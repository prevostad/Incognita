#!/usr/bin/env bash
# Offline test of the task selection of scripts/loop.sh (dry run, one pass) on fake worlds: a local
# bare repository as origin and a fake `gh` answering from JSON files. Needs git, jq, python3.
# No GitHub, no sudo, no Claude. Usage: bash scripts/test-loop.sh
set -u -o pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fails=0
FAKE=$t/fake; export FAKE
mkdir -p "$FAKE/bin"
# The agents' env file: a throwaway path, never the real one (the loop reads the usage with its token);
# never the real Tau Ceti pacer either (the fallback reader of the usage).
export INCOGNITA_AGENT_ENV=$t/agent.env INCOGNITA_TAUCETI_BIN=/nonexistent/tauceti
# Tau Ceti's rubrics are off by default (2026-11-20): their tests turn them all on.
export INCOGNITA_RUBRICS=correctness,reuse,scope,attribution,api-design,generality,placement,naming,documentation,proof-quality,quality-pass

cat > "$FAKE/bin/gh" <<'GH'
#!/usr/bin/env bash
# fake gh: answers from $FAKE/*.json; applies --jq like gh does
jqf=""; args=()
while [ $# -gt 0 ]; do case "$1" in --jq) jqf=$2; shift 2 ;; *) args+=("$1"); shift ;; esac; done
set -- "${args[@]}"
out() { if [ -n "$jqf" ]; then jq -r "$jqf"; else cat; fi; }
path=""; for a in "$@"; do case "$a" in repos/*) path=$a ;; esac; done
case "$1" in
  api)
    case "$path" in
      "") [[ " $* " == *" user "* ]] && echo '{"login": "owner"}' | out ;;
      */statuses*) sha=${path#*/commits/}; sha=${sha%%/*}; cat "$FAKE/statuses-$sha.json" 2>/dev/null || echo '[]' ;;
      */comments*) n=${path#*/issues/}; n=${n%%/*}; cat "$FAKE/comments-$n.json" 2>/dev/null || echo '[]' ;;
      */actions/runs*) sha=$(printf '%s' "$path" | sed -n 's/.*head_sha=\([0-9a-f]*\).*/\1/p')
                       if [ -n "$sha" ] && [ -f "$FAKE/runs-$sha.json" ]; then out < "$FAKE/runs-$sha.json"
                       else echo '{"workflow_runs": []}' | out; fi ;;
      *) echo '{}' | out ;;
    esac ;;
  pr)
    case "$2" in
      # Closed pull requests with a label: $FAKE/closed-<label>.json (--search: closed-unmerged.json); GitHub fails on that list when
      # $FAKE/fail-label-<label>.json exists.
      list) lab=""; prev=""; for a in "$@"; do [ "$prev" = --label ] && lab=$a; [ "$prev" = --search ] && lab=unmerged; prev=$a; done
            [ -n "$lab" ] && [ -e "$FAKE/fail-label-$lab.json" ] && { echo "HTTP 502" >&2; exit 1; }
            if [[ " $* " == *" --state open "* ]]; then cat "$FAKE/prs.json"
            elif [ -n "$lab" ] && [ -f "$FAKE/closed-$lab.json" ]; then cat "$FAKE/closed-$lab.json"
            else echo '[]'; fi | out ;;
      view) jq --argjson n "$3" '.[] | select(.number == $n) + {state: "OPEN"}' "$FAKE/prs.json" | out ;;
      *) exit 0 ;;
    esac ;;
  *) echo '[]' | out ;;
esac
GH
chmod +x "$FAKE/bin/gh"
export PATH=$FAKE/bin:$PATH

# world <known-first-line> [paper-on-main [kind]]: a fresh origin with an approved roadmap.
world() {
  rm -rf "${t:?}/origin.git" "${t:?}/repo" "${t:?}/w" "${t:?}/home"; rm -f "${FAKE:?}"/*.json
  git init -q --bare -b main "$t/origin.git"
  git init -q -b main "$t/w"; cd "$t/w" || exit 1
  git config user.name t; git config user.email t@t
  mkdir -p roadmaps/BB
  printf '# Roadmap\n\n| | |\n|---|---|\n| Status | **approved** (2026-11-14) |\n| Domain | `bandits` |\n\n## Open directions\n\n- **D1. One.** Text.\n' > roadmaps/BB/ROADMAP.md
  printf '%s\n' "$1" > roadmaps/BB/KNOWN.md
  mkdir -p catalogue/results; echo '# Proof markers' > catalogue/results/README.md   # not material to garden
  if [ -n "${2:-}" ]; then
    mkdir -p "papers/$2"; printf 'roadmap = "BB"\nkind = "%s"\ndirections = ["D1"]\n' "${3:-internal}" > "papers/$2/META.toml"
    echo x > "papers/$2/paper.tex"
  fi
  git add -A; git commit -qm main; git push -q "$t/origin.git" main
  git clone -q "$t/origin.git" "$t/repo"
  echo '[]' > "$FAKE/prs.json"
}
# free_items: BB gets directions D2-D5 too, so that it is not exhausted (scripts/certify.py items --free).
free_items() {
  on_main roadmaps/BB/ROADMAP.md "$(printf '# Roadmap

| | |
|---|---|
| Status | **approved** (2026-11-14) |
| Domain | `bandits` |

## Open directions

- **D1. One.** Text.
- **D2. Two.** Text.
- **D3. Three.** Text.
- **D4. Four.** Text.
- **D5. Five.** Text.
')"
}
# pr <number> <role> <target> [draft]: a PR adding a paper (write-paper) or a file, head in refs/pull/N/head
pr() {
  local n=$1 role=$2 target=$3 draft=${4:-false} sha
  cd "$t/w" || exit 1
  git checkout -q -B "pr$n" main
  if [ "$role" = write-paper ]; then mkdir -p "papers/P10$n-new"; printf 'roadmap = "BB"\n' > "papers/P10$n-new/META.toml"
  else mkdir -p literature; echo "$n" > "literature/n$n.md"; fi
  git add -A; git commit -qm "pr $n"; sha=$(git rev-parse HEAD)
  addpr "$n" "$role" "$target" "$sha" "$draft"
}
# prx <number> <role> <target> <commands>: a PR whose head is made by the commands (run in $t/w on a
# branch from main; they may commit; what they leave is committed last).
prx() {
  local n=$1 role=$2 target=$3 sha; shift 3
  cd "$t/w" || exit 1
  git checkout -q -B "pr$n" main
  eval "$*" >/dev/null
  git add -A; git commit -qm "pr $n" >/dev/null 2>&1; sha=$(git rev-parse HEAD)
  addpr "$n" "$role" "$target" "$sha" false
}
addpr() {  # number role target sha draft: push the head and add the PR to the fake GitHub
  local n=$1 role=$2 target=$3 sha=$4 draft=$5
  git push -q "$t/origin.git" "+$sha:refs/pull/$n/head"
  git checkout -q main
  jq --argjson n "$n" --arg r "$role" --arg tg "$target" --arg h "$sha" --argjson d "$draft" \
    '. + [{number: $n, title: "PR \($n)", body: "Role: `\($r)`. Target: `\($tg)`. Model: `m`.\n\ntext",
      headRefName: "agent/\($r)-\($n)", headRefOid: $h, isCrossRepository: false, isDraft: $d,
      labels: (if $d then [{name: "incomplete"}] else [] end), mergeable: "MERGEABLE", author: {login: "owner"},
      baseRefName: "main", createdAt: "", updatedAt: "",
      statusCheckRollup: ([{name: "Build and check", status: "COMPLETED", conclusion: "SUCCESS"}]
        + (if $r == "write-paper" or $r == "revise"
           then [{name: "Compile papers", status: "COMPLETED", conclusion: "SUCCESS"}] else [] end))}]' \
    "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
  echo "$sha"
}
owner_pr() {  # <pr> <branch>: the pull request is the owner's (branch owner/*, model owner)
  jq --argjson n "$1" --arg b "$2" \
    'map(if .number == $n then (.headRefName = $b | .body |= sub("Model: `m`"; "Model: `owner`")) else . end)' \
    "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
}
check() {  # <pr> <check name> <conclusion>: set the conclusion of a check of a PR
  jq --argjson n "$1" --arg c "$2" --arg v "$3" \
    'map(if .number == $n then .statusCheckRollup |= ([.[] | select(.name != $c)] + [{name: $c, status: "COMPLETED", conclusion: $v}]) else . end)' \
    "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
}
on_main() {  # <path> <content>: commit a file on main (origin) and refresh the loop's clone
  cd "$t/w" || exit 1
  mkdir -p "$(dirname "$1")"; printf '%s\n' "$2" > "$1"
  git add -A; git commit -qm "main: $1"; git push -q "$t/origin.git" main
}
nopass() {  # the dry pass must NOT print this fragment
  local out
  out=$(cd "$t/repo" && INCOGNITA_REPO=$t/repo INCOGNITA_HOME=$t/home INCOGNITA_GH_REPO=o/r INCOGNITA_DRY_RUN=1 \
    INCOGNITA_DEADLINE_EPOCH=$(( $(date +%s) + 36000 )) bash "$here/loop.sh" 2>&1)
  if [[ "$out" != *"$2"* && "$out" == *"dry run: one pass done"* ]]; then echo "ok   $1"
  else echo "FAIL $1 (did not want \"$2\", or the pass did not end)"; printf '%s\n' "$out" | grep -E '== task|would|error|fatal' | head -n 5; fails=$(( fails + 1 )); fi
}
status() {  # sha context role verdict state
  local f=$FAKE/statuses-$1.json
  [ -f "$f" ] || echo '[]' > "$f"
  jq --arg c "$2" --arg d "role=$3 verdict=$4 pr=1" --arg s "$5" \
    '. + [{context: $c, state: $s, description: $d, creator: {login: "owner"}, created_at: "2026-11-14T10:00:00Z"}]' \
    "$f" > "$f.tmp" && mv "$f.tmp" "$f"
}
comment() {  # pr author first-line rest-of-body created_at: add a comment to the fake GitHub
  local f=$FAKE/comments-$1.json
  [ -f "$f" ] || echo '[]' > "$f"
  jq --arg u "$2" --arg b "$(printf '%s\n%s' "$3" "$4")" --arg c "$5" \
    '. + [{user: {login: $u}, body: $b, created_at: $c, html_url: "u"}]' "$f" > "$f.tmp" && mv "$f.tmp" "$f"
}
C() { python3 "$here/certify.py" --repo "$t/w" "$@"; }
PROPOSAL='mkdir -p roadmaps/NewArea; printf "# R\n\n| | |\n|---|---|\n| Status | **proposed** (by propose-roadmap, m, d) |\n| Domain | \`bandits\` |\n\n- **D1. A.** x\n" > roadmaps/NewArea/ROADMAP.md; printf "Reviewed by owner: no\n" > roadmaps/NewArea/KNOWN.md'
pass() {  # expected "== task: ..." or "would merge" fragment
  local out
  out=$(cd "$t/repo" && INCOGNITA_REPO=$t/repo INCOGNITA_HOME=$t/home INCOGNITA_GH_REPO=o/r INCOGNITA_DRY_RUN=1 \
    INCOGNITA_DEADLINE_EPOCH=$(( $(date +%s) + 36000 )) bash "$here/loop.sh" 2>&1)
  if [[ "$out" == *"$2"* ]]; then echo "ok   $1"; else echo "FAIL $1 (wanted \"$2\")"; printf '%s\n' "$out" | grep -E '== task|would|FAIL|error|fatal' | head -n 5; fails=$(( fails + 1 )); fi
}

world "Reviewed by owner: 2026-11-14"
pass "an approved, reviewed roadmap gets a paper" "== task: write-paper BB"
pass "task.md gives the number of the new paper" 'a new directory `papers/P000-<slug>/`'
pass "task.md gives the roadmap and its KNOWN.md" 'KNOWN.md: `roadmaps/BB/KNOWN.md`'
world "Reviewed by owner: no (draft)"
pass "KNOWN not reviewed: no paper, nothing to do: the loop sleeps (no bibliographer without a target)" "dry run: one pass done (rc 10)"
nopass "nothing to do: no fallback bibliographer (owner, 2026-12-07)" "== task: bibliographer"
on_main catalogue/results/P001-x.toml "$(printf 'paper = "P001-x"
label = "thm:main"
status = "proved"
')"
nopass "a proof marker but no paper entirely Lean-verified: no gardening (owner, 2026-11-17)" "== task: garden -"
world "Reviewed by owner: 2026-11-14" P001-old definitions
pass "formalisation before writing" "== task: formalize-statements P001-old"
# L6: the definitions paper and the dependencies are frozen first; one statements PR per roadmap.
world "Reviewed by owner: 2026-11-14" P000-setting definitions
on_main papers/P001-x/META.toml "$(printf 'roadmap = "BB"\nkind = "internal"\ndirections = ["D1"]\n')"
pass "the definitions paper (P000) is frozen first" "== task: formalize-statements P000-setting"
on_main Statements/P000/defs.lock x
pass "then the papers of its roadmap" "== task: formalize-statements P001-x"
on_main papers/P002-y/META.toml "$(printf 'roadmap = "BB"\nkind = "internal"\ndirections = ["D1"]\n')"
h=$(prx 41 formalize-statements P001-x 'mkdir -p Statements/P001; echo s > Statements/P001/a.lean')
check 41 "Build and check" IN_PROGRESS
nopass "one statements pull request per roadmap" "== task: formalize-statements P002-y"
world "Reviewed by owner: 2026-11-14" P000-setting definitions
on_main Statements/P000/defs.lock x
on_main papers/P001-x/META.toml "$(printf 'roadmap = "BB"\nkind = "internal"\ndirections = ["D1"]\ndepends_on = ["P002v1:thm:main"]\n')"
on_main papers/P002-y/META.toml "$(printf 'roadmap = "BB"\nkind = "internal"\ndirections = ["D1"]\n')"
pass "a paper waits for the frozen statements of its dependencies" "== task: formalize-statements P002-y"
# The definitions paper stays first when it already has frozen statements and still needs some, even
# if a paper with a lower number is waiting (2026-12-10: P007 behind P001 and P004).
world "Reviewed by owner: 2026-11-14" P003-setting definitions
on_main Statements/P003/main_thm.lock x
on_main papers/P003-setting/statement-corrections.md "$(printf '## SC1 (d)\n- Frozen statement: Incognita.Statements.P003.main_thm')"
on_main papers/P001-x/META.toml "$(printf 'roadmap = "BB"\nkind = "internal"\ndirections = ["D1"]\n')"
pass "the definitions paper first, also after its first statements" "== task: formalize-statements P003-setting"
on_main papers/P002-bad/META.toml 'version = ['
pass "the states of the papers cannot be read: said in the log" "certify.py states failed: only repairs, revisions and reviews in this pass"
nopass "and no task on an unknown state" "== task: "
world "Reviewed by owner: 2026-11-14"
on_main papers/P001-old/META.toml "$(printf 'roadmap = "BB"\nkind = "internal"\ndirections = ["D9"]\n')"
# Owner, 2026-11-17: by default (INCOGNITA_ACCEPTED_UNVERIFIED_MAX=1) an accepted paper not verified
# in Lean stops write-paper in its roadmap.
nopass "formalise first: an accepted paper not verified blocks writing" "== task: write-paper BB"
on_main catalogue/results/P001-old.toml "$(printf 'paper = "P001-old"\nlabel = "thm:main"\nstatus = "proved"\n')"; on_main Statements/P001/a.lock x
nopass "without the audit of main, a paper whose markers say proved is not verified" "== task: write-paper BB"
on_main papers/P001-old/withdrawn.md ""
pass "a withdrawn paper does not, even with an empty withdrawn.md" "== task: write-paper BB"
(cd "$t/w" && git rm -q papers/P001-old/withdrawn.md && git commit -qm "main: back" && git push -q "$t/origin.git" main)
export INCOGNITA_ACCEPTED_UNVERIFIED_MAX=2
pass "no definitions paper on main: no statements yet, a paper instead" "== task: write-paper BB"
h=$(pr 42 write-paper BB)
check 42 "Build and check" IN_PROGRESS
nopass "no definitions paper on main: one paper in review at a time" "== task: write-paper BB"
unset INCOGNITA_ACCEPTED_UNVERIFIED_MAX
# The incident of 2026-12-07 (AMELIORATIONS piste 35, #221 and #226): writing blocked by an accepted
# paper not verified, its statements pull request waiting for CI, nothing else ready: the loop used
# to start an untargeted bibliographer; it now sleeps and looks again.
world "Reviewed by owner: 2026-11-14" P000-setting definitions
free_items
on_main Statements/P000/defs.lock x
on_main papers/P001-x/META.toml "$(printf 'roadmap = "BB"
kind = "internal"
directions = ["D1"]
')"
h=$(prx 47 formalize-statements P001-x 'mkdir -p Statements/P001; echo s > Statements/P001/a.lean')
check 47 "Build and check" IN_PROGRESS
pass "Lean pull request waiting for CI, writing blocked: the loop sleeps" "dry run: one pass done (rc 10)"
nopass "Lean pull request waiting for CI, writing blocked: no fallback bibliographer" "== task: bibliographer"
world "Reviewed by owner: 2026-11-14"
h=$(pr 5 write-paper BB)
pass "a new paper PR goes to referee-scope" "== task: referee-scope 5"
status "$h" "Referee scope" referee-scope accept success
pass "scope accepted: referee-proofs" "== task: referee-proofs 5"
status "$h" "Referee proofs" referee-proofs major failure
pass "a gap: revise" "== task: revise 5"
world "Reviewed by owner: 2026-11-14"
h=$(pr 6 write-paper BB)
status "$h" "Referee scope" referee-scope accept success
status "$h" "Referee proofs" referee-proofs accept success
status "$h" "Incognita review" referees accept success
pass "both referees accept: merged" "would merge #6"
world "Reviewed by owner: 2026-11-14"
h=$(pr 7 write-paper BB)
jq '.[0].statusCheckRollup = [{name: "Build and check", status: "COMPLETED", conclusion: "SUCCESS"}] | .[0].isCrossRepository = true' \
  "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
pass "fork PRs are ignored" "== task: write-paper BB"
world "Reviewed by owner: 2026-11-14"
h=$(pr 8 bibliographer -)
status "$h" "Incognita review" review-pr request_changes failure
pass "changes requested: fix-pr" "== task: fix-pr 8"
world "Reviewed by owner: 2026-11-14"
h=$(pr 9 bibliographer -)
f=$FAKE/statuses-$h.json; echo '[{"context": "Incognita review", "state": "success", "description": "role=review-pr verdict=approve pr=9", "creator": {"login": "github-actions[bot]"}, "created_at": "2026-11-14T10:00:00Z"}]' > "$f"
pass "a workflow's status is not trusted: review-pr" "== task: review-pr 9"
world "Reviewed by owner: 2026-11-14"
h=$(pr 10 prove P001-x true)
pass "an incomplete draft is continued" "== task: fix-pr 10"

# Papers: the check "Compile papers" (workflow Papers) counts; repairs of paper PRs go to revise.
world "Reviewed by owner: 2026-11-14"
h=$(pr 11 write-paper BB true)
pass "an incomplete paper draft is continued by revise" "== task: revise 11"
mkdir -p "$t/home/state/lifetime"; echo 2 > "$t/home/state/lifetime/stall_11"
pass "a draft two rounds without progress is still continued" "== task: revise 11"
echo 3 > "$t/home/state/lifetime/stall_11"
pass "a draft three rounds in a row without progress is set aside" "would set #11 aside"
rm -f "$t/home/state/lifetime/stall_11"
# The research phase of a new paper (AGENTS.md §3; owner, 2026-12-19): a draft labelled `research`.
research() {  # <pr> <labels, comma-separated>: the pull request is a draft with these labels
  jq --argjson n "$1" --arg l "$2" \
    'map(if .number == $n then (.isDraft = true | .labels = ($l | split(",") | map(select(. != "")) | map({name: .}))) else . end)' \
    "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
}
judged() {  # <pr> <sha> <score> <created_at>: a draft-judge report on that head
  comment "$1" owner "<!-- incognita:draft-judge:$2 -->" "$(printf 'Verdict: %s/10\n\nreport' "$3")" "$4"
}
world "Reviewed by owner: 2026-11-14"
h=$(pr 15 write-paper BB); research 15 research
pass "a research draft not judged on its head: draft-judge" "== task: draft-judge 15"
nopass "a research draft is not refereed" "== task: referee-scope 15"
judged 15 "$h" 5 2026-12-20T01:00:00Z
pass "judged 5/10: a research round" "== task: revise 15"
pass "the research round reads the judge's score, the judgement number and the rule" 'rated the interest of this draft 5/10, judgement 1 of at most 4'
pass "the research round is told when the phase ends" 'rates the paper 7/10 or more, after its judgement 4'
judged 15 "$h" 7 2026-12-20T02:00:00Z
pass "judged 7/10: submitted to the referees" "would submit #15 to the referees (draft-judge rated its interest 7/10)"
nopass "judged 7/10: no research round" "== task: revise 15"
world "Reviewed by owner: 2026-11-14"
h=$(pr 16 write-paper BB); research 16 research
judged 16 0000000000000000000000000000000000000000 3 2026-12-20T01:00:00Z
comment 16 owner "<!-- incognita:rebase:$h -->" "Rebased on main." 2026-12-20T02:00:00Z
pass "a mechanical rebase since the judgement: not judged again" "== task: revise 16"
comment 16 owner "<!-- incognita:revise-fix:$h -->" "Research round: pushed \`$h\`." 2026-12-20T03:00:00Z
pass "a round pushed without a new result: not judged again" "== task: revise 16"
comment 16 owner "<!-- incognita:revise-fix:$h -->" "Research round: pushed \`$h\`. New result: \`thm:b\`." 2026-12-20T04:00:00Z
pass "a new result since the judgement: judged again" "== task: draft-judge 16"
judged 16 "$h" 4 2026-12-20T05:00:00Z
mkdir -p "$t/home/state/lifetime"; echo 1 > "$t/home/state/lifetime/stall_16"
pass "a research round without a new result after a judgement: submitted" "would submit #16 to the referees (a research round after a judgement found no new result)"
world "Reviewed by owner: 2026-11-14"
h=$(pr 17 write-paper BB); research 17 research
for i in 1 2 3; do judged 17 0000000000000000000000000000000000000000 3 "2026-12-20T0$i:00:00Z"; done
judged 17 "$h" 4 2026-12-20T05:00:00Z
pass "the fourth judgement: submitted as it stands" "would submit #17 to the referees (4 judgements (last: 4/10))"
world "Reviewed by owner: 2026-11-14"
h=$(pr 18 write-paper BB); research 18 research,incomplete
pass "a research draft cut before the end: continued first" "== task: revise 18"
pass "a research draft cut before the end: continued as an incomplete draft" "Continue the incomplete work of this draft"
judged 18 "$h" 4 2026-12-20T01:00:00Z
mkdir -p "$t/home/state/lifetime"; echo 3 > "$t/home/state/lifetime/stall_18"
pass "a rated draft three rounds without progress: submitted, not set aside" "would submit #18 to the referees (3 rounds in a row without a new result after a judgement)"
nopass "a rated draft three rounds without progress: not set aside" "would set #18 aside"
world "Reviewed by owner: 2026-11-14"
h=$(pr 12 write-paper BB)
check 12 "Build and check" FAILURE
pass "a paper whose build failed: revise (not fix-pr)" "== task: revise 12"
world "Reviewed by owner: 2026-11-14"
h=$(pr 13 write-paper BB)
check 13 "Compile papers" FAILURE
status "$h" "Referee scope" referee-scope accept success
status "$h" "Referee proofs" referee-proofs accept success
status "$h" "Incognita review" referees accept success
nopass "accepted but LaTeX fails: not merged" "would merge #13"
pass "accepted but LaTeX fails: revise" "== task: revise 13"
world "Reviewed by owner: 2026-11-14"
h=$(pr 14 write-paper BB)
jq 'map(.statusCheckRollup |= map(select(.name != "Compile papers")))' "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
nopass "Compile papers missing: no referee yet" "== task: referee-scope 14"

# Errata and statement corrections (AGENTS.md §6.6).
world "Reviewed by owner: 2026-11-14" P001-old
on_main papers/P001-old/errata.md "$(printf '## E1 (d)\n- Node: thm:main')"
pass "a disputed paper is revised" "== task: revise P001-old"
pass "task.md names the errata entries" "for the errata entries E1"
world "Reviewed by owner: 2026-11-14" P001-old definitions
on_main Statements/P001/main_thm.lock "x"
on_main papers/P001-old/errata.md "$(printf '## E1 (d)\n- Node: thm:main\nRevised in the version of d: x')"
pass "an erratum revised in a new version: corrected statements to freeze" "== task: formalize-statements P001-old"
world "Reviewed by owner: 2026-11-14" P001-old definitions
on_main Statements/P001/main_thm.lock "x"
on_main papers/P001-old/statement-corrections.md "$(printf '## SC1 (d)\n- Frozen statement: Incognita.Statements.P001.main_thm')"
pass "a statement correction: corrected statement to freeze" "== task: formalize-statements P001-old"
pass "task.md names the entries to resolve" "Entries to resolve: SC1"
on_main papers/P001-old/paper.tex "$(printf '\\begin{document}\n\\begin{theorem}\\label{thm:main}x\\end{theorem}\n\\begin{proposition}\\label{prop:b}y\\end{proposition}\n\\end{document}')"
pass "an entry does not hide the results without a frozen statement" "none yet: thm:main prop:b"
world "Reviewed by owner: 2026-11-14" P001-old definitions
on_main Statements/P001/main_thm.lock "x"
on_main papers/P001-old/statement-corrections.md "$(printf '## SC1 (d)\n- Frozen statement: Incognita.Statements.P001.main_thm\nResolved by Incognita.Statements.P001.main_thm_v2')"
nopass "a resolved correction needs nothing" "== task: formalize-statements P001-old"
# The corrections of accepted papers come before any new proof (owner, 2026-12-22; P009's erratum
# waited behind `prove` for a whole night). In each world a frozen statement is still open.
open_statement() {  # P001's main_thm is frozen and open
  on_main Statements/P001/main_thm.lock "x"
}
audited() {  # the audit of main as it stands (its last commit): P001's main_thm is open
  mkdir -p "$t/home/state/audit"
  printf 'P001 main_thm open\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
}
world "Reviewed by owner: 2026-11-14" P001-old definitions
open_statement; audited
pass "no correction waits: the open statement is proved" "== task: prove P001-old"
on_main papers/P001-old/errata.md "$(printf '## E1 (d)\n- Node: thm:main')"; audited
pass "a disputed paper with an open statement: revised before it is proved" "== task: revise P001-old"
nopass "a disputed paper with an open statement: no proof first" "== task: prove P001-old"
mkdir -p "$t/home/state/nights/$(date +%F)/attempts"
printf '1 fail x\n2 fail x\n' > "$t/home/state/nights/$(date +%F)/attempts/revise_P001-old"
pass "its revision failed twice tonight: the proofs go on" "== task: prove P001-old"
rm -f "$t/home/state/nights/$(date +%F)/attempts/revise_P001-old"
on_main papers/P001-old/errata.md "$(printf '## E1 (d)\n- Node: thm:main\nRevised in the version of d: x')"; audited
pass "a revised erratum with an open statement: the corrected statement is frozen first" "== task: formalize-statements P001-old"
on_main papers/P001-old/errata.md "$(printf '## E1 (d)\n- Node: thm:main\nRevised in the version of d: x\nResolved by the version of d: no frozen statement changes')"; audited
pass "a resolved erratum: the proofs go on" "== task: prove P001-old"

# A presentation revision of an accepted paper by the owner (branch owner/*, role revise, AGENTS.md
# 5.6): refereed, revised and merged like a paper pull request; its paper is busy meanwhile.
PRESENTATION='echo v2 > papers/P002-x/paper.tex; printf "roadmap = \"BB\"\nkind = \"internal\"\ndirections = [\"D1\"]\nversion = 2\n" > papers/P002-x/META.toml; echo d > papers/P002-x/DOSSIER.md; mkdir -p papers/P002-x/notebook; echo n > papers/P002-x/notebook/NOTEBOOK.md'
world "Reviewed by owner: 2026-11-14" P002-x
h=$(prx 71 revise P002-x "$PRESENTATION")
owner_pr 71 owner/p002-v2
pass "a presentation revision of the owner goes to referee-scope" "== task: referee-scope 71"
pass "task.md says it is a presentation revision" 'a **presentation revision** of the accepted paper `P002-x`'
status "$h" "Referee scope" referee-scope major failure
pass "the proofs are refereed before its revision" "== task: referee-proofs 71"
status "$h" "Referee proofs" referee-proofs accept success
pass "a major on a presentation revision: revise on its branch" "== task: revise 71"
world "Reviewed by owner: 2026-11-14" P002-x
h=$(prx 72 revise P002-x "$PRESENTATION")
owner_pr 72 owner/p002-v2
for c in "Referee scope:referee-scope" "Referee proofs:referee-proofs" "Incognita review:referees"; do status "$h" "${c%%:*}" "${c#*:}" accept success; done
pass "an accepted presentation revision is merged (paths of revise, DOSSIER.md included)" "would merge #72 (paper"
world "Reviewed by owner: 2026-11-14" P002-x
on_main papers/P002-x/errata.md "$(printf '## E1 (d)\n- Node: thm:main')"
h=$(prx 73 revise P002-x "$PRESENTATION")
owner_pr 73 owner/p002-v2
check 73 "Build and check" IN_PROGRESS
nopass "a presentation revision in review makes its paper busy for revise" "== task: revise P002-x"
h=$(prx 74 prove P002-x 'mkdir -p Incognita; echo l > Incognita/L.lean')
owner_pr 74 owner/prove
nopass "an owner/ branch with another role is ignored" "== task: review-pr 74"

# Roadmap proposals (AGENTS.md section 4): review, veto window, scripted approval, merge.
world "Reviewed by owner: 2026-11-14"
h=$(prx 21 propose-roadmap BB "$PROPOSAL")
pass "a roadmap proposal goes to review-roadmap" "== task: review-roadmap 21"
status "$h" "Incognita review" review-roadmap request_changes failure
pass "changes requested on a proposal: fix-pr" "== task: fix-pr 21"
world "Reviewed by owner: 2026-11-14"
h=$(prx 22 propose-roadmap BB "$PROPOSAL")
status "$h" "Incognita review" review-roadmap approve success
pass "an approved proposal opens its veto window" "would comment on #22 (veto-window)"
nopass "an approved proposal is not merged without the scripted approval" "would merge #22"
comment 22 owner "<!-- incognita:veto-window:$h -->" "$(printf 'Veto window.\nWindow: 2026-01-01 to 2026-01-03')" "2026-01-01T22:00:00Z"
pass "after the veto window: the scripted approval" "would push a scripted commit (approved) to #22"
comment 22 owner "veto: not this area" "" "2026-01-02T08:00:00Z"
nopass "a veto of the owner stops it" "would push a scripted commit (approved)"
comment 22 owner "approve, after all" "" "2026-01-02T09:00:00Z"
pass "the owner's latest word wins" "would push a scripted commit (approved) to #22"
world "Reviewed by owner: 2026-11-14"
h=$(prx 26 propose-roadmap BB "$PROPOSAL")
status "$h" "Incognita review" review-roadmap approve success
comment 26 owner "approve" "" "2026-01-01T08:00:00Z"
comment 26 owner "<!-- incognita:fix-pr:$h -->" "Fix round: pushed." "2026-01-02T08:00:00Z"
nopass "an approval written before the last fix round does not count" "would push a scripted commit"
world "Reviewed by owner: 2026-11-14"
h=$(prx 23 propose-roadmap BB "${PROPOSAL//bandits/games}")
status "$h" "Incognita review" review-roadmap approve success
pass "a new domain waits for the owner" "would comment on #23 (owner-approval)"
comment 23 owner "<!-- incognita:veto-window:$h -->" "$(printf 'Veto window.\nWindow: 2026-01-01 to 2026-01-03')" "2026-01-01T22:00:00Z"
nopass "a new domain is never approved by the window" "would push a scripted commit"
comment 23 owner "Approve" "" "2026-01-02T09:00:00Z"
pass "a new domain approved by the owner's comment" "would push a scripted commit (approved) to #23"
world "Reviewed by owner: 2026-11-14"
h=$(prx 24 propose-roadmap BB "$PROPOSAL"'; git add -A; git commit -qm proposal; python3 "$here/certify.py" --repo "$t/w" approve-roadmap --base main --text "by the loop on 2026-01-03: test"')
status "$h" "Incognita review" review-roadmap approve success
status "$h" "Incognita loop" loop approved success
pass "a scripted approval is merged" "would merge #24 (roadmap"
comment 24 owner "veto: too early" "" "2026-01-05T08:00:00Z"
nopass "a veto written after the scripted approval stops the merge (S5)" "would merge #24"
world "Reviewed by owner: 2026-11-14"
h=$(prx 27 propose-roadmap BB "$PROPOSAL")
status "$h" "Incognita review" review-roadmap approve success
comment 27 owner "approve" "" "2026-01-01T08:00:00Z"
comment 27 owner "<!-- incognita:review-roadmap:$h -->" "Verdict: approve" "2026-01-01T09:00:00Z"
nopass "an approval written before the review-roadmap report does not count (S5)" "would push a scripted commit"
comment 27 owner "approve" "" "2026-01-01T10:00:00Z"
pass "an approval written after it counts" "would push a scripted commit (approved) to #27"
h=$(prx 25 propose-roadmap BB "$PROPOSAL"'; git add -A; git commit -qm proposal; sed -i "s/proposed/approved/" roadmaps/NewArea/ROADMAP.md; echo "- **D2. B.** y" >> roadmaps/NewArea/ROADMAP.md')
jq 'map(select(.number == 25))' "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
status "$h" "Incognita review" review-roadmap approve success
status "$h" "Incognita loop" loop approved success
nopass "a forged approval commit is never merged" "would merge #25"

# Accepted papers: merged as reviewed; then the open questions rated by the scope referee become
# candidate directions, by a pull request of the loop itself (L1).
PAPER='mkdir -p papers/P130-new; printf "roadmap = \"BB\"\nkind = \"internal\"\ndirections = [\"D1\"]\nauthors = [\"m\"]\nversion = 1\ndepends_on = []\n" > papers/P130-new/META.toml; printf "%s\n" "\\title{New}" "\\section{Open questions}" "\\begin{openquestion}[Q]\\label{oq:q}" "Is it true for every grid?" "\\end{openquestion}" > papers/P130-new/paper.tex'
SCOPE=$(printf 'Verdict: accept\n\n## Open questions\n| Question | Interest | Novelty | Fit | Candidate | Reason |\n|---|---|---|---|---|---|\n| oq:q | high | open | D1 | yes | |')
world "Reviewed by owner: 2026-11-14"
h=$(prx 31 write-paper BB "$PAPER")
for c in "Referee scope:referee-scope" "Referee proofs:referee-proofs" "Incognita review:referees"; do status "$h" "${c%%:*}" "${c#*:}" accept success; done
comment 31 owner "<!-- incognita:referee-scope:$h -->" "$SCOPE" "2026-11-14T10:00:00Z"
pass "an accepted paper is merged as reviewed" "would merge #31 (paper"
nopass "no scripted commit in a paper's pull request" "would push a scripted commit"
world "Reviewed by owner: 2026-11-14"
cd "$t/w" && eval "$PAPER" && git add -A && git commit -qm "P130 (#31)" && git push -q "$t/origin.git" main
h0=$(git -C "$t/w" rev-parse HEAD)
mkdir -p "$t/home/state/candidates"; echo "31 $h0 P130-new" > "$t/home/state/candidates/P130-new"
comment 31 owner "<!-- incognita:referee-scope:$h0 -->" "$(printf 'Verdict: accept\n\n## Open questions\n| Question | Interest | Novelty | Fit | Candidate | Reason |\n|---|---|---|---|---|---|\n| oq:q | high | open | D1 | no | |')" "2026-11-14T09:00:00Z"
comment 31 owner "<!-- incognita:referee-scope:$h0 -->" "$SCOPE" "2026-11-14T10:00:00Z"
pass "after the merge: a pull request of candidate directions (latest rating wins, L8)" "would open a pull request of candidate directions from P130-new (#31)"
printf '%s\n' "$SCOPE" > "$t/scope.md"
h=$(prx 35 loop P130-new 'C add-candidates --paper P130-new --report "$t/scope.md" --pr 31 --head 0123456789abcdef')
status "$h" "Incognita loop" loop directions success
pass "the loop's pull request of candidate directions is merged" "would merge #35 (scripted, categories: directions)"
nopass "it gets no reviewer and no second pull request" "== task: review-pr 35"
jq 'map(if .number == 35 then .mergeable = "CONFLICTING" else . end)' "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
pass "a conflicting one is closed (and made again on the new main)" "would close the conflicting pull request #35"
world "Reviewed by owner: 2026-11-14"
cd "$t/w" && eval "$PAPER" && git add -A && git commit -qm "P130 (#31)" && git push -q "$t/origin.git" main
printf '%s\n' "$SCOPE" > "$t/scope.md"
h=$(prx 36 loop P130-new 'C add-candidates --paper P130-new --report "$t/scope.md" --pr 31 --head 0123456789abcdef; mkdir -p literature; echo x > literature/smuggled.md')
status "$h" "Incognita loop" loop directions success
nopass "a scripted pull request that does more is never merged" "would merge #36"
world "Reviewed by owner: 2026-11-14"
h=$(prx 33 write-paper BB "$PAPER")
for c in "Referee scope:referee-scope" "Referee proofs:referee-proofs" "Incognita review:referees"; do status "$h" "${c%%:*}" "${c#*:}" accept success; done
pass "an accepted paper without candidates is merged at once" "would merge #33 (paper"

# A paper rejected by a referee is closed; reopened by the owner, it is revised (L10).
world "Reviewed by owner: 2026-11-14"
h=$(pr 51 write-paper BB)
status "$h" "Referee scope" referee-scope reject failure
pass "a referee's reject closes the paper" "would close #51 as rejected"
comment 51 owner "<!-- incognita:rejected:$h -->" "Closed by the script: referee-scope: reject." "2026-11-14T09:00:00Z"
pass "reopened by the owner: a revision round instead" "== task: revise 51"
pass "and its round count starts again" "Revision round 1 of 4"

# The bibliographer works on the paper that waits for it (L9).
world "Reviewed by owner: 2026-11-14"
on_main papers/P001-ext/META.toml "$(printf 'roadmap = "BB"\nkind = "external"\ndirections = ["D1"]\nsource = "[GMS19]"\n')"
pass "an external paper without its source note: the bibliographer on it" "== task: bibliographer P001-ext"
pass "task.md names the paper" 'The paper `P001-ext` waits for you'

# Roadmaps without free items get proposals; the periodic proposal.
world "Reviewed by owner: 2026-11-14"
on_main roadmaps/BB/ROADMAP.md "$(printf '# Roadmap\n\n| | |\n|---|---|\n| Status | **approved** (2026-11-14) |\n| Domain | `bandits` |\n\n- **D1. One.** **On hold**.')"
pass "an exhausted roadmap gets a proposal" "== task: propose-roadmap BB"
pass "the proposer gets the roadmaps and the items" '`items.md` `roadmaps.md`'
world "Reviewed by owner: no"
mkdir -p "$t/home/state"; echo 2026-01-01 > "$t/home/state/first-night"
nopass "no periodic proposal by default (L11)" "== task: propose-roadmap -"
export INCOGNITA_PROPOSE_EVERY=7
pass "a periodic proposal every INCOGNITA_PROPOSE_EVERY nights, when the owner sets it" "== task: propose-roadmap -"
unset INCOGNITA_PROPOSE_EVERY

# write-paper reads the open, rejected and set-aside pull requests for the status of the items
# (AGENTS.md 4.1): a list it cannot read fails the task (counted against the roadmap; not exit 5,
# which the loop would retry all night), never "no pull request"; the other roles go on.
mkdir -p "$FAKE/nosleep"; printf '#!/bin/sh\nexit 0\n' > "$FAKE/nosleep/sleep"; chmod +x "$FAKE/nosleep/sleep"
agent() {  # <role> <target>: one dry run of scripts/agent.sh (the retries of gh do not wait; APATH: a
           # directory put first in PATH); sets AOUT, ARC
  AOUT=$(cd "$t/repo" && PATH=${APATH:+$APATH:}$FAKE/nosleep:$PATH INCOGNITA_REPO=$t/repo INCOGNITA_HOME=$t/home INCOGNITA_GH_REPO=o/r \
    INCOGNITA_DRY_RUN=1 INCOGNITA_DEADLINE_EPOCH=$(( $(date +%s) + 36000 )) bash "$here/agent.sh" "$1" "$2" 2>&1); ARC=$?
}
aok() {  # <name> <condition on AOUT and ARC>
  if eval "$2"; then echo "ok   $1"
  else echo "FAIL $1 (exit $ARC)"; printf '%s\n' "$AOUT" | grep -E 'fatal|error|== |Item' | head -n 5; fails=$(( fails + 1 )); fi
}
world "Reviewed by owner: 2026-11-14"
h=$(pr 61 write-paper BB)
: > "$FAKE/fail-label-rejected.json"
agent write-paper BB
aok "write-paper: the rejected pull requests cannot be read: the task fails (not exit 5), no session" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"cannot read the pull requests closed with the label rejected"* ]] && [[ "$AOUT" == *"fail prs-unreadable"* ]] && [[ "$AOUT" != *"----- .agents/task.md"* ]]'
agent referee-scope 61
aok "referee-scope: the same failure does not stop it (logged)" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"----- .agents/task.md"* ]] && [[ "$AOUT" == *"the rejected pull requests could not be read"* ]]'
rm -f "$FAKE/fail-label-rejected.json"
# certify.py items --prs fails: the write-paper task fails (never an items.md without the statuses;
# not an infrastructure failure, which the loop would retry: certify.py reads only the clone).
mkdir -p "$FAKE/badpy"
printf '#!/usr/bin/env bash\ncase " $* " in *" items "*" --prs "*) echo "Traceback: boom" >&2; exit 1 ;; esac\nexec %s "$@"\n' \
  "$(command -v python3)" > "$FAKE/badpy/python3"; chmod +x "$FAKE/badpy/python3"
APATH=$FAKE/badpy agent write-paper BB
aok "write-paper: certify.py items --prs fails: the task fails (not exit 5), no session" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"certify.py items BB --prs failed: Traceback: boom"* ]] && [[ "$AOUT" == *"fail items-failed"* ]] && [[ "$AOUT" != *"----- .agents/task.md"* ]]'

# The script draws the class of the writer's item, D or C at 1/2, the other one when a class has no
# free item; neither: no session (AGENTS.md 4.1; owner, 2026-12-04 and 2026-12-05).
CAND='## C1 (2026-12-01, from P001-x)
- Title: A question
- Statement: x
- Source: papers/P001-x, version 1, label oq:a
- Rating: interest high; novelty high; fit high (referee-scope, pull request #5, head abc)'
TAKE='mkdir -p papers/P101-d1; printf "roadmap = \"BB\"\nkind = \"internal\"\ndirections = [\"D1\"]\n" > papers/P101-d1/META.toml'
world "Reviewed by owner: 2026-11-14"
on_main roadmaps/BB/directions.md "$CAND"
agent write-paper BB
aok "write-paper: task.md names the class drawn and its free items" \
  '[ "$ARC" = 0 ] && { [[ "$AOUT" == *"the script drew the class D. Choose one as agents/roles/write-paper.md says (Choose the item): D1."* ]] || [[ "$AOUT" == *"the script drew the class C. Choose one as agents/roles/write-paper.md says (Choose the item): C1 (high)."* ]]; }'
aok "write-paper: task.md says how the research phase ends (7/10, 4 judgements)" \
  '[[ "$AOUT" == *"At 7/10 or more it goes straight to the referees; below, research rounds continue it, for at most 4 judgements"* ]]'
prx 62 write-paper BB "$TAKE" > /dev/null
agent write-paper BB
aok "write-paper: D1 taken by an open pull request: only the class C" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"only the class C has free items. Choose one as agents/roles/write-paper.md says (Choose the item): C1 (high)."* ]]'
world "Reviewed by owner: 2026-11-14"
prx 62 write-paper BB "$TAKE" > /dev/null
agent write-paper BB
aok "write-paper: nothing free but D1 taken by an open pull request: no session, not exhausted" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"skip busy"* ]] && [[ "$AOUT" != *"marked exhausted"* ]] && [[ "$AOUT" != *"----- .agents/task.md"* ]]'
world "Reviewed by owner: 2026-11-14"
on_main roadmaps/BB/ROADMAP.md "$(printf '# Roadmap\n\n| | |\n|---|---|\n| Status | **approved** (2026-11-14) |\n| Domain | `bandits` |\n\n- **D1. One.** **On hold**.')"
agent write-paper BB
aok "write-paper: nothing free and nothing taken: no session, the roadmap would be marked exhausted" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"skip no-free-item"* ]] && [[ "$AOUT" == *"the roadmap would be marked exhausted"* ]] && [[ "$AOUT" != *"----- .agents/task.md"* ]]'

# Dependencies: a revised library paper sends its dependants to a dependency check; the papers
# used by others are proved first.
meta() { printf 'roadmap = "BB"\nkind = "internal"\ndirections = ["D1"]\nauthors = ["m"]\nversion = %s\ndepends_on = %s' "$1" "$2"; }
world "Reviewed by owner: 2026-11-14"
on_main papers/P001-a/META.toml "$(meta 2 '[]')"
on_main papers/P002-b/META.toml "$(meta 1 '["P001v1:thm:main"]')"
on_main Statements/P001/a.lock x
on_main Statements/P002/b.lock x
pass "a dependency revised since it was cited: revise (dependency check)" "== task: revise P002-b"
pass "task.md explains the dependency check" "Dependency check (AGENTS.md section 5.6)"
mkdir -p "$t/home/state/audit"; printf 'P001 a open\nP002 b open\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
pass "a dependency check comes before the open statements (owner, 2026-12-22)" "== task: revise P002-b"
world "Reviewed by owner: 2026-11-14"
on_main papers/P001-a/META.toml "$(meta 1 '["P002v1:thm:main"]')"
on_main papers/P002-b/META.toml "$(meta 1 '[]')"
on_main Statements/P001/a.lock x
on_main Statements/P002/b.lock x
mkdir -p "$t/home/state/audit"; printf 'P001 a open\nP002 b open\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
pass "prove: the paper others depend on first" "== task: prove P002-b"

# A source correction (owner, 2026-12-28; AGENTS.md 5.6): the audit asks for it, `revise` runs without the owner.
world "Reviewed by owner: 2026-11-14"
free_items
on_main papers/P002-b/META.toml "$(meta 1 '[]' | sed 's/^kind = .*/kind = "definitions"/')"
on_main papers/P002-b/paper.tex x
on_main Statements/P002/b.lock x
SRC='printf "roadmap = \"BB\"\nkind = \"definitions\"\ndirections = [\"D1\"]\nauthors = [\"m\"]\nversion = 2\ndepends_on = []\n" > papers/P002-b/META.toml; echo v2 > papers/P002-b/paper.tex; echo "Corrected in version 2: x." >> catalogue/attribution/P002.md'
srcaudit() { mkdir -p "$t/home/state/audit"; printf 'P002 b proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"; }
on_main catalogue/attribution/P002.md "Paper to correct: no"; srcaudit
nopass "an audit with nothing to correct: no source correction" "== task: revise P002-b"
on_main catalogue/attribution/P002.md "Paper to correct: owner"; srcaudit
nopass "an audit that leaves the decision to the owner: no source correction" "== task: revise P002-b"
on_main catalogue/attribution/P002.md "Paper to correct: yes"; srcaudit
pass "an audit that asks for it: revise (source correction)" "== task: revise P002-b"
pass "task.md explains the source correction" "Source correction (AGENTS.md section 5.6): the attribution audit"
printf '[{"number": 80, "body": "Role: `revise`. Target: `P002-b`. Model: `m`.", "createdAt": "2020-01-01T00:00:00Z"}, {"number": 81, "body": "Role: `revise`. Target: `P003-c`. Model: `m`.", "createdAt": "2100-01-01T00:00:00Z"}]' > "$FAKE/closed-unmerged.json"
pass "a revision refused before the audit, or of another paper, does not stop it" "== task: revise P002-b"
printf '[{"number": 80, "body": "Role: `revise`. Target: `P002-b`. Model: `m`.", "createdAt": "2100-01-01T00:00:00Z"}]' > "$FAKE/closed-unmerged.json"
pass "a source correction refused by the referees: the log says that it waits for the owner" "P002-b: its source correction was refused"
nopass "a source correction refused, or closed by the owner, is not asked again" "== task: revise P002-b"
rm -f "$FAKE/closed-unmerged.json" "$t"/home/state/marks/*source-correction*
: > "$FAKE/fail-label-unmerged.json"
nopass "the closed pull requests cannot be read: not asked in this pass" "== task: revise P002-b"
pass "and the log does not call it refused" "source correction not asked in this pass"
rm -f "$FAKE/fail-label-unmerged.json" "$t"/home/state/marks/*source-correction*
h=$(prx 82 revise P002-b "$SRC")
nopass "its pull request open: not asked twice" "== task: revise P002-b"
pass "its pull request goes to referee-scope" "== task: referee-scope 82"
pass "the referee knows that it is a source correction" 'makes a **source correction** of the accepted paper `P002-b`'
for c in "Referee scope:referee-scope" "Referee proofs:referee-proofs" "Incognita review:referees"; do status "$h" "${c%%:*}" "${c#*:}" accept success; done
pass "accepted by both, it is merged (the audit of its paper included)" "would merge #82 (paper"
echo '[]' > "$FAKE/prs.json"
h=$(prx 83 revise P002-b "${SRC%;*}")
agent revise 83
aok "a session cut before the line of the audit: the next one is told of the source correction" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"Source correction (AGENTS.md section 5.6): the attribution audit"* ]]'
echo '[]' > "$FAKE/prs.json"
h=$(prx 84 revise P002-b "$SRC"); owner_pr 84 owner/p002-v2
agent referee-scope 84
aok "a source correction of the owner is not judged as a presentation revision" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"makes a **source correction**"* ]] && [[ "$AOUT" != *"is a **presentation revision**"* ]]'
echo '[]' > "$FAKE/prs.json"
on_main papers/P002-b/errata.md "$(printf '# E\n\n## E1 (2026-12-28, garden, m)\n- Node: thm:main\n- Problem: x.')"; srcaudit
agent revise P002-b
aok "an erratum and a source correction: one session, one version" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"for the errata entries E1"* ]] && [[ "$AOUT" == *"the same version and pull request as for an erratum"* ]]'
printf '[{"number": 80, "body": "Role: `revise`. Target: `P002-b`. Model: `m`.", "createdAt": "2100-01-01T00:00:00Z"}]' > "$FAKE/closed-unmerged.json"
agent revise P002-b
aok "an erratum after a refused source correction: the erratum only" \
  '[ "$ARC" = 0 ] && [[ "$AOUT" == *"for the errata entries E1"* ]] && [[ "$AOUT" != *"Source correction (AGENTS.md section 5.6)"* ]]'

# Lean pull requests (owner, 2026-11-17): reviewed like LMLExplore's, by Tau Ceti's 11 rubrics, one
# session each, in order, after the Incognita review; merged only when every rubric approves the head.
RUBRICS="correctness reuse scope attribution api-design generality placement naming documentation proof-quality quality-pass"
rubrics() {  # sha verdict state rubric...: trusted statuses of these rubrics on this head
  local h=$1 v=$2 s=$3 r; shift 3
  for r in "$@"; do status "$h" "Incognita rubric/$r" "rubric-$r" "$v" "$s"; done
}
LEAN='mkdir -p Incognita/P001; printf "theorem t : True := trivial\n" > Incognita/P001/T.lean'
world "Reviewed by owner: 2026-11-14"
h=$(prx 81 prove P001-x "$LEAN")
pass "a Lean pull request: its Incognita review first" "== task: review-pr 81"
status "$h" "Incognita review" review-pr approve success
pass "then the first rubric (correctness)" "== task: rubric-correctness 81"
pass "task.md of a rubric session names its rubric" 'You are the rubric `correctness` of Tau Ceti'
nopass "approved by review-pr alone: not merged" "would merge #81"
INCOGNITA_RUBRICS= pass "rubrics off (the default): approved by review-pr alone, merged" "would merge #81"
INCOGNITA_RUBRICS= nopass "rubrics off: no rubric session" "== task: rubric-"
rubrics "$h" approve success correctness
pass "the rubrics run in Tau Ceti's order" "== task: rubric-reuse 81"
rubrics "$h" approve success reuse scope attribution api-design generality placement naming documentation proof-quality
pass "the last rubric: quality-pass" "== task: rubric-quality-pass 81"
nopass "one rubric without a verdict: not merged" "would merge #81"
rubrics "$h" approve success quality-pass
pass "every rubric approves the head: merged" "would merge #81 (generic, categories: proofs)"
world "Reviewed by owner: 2026-11-14"
h=$(prx 82 prove P001-x "$LEAN")
old=$(git -C "$t/w" rev-parse main)
status "$h" "Incognita review" review-pr approve success
# shellcheck disable=SC2086
rubrics "$old" approve success $RUBRICS
nopass "a rubric verdict on another head is stale: not merged" "would merge #82"
pass "a stale verdict does not count: the rubrics run again on the head" "== task: rubric-correctness 82"
world "Reviewed by owner: 2026-11-14"
h=$(prx 83 prove P001-x "$LEAN")
status "$h" "Incognita review" review-pr approve success
rubrics "$h" approve success correctness
rubrics "$h" block failure reuse
pass "a block stops the round: a fix round answers it" "== task: fix-pr 83"
pass "the fixer is told which rubric blocked" 'The rubric `reuse` (Tau Ceti'"'"'s review) blocked the head'
nopass "no rubric runs after a block" "== task: rubric-scope 83"
comment 83 owner "<!-- incognita:rubric-reuse:$old -->" "Verdict: block" "2026-11-14T09:00:00Z"
comment 83 owner "<!-- incognita:rubric-reuse:$h -->" "Verdict: block" "2026-11-14T10:00:00Z"
pass "a block on INCOGNITA_BLOCK_LIMIT (2) heads goes to the owner" "would label #83 needs-human"
# Proportionate reviews (owner, 2026-11-19): a fix round that changed only comments keeps the
# approvals of the previous head, except documentation, attribution and the quality pass.
LEANDOC='mkdir -p Incognita/P001; printf "/-- T. -/\ntheorem t : True := trivial\n" > Incognita/P001/T.lean'
LEANCODE='mkdir -p Incognita/P001; printf "theorem t : True := by trivial\n" > Incognita/P001/T.lean'
world "Reviewed by owner: 2026-11-14"
h0=$(prx 88 prove P001-x "$LEAN")
jq 'map(select(.number != 88))' "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
# shellcheck disable=SC2086
rubrics "$h0" approve success $RUBRICS
comment 89 owner "<!-- incognita:rubric-quality-pass:$h0 -->" "Verdict: approve" "2026-11-14T09:00:00Z"
h=$(prx 89 prove P001-x "$LEANDOC")
pass "comments only: the approval of correctness is carried" "would set status Incognita rubric/correctness=success on ${h:0:12}"
nopass "comments only: documentation judges again" "would set status Incognita rubric/documentation=success"
nopass "comments only: the quality pass judges again" "would set status Incognita rubric/quality-pass=success"
INCOGNITA_RUBRIC_CARRY=off nopass "INCOGNITA_RUBRIC_CARRY=off: nothing carried" "would set status Incognita rubric/correctness"
world "Reviewed by owner: 2026-11-14"
h0=$(prx 88 prove P001-x "$LEAN")
jq 'map(select(.number != 88))' "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
# shellcheck disable=SC2086
rubrics "$h0" approve success $RUBRICS
comment 89 owner "<!-- incognita:rubric-quality-pass:$h0 -->" "Verdict: approve" "2026-11-14T09:00:00Z"
h=$(prx 89 prove P001-x "$LEANCODE")
nopass "a code change: no approval carried" "would set status Incognita rubric/"
world "Reviewed by owner: 2026-11-14"
h=$(prx 84 prove P001-x "$LEAN")
status "$h" "Incognita review" review-pr approve success
rubrics "$h" request_changes failure correctness
pass "a request_changes does not stop the round" "== task: rubric-reuse 84"
nopass "no fix round before every rubric has judged the head" "== task: fix-pr 84"
rubrics "$h" approve success reuse scope attribution api-design generality placement naming documentation proof-quality quality-pass
pass "then one fix round answers every report" "== task: fix-pr 84"
world "Reviewed by owner: 2026-11-14"
h=$(prx 85 prove P001-x "$LEAN")
status "$h" "Incognita review" review-pr request_changes failure
pass "the Incognita review asked for changes: the rubrics still judge the head" "== task: rubric-correctness 85"
# shellcheck disable=SC2086
rubrics "$h" approve success $RUBRICS
pass "then the fix round" "== task: fix-pr 85"
world "Reviewed by owner: 2026-11-14"
h=$(prx 86 garden - "$LEAN")
status "$h" "Incognita review" review-pr approve success
pass "a garden pull request that changes Incognita/*.lean gets the rubrics" "== task: rubric-correctness 86"
world "Reviewed by owner: 2026-11-14"
h=$(prx 87 formalize-statements P001-x 'mkdir -p Statements/P001; echo s > Statements/P001/a.lean')
pass "a statements pull request: review-statements first" "== task: review-statements 87"
status "$h" "Incognita review" review-statements approve success
pass "then the rubrics" "== task: rubric-correctness 87"
world "Reviewed by owner: 2026-11-14"
h=$(pr 88 bibliographer -)
status "$h" "Incognita review" review-pr approve success
pass "a pull request without Lean: merged on its Incognita review alone" "would merge #88"
nopass "and no rubric" "== task: rubric-"
world "Reviewed by owner: 2026-11-14"
h=$(prx 89 prove P001-x "$LEAN")
status "$h" "Incognita review" review-pr approve success
export INCOGNITA_RUBRICS="scope, correctness"
pass "INCOGNITA_RUBRICS trims the list (Tau Ceti's order kept)" "== task: rubric-correctness 89"
rubrics "$h" approve success correctness
pass "the next rubric of the trimmed list" "== task: rubric-scope 89"
rubrics "$h" approve success scope
pass "every rubric of the trimmed list approves: merged" "would merge #89"
export INCOGNITA_RUBRICS=
world "Reviewed by owner: 2026-11-14"
h=$(prx 90 prove P001-x "$LEAN")
status "$h" "Incognita review" review-pr approve success
pass "an empty INCOGNITA_RUBRICS: merged on the Incognita review" "would merge #90"
unset INCOGNITA_RUBRICS

# main is red (2026-11-25 audit): no build repair and no writing task, but the fix of main.
world "Reviewed by owner: 2026-11-14"
echo '{"workflow_runs": [{"id": 9, "name": "CI", "conclusion": "failure", "run_attempt": 2, "created_at": "2026-11-25T01:00:00Z", "updated_at": "2026-11-25T01:00:00Z"}]}' \
  > "$FAKE/runs-$(git -C "$t/w" rev-parse main).json"
h=$(pr 70 bibliographer -)
check 70 "Build and check" FAILURE
pass "main red: the fix of main first" "== task: fix-pr main"
h=$(pr 71 fix-pr main)
nopass "main red: no build repair of another pull request" "== task: fix-pr 70"
nopass "main red: no writing task" "== task: write-paper BB"
pass "main red: the pull request that fixes main is reviewed" "== task: review-pr 71"
check 71 "Build and check" FAILURE
pass "main red: the pull request that fixes main is repaired" "== task: fix-pr 71"
# A paper's build that stays red: repaired, then to the owner after 3 rounds in a row, never closed.
world "Reviewed by owner: 2026-11-14"
h=$(pr 72 write-paper BB)
check 72 "Build and check" FAILURE
mkdir -p "$t/home/state/lifetime"; echo 2 > "$t/home/state/lifetime/build-repairs_72"
pass "a paper's build red after 2 repair rounds: repaired again" "== task: revise 72"
echo 3 > "$t/home/state/lifetime/build-repairs_72"
pass "after 3 repair rounds in a row: to the owner" "would label #72 needs-human"
nopass "after 3 repair rounds in a row: never closed" "would close #72"
# At most INCOGNITA_DRAFT_ROUNDS_NIGHT rounds of one paper draft per night, cut rounds aside.
world "Reviewed by owner: 2026-11-14"
h=$(pr 73 write-paper BB true)
mkdir -p "$t/home/state/nights/$(date +%F)/attempts"
printf '1 ok pushed #73\n2 ok pushed #73\n3 ok pushed #73\n4 skip no-commit (success)\n' > "$t/home/state/nights/$(date +%F)/attempts/revise_73"
nopass "four rounds of a draft tonight: no fifth" "== task: revise 73"
printf '1 ok pushed #73\n2 ok pushed #73\n3 ok pushed #73\n4 skip quota-cut no-commit\n' > "$t/home/state/nights/$(date +%F)/attempts/revise_73"
pass "a cut round is not a round" "== task: revise 73"
# Sessions without a commit on the same state: the target waits for a change.
world "Reviewed by owner: 2026-11-14"
mkdir -p "$t/home/state/nocommit"
printf '%s 2 %s write-paper BB\n' "$(git -C "$t/w" rev-parse main)" "$(date +%F)" > "$t/home/state/nocommit/write-paper_BB"
nopass "two sessions without a commit on this main: write-paper waits" "== task: write-paper BB"
on_main literature/new.md x
pass "a new main: it is tried again" "== task: write-paper BB"

# A build that failed on a head behind main: rebased mechanically first (once per head).
world "Reviewed by owner: 2026-11-14"
h=$(pr 74 bibliographer -)
check 74 "Build and check" FAILURE
pass "a failed build on a head on top of main: fix-pr" "== task: fix-pr 74"
nopass "a failed build on a head on top of main: no rebase" "would rebase #74"
on_main literature/moved.md x
pass "a failed build on a head behind main: rebased first" "would rebase #74"
mkdir -p "$t/home/state/marks"; : > "$t/home/state/marks/ci-rebase_$h"
nopass "once per head" "would rebase #74"
pass "then the repair" "== task: fix-pr 74"
# A per-role minimum: a long referee session does not start near the deadline.
world "Reviewed by owner: 2026-11-14"
h=$(pr 75 write-paper BB)
status "$h" "Referee scope" referee-scope accept success
INCOGNITA_MIN_REFEREE_PROOFS=40000 nopass "less than INCOGNITA_MIN_REFEREE_PROOFS left: no referee-proofs" "== task: referee-proofs 75"
pass "otherwise referee-proofs" "== task: referee-proofs 75"

# The weekly cap (INCOGNITA_WEEKLY_CAP), read before every task, a dry run included: a fake sudo
# reads the throwaway env file, a fake curl answers the usage endpoint with $FAKE/weekly percent.
mkdir -p "$FAKE/capbin"
printf '#!/usr/bin/env bash\n[ "$1" = -n ] && shift\nexec "$@"\n' > "$FAKE/capbin/sudo"
cat > "$FAKE/capbin/curl" <<'EOF'
#!/usr/bin/env bash
out=""; while [ $# -gt 0 ]; do case "$1" in -o) out=$2; shift 2 ;; *) shift ;; esac; done
cat > /dev/null
printf '{"seven_day": {"utilization": %s, "resets_at": "2026-11-16T02:00:00Z"}, "five_hour": {"utilization": 5, "resets_at": null}}' "$(cat "$FAKE/weekly")" > "$out"
printf 200
EOF
chmod +x "$FAKE/capbin/sudo" "$FAKE/capbin/curl"
printf 'CLAUDE_CODE_OAUTH_TOKEN=sk-ant-oat01-%s\n' "$(printf 'x%.0s' $(seq 40))" > "$INCOGNITA_AGENT_ENV"
OLDPATH=$PATH
export PATH=$FAKE/capbin:$PATH INCOGNITA_WEEKLY_CAP=88 INCOGNITA_USAGE_TTL=0
world "Reviewed by owner: 2026-11-14"
echo 50 > "$FAKE/weekly"
pass "weekly usage far from the cap: any task" "== task: write-paper BB"
echo 86 > "$FAKE/weekly"
nopass "within 3 points of the cap: no long task" "== task: write-paper BB"
pass "within 3 points of the cap, only long tasks ready: the loop sleeps" "dry run: one pass done (rc 10)"
nopass "within 3 points of the cap: no bibliographer (a long session)" "== task: bibliographer"
h=$(pr 61 write-paper BB)
pass "within 3 points of the cap: the referees still work" "== task: referee-scope 61"
echo 88 > "$FAKE/weekly"
pass "at the cap: the night stops" "weekly usage of claude 88 % reached the cap 88 %"
nopass "at the cap: no task starts" "== task:"
export PATH=$OLDPATH; unset INCOGNITA_WEEKLY_CAP INCOGNITA_USAGE_TTL; rm -f "$INCOGNITA_AGENT_ENV"

# The quota of each CLI (owner, 2026-12-18): a blocked CLI's tasks are skipped, the other CLI of a
# crossed night keeps working; when every task that could start is blocked, the pass returns 13.
export INCOGNITA_AGY_BIN=/nonexistent/agy
world "Reviewed by owner: 2026-11-14"
h=$(pr 61 write-paper BB)
block() { mkdir -p "$t/home/state"; printf '%s %s\n' "$(( $(date +%s) + 3600 ))" "$2" > "$t/home/state/blocked-$1"; }
pass "one family: a referee first" "== task: referee-scope 61"
block claude "five-hour window exhausted"
pass "one family, its CLI blocked: every task waits (13)" "dry run: one pass done (rc 13)"
nopass "one family, its CLI blocked: no task" "== task:"
rm -f "$t/home/state/blocked-claude"
export INCOGNITA_CLI_REVIEWER=agy
block agy "rate limit"
nopass "crossed, the reviewers' CLI blocked: no referee" "== task: referee-scope 61"
pass "crossed, the reviewers' CLI blocked, no author task ready (one paper at a time before L6): every task waits (13)" "dry run: one pass done (rc 13)"
rm -f "$t/home/state/blocked-agy"; block claude "five-hour window exhausted"
pass "crossed, the authors' CLI blocked: the referee still works" "== task: referee-scope 61"
world "Reviewed by owner: 2026-11-14"
block agy "rate limit"
pass "crossed, the reviewers' CLI blocked: the authors work" "== task: write-paper BB"
unset INCOGNITA_CLI_REVIEWER INCOGNITA_AGY_BIN

# Rotation (AGENTS.md section 3, item 5): one garden or bibliographer task every 40 agent tasks
# (INCOGNITA_ROTATION_EVERY; owner: too often at 20, 2026-12-10; too rare at 80, 2026-12-25).
world "Reviewed by owner: 2026-11-14"
on_main papers/P001-a/META.toml "$(meta 1 '[]')"
on_main Statements/P001/a.lock x
on_main catalogue/results/P001-a.toml "$(printf 'paper = "P001-a"\nlabel = "thm:main"\nstatus = "proved"\n')"
mkdir -p "$t/home/state/audit" "$t/home/state/lifetime"; printf 'P001 a proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
echo 39 > "$t/home/state/lifetime/since-rotation"
nopass "rotation: no garden after 39 tasks" "== task: garden -"
echo 40 > "$t/home/state/lifetime/since-rotation"
pass "rotation: a garden after 40 tasks" "== task: garden -"
rm -f "$t/home/state/lifetime/since-rotation"

# Priority gardening: a Lean-verified paper disputed only by an earlier failed re-check (after its
# fix landed, no open errata or statement corrections) triggers garden before waiting for rotation.
world "Reviewed by owner: 2026-11-14"
on_main papers/P001-a/META.toml "$(meta 1 '[]')"
on_main Statements/P001/a.lock x
on_main catalogue/results/P001-a.toml "$(printf 'paper = "P001-a"\nlabel = "thm:main"\nstatus = "proved"\n')"
on_main papers/P001-a/statement-corrections.md "$(printf '# SC\n\n## SC1 (2026-11-20)\n- Frozen statement: Incognita.Statements.P001.a\n- Problem: weak\n')"
fail_sha=$(git -C "$t/w" rev-parse --short=12 main)
on_main catalogue/garden.md "$(printf '| Date | Model | Item | Check | Outcome | Main |\n|---|---|---|---|---|---|\n| 2026-11-20 | m | P001 | back-translation | failed: SC1 | %s |\n' "$fail_sha")"
mkdir -p "$t/home/state/audit"; printf 'P001 a proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
nopass "failed re-check with open SC: no priority garden yet" "== task: garden -"
on_main Statements/P001/a_v2.lock x
on_main catalogue/results/P001-a_v2.toml "$(printf 'paper = "P001-a"\nlabel = "thm:main"\nstatus = "proved"\n')"
on_main papers/P001-a/statement-corrections.md "$(printf '# SC\n\n## SC1 (2026-11-20)\n- Frozen statement: Incognita.Statements.P001.a\n- Problem: weak\nResolved by Incognita.Statements.P001.a_v2\n')"
printf 'P001 a proved\nP001 a_v2 proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
pass "failed re-check fixed and proved: priority garden runs" "== task: garden -"
pass "priority garden task.md names the paper to re-verify" "Priority re-verification after fix: P001-a (back-translation)"
same_sha=$(git -C "$t/w" rev-parse --short=12 main)
on_main catalogue/garden.md "$(printf '| Date | Model | Item | Check | Outcome | Main |\n|---|---|---|---|---|---|\n| 2026-11-20 | m | P001 | back-translation | failed: SC1 | %s |\n| 2026-11-30 | m | P001 | back-translation | failed: still bad | %s |\n' "$fail_sha" "$same_sha")"
printf 'P001 a proved\nP001 a_v2 proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
nopass "failed re-check on current tree (no fix since): no garden loop" "== task: garden -"
on_main catalogue/garden.md "$(printf '| Date | Model | Item | Check | Outcome | Main |\n|---|---|---|---|---|---|\n| 2026-11-20 | m | P001 | back-translation | failed: SC1 | %s |\n| 2026-11-30 | m | P001 | back-translation | confirmed: ok | %s |\n' "$fail_sha" "$same_sha")"
printf 'P001 a proved\nP001 a_v2 proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
nopass "confirmed re-check: no priority garden" "== task: garden -"
# A theorem changed since the Lean was checked (owner, 2026-12-26): not level 2, so priority garden too.
on_main Statements/P001/a_v2.lean "$(printf '/-! # P001, x -/\n\n/-- [INC-P001, Theorem `thm:main`] -/\ntheorem Incognita.Statements.P001.a_v2 : True := by\n  sorry\n')"
on_main papers/P001-a/paper.tex '\begin{theorem}\label{thm:main} T, not as frozen. \end{theorem}'
printf 'P001 a proved\nP001 a_v2 proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
pass "a theorem changed since its Lean was checked: priority garden" "== task: garden -"
pass "its task.md names what to compare again" "Priority re-verification after fix: P001-a (back-translation of what changed: thm:main)"
ask() { printf '%s\trecheck-asked\t-\tP001-a\tP001-a back-translation labels thm:main\n' "$(date '+%F %T')" >> "$t/home/state/nights/$(date +%F)/events.tsv"; }
ask; pass "asked once tonight: once more" "Priority re-verification after fix: P001-a"
ask; nopass "asked twice tonight: not again, though not settled" "== task: garden -"
rm -f "$t/home/state/nights/$(date +%F)/events.tsv"
( cd "$t/w" && git rm -q papers/P001-a/paper.tex Statements/P001/a_v2.lean && git commit -qm "main: as before" && git push -q "$t/origin.git" main )
# A claim without a frozen statement (owner, 2026-12-23): every frozen statement is proved, but an open
# SC keeps the paper below level 2, as in scripts/certify.py: statements first, no gardening of it.
# (P001-a is a definitions paper here: nothing is frozen in a roadmap without one.)
on_main papers/P001-a/META.toml "$(meta 1 '[]' | sed 's/^kind = .*/kind = "definitions"/')"
on_main papers/P001-a/statement-corrections.md "$(printf '# SC\n\n## SC1 (2026-11-20)\n- Frozen statement: Incognita.Statements.P001.a\n- Problem: weak\nResolved by Incognita.Statements.P001.a_v2\n\n## SC2 (2026-12-23)\n- Node: thm:main\n- Problem: item (ii) is in no frozen statement.\n')"
printf 'P001 a proved\nP001 a_v2 proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
pass "a claim without a frozen statement: formalize-statements" "== task: formalize-statements P001-a"
on_main papers/P001-a/statement-corrections.md "$(printf '# SC\n\n## SC1 (2026-11-20)\n- Frozen statement: Incognita.Statements.P001.a\n- Problem: weak\nResolved by Incognita.Statements.P001.a_v2\n')"
on_main papers/P001-a/META.toml "$(meta 1 '[]')"
# The incident of 2026-12-07 as on main that day: a Lean-verified paper (something to garden), another
# accepted paper not verified (writing blocked), its statements pull request waiting for CI, nothing
# else ready: no untargeted garden or bibliographer, the loop sleeps (owner, 2026-12-07).
free_items
on_main catalogue/attribution/P001.md x
on_main papers/P002-b/META.toml "$(meta 1 '[]')"
h=$(prx 48 formalize-statements P002-b 'mkdir -p Statements/P002; echo s > Statements/P002/b.lean')
check 48 "Build and check" IN_PROGRESS
printf 'P001 a proved
P001 a_v2 proved
' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
# The same paper without its attribution audit: due, unless one of its claims has no frozen statement.
keep=$(git -C "$t/w" rev-parse main)
git -C "$t/w" rm -q catalogue/attribution/P001.md
on_main catalogue/x.md x
printf 'P001 a proved
P001 a_v2 proved
' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
pass "Lean-verified paper without an attribution audit: bibliographer" "== task: bibliographer P001-a"
on_main papers/P001-a/statement-corrections.md "$(printf '# SC\n\n## SC1 (2026-12-23)\n- Node: thm:main\n- Problem: (ii) is in no frozen statement\n')"
printf 'P001 a proved
P001 a_v2 proved
' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"
nopass "a claim without a frozen statement: no attribution audit yet (not Lean-verified)" "== task: bibliographer P001-a"
git -C "$t/w" reset -q --hard "$keep"; git -C "$t/w" push -qf "$t/origin.git" main; git -C "$t/repo" fetch -q origin
pass "Lean-verified paper on main, writing blocked, Lean PR waiting for CI: the loop sleeps" "dry run: one pass done (rc 10)"
nopass "Lean-verified paper on main, nothing ready: no fallback garden" "== task: garden"
nopass "Lean-verified paper on main, nothing ready: no fallback bibliographer" "== task: bibliographer"
# One paper at a time per roadmap (owner, 2026-12-24: P014 and a second paper of the same roadmap were
# in progress together), a draft included, even with nothing else to do: the loop sleeps.
world "Reviewed by owner: 2026-11-14" P000-setting definitions
free_items
on_main Statements/P000/defs.lock x
export INCOGNITA_ACCEPTED_UNVERIFIED_MAX=9
pass "no paper in review: a paper" "== task: write-paper BB"
h=$(pr 51 write-paper BB); check 51 "Build and check" IN_PROGRESS
nopass "a paper in review: no second one in this roadmap" "== task: write-paper BB"
pass "a paper in review and nothing else ready: the loop sleeps" "dry run: one pass done (rc 10)"
INCOGNITA_PAPERS_IN_REVIEW=2 pass "the limit is a setting" "== task: write-paper BB"
jq 'map(.isDraft = true | .labels = [{name: "needs-human"}])' "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
nopass "a draft that waits for the owner: no second paper" "== task: write-paper BB"
echo '[]' > "$FAKE/prs.json"
pass "its pull request closed: the roadmap is free" "== task: write-paper BB"
h=$(pr 52 write-paper OTHER); check 52 "Build and check" IN_PROGRESS
jq 'map(select(.number == 52))' "$FAKE/prs.json" > "$FAKE/p.tmp" && mv "$FAKE/p.tmp" "$FAKE/prs.json"
pass "a paper in review in another roadmap does not count" "== task: write-paper BB"
unset INCOGNITA_ACCEPTED_UNVERIFIED_MAX
# A disputed paper keeps its roadmap closed, verified before or not, while its new version is in review.
world "Reviewed by owner: 2026-11-14" P001-old
free_items
on_main Statements/P001/main_thm.lock x
mkdir -p "$t/home/state/audit"
proved() { printf 'P001 main_thm proved\n' > "$t/home/state/audit/$(git -C "$t/w" rev-parse main).txt"; }
proved
h=$(pr 55 bibliographer P001-old); check 55 "Build and check" IN_PROGRESS   # its audit is under way
pass "the accepted paper is verified: a new paper" "== task: write-paper BB"
on_main papers/P001-old/errata.md "$(printf '## E1 (d)\n- Node: thm:main')"; proved
h=$(pr 54 revise P001-old); check 54 "Build and check" IN_PROGRESS
nopass "a verified paper disputed, under revision: no new paper in its roadmap" "== task: write-paper BB"
rm -rf "$t/home/state/audit"
nopass "a disputed paper not verified, under revision: no new paper either" "== task: write-paper BB"
world "Reviewed by owner: 2026-11-14" P000-setting definitions
free_items
on_main Statements/P000/defs.lock x
pass "a definitions paper need not be verified: a new paper" "== task: write-paper BB"
on_main papers/P000-setting/errata.md "$(printf '## E1 (d)\n- Node: def:a')"
h=$(pr 56 revise P000-setting); check 56 "Build and check" IN_PROGRESS
nopass "a definitions paper disputed, under revision: no new paper in its roadmap" "== task: write-paper BB"

# Automerge: formalize-statements may add definitions (reviewed by review-statements), while prove
# adding a definition still waits for the owner; prove adding an erratum auto-merges (`corrections`).
world "Reviewed by owner: 2026-11-14"
h=$(prx 91 formalize-statements P001-a 'mkdir -p Incognita/P001 Statements/P001; printf "def myDef : Nat := 0\n" > Incognita/P001/Defs.lean; echo x > Statements/P001/s.lean')
status "$h" "Incognita review" review-statements approve success
INCOGNITA_RUBRICS= pass "formalize-statements adding definitions auto-merges after review-statements" "would merge #91"
world "Reviewed by owner: 2026-11-14"
h=$(prx 92 prove P001-a 'mkdir -p Incognita/P001; printf "def sneaky : Nat := 0\n" > Incognita/P001/Bad.lean')
status "$h" "Incognita review" review-pr approve success
INCOGNITA_RUBRICS= pass "prove adding definitions logs waits for the owner" "#92 adds definitions: waits for the owner"
INCOGNITA_RUBRICS= nopass "prove adding definitions still waits for the owner" "would merge #92"
world "Reviewed by owner: 2026-11-14"
h=$(prx 93 prove P001-a 'mkdir -p papers/P001-a; printf "## E1 (2026-12-01)\n- Node: thm:main\n" > papers/P001-a/errata.md')
status "$h" "Incognita review" review-pr approve success
INCOGNITA_RUBRICS= pass "prove adding errata.md auto-merges (corrections)" "would merge #93"

echo "$fails failure(s)"
[ "$fails" = 0 ]
