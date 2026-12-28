#!/usr/bin/env bash
# Offline tests of scripts/lib.sh: sanitising, trusted statuses, PR rows and busy targets, the path
# whitelist (D12), merge categories, the mechanical resolution of root import files, the state.
# Needs git, jq, python3. No GitHub, no sudo, no Claude. Usage: bash scripts/test-lib.sh
# shellcheck disable=SC2034  # variables are read inside the eval'd checks
set -u -o pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export INCOGNITA_HOME=$t/home INCOGNITA_NIGHT=test INCOGNITA_GH_REPO=owner/repo
export INCOGNITA_REPO=$t/repo
# Tau Ceti's rubrics are off by default (2026-11-20): their tests turn them all on.
export INCOGNITA_RUBRICS=correctness,reuse,scope,attribution,api-design,generality,placement,naming,documentation,proof-quality,quality-pass
mkdir -p "$INCOGNITA_REPO"
# shellcheck source=scripts/lib.sh
. "$here/lib.sh"
init_state
OWNER=owner
fails=0
ok() { if eval "$2"; then echo "ok   $1"; else echo "FAIL $1"; fails=$(( fails + 1 )); fi; }

# ---- sanitize
s=$(printf 'a <!-- x --> @bob fixes #3 sk-ant-oat01-ABCDEFGHIJKLMNOP \xe2\x80\xaeevil\n' | sanitize 1000)
ok "sanitize escapes <!--" '[[ "$s" == *"&lt;!-- x"* ]]'
ok "sanitize breaks @mentions" '[[ "$s" == *$'"'"'@​bob'"'"'* ]]'
ok "sanitize neutralises closing keywords" '[[ "$s" != *"fixes #3"* ]]'
ok "sanitize redacts tokens" '[[ "$s" != *"sk-ant-oat01-ABC"* && "$s" == *"[redacted]"* ]]'
ok "sanitize drops bidi overrides" '[[ "$s" != *$'"'"'‮'"'"'* ]]'
s=$(printf 'gh: oauth_token: gho_ABCDEFGHIJKLMNOPQRSTUVWXYZ0123 and ghp_abcdefghijklmnopqrstuvwxyz012345 and github_pat_11ABCDEFG0123456789_abcdefghijklmnop\n-----BEGIN OPENSSH PRIVATE KEY-----\nb3BlbnNzaC1rZXktdjEAAAAA\n-----END OPENSSH PRIVATE KEY-----\nafter\n-----BEGIN RSA PRIVATE KEY-----\nMIIE truncated\n' | sanitize 1000)
ok "sanitize redacts GitHub tokens" '[[ "$s" != *gho_ABC* && "$s" != *ghp_abc* && "$s" != *github_pat_11* ]]'
ok "sanitize redacts private keys (with or without their end)" '[[ "$s" != *b3BlbnNz* && "$s" != *MIIE* && "$s" == *after* ]]'
long=$(python3 -c 'print("x" * 70000)' | sanitize 60000)
ok "sanitize truncates" '[ ${#long} -lt 60200 ] && [[ "$long" == *"truncated by the script"* ]]'
ok "one_line" '[ "$(printf "a\nb  c\n" | one_line 10)" = "a b c" ]'

# ---- ghr: a failed gh is a failure (2026-11-14: a refused merge was taken for a merge)
ok "ghr passes the output of gh" '[ "$( gh() { echo hi; }; ghr api x )" = hi ]'
ok "ghr fails when gh fails three times" '! ( gh() { echo partial; return 4; }; sleep() { :; }; ghr api x >/dev/null 2>&1 )'
ok "ghr keeps the status of gh" '( gh() { return 4; }; sleep() { :; }; ghr api x >/dev/null 2>&1; [ $? = 4 ] )'
ok "ghr succeeds at the second try" '[ "$( : > "$t/ghcount"; gh() { echo x >> "$t/ghcount"; [ "$(wc -l < "$t/ghcount")" -ge 2 ] && echo ok2; }; sleep() { :; }; ghr api x 2>/dev/null )" = ok2 ]'

# ---- statuses and verdicts
sts=$(printf '%s\t%s\t%s\t%s\n' \
  "Referee scope" success yes "role=referee-scope verdict=accept pr=4" \
  "Referee proofs" failure no "role=referee-proofs verdict=accept pr=4" \
  "Incognita review" success yes "role=review-pr verdict=approve pr=5 copied-from=abc")
ok "trusted verdict" '[ "$(verdict_in "$sts" "Referee scope" referee-scope)" = accept ]'
ok "untrusted status ignored" '[ "$(verdict_in "$sts" "Referee proofs" referee-proofs)" = none ]'
ok "role must match" '[ "$(verdict_in "$sts" "Incognita review" review-statements)" = none ]'
ok "copied status parsed" '[ "$(verdict_in "$sts" "Incognita review" "review-pr|review-statements")" = approve ]'

# ---- PR rows, busy targets
cat > "$t/prs.json" <<'EOF'
[
 {"number": 7, "title": "Paper", "body": "Role: `write-paper`. Target: `BatchedBandits`. Model: `opus`.\n\nx",
  "headRefName": "agent/write-paper-1", "headRefOid": "aaa", "isCrossRepository": false, "isDraft": false,
  "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main",
  "statusCheckRollup": [{"name": "Build and check", "status": "COMPLETED", "conclusion": "SUCCESS"},
                        {"name": "Compile papers", "status": "COMPLETED", "conclusion": "SUCCESS"}]},
 {"number": 8, "title": "Fork", "body": "Role: `prove`. Target: `P001-x`. Model: `opus`.",
  "headRefName": "agent/prove-1", "headRefOid": "bbb", "isCrossRepository": true, "isDraft": false,
  "labels": [], "mergeable": "MERGEABLE", "author": {"login": "mallory"}, "baseRefName": "main", "statusCheckRollup": []},
 {"number": 9, "title": "Human", "body": "no role line", "headRefName": "fix-docs", "headRefOid": "ccc",
  "isCrossRepository": false, "isDraft": false, "labels": [{"name": "x"}], "mergeable": "CONFLICTING",
  "author": {"login": "owner"}, "baseRefName": "main", "statusCheckRollup": []},
 {"number": 10, "title": "Draft", "body": "Role: `prove`. Target: `P001-x`. Model: `opus`.",
  "headRefName": "agent/prove-2", "headRefOid": "ddd", "isCrossRepository": false, "isDraft": true,
  "labels": [{"name": "incomplete"}], "mergeable": "UNKNOWN", "author": {"login": "owner"}, "baseRefName": "main",
  "statusCheckRollup": [{"name": "Build and check", "status": "IN_PROGRESS", "conclusion": ""}]}
]
EOF
rows=$(agent_rows "$t/prs.json")
ok "agent rows: same-repository agent PRs only" '[ "$(printf "%s\n" "$rows" | cut -f1 | tr "\n" " ")" = "7 10 " ]'
ok "row fields" '[ "$(printf "%s\n" "$rows" | head -n1)" = "$(printf "7\taaa\tagent/write-paper-1\tready\tMERGEABLE\twrite-paper\tBatchedBandits\t-\tSUCCESS")" ]'
ok "draft row" '[ "$(printf "%s\n" "$rows" | tail -n1 | cut -f4,8,9)" = "$(printf "draft\tincomplete\tIN_PROGRESS")" ]'
busy=$(busy_pairs "$t/prs.json")
ok "busy pairs ignore forks" '[ "$busy" = "$(printf "write-paper BatchedBandits\nprove P001-x")" ]'
# Papers of the owner: branch owner/*, role write-paper (a new paper) or revise (a presentation
# revision of an accepted paper, AGENTS.md 5.6) only, opened by the owner's account.
cat > "$t/prs3.json" <<'EOF'
[
 {"number": 20, "title": "HY", "body": "Role: `write-paper`. Target: `BatchedBandits`. Model: `owner`.",
  "headRefName": "owner/hy", "headRefOid": "o1", "isCrossRepository": false, "isDraft": false,
  "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main", "statusCheckRollup": []},
 {"number": 23, "title": "P002 v2", "body": "Role: `revise`. Target: `P002-drift`. Model: `claude-opus-5-5`.",
  "headRefName": "owner/p002-v2", "headRefOid": "o4", "isCrossRepository": false, "isDraft": false,
  "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main", "statusCheckRollup": []},
 {"number": 21, "title": "Not a paper", "body": "Role: `prove`. Target: `P001-x`. Model: `owner`.",
  "headRefName": "owner/prove", "headRefOid": "o2", "isCrossRepository": false, "isDraft": false,
  "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main", "statusCheckRollup": []},
 {"number": 22, "title": "Someone else", "body": "Role: `write-paper`. Target: `BatchedBandits`. Model: `x`.",
  "headRefName": "owner/x", "headRefOid": "o3", "isCrossRepository": false, "isDraft": false,
  "labels": [], "mergeable": "MERGEABLE", "author": {"login": "mallory"}, "baseRefName": "main", "statusCheckRollup": []}
]
EOF
ok "owner rows: a paper of the owner and a presentation revision only" '[ "$(agent_rows "$t/prs3.json" | cut -f1,3,6,7 | tr "\t\n" ", ")" = "20,owner/hy,write-paper,BatchedBandits 23,owner/p002-v2,revise,P002-drift " ]'
ok "owner rows: a presentation revision makes its paper busy for revise" 'busy_pairs "$t/prs3.json" | grep -qx "revise P002-drift"'
ok "owner rows: a presentation revision needs Compile papers" '[ "$(agent_rows "$t/prs3.json" | awk -F"\t" "\$1 == 23 { print \$9 }")" = NONE ]'
ok "open-prs.md" '[ "$(open_prs_md "$t/prs.json" | wc -l)" = 3 ]'

# ---- the build of a head: "Build and check" (CI) and "Compile papers" (Papers), CI_JQ
cat > "$t/prs2.json" <<'EOF'
[
 {"number": 11, "body": "Role: `write-paper`. Target: `BB`. Model: `m`.", "headRefName": "agent/a", "headRefOid": "e",
  "isCrossRepository": false, "isDraft": false, "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main",
  "statusCheckRollup": [{"name": "Build and check", "status": "COMPLETED", "conclusion": "SUCCESS"},
                        {"name": "Compile papers", "status": "COMPLETED", "conclusion": "FAILURE"}]},
 {"number": 12, "body": "Role: `revise`. Target: `P001-x`. Model: `m`.", "headRefName": "agent/b", "headRefOid": "f",
  "isCrossRepository": false, "isDraft": false, "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main",
  "statusCheckRollup": [{"name": "Build and check", "status": "COMPLETED", "conclusion": "SUCCESS"}]},
 {"number": 13, "body": "Role: `prove`. Target: `P001-x`. Model: `m`.", "headRefName": "agent/c", "headRefOid": "g",
  "isCrossRepository": false, "isDraft": false, "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main",
  "statusCheckRollup": [{"name": "Compile papers", "status": "COMPLETED", "conclusion": "SUCCESS"},
                        {"name": "Build and check", "status": "COMPLETED", "conclusion": "SUCCESS"},
                        {"name": "Summary PDF", "status": "COMPLETED", "conclusion": "FAILURE"}]},
 {"number": 14, "body": "Role: `prove`. Target: `P001-x`. Model: `m`.", "headRefName": "agent/d", "headRefOid": "h",
  "isCrossRepository": false, "isDraft": false, "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main",
  "statusCheckRollup": [{"name": "Build and check", "status": "COMPLETED", "conclusion": "SUCCESS"},
                        {"name": "Compile papers", "status": "IN_PROGRESS", "conclusion": ""}]},
 {"number": 15, "body": "Role: `garden`. Target: `-`. Model: `m`.", "headRefName": "agent/e", "headRefOid": "i",
  "isCrossRepository": false, "isDraft": false, "labels": [], "mergeable": "MERGEABLE", "author": {"login": "owner"}, "baseRefName": "main",
  "statusCheckRollup": [{"name": "Build and check", "status": "COMPLETED", "conclusion": "SUCCESS"}]}
]
EOF
ci_col() { agent_rows "$t/prs2.json" | awk -F'\t' -v n="$1" '$1 == n { print $9 }'; }
ok "CI: a paper PR needs Compile papers (failed)" '[ "$(ci_col 11)" = FAILURE ]'
ok "CI: a paper PR without Compile papers is not green" '[ "$(ci_col 12)" = NONE ]'
ok "CI: other checks are ignored" '[ "$(ci_col 13)" = SUCCESS ]'
ok "CI: Compile papers counts for any PR when it runs" '[ "$(ci_col 14)" = IN_PROGRESS ]'
ok "CI: a non-paper PR needs only Build and check" '[ "$(ci_col 15)" = SUCCESS ]'
ok "CI: the same rule in agent.sh (ci_of)" '[ "$(jq -r --arg role write-paper "$CI_JQ"'"'"' .[0] | ci_of($role)'"'"' "$t/prs2.json")" = FAILURE ]'

# ---- path whitelist on a scratch repository
cd "$INCOGNITA_REPO" || exit 1
git init -q -b main . && git config user.name t && git config user.email t@t
mkdir -p Statements Incognita papers literature roadmaps/BB
printf 'module\n\npublic import Statements.Basic\n' > Statements.lean
printf 'module\n\npublic import Incognita.Basic\n' > Incognita.lean
echo x > Statements/Basic.lean; echo x > Incognita/Basic.lean; echo r > README.md
printf '# Roadmap\n\n| | |\n|---|---|\n| Status | **approved** (2026-11-14) |\n| Domain | `bandits` |\n\n## Open directions\n\n- **D1. One.** Text.\n- **D2. Two.** On hold.\n' > roadmaps/BB/ROADMAP.md
printf 'Reviewed by owner: 2026-11-14\n' > roadmaps/BB/KNOWN.md
printf '# Candidate directions of BB\n' > roadmaps/BB/directions.md
git add -A && git commit -qm base && git update-ref refs/remotes/origin/main HEAD
base=$(git rev-parse HEAD)
try() {  # name role paper expect(0 pass, 1 refuse) setup-commands
  local name=$1 role=$2 paper=$3 expect=$4 rc=0; shift 4
  git checkout -q -f "$base" && git clean -qfdx
  eval "$*"
  git add -A && git commit -qm change
  check_paths "$role" "$paper" "$base" HEAD 2>"$t/why" || rc=1
  ok "whitelist: $name" '[ "$rc" = "$expect" ]'
  [ "$rc" = "$expect" ] || cat "$t/why"
}
# A long text at the left of a pipe (incident of 2026-12-26): the test at its right must read it all.
ok "gq: finds a line at the start of a long input, as at its end; no match is no" \
  '{ echo first; seq 200000; } | gq -x first && seq 200000 | gq -x 200000 && ! seq 200000 | gq -x none && ! : | gq x'
{ echo 'Reviewed by owner: 2026-11-14'; seq 1 40000; } > roadmaps/BB/KNOWN.md
{ cat roadmaps/BB/ROADMAP.md; seq 1 40000; } > "$t/rm.md"; mv "$t/rm.md" roadmaps/BB/ROADMAP.md
git commit -qam long && git update-ref refs/remotes/origin/main HEAD
ok "roadmaps_writable: long ROADMAP.md and KNOWN.md (200 KB)" '[ "$(roadmaps_writable)" = BB ]'
{ echo 'Reviewed by owner: no'; echo 'Reviewed by owner: 2026-11-14'; seq 1 40000; } > roadmaps/BB/KNOWN.md
git commit -qam unread && git update-ref refs/remotes/origin/main HEAD
ok "roadmaps_writable: only the first line of KNOWN.md counts" '[ -z "$(roadmaps_writable)" ] && ! known_reviewed BB && roadmap_approved BB'
{ echo 'Reviewed by owner: 2026-11-14'; seq 1 40000; } > roadmaps/BB/KNOWN.md; sed -i 's/\*\*approved\*\*/**proposed**/' roadmaps/BB/ROADMAP.md
git commit -qam proposed && git update-ref refs/remotes/origin/main HEAD
ok "roadmaps_writable: not a proposed roadmap" '[ -z "$(roadmaps_writable)" ] && known_reviewed BB && ! roadmap_approved BB'
git update-ref refs/remotes/origin/main "$base"
try "a secret at the start of a long diff refused" write-paper "" 1 \
  'mkdir -p papers/P001-t; { echo "sk-ant-""oat01-ABCDEFGHIJKLMNOPQRSTUV"; seq 1 60000; } > papers/P001-t/paper.tex'
ok "whitelist: that refusal names the secret" 'grep -q "looks like a secret" "$t/why"'
try "a secret in a file with a NUL byte refused" write-paper "" 1 "mkdir -p papers/P001-t/notebook; printf 'a\\0b\\nkey: sk-an''t-ABCDEFGHIJKLMNOPQRSTUVWX\\n' > papers/P001-t/notebook/a.txt"
for f in Incognita.lean Statements.lean Incognita/X.lean; do   # a NUL byte hides the lines of a file from git diff
  try "a NUL byte in a Lean file refused: $f" prove "" 1 "mkdir -p Incognita; printf 'import Incognita.X\\n-- \\0\\n' >> $f"
  ok "whitelist: that refusal names the NUL byte: $f" 'grep -q "$f holds a NUL byte" "$t/why"'
done
git checkout -q -f "$base"; git clean -qfdx; mkdir -p Incognita; echo 'theorem t : True := trivial' > "Incognita/Théo.lean"; git add -A; git commit -qm accent
ok "is_lean_pr: a path with an accent" 'is_lean_pr x "$base" HEAD'
try "write-paper adds a paper, notebook, exploration, literature" write-paper "" 0 \
  'mkdir -p papers/P001-test/notebook Exploration literature/notes; echo a > papers/P001-test/paper.tex; echo b > papers/P001-test/notebook/x.py; echo c > Exploration/A.lean; echo d > literature/notes/K.md'
try "write-paper may not touch README.md" write-paper "" 1 'mkdir -p papers/P001-t; echo a > papers/P001-t/paper.tex; echo s >> README.md'
try "write-paper adds exactly one paper" write-paper "" 1 'mkdir -p papers/P001-a papers/P002-b; echo a > papers/P001-a/x; echo b > papers/P002-b/x'
try "symlinks refused" write-paper "" 1 'mkdir -p papers/P001-t; ln -s /etc/passwd papers/P001-t/link'
try "dot paths refused" write-paper "" 1 'mkdir -p papers/P001-t/.hidden; echo a > papers/P001-t/.hidden/x'
for f in CLAUDE.local.md GEMINI.md AGENTS.override.md claude.md; do
  try "instruction file refused in a paper: $f" write-paper "" 1 "mkdir -p papers/P001-t/notebook; echo a > papers/P001-t/notebook/$f"
done
# Fake tokens built in two pieces: this file must not look like it holds a secret.
x=ABCDEFGHIJKLMNOPQRSTUVWXYZ012345678
for f in "AIz""a$x" "AQ"".Ab$x" "AQ"".Ac$x" "GOCSP""X-$x" "ya2""9.c.b0$x" "1/""/0$x" "sk-an""t-$x" "gh""p_$x"; do
  try "secret refused: ${f:0:6}..." write-paper "" 1 "mkdir -p papers/P001-t; echo 'key: $f' > papers/P001-t/paper.tex"
  ok "stats.py leaves such a line out: ${f:0:6}..." 'python3 -c "import sys; sys.path.insert(0, sys.argv[1]); import stats; sys.exit(not stats.SECRET_RE.search(sys.argv[2]))" "$here" "$f"'
  ok "sanitize redacts it: ${f:0:6}..." '[ "$(printf "key: %s end" "$f" | sanitize)" = "key: [redacted] end" ]'
done
try "a formula is not a secret" write-paper "" 0 "mkdir -p papers/P001-t; echo '\\(1//0\\), AIzawa, FAQ., AQ.integral_log_likelihood_ratio_le_of_bdd' > papers/P001-t/paper.tex"
try "AGENTS.md anywhere refused" write-paper "" 1 'mkdir -p papers/P001-t; echo a > papers/P001-t/AGENTS.md'
try "files over 1 MB refused" write-paper "" 1 'mkdir -p papers/P001-t; head -c 1100000 /dev/zero | tr "\0" a > papers/P001-t/big.txt'
try "tokens refused" write-paper "" 1 'mkdir -p papers/P001-t; echo "sk-ant-oat01-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" > papers/P001-t/x'
try "GitHub tokens refused" write-paper "" 1 'mkdir -p papers/P001-t; echo "token: gho_AAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" > papers/P001-t/paper.tex'
try "private keys refused" write-paper "" 1 'mkdir -p papers/P001-t; printf -- "-----BEGIN OPENSSH PRIVATE KEY-----\nx\n" > papers/P001-t/paper.tex'
try "revise changes its paper" revise P001-test 0 'mkdir -p papers/P001-test; echo v2 > papers/P001-test/paper.tex'
# A paper of the owner keeps its human_authors and its \author line through a revision.
git checkout -q -f "$base" && git clean -qfdx
mkdir -p papers/P005-hy && printf 'roadmap = "BB"\nhuman_authors = ["Adrien Prevost"]\n' > papers/P005-hy/META.toml
printf '\\title{HY}\n\\author{Adrien Prevost}\n' > papers/P005-hy/paper.tex
git add -A && git commit -qm owner && hb=$(git rev-parse HEAD)
printf 'roadmap = "BB"\nhuman_authors = ["Adrien Prevost"]\nauthors = ["m"]\n' > papers/P005-hy/META.toml
printf '\\title{HY v2}\n\\author{Adrien Prevost}\n' > papers/P005-hy/paper.tex
git add -A && git commit -qm rev1 && h1=$(git rev-parse HEAD)
git checkout -q -f "$hb" && printf 'roadmap = "BB"\nhuman_authors = ["Someone"]\n' > papers/P005-hy/META.toml
git add -A && git commit -qm rev2 && h2=$(git rev-parse HEAD)
git checkout -q -f "$hb" && printf '\\title{HY}\n\\author{Incognita agents}\n' > papers/P005-hy/paper.tex
git add -A && git commit -qm rev3 && h3=$(git rev-parse HEAD)
ok "owner paper: a revision keeps its authors" 'human_authors_kept "$hb" "$h1" 2>/dev/null'
ok "owner paper: a change of human_authors is refused" '! human_authors_kept "$hb" "$h2" 2>/dev/null'
ok "owner paper: a change of the author line is refused" '! human_authors_kept "$hb" "$h3" 2>/dev/null'
git checkout -q -f "$hb" && printf 'roadmap = "BB"\n' > papers/P005-hy/META.toml && printf '\\title{HY}\n\\author{Claude}\n' > papers/P005-hy/paper.tex
git add -A && git commit -qm rev4 && h5=$(git rev-parse HEAD)
ok "owner paper: an agent may not withdraw the owner's name (attribution correction is the owner's)" '! human_authors_kept "$hb" "$h5" 2>/dev/null'
ok "agent paper: an agent may not add human_authors to a new paper" '! human_authors_kept "$base" "$h2" 2>/dev/null'
git checkout -q -f "$base" && mkdir -p papers/P006-ag && printf 'roadmap = "BB"
authors = ["m"]
' > papers/P006-ag/META.toml
git add -A && git commit -qm agent && h4=$(git rev-parse HEAD)
ok "agent paper: no human_authors, no constraint" 'human_authors_kept "$base" "$h4" 2>/dev/null'
# An attribution correction of the owner on main (h5: name withdrawn), merged into a pull request whose
# head (hb) predates it: the change came from main, not from the agent (#141 and PR #144, 2026-12-02).
ok "owner's correction on main, merged into an older head: accepted" 'human_authors_kept "$hb" "$h5" "$h5" 2>/dev/null'
ok "the same change, absent from main: still refused" '! human_authors_kept "$hb" "$h5" "$hb" 2>/dev/null'
ok "an agent's own change of the author line, main unchanged: refused" '! human_authors_kept "$hb" "$h3" "$h1" 2>/dev/null'
# An open owner PR (hb) whose paper does not exist on main (base) yet: a revision may keep its
# human_authors against cbase (using H as ref), and may never remove human_authors because main lacks the file.
ok "open owner PR not yet on main: revision keeping human_authors accepted against cbase" 'human_authors_kept "$base" "$h1" "$hb" 2>/dev/null'
ok "open owner PR not yet on main: removing human_authors still refused" '! human_authors_kept "$hb" "$h5" "$base" 2>/dev/null'
git checkout -q -f "$base" && git clean -qfdx
try "revise may not change another paper" revise P001-test 1 'mkdir -p papers/P002-other; echo a > papers/P002-other/x'
try "formalize-statements adds statements and imports" formalize-statements P001-test 0 \
  'mkdir -p Statements/P001 papers/P001-test; echo t > Statements/P001/thm.lean; echo h > Statements/P001/thm.lock; echo "public import Statements.P001.thm" >> Statements.lean; echo b > papers/P001-test/blueprint.md'
try "formalize-statements may not modify a frozen statement" formalize-statements P001-test 1 'echo y >> Statements/Basic.lean'
try "Statements.lean may not lose an import" formalize-statements P001-test 1 'printf "module\n\n" > Statements.lean'
try "root files: imports only" prove P001-test 1 'echo "theorem x : True := trivial" >> Incognita.lean'
try "prove: library, results marker, blueprint.md, formalisation.tex, errata, corrections" prove P001-test 0 \
  'mkdir -p catalogue/results papers/P001-test; echo l > Incognita/L.lean; echo m > catalogue/results/P001-thm.toml; echo b > papers/P001-test/blueprint.md; echo f > papers/P001-test/formalisation.tex; echo e > papers/P001-test/errata.md; echo s > papers/P001-test/statement-corrections.md'
try "prove may not edit the paper" prove P001-test 1 'mkdir -p papers/P001-test; echo p > papers/P001-test/paper.tex'
try "prove may not touch Statements/" prove P001-test 1 'mkdir -p Statements/P001; echo t > Statements/P001/x.lean'
try "bibliographer: literature and catalogue only" bibliographer "" 1 'echo l > Incognita/L.lean'
try "review roles change nothing" review-pr "" 1 'mkdir -p literature; echo l > literature/x.md'
try "fix-main may fix the library" fix-main "" 0 'echo z >> Incognita/Basic.lean'

# ---- the table of AGENTS.md §2, line by line (role_allows)
# write-paper: one new directory with paper.tex, refs.bib, META.toml, notebook/; literature; drafts
try "write-paper: refs.bib, META.toml, DOSSIER.md" write-paper "" 0 'mkdir -p papers/P001-t; echo a > papers/P001-t/paper.tex; echo b > papers/P001-t/refs.bib; echo c > papers/P001-t/META.toml; echo d > papers/P001-t/DOSSIER.md'
try "write-paper: a figure of the paper in notebook/" write-paper "" 0 'mkdir -p papers/P001-t/notebook; echo a > papers/P001-t/paper.tex; echo f > papers/P001-t/notebook/fig.pdf'
try "write-paper may not write blueprint.md" write-paper "" 1 'mkdir -p papers/P001-t; echo a > papers/P001-t/paper.tex; echo b > papers/P001-t/blueprint.md'
try "write-paper may not write errata.md" write-paper "" 1 'mkdir -p papers/P001-t; echo a > papers/P001-t/paper.tex; echo b > papers/P001-t/errata.md'
try "write-paper: no file in a subdirectory but notebook/" write-paper "" 1 'mkdir -p papers/P001-t/fig; echo a > papers/P001-t/paper.tex; echo b > papers/P001-t/fig/x.tex'
try "write-paper may not touch the library" write-paper "" 1 'mkdir -p papers/P001-t; echo a > papers/P001-t/paper.tex; echo l > Incognita/L.lean'
try "write-paper may not touch catalogue/" write-paper "" 1 'mkdir -p papers/P001-t catalogue/definitions; echo a > papers/P001-t/paper.tex; echo d > catalogue/definitions/X.toml'
try "write-paper: a paper is required" write-paper "" 1 'mkdir -p literature; echo l > literature/x.md'
try "write-paper: bad paper id" write-paper "" 1 'mkdir -p papers/P01-t; echo a > papers/P01-t/paper.tex'
# revise: its paper's sources, notebook and errata.md (Revised in lines); literature; drafts
try "revise: notebook, errata.md, refs.bib, META.toml, literature, exploration" revise P001-test 0 \
  'mkdir -p papers/P001-test/notebook literature Exploration; echo n > papers/P001-test/notebook/N.md; echo e > papers/P001-test/errata.md; echo r > papers/P001-test/refs.bib; echo m > papers/P001-test/META.toml; echo l > literature/x.md; echo x > Exploration/X.lean'
try "revise: DOSSIER.md (a presentation revision: paper.tex, DOSSIER.md, refs.bib, META.toml, notebook/)" revise P001-test 0 \
  'mkdir -p papers/P001-test/notebook; echo p > papers/P001-test/paper.tex; echo d > papers/P001-test/DOSSIER.md; echo r > papers/P001-test/refs.bib; echo m > papers/P001-test/META.toml; echo n > papers/P001-test/notebook/N.md'
try "revise may not write the DOSSIER.md of another paper" revise P001-test 1 'mkdir -p papers/P002-other; echo d > papers/P002-other/DOSSIER.md'
try "revise may not write blueprint.md" revise P001-test 1 'mkdir -p papers/P001-test; echo b > papers/P001-test/blueprint.md'
try "revise may not write statement-corrections.md" revise P001-test 1 'mkdir -p papers/P001-test; echo b > papers/P001-test/statement-corrections.md'
try "revise may not touch the library" revise P001-test 1 'echo l > Incognita/L.lean'
# formalize-statements
try "formalize-statements: definitions, catalogue/definitions, errata, corrections" formalize-statements P001-test 0 \
  'mkdir -p Incognita/BB catalogue/definitions papers/P001-test; echo d > Incognita/BB/Grid.lean; echo "public import Incognita.BB.Grid" >> Incognita.lean; echo c > catalogue/definitions/Grid.toml; echo e > papers/P001-test/errata.md; echo s > papers/P001-test/statement-corrections.md'
try "formalize-statements may not edit paper.tex" formalize-statements P001-test 1 'mkdir -p papers/P001-test; echo p > papers/P001-test/paper.tex'
try "formalize-statements may not write the notebook" formalize-statements P001-test 1 'mkdir -p papers/P001-test/notebook; echo p > papers/P001-test/notebook/N.md'
try "formalize-statements may not write formalisation.tex" formalize-statements P001-test 1 'mkdir -p papers/P001-test; echo p > papers/P001-test/formalisation.tex'
try "formalize-statements: only .lean and .lock under Statements/P<nnn>/" formalize-statements P001-test 1 'mkdir -p Statements/P001; echo x > Statements/P001/notes.md'
try "formalize-statements: Statements/<dir> is a paper prefix" formalize-statements P001-test 1 'mkdir -p Statements/Foo; echo x > Statements/Foo/a.lean'
try "formalize-statements may not touch another paper" formalize-statements P001-test 1 'mkdir -p papers/P002-x; echo b > papers/P002-x/blueprint.md'
try "formalize-statements may not write proof markers" formalize-statements P001-test 1 'mkdir -p catalogue/results; echo m > catalogue/results/P001-a.toml'
# prove
try "prove may not write the notebook" prove P001-test 1 'mkdir -p papers/P001-test/notebook; echo n > papers/P001-test/notebook/n.py'
try "prove: a proof marker is P<nnn>-<name>.toml" prove P001-test 1 'mkdir -p catalogue/results; echo m > catalogue/results/thm.toml'
try "prove may not write catalogue/definitions" prove P001-test 1 'mkdir -p catalogue/definitions; echo d > catalogue/definitions/X.toml'
try "prove may not delete a library file" prove P001-test 1 'git rm -q Incognita/Basic.lean'
# bibliographer
try "bibliographer: literature, attribution, refs.bib of any paper" bibliographer "" 0 \
  'mkdir -p literature/notes catalogue/attribution papers/P007-z; echo n > literature/notes/K.md; echo a > catalogue/attribution/P001.md; echo r > papers/P007-z/refs.bib'
try "bibliographer may not write proof markers" bibliographer "" 1 'mkdir -p catalogue/results; echo m > catalogue/results/P001-a.toml'
try "bibliographer may not write catalogue/relations.toml" bibliographer "" 1 'mkdir -p catalogue; echo r > catalogue/relations.toml'
try "bibliographer may not edit a paper" bibliographer "" 1 'mkdir -p papers/P001-test; echo p > papers/P001-test/paper.tex'
try "bibliographer writes no Lean draft" bibliographer "" 1 'mkdir -p Exploration; echo x > Exploration/X.lean'
# garden
try "garden: library theorems, relations.toml, garden.md, exploration" garden "" 0 \
  'mkdir -p Incognita/BB catalogue Exploration; echo r > Incognita/BB/Relations.lean; echo r > catalogue/relations.toml; echo g > catalogue/garden.md; echo x > Exploration/X.lean'
try "garden may not write literature/" garden "" 1 'mkdir -p literature; echo l > literature/x.md'
try "garden may not write attribution audits" garden "" 1 'mkdir -p catalogue/attribution; echo a > catalogue/attribution/P001.md'
# fix-main
try "fix-main: Statements.lean imports" fix-main "" 0 'echo "public import Statements.P001.x" >> Statements.lean'
try "fix-main may not touch papers/" fix-main "" 1 'mkdir -p papers/P001-test; echo p > papers/P001-test/blueprint.md'
try "fix-main may not touch Statements/" fix-main "" 1 'mkdir -p Statements/P001; echo t > Statements/P001/x.lean'
# library.bib is generated, never committed; dependency checks (AGENTS.md 5.6)
try "write-paper may not commit papers/library.bib" write-paper "" 1 'mkdir -p papers/P001-t; echo a > papers/P001-t/paper.tex; echo b > papers/library.bib'
try "revise: dependency-checks.md" revise P001-test 0 'mkdir -p papers/P001-test; echo d > papers/P001-test/dependency-checks.md'
# A source correction (AGENTS.md 5.6): the line "Corrected in version" of its own paper's audit.
git checkout -q -f "$base"; mkdir -p catalogue/attribution; echo a > catalogue/attribution/P001.md; echo b > catalogue/attribution/P002.md
git add -A; git commit -qm audits; git update-ref refs/remotes/origin/main HEAD; base_a=$base; base=$(git rev-parse HEAD)
try "revise: the attribution audit of its paper" revise P001-test 0 'mkdir -p papers/P001-test; echo p > papers/P001-test/paper.tex; echo c >> catalogue/attribution/P001.md'
try "revise may not write the audit of another paper" revise P001-test 1 'echo c >> catalogue/attribution/P002.md'
try "revise may not create an audit" revise P003-test 1 'echo c > catalogue/attribution/P003.md'
try "revise may not delete an audit" revise P001-test 1 'rm catalogue/attribution/P001.md'
base=$base_a; git update-ref refs/remotes/origin/main "$base"
try "revise may not commit library.bib" revise P001-test 1 'mkdir -p papers/P001-test; echo b > papers/library.bib'
try "fix-main may not commit library.bib" fix-main "" 1 'mkdir -p papers; echo b > papers/library.bib'
# P000 is a number like the others (L4)
git checkout -q -f "$base"; mkdir -p papers/P000-setting; echo s > papers/P000-setting/paper.tex
git add -A; git commit -qm P000; git update-ref refs/remotes/origin/main HEAD; base0=$(git rev-parse HEAD)
mkdir -p papers/P000-again; echo a > papers/P000-again/paper.tex; git add -A; git commit -qm again
ok "whitelist: the number of P000 is taken" '! check_paths write-paper "" "$base0" HEAD 2>/dev/null'
ok "paper_num: P000 is 0, P010 is 10" '[ "$(paper_num P000-setting)" = 0 ] && [ "$(paper_num P010-x)" = 10 ] && [ -z "$(paper_num README.md)" ]'
ok "AWK_NUM: P000 is 0" '[ "$(printf "P000 a open\nP001 b open\n" | awk "$AWK_NUM"'"'"' num($1) == 0 { print $2 }'"'"')" = a ]'
git update-ref refs/remotes/origin/main "$base"
# candidate directions (roadmaps/<R>/directions.md): entries by the loop, Dropped lines by garden
git checkout -q -f "$base"; printf '\n## C1 (d, from P001v1 oq:a)\n- Title: -\n- Statement: Q?\n- Source: s\n- Rating: r\n' >> roadmaps/BB/directions.md
git add -A; git commit -qm C1; git update-ref refs/remotes/origin/main HEAD; base_c=$base; base=$(git rev-parse HEAD)
try "garden may add a Dropped line to directions.md" garden "" 0 'echo "Dropped (d, garden, m): known." >> roadmaps/BB/directions.md'
try "garden may not add a candidate direction (S6)" garden "" 1 'printf "\n## C2 (d, from P001v1 oq:b)\n- Title: -\n- Statement: R?\n- Source: s\n- Rating: r\n" >> roadmaps/BB/directions.md'
try "garden may not edit a candidate direction" garden "" 1 'sed -i "s/Statement: Q?/Statement: Z?/" roadmaps/BB/directions.md'
base=$base_c; git update-ref refs/remotes/origin/main "$base"
try "garden may not create directions.md" garden "" 1 'mkdir -p roadmaps/XX; echo x > roadmaps/XX/directions.md'
try "garden may not touch ROADMAP.md" garden "" 1 'echo x >> roadmaps/BB/ROADMAP.md'
try "garden: an erratum after a failed re-check" garden "" 0 'mkdir -p papers/P001-test; echo e > papers/P001-test/errata.md'
try "write-paper may not touch directions.md" write-paper "" 1 'mkdir -p papers/P001-t; echo a > papers/P001-t/paper.tex; echo x >> roadmaps/BB/directions.md'
# roadmap proposals (propose-roadmap): one new roadmap or one extension, status proposed
newrm='mkdir -p roadmaps/NewArea; printf "# R\n\n| | |\n|---|---|\n| Status | **proposed** (by propose-roadmap, m, d) |\n| Domain | \`bandits\` |\n\n- **D1. A.** x\n" > roadmaps/NewArea/ROADMAP.md'
try "propose-roadmap: a new roadmap" propose-roadmap "" 0 "$newrm; printf 'Reviewed by owner: no\n' > roadmaps/NewArea/KNOWN.md"
try "propose-roadmap: KNOWN.md not reviewed" propose-roadmap "" 1 "$newrm; printf 'Reviewed by owner: 2026-01-01\n' > roadmaps/NewArea/KNOWN.md"
try "propose-roadmap: never approved by the agent" propose-roadmap "" 1 "$newrm; sed -i 's/proposed/approved/' roadmaps/NewArea/ROADMAP.md; printf 'Reviewed by owner: no\n' > roadmaps/NewArea/KNOWN.md"
try "propose-roadmap: without KNOWN.md" propose-roadmap "" 1 "$newrm"
ext='mkdir -p roadmaps/BB/extensions; printf "# X1\n\n| | |\n|---|---|\n| Status | **proposed** (by propose-roadmap, m, d) |\n\n- **D3. New.** x\n" > roadmaps/BB/extensions/X1.md'
try "propose-roadmap: an extension" propose-roadmap "" 0 "$ext"
try "propose-roadmap: an extension reuses no direction number" propose-roadmap "" 1 "$ext; sed -i 's/D3/D2/' roadmaps/BB/extensions/X1.md"
try "propose-roadmap: extensions are numbered" propose-roadmap "" 1 "$ext; git mv -f roadmaps/BB/extensions/X1.md roadmaps/BB/extensions/X2.md 2>/dev/null || mv roadmaps/BB/extensions/X1.md roadmaps/BB/extensions/X2.md"
try "propose-roadmap: one proposal per pull request" propose-roadmap "" 1 "$ext; $newrm; printf 'Reviewed by owner: no\n' > roadmaps/NewArea/KNOWN.md"
try "propose-roadmap may not edit a roadmap" propose-roadmap "" 1 'echo x >> roadmaps/BB/ROADMAP.md'
try "propose-roadmap may not write papers" propose-roadmap "" 1 "$ext; mkdir -p papers/P001-t; echo a > papers/P001-t/paper.tex"
try "review-roadmap changes nothing" review-roadmap "" 1 "$ext"
# the owner's paths, for every role
try "human audits are the owner's" garden "" 1 'mkdir -p papers/P001-test; echo h > papers/P001-test/human-audits.md'
try "the certification is generated, never committed" fix-main "" 1 'mkdir -p papers/P001-test; echo c > papers/P001-test/certification.tex'
try "README.md anywhere is the owner's" bibliographer "" 1 'mkdir -p literature; echo r > literature/README.md'
try "withdrawn.md is the owner's" revise P001-test 1 'mkdir -p papers/P001-test; echo w > papers/P001-test/withdrawn.md'
try "tests/ is the owner's" prove P001-test 1 'mkdir -p tests; echo t > tests/x.sh'
try "the template of notes is the owner's" bibliographer "" 1 'mkdir -p literature/notes; echo t > literature/notes/TEMPLATE.md'
git checkout -q -f "$base"; mkdir -p papers/P001-test/notebook; echo n > papers/P001-test/notebook/N.md
git add -A; git commit -qm paper; base2=$(git rev-parse HEAD)
git rm -q papers/P001-test/notebook/N.md; git commit -qm del
ok "whitelist: nothing under papers/ is deleted" '! check_paths revise P001-test "$base2" HEAD 2>/dev/null'

# ---- merge categories, definitions in proof PRs
ok "category papers" '[ "$(path_category paper papers/P001-a/paper.tex M)" = papers ]'
ok "papers/ in a proof PR: blueprint.md, formalisation.tex proofs; errata.md corrections; paper.tex for the owner" '[ "$(path_category generic papers/P001-a/blueprint.md M)" = proofs ] && [ "$(path_category generic papers/P001-a/formalisation.tex A)" = proofs ] && [ "$(path_category generic papers/P001-a/errata.md A)" = corrections ] && [ "$(path_category generic papers/P001-a/paper.tex M)" = other ]'
ok "statement corrections have their own category (corrections, auto-merged after review-statements), errata too in a statements PR" '[ "$(path_category generic papers/P001-a/statement-corrections.md A)" = corrections ] && [ "$(path_category statements papers/P001-a/statement-corrections.md M)" = corrections ] && [ "$(path_category statements papers/P001-a/errata.md M)" = corrections ] && [ "$(path_category statements papers/P001-a/blueprint.md M)" = statements ] && [ "$(path_category paper papers/P001-a/errata.md M)" = papers ] && automerge_enabled corrections'
ok "refs.bib fixed by the bibliographer: literature" '[ "$(path_category generic papers/P001-a/refs.bib M)" = literature ]'
ok "category statements" '[ "$(path_category generic Statements/P/x.lean A)" = statements ]'
ok "results markers: additions are proofs" '[ "$(path_category generic catalogue/results/x.toml A)" = proofs ] && [ "$(path_category generic catalogue/results/x.toml M)" = literature ]'
ok "categories directions and roadmap" '[ "$(path_category generic roadmaps/BB/directions.md M)" = directions ] && [ "$(path_category roadmap roadmaps/X/ROADMAP.md A)" = roadmap ]'
ok "pr_kind of a proposal" '[ "$(pr_kind propose-roadmap)" = roadmap ]'
ok "pr_kind of the loop's own pull requests" '[ "$(pr_kind loop)" = scripted ]'
ok "roadmap is never an automerge category by default" '! automerge_enabled roadmap && automerge_enabled directions'
git checkout -q -f "$base"; mkdir -p Incognita/P; printf 'theorem a : True := trivial\n' > Incognita/P/A.lean; git add -A; git commit -qm thm
ok "a theorem is a proof" 'adds_only_theorems "$base" HEAD'
printf 'noncomputable def f : Nat := 0\n' >> Incognita/P/A.lean; git add -A; git commit -qm def
ok "a def is not" '! adds_only_theorems "$base" HEAD'
# aot <name> <expected 0|1> <lines>: a proof PR adding these lines to a new file.
aot() {
  git checkout -q -f "$base"; mkdir -p Incognita/P; printf '%s\n' "$3" > Incognita/P/B.lean
  git add -A; git commit -qm aot
  if [ "$2" = 0 ]; then ok "adds_only_theorems: $1" 'adds_only_theorems "$base" HEAD 2>/dev/null'
  else ok "adds_only_theorems: $1" '! adds_only_theorems "$base" HEAD 2>/dev/null'; fi
}
aot "a docstring, attributes and open in before a theorem" 0 $'/-- A def in words: `def`. -/\n@[simp] @[norm_cast] theorem t : True := trivial\nopen Classical in theorem u : True := by classical; trivial\n-- def f := 0\n/- instance : X := y\n   def g := 1 -/\nopen scoped ENNReal\nlemma v : ∑ i ∈ Finset.range 2, i = 1 := rfl'
aot "local notation" 1 'local notation "𝔼" => id'
aot "scoped instance" 1 'scoped[Foo] instance : Inhabited Nat := ⟨0⟩'
aot "irreducible_def" 1 'irreducible_def f : Nat := 0'
aot "notation3" 1 'notation3 "Sum " x => x'
aot "a docstring on the same line" 1 '/-- doc -/ noncomputable def f : Nat := 0'
aot "open in on the same line" 1 'open Classical in def f : Nat := 0'
aot "several attribute groups" 1 '@[simp] @[reducible] private def f : Nat := 0'
aot "an attribute group over two lines" 1 $'@[simp,\n  reducible] def f : Nat := 0'
aot "unsafe" 1 'unsafe def f : Nat := 0'
aot "a word that only contains a keyword" 0 $'theorem classical_instances (instance_count : Nat) : True := by\n  exact trivial'
# Lean pull requests (Tau Ceti's rubrics review them too; owner, 2026-11-17)
ok "a garden PR changing Incognita/*.lean is a Lean PR" 'is_lean_pr garden "$base" HEAD'
ok "prove and formalize-statements always are" 'is_lean_pr prove x y && is_lean_pr formalize-statements x y'
ok "papers, proposals and the loop's pull requests never are" '! is_lean_pr write-paper "$base" HEAD && ! is_lean_pr revise "$base" HEAD && ! is_lean_pr propose-roadmap "$base" HEAD && ! is_lean_pr loop "$base" HEAD'
git checkout -q -f "$base"; mkdir -p literature Exploration; echo n > literature/n.md; echo e > Exploration/E.lean; git add -A; git commit -qm lit
ok "a PR without .lean under Incognita/ or Statements/ is not (Exploration/ does not count)" '! is_lean_pr bibliographer "$base" HEAD && ! is_lean_pr garden "$base" HEAD'
git checkout -q -f "$base"; mkdir -p Statements/P001; echo s > Statements/P001/a.lean; git add -A; git commit -qm st
ok "a fix of main adding under Statements/ is" 'is_lean_pr fix-pr "$base" HEAD'
git checkout -q -f "$base"

# ---- Tau Ceti's rubrics: the list, the state of a head, blocks, the quality pass of a description
ok "rubric roles are review roles (budget, model, short near the cap)" 'is_rubric_role rubric-api-design && is_review_role rubric-quality-pass && short_role rubric-naming && is_role rubric-correctness && ! is_rubric_role rubric-bogus && ! is_rubric_role review-pr'
ok "the default list: the 11 rubrics in Tau Ceti's order" '[ "$(rubrics_enabled | tr "\n" " ")" = "$RUBRICS_ALL " ] && [ "$(rubrics_enabled | wc -l | tr -d " ")" = 11 ]'
ok "INCOGNITA_RUBRICS trims the list (Tau Ceti's order kept, unknown names ignored)" '[ "$(INCOGNITA_RUBRICS="quality-pass, correctness,bogus" rubrics_enabled | tr "\n" " ")" = "correctness quality-pass " ]'
rsts() {  # verdict of each rubric, in order (- or missing: none): trusted status lines of one head
  local r v i=0 out=""
  for r in $RUBRICS_ALL; do
    i=$(( i + 1 )); v=${!i:--}
    [ "$v" = - ] || out="$out$(printf '%s\t%s\t%s\t%s' "Incognita rubric/$r" x yes "role=rubric-$r verdict=$v pr=5")"$'\n'
  done
  printf '%s' "$out"
}
A="approve approve approve approve approve approve approve approve approve approve approve"
ok "no verdict yet: the first rubric is next" '[ "$(rubrics_state "")" = "next correctness" ]'
ok "in order: the first rubric without a verdict" '[ "$(rubrics_state "$(rsts approve approve)")" = "next scope" ]'
ok "a block stops the round" '[ "$(rubrics_state "$(rsts approve block)")" = "block reuse" ]'
ok "every rubric approves" '[ "$(rubrics_state "$(rsts $A)")" = approve ]'
ok "one asks for changes" '[ "$(rubrics_state "$(rsts approve request_changes approve approve approve approve approve approve approve approve approve)")" = changes ]'
ok "a request_changes does not stop the round" '[ "$(rubrics_state "$(rsts approve request_changes)")" = "next scope" ]'
ok "an untrusted rubric status does not count" '[ "$(rubrics_state "$(rsts $A | sed "s/\tyes\t/\tno\t/")")" = "next correctness" ]'
ok "a status of another role does not count" '[ "$(rubrics_state "$(rsts $A | sed "s/role=rubric-correctness/role=review-pr/")")" = "next correctness" ]'
ok "an empty INCOGNITA_RUBRICS: nothing to wait for" '[ "$(INCOGNITA_RUBRICS= rubrics_state "")" = approve ]'
ok "a trimmed list waits only for its rubrics" '[ "$(INCOGNITA_RUBRICS=reuse rubrics_state "$(rsts - approve)")" = approve ]'
cat > "$t/rc.json" <<'EOF'
[{"kind": "rubric-reuse", "sha": "aaaa", "body": "Verdict: block\n\n## Summary\nx"},
 {"kind": "rubric-scope", "sha": "aaaa", "body": "Verdict: block\nx"},
 {"kind": "rubric-scope", "sha": "bbbb", "body": "intro\nVerdict: `block`\nx"},
 {"kind": "rubric-scope-partial", "sha": "cccc", "body": "Verdict: block"},
 {"kind": "rubric-correctness", "sha": "dddd", "body": "Verdict: request_changes\nblock"},
 {"kind": "review-pr", "sha": "eeee", "body": "Verdict: block"}]
EOF
ok "blocked heads: distinct heads of rubric reports with the verdict block" '[ "$(rubric_blocked_heads < "$t/rc.json")" = 2 ]'
printf 'Role: `prove`. Target: `P001-x`. Model: `m`.\n\n## Results\nr\n## Quality pass\nQuality pass:\n- Q1 Mathlib duplicates: old\n## Not done\nn\n\nOpened by `scripts/agent.sh` (see agents/README.md).\n' > "$t/body1.md"
printf 'Role: `prove`. Target: `P001-x`. Model: `m`.\n\n## Results\nr\n\nOpened by `scripts/agent.sh` (see agents/README.md).\n' > "$t/body2.md"
printf '## Results\nnew\n## Quality pass\nQuality pass:\n- Q1 Mathlib duplicates: checked \\le new\n## Not done\nx\n' > "$t/sum.md"
replace_section "$t/body1.md" "$t/sum.md" "Quality pass" > "$t/nb1.md"
ok "the quality pass of a fix round replaces the one of the description" 'head -n 1 "$t/nb1.md" | grep -q "^Role: " && grep -qF "checked \\le new" "$t/nb1.md" && ! grep -q old "$t/nb1.md" && grep -qx r "$t/nb1.md" && grep -qx n "$t/nb1.md" && ! grep -qx new "$t/nb1.md" && [ "$(grep -c "^## Quality pass" "$t/nb1.md")" = 1 ]'
replace_section "$t/body2.md" "$t/sum.md" "Quality pass" > "$t/nb2.md"
ok "a description without one gets it before its last line" 'head -n 1 "$t/nb2.md" | grep -q "^Role: " && [ "$(grep -n "^## Quality pass" "$t/nb2.md" | cut -d: -f1)" -lt "$(grep -n "^Opened by" "$t/nb2.md" | cut -d: -f1)" ]'
ok "a summary without a quality pass changes nothing" '! replace_section "$t/body2.md" "$t/body2.md" "Quality pass" >/dev/null'

# ---- mechanical resolution of root import files
git checkout -q -f -B side "$base"; printf 'public import Incognita.Side\n' >> Incognita.lean; git commit -qam side
git checkout -q -f -B main2 "$base"; printf 'public import Incognita.Alpha\n' >> Incognita.lean; git commit -qam alpha
git checkout -q -f side
GIT_EDITOR=true git rebase -q main2 >/dev/null 2>&1
ok "rebase conflicts on the root file" '[ "$(git diff --name-only --diff-filter=U)" = Incognita.lean ]'
resolve_imports "$INCOGNITA_REPO" Incognita.lean && git add Incognita.lean && GIT_EDITOR=true git rebase --continue >/dev/null 2>&1
ok "sorted union of imports" '[ "$(cat Incognita.lean)" = "$(printf "module\n\npublic import Incognita.Alpha\npublic import Incognita.Basic\npublic import Incognita.Side")" ]'

# ---- the states of the papers (certify.py states, state_of; AGENTS.md §6.6)
SD=$t/states; mkdir -p "$SD/papers/P001-test" "$SD/papers/P002-none" "$SD/Statements/P001" "$SD/Statements/P002" "$SD/catalogue"
for p in P001-test P002-none; do
  printf 'kind = "internal"\nversion = 1\n' > "$SD/papers/$p/META.toml"
  printf '\\title{T}\n\\begin{theorem}\\label{thm:main} T. \\end{theorem}\n\\begin{lemma}\\label{lem:b} L. \\end{lemma}\n' > "$SD/papers/$p/paper.tex"
done
S1=Incognita.Statements.P001
cat > "$SD/papers/P001-test/errata.md" <<EOF
# Errata of P001

## E1 (2026-11-20, prove, m)
- Node: thm:main

## E2 (2026-11-21, prove, m)
Revised in the version of 2026-11-22: x

## E3 (2026-11-21, prove, m)
- Frozen statement: \`$S1.a\`
- Revised in the version of 2026-11-23: constant fixed.
- Resolved by $S1.a_v2 (statements pull request #9).

## Notes
Resolved by nothing: not an entry.
EOF
printf '## SC1 (d)\n- Frozen statement: %s.b\n\n## SC2 (d)\n- Frozen statement: %s.c\nResolved by %s.c_v2\n\n## SC3 (d)\n- Frozen statement: %s.d\nResolved by %s.d (itself)\n\n## SC4 (d)\n- Frozen statement: %s.e\nResolved by Incognita.Statements.P002.e_v2 (another paper)\n\n## SC5 (d)\n- Frozen statement: %s.f\nResolved by %s.f_v2 (never frozen)\n\n## SC6 (d)\n- Frozen statement: %s.g\nResolved by `%s.h`.\n\n## SC7 (d)\n- Frozen statement: %s.h\nResolved by %s.g\n' \
  $S1 $S1 $S1 $S1 $S1 $S1 $S1 $S1 $S1 $S1 $S1 $S1 > "$SD/papers/P001-test/statement-corrections.md"
locks="a a_v2 b c c_v2 d e f g h"; for s in $locks; do : > "$SD/Statements/P001/$s.lock"; done
au() { for s in $locks; do case " $1 " in *" $s "*) echo "P001 $s open" ;; *" $s! "*) echo "P001 $s refuted" ;; *) echo "P001 $s proved" ;; esac; done; }
states() { INCOGNITA_REPO=$SD paper_states "$@"; }
STATES=$(states "$(au "")")
ok "states: disputed, an erratum neither revised nor resolved" '[ "$(state_of P001-test disputed)" = E1 ]'
ok "states: to freeze, errata revised and corrections not resolved" '[ "$(state_of P001-test to-freeze)" = "E2 SC1" ]'
ok "states: the results without a frozen statement" '[ "$(state_of P001-test missing)" = "thm:main lem:b" ]'
ok "states: every statement proved, and yet not level 2" '[ "$(state_of P001-test statements) $(state_of P001-test level2)" = "proved no" ]'
ok "states: no frozen statement, nothing disputed" '[ "$(state_of P002-none statements)|$(state_of P002-none disputed)|$(state_of P002-none to-freeze)" = "none||" ]'
ok "states: a paper that is not there, or states unknown: nothing" '[ -z "$(state_of P009-x statements)$(STATES="" state_of P001-test statements)" ]'
ok "states: a superseded statement does not count, open or refuted" '[ "$(STATES=$(states "$(au "a c!")"); state_of P001-test statements)" = proved ]'
for s in b d e f g h a_v2; do   # not resolved, by itself, by another paper's, by an unfrozen one, by a cycle
  ok "states: $s counts, open or refuted" '[ "$(STATES=$(states "$(au "$s")"); state_of P001-test statements) $(STATES=$(states "$(au "$s!")"); state_of P001-test statements)" = "open settled" ]'
done
ok "states: a withdrawn paper is left out" '[ -n "$(STATES=$(states); state_of P002-none statements)" ] && echo x > "$SD/papers/P002-none/withdrawn.md" && [ -z "$(STATES=$(states); state_of P002-none statements)" ]'
ok "states: without the audit, from the proof markers" '[ "$(STATES=$(states); state_of P001-test statements)" = open ]'
ok "states: a certify.py that fails is not an empty answer" '! INCOGNITA_REPO=$t/nowhere INCOGNITA_SCRIPTS=$t/nowhere paper_states 2>/dev/null'
STATES=""

# ---- library metadata (scripts/certify.py): versions, dependencies, library.bib, certification,
#      roadmap items, candidate directions, roadmap proposals
wbase=$base   # the base of the whitelist repository (base is reused below)
L=$t/lib; mkdir -p "$L"; cd "$L" || exit 1
git init -q -b main . && git config user.name t && git config user.email t@t
C() { python3 "$here/certify.py" --repo "$L" "$@"; }
mkpaper() {  # dir version depends_on cite-line [directions]
  mkdir -p "papers/$1"
  printf 'roadmap = "BB"\nkind = "internal"\ndirections = [%s]\nauthors = ["m"]\nversion = %s\ndepends_on = %s\n' \
    "${5:-\"D1\"}" "$2" "$3" > "papers/$1/META.toml"
  printf '# Dossier of %s\n\n## Closest known\n- K1: not the same class.\n' "$1" > "papers/$1/DOSSIER.md"
  cat > "papers/$1/paper.tex" <<EOF
\title{Paper $1\thanks{Written by agents.}}
\date{2026-11-20}
\begin{theorem}\label{thm:main} T. \end{theorem}
$4
\section{Open questions}
\begin{openquestion}[Rate]\label{oq:rate}
\extends{D1}
Is the rate optimal on every grid?
\end{openquestion}
\begin{openquestion}\label{oq:other}
Another question.
\end{openquestion}
EOF
}
mkdir -p roadmaps/BB
printf '# R\n\n| | |\n|---|---|\n| Status | **approved** (d) |\n| Domain | `bandits` |\n\n- **F0. Setting.** x\n- **D1. One.** x\n- **D2. Two.** **On hold**.\n' > roadmaps/BB/ROADMAP.md
printf 'Reviewed by owner: 2026-11-14\n' > roadmaps/BB/KNOWN.md
mkpaper P001-first 1 '[]' ''
# (P002 keeps a KNOWN id in its text, as the papers written before the rules of 2026-11-15: it is
# checked only when a pull request changes its paper.tex.)
mkpaper P002-second 1 '["P001v1:thm:main"]' 'By \cite[Theorem~1]{INC-P001}. Compare with K7.' '"D2"'
C bib >/dev/null
ok "certify: a consistent library passes" 'C check >/dev/null'
ok "certify: library.bib has the key and the version" 'grep -q "@misc{INC-P002," papers/library.bib && grep -q "version      = {1}" papers/library.bib && grep -q "title        = {{Paper P001-first}}" papers/library.bib'
git add -A; git commit -qm "P001, P002

Incognita-Role: write-paper
Incognita-Reviews: referee-scope=accept referee-proofs=accept"
base=$(git rev-parse HEAD)
sed -i 's/By .cite.Theorem~1..INC-P001../By the first paper./' papers/P002-second/paper.tex
ok "certify: depends_on without a citation fails" '! C check >/dev/null'
git checkout -q -- .
sed -i 's/section{Open questions}/section{Conclusion and open questions}/' papers/P002-second/paper.tex
ok "certify: the section of the template, Conclusion and open questions, passes" 'C check >/dev/null'
sed -i 's/section{Conclusion and open questions}/section{Questions}/' papers/P002-second/paper.tex
ok "certify: a paper without its open questions section fails" '! C check >/dev/null'
git checkout -q -- .
sed -i 's/thm:main/thm:nope/' papers/P002-second/META.toml
ok "certify: a dependency on a missing label fails" '! C check >/dev/null'
git checkout -q -- .
sed -i 's/^roadmap = "BB"/roadmap = "..\/..\/x"/' papers/P002-second/META.toml
ok "certify: a roadmap that is not a name fails (S4)" '[[ "$(C check 2>&1)" == *"roadmap must be the name of a roadmap"* ]]'
git checkout -q -- .
sed -i 's/^roadmap = "BB"/roadmap = "Nope"/' papers/P002-second/META.toml
ok "certify: a roadmap that does not exist fails" '[[ "$(C check 2>&1)" == *"there is no roadmap roadmaps/Nope/"* ]]'
ok "certify: add-candidates refuses a bad paper directory" '! C add-candidates --paper ../x --report /dev/null --pr 1 --head 0 >/dev/null 2>&1'
git checkout -q -- .
echo 'More.' >> papers/P001-first/paper.tex
ok "certify: a new paper.tex needs a new version" '! C check --base "$base" >/dev/null'
sed -i 's/^version = 1/version = 2/' papers/P001-first/META.toml; C bib >/dev/null
ok "certify: version 2 with the new paper.tex passes" 'C check --base "$base" >/dev/null'
# What never appears in a new or changed paper.tex (AGENTS.md 5.2): KNOWN ids in the prose, "(to be
# checked)"; and its DOSSIER.md.
ok "certify: a paper unchanged since the base is not checked again (P002 keeps its KNOWN id)" 'C check --base "$base" >/dev/null && grep -q K7 papers/P002-second/paper.tex'
cp papers/P001-first/paper.tex "$t/p1.tex"
printf '%s\n' 'As in K12, the rate is $\log T$.' >> papers/P001-first/paper.tex
n=$(wc -l < papers/P001-first/paper.tex | tr -d ' ')
ok "certify: a KNOWN id in the text of a changed paper fails, naming the line" '[[ "$(C check --base "$base" 2>&1)" == *"paper.tex:$n: a KNOWN id (K12)"* ]]'
cp "$t/p1.tex" papers/P001-first/paper.tex
printf '%s\n' '% K12 is the closest entry.' 'With $K_2 = 1$, \(K3\) and \extends{K4} in a remark.' '\begin{align} K5 \end{align}' >> papers/P001-first/paper.tex
ok "certify: KNOWN ids in comments, mathematics and \\extends are not seen" 'C check --base "$base" >/dev/null'
cp "$t/p1.tex" papers/P001-first/paper.tex
printf '%s\n' 'See \cite{GMS19} (to be checked).' >> papers/P001-first/paper.tex
n=$(wc -l < papers/P001-first/paper.tex | tr -d ' ')
ok "certify: \"(to be checked)\" in a changed paper fails" '[[ "$(C check --base "$base" 2>&1)" == *"paper.tex:$n: \"(to be checked)\""* ]]'
cp "$t/p1.tex" papers/P001-first/paper.tex
rm papers/P001-first/DOSSIER.md
ok "certify: a changed paper.tex needs a DOSSIER.md" '[[ "$(C check --base "$base" 2>&1)" == *"papers/P001-first: no DOSSIER.md"* ]]'
git checkout -q -- papers/P001-first/DOSSIER.md
sed -i 's/^\\extends{D1}$/\\extends{K1}/' papers/P001-first/paper.tex
ok "certify: \\extends names roadmap items" '[[ "$(C check 2>&1)" == *"\\extends{K1} in oq:rate"* ]]'
cp "$t/p1.tex" papers/P001-first/paper.tex
ok "certify: back to a passing version 2" 'C check --base "$base" >/dev/null'
ok "certify: the dependants of a revised paper need a check" '[ "$(C depchecks)" = "P002-second P001v1->v2" ]'
ok "certify: formalisation priority (dependants)" '[ "$(C dependants | tr "\n" " ")" = "P001-first 1 P002-second 0 " ]'
git add -A; git commit -qm "P001 v2"
lv() { C report | awk -F'|' -v p="$1" 'index($2, "[" p "]") { print $5 }' | sed 's/^ *//; s/ *$//'; }
ok "certify: a paper.tex last merged outside the loop is accepted by the owner" '[ "$(lv P001)" = "1 accepted (by the owner)" ]'
# Certification: frozen statements (locks), proof markers, garden log, human audits.
mkdir -p Statements/P001 Statements/P002 catalogue/results
# stmt <prefix> <name> <citation>: a frozen statement whose docstring starts with the citation.
stmt() { : > "Statements/$1/$2.lock"; printf '/-! # %s, x -/\n\n/-- %s The statement. -/\ntheorem Incognita.Statements.%s.%s : True := by\n  sorry\n' "$1" "$3" "$1" "$2" > "Statements/$1/$2.lean"; }
stmt P001 main '[INC-P001, Theorem `thm:main`]'
printf 'paper = "P001-first"\nlabel = "thm:main"\nstatement = "Incognita.Statements.P001.main"\nproof = "Incognita.P001.main"\nstatus = "proved"\n' > catalogue/results/P001-main.toml
git add -A; git commit -qm "P001 proved"
ok "certify: level 2 when every frozen statement is proved" '[[ "$(lv P001)" == "2 Lean-verified" ]]'
ok "certify: level 1 without frozen statements (accepted by both referees)" '[ "$(lv P002)" = "1 accepted" ]'
stmt P002 main '[INC-P002, Theorem (thm:main), item (a)]'
printf 'paper = "P002-second"\nlabel = "thm:main (a)"\nstatus = "proved"\n' > catalogue/results/P002-main.toml
m1=$(git rev-parse HEAD)
printf '| Date | Model | Item | Check | Outcome | Main |\n|---|---|---|---|---|---|\n| 2026-11-21 | m1 | P001 | back-translation | confirmed: the Lean says the statement | %s |\n| 2026-11-22 | m1 | P001 thm:main | back-translation | confirmed | %s |\n' "$m1" "$m1" > catalogue/garden.md
ok "certify: one re-check (documented format \"confirmed: ...\") is not level 3; a repeated pass brings nothing new" '[[ "$(lv P001)" == "2 Lean-verified" ]] && C report | grep -F "[P001]" | grep -qF "still to check for level 3: coverage, numerical" && C report | grep -q "| 1 (back-translation by m1) |"'
printf '| 2026-11-23 | m2 | P001 | back-translation | Confirmed: again | %s |\n' "$m1" >> catalogue/garden.md
ok "certify: another model counts" 'C report | grep -q "| 2 (back-translation by m1, back-translation by m2) |"'
# Level 3 (owner, 2026-12-23): back-translation, coverage and numerical, each confirmed on the whole
# paper as it is now; a row on one label, or a check of an older paper.tex, is not enough.
gkeep=$(cat catalogue/garden.md)
printf '| 2026-11-23 | m2 | P001 | coverage | confirmed | %s |\n| 2026-11-23 | m2 | P001 fig:a | numerical | confirmed | %s |\n' "$m1" "$m1" >> catalogue/garden.md
ok "certify: a numerical check of one figure is not the whole paper: level 2" '[ "$(lv P001)" = "2 Lean-verified" ] && C report | grep -F "[P001]" | grep -q "still to check for level 3: numerical |"'
printf '| 2026-11-23 | m2 | P001 | numerical | not checked: too long | %s |\n' "$m1" >> catalogue/garden.md
ok "certify: nor is a numerical check not done" '[ "$(lv P001)" = "2 Lean-verified" ]'
printf '| 2026-11-23 | m2 | P001 | numerical | confirmed: 3 numbers, P(A | B) = 1/2 | %s |\n' "$m1" >> catalogue/garden.md
ok "certify: level 3 with the three checks on the whole paper" '[ "$(lv P001)" = "3 re-verified" ]'
cp papers/P001-first/paper.tex "$t/p1l3.tex"; printf 'A new sentence.\n' >> papers/P001-first/paper.tex
ok "certify: a changed paper.tex asks for the three checks again" '[[ "$(lv P001)" == 2* ]] && C report | grep -F "[P001]" | grep -q "level 3: back-translation, coverage, numerical"'
ok "certify: and the counter starts again from zero (owner, 2026-12-24)" 'C report | grep -F "[P001]" | grep -qF "| 2 Lean-verified | 0 |"'
cp "$t/p1l3.tex" papers/P001-first/paper.tex
gfull=$(cat catalogue/garden.md)
printf '| 2026-11-24 | m2 | P001 | back-translation | failed: SC1 | %s |\n| 2026-11-24 | m2 | P001 | numerical | confirmed | %s |\n' "$m1" "$m1" >> catalogue/garden.md
ok "certify: a numerical check never clears a failed back-translation" '[[ "$(lv P001)" == "0 disputed"* ]]'
printf '%s\n| 2026-11-24 | m2 | P001 | numerical | failed: E1 | %s |\n' "$gfull" "$m1" > catalogue/garden.md
ok "certify: a wrong number disputes the paper" '[[ "$(lv P001)" == "0 disputed"* ]]'
printf '%s\n| 2026-11-24 | m2 | P001 | coverage | incomplete: SC1 | %s |\n' "$gfull" "$m1" > catalogue/garden.md
ok "certify: a missing claim does not dispute it, but coverage is to redo" '[ "$(lv P001)" = "2 Lean-verified" ]'
# Which rows are on the whole paper, and what clears a failure (independent review, 2026-12-23).
g3() { printf '%s\n' "$gkeep" > catalogue/garden.md; printf "$1" >> catalogue/garden.md; lv P001; }
row() { printf '| 2026-11-25 | m3 | %s | %s | %s | %s |\\n' "$1" "$2" "$3" "${4:-$m1}"; }
cov=$(row P001 coverage confirmed)
for it in '(thm:main)' '(partial: 3 of 46 statements)' '(3 frozen statements added since 2026-12-01)' '(v3 to v4)' '(since 0123456789ab)'; do
  ok "certify: $it is not the whole paper" '[ "$(g3 "$cov$(row "P001 $it" numerical confirmed)")" = "2 Lean-verified" ]'
done
ok "certify: a check since the last pass over the whole paper is on the whole paper" '[ "$(g3 "$cov$(row P001 numerical "failed: E1")$(row "P001 (since ${m1:0:12})" numerical confirmed)")" = "3 re-verified" ]'
ok "certify: since a commit without a pass over the whole paper, it is not" '[ "$(g3 "$cov$(row "P001 (since ${m1:0:12})" numerical confirmed)")" = "2 Lean-verified" ]'
full="$cov$(row P001 numerical confirmed)"
ok "certify: a failure is not cleared by another item" '[[ "$(g3 "$full$(row "P001 fig:a" numerical "failed: E1")$(row "P001 fig:b" numerical confirmed)")" == "0 disputed"* && "$(g3 "$full$(row "P001 thm:a" back-translation "failed: SC1")$(row "P001 thm:b" known-cases confirmed)")" == "0 disputed"* ]]'
ok "certify: it is by the same item" '[ "$(g3 "$full$(row "P001 fig:a" numerical "failed: E1")$(row "P001 fig:a" numerical confirmed)")" = "3 re-verified" ]'
# What was confirmed before a row `reset` (owner, 2026-12-24) counts neither for level 3 nor in the counter.
rst='| 2026-11-25 | owner | all papers | reset | the checks changed | 0123456 |\n'; bt=$(row P001 back-translation confirmed)
g3only() { sed -n '1,2p' <<< "$gkeep" > catalogue/garden.md; printf "$1" >> catalogue/garden.md; lv P001; }
ok "certify: the three checks, without a reset" '[ "$(g3only "$bt$full")" = "3 re-verified" ] && C report | grep -F "[P001]" | grep -qF "| 3 re-verified | 3 ("'
ok "certify: a reset puts the level and the counter back" '[ "$(g3only "$bt$full$rst")" = "2 Lean-verified" ] && C report | grep -F "[P001]" | grep -qF "| 2 Lean-verified | 0 |"'
ok "certify: the same checks after it count" '[ "$(g3only "$bt$full$rst$bt$full")" = "3 re-verified" ] && C report | grep -F "[P001]" | grep -qF "| 3 re-verified | 3 ("'
ok "certify: no check since a pass confirmed before the reset" '[ "$(g3only "$full$rst$bt$cov$(row "P001 (since ${m1:0:12})" numerical confirmed)")" = "2 Lean-verified" ]'
ok "certify: a failure before the reset still disputes the paper, one already cleared does not come back" '[[ "$(g3only "$(row P001 numerical "failed: E1")$rst")" == "0 disputed"* && "$(g3only "$(row P001 numerical "failed: E1")$full$rst")" == 2* ]]'
stmt P001 later '[INC-P001, Theorem `thm:main`, item (b)]'
printf 'paper = "P001-first"\nlabel = "thm:main"\nstatement = "Incognita.Statements.P001.later"\nproof = "Incognita.P001.later"\nstatus = "proved"\n' > catalogue/results/P001-later.toml
ok "certify: a new frozen statement asks for the statements and the coverage again, not for the numbers" '[ "$(g3 "$full")" = "2 Lean-verified" ] && C report | grep -F "[P001]" | grep -q "level 3: back-translation, coverage |"'
rm -f Statements/P001/later.* catalogue/results/P001-later.toml
git add -A; git commit -qm "after the check"
printf 'x\n' > papers/P001-first/notes.txt; git add -A; git commit -qm "a fix"; m2=$(git rev-parse HEAD)
g3 "$full$(row P001 numerical "failed: E1")" >/dev/null
ok "certify: a failed numerical check after a fix is to redo" '[[ "$(C recheck-needed)" == "P001-first numerical "* ]]'
g3 "$full$(row P001 numerical "failed: E1")$(row "P001 fig:a" numerical "not checked: too long" "$m2")" >/dev/null
fr() { local a r=; for a; do r+=$(row "P001 ${a#*=}" numerical "$([ "${a%%=*}" = no ] && echo "failed: E1" || echo confirmed)"); done; g3 "$r"; }
ok "certify: a failed figure is not cleared with the definition named beside it, nor \"all but\" a result by this result" '[[ "$(fr "no=fig:a, def:grid" "ok=def:grid")$(fr "no=rem:x, thm:main" "ok=thm:main")$(fr "no=all but thm:main" "ok=thm:main")$(fr "no=fig:a" "ok=fig:a (i)")" == "0 disputed"*"0 disputed"*"0 disputed"*"0 disputed"* ]]'
ok "certify: cleared by a row for each label, or by the result in full for a part of it" '[ "$(fr "no=fig:a, tab:b" "ok=tab:b" "ok=fig:a")$(fr "no=thm:main (i) and (iii)" "ok=thm:main")$(fr "no=all but thm:main" "ok=all but thm:main")" = "2 Lean-verified2 Lean-verified2 Lean-verified" ]'
git checkout -q -- catalogue/garden.md; g0=$(git rev-parse HEAD)
# The text since the Lean was checked (owner, 2026-12-26): a result, a definition or a macro that changes
# takes level 2 away until a back-translation of it is confirmed.
main0=$(git rev-parse --abbrev-ref HEAD); git checkout -q -b textch; pt=papers/P001-first/paper.tex
{ printf '\\newcommand{\\R}{\\mathbb{R}}\n'; cat $pt; printf '%s\n' '\begin{definition}\label{def:grid} G. $\R \kTC \ball{x} \lt$ \end{definition}' '\renewcommand{\arraystretch}{1.2}' '\newcommand{\kTC}{TC}' '\newcommand{\ball}[2][{r}]{#1 b}' '\let\lt=\le' '\begin{algorithm}\label{alg:a} pull 1 \end{algorithm}' '\begin{definition}\label{cite:INC-P002-def:x} X. \end{definition}'; } > "$t/pt" && cp "$t/pt" $pt
git add -A; git commit -qm "a definition, a macro"
stmt P001 late '[INC-P001, Theorem `thm:main`, item (b)]'; cp catalogue/results/P001-main.toml catalogue/results/P001-late.toml
git add -A; git commit -qm "frozen and proved"
ed() { git checkout -q -- $pt; sed -i "$1" $pt; lv P001; }   # the level after this edit of paper.tex
cm() { git commit -qam "$1"; git rev-parse HEAD; }
ok "text: level 2 as frozen" '[ "$(lv P001)" = "2 Lean-verified" ]'
ok "text: a comment, spaces, \\uses, a new macro, a new definition, a sentence elsewhere change nothing" '[ "$(ed "s/ G\\. / \\\\uses{thm:main} \\\\label{eq:g} G. % why\n/")" = "2 Lean-verified" ] && ! git diff --quiet && echo "A sentence. \\newcommand{\\N}{N} \\begin{definition}\\label{def:new} N. \\end{definition}" >> $pt && [ "$(lv P001)" = "2 Lean-verified" ]'
sed -i "s/ G\\. / G2. /" $pt; git commit -qam "the definition changes"; stmt P001 last '[INC-P001, Theorem `thm:main`, item (c)]'; sed 's/P001\.main/P001.last/' catalogue/results/P001-main.toml > catalogue/results/P001-last.toml; git add -A; git commit -qm "frozen after it"
ok "text: a definition changed between two freezes: the statements frozen before it are to compare again" '[[ "$(lv P001)" == "1 accepted"* ]] && [ "$(C recheck-needed)" = "P001-first back-translation labels def:grid" ]'
git reset -q --hard HEAD~2
ok "text: a changed definition" '[[ "$(ed "s/ G\\. / G2. /")" == "1 accepted"* ]] && C report | grep -F "[P001]" | grep -q "text changed since the Lean was checked: def:grid"'
ok "text: a removed definition" '[[ "$(ed "/def:grid/d")" == "1 accepted"* ]]'
ok "text: a changed algorithm, a macro defined in the text, one with a default argument, one by \\let" '[[ "$(ed "s/ pull 1/ pull 2/")" == "1 accepted"* && "$(ed "s/{TC}/{2TC}/")" == "1 accepted"* && "$(ed "s/#1 b/#1 c/")" == "1 accepted"* && "$(ed "s/=\\\\le/=\\\\ge/")" == "1 accepted"* ]]'
ok "text: a macro that no statement uses (the layout of a table)" '[ "$(ed "s/{1.2}/{1.3}/")" = "2 Lean-verified" ] && ! git diff --quiet'
ok "text: a changed macro" '[[ "$(ed "s/mathbb/mathbf/")" == "1 accepted"* ]] && C report | grep -F "[P001]" | grep -qF "was checked: \\R"'
ok "text: its name is text in the PDF, not a command (in a sentence, \\R does not compile)" 'C leanok >/dev/null; grep -qF "was checked: \\textbackslash{}R" papers/P001-first/certification.tex'
rm -f papers/*/certification.tex
mac=$(cm "macro"); g3 "$(row "P001 thm:main" back-translation confirmed "$mac")" >/dev/null
ok "text: the labels do not settle a macro: still to do, on the whole paper" '[ "$(C recheck-needed)" = "P001-first back-translation whole-paper \\R" ]'
ok "text: only the whole paper confirms a macro" '[[ "$(lv P001)" == "1 accepted"* ]] && [ "$(g3 "$(row P001 back-translation confirmed "$mac")")" = "2 Lean-verified" ]'
git checkout -q -- catalogue; git reset -q --hard HEAD^
ok "text: a changed theorem, and its green box goes" '[[ "$(ed "s/\\(label{thm:main}\\) /\\1 If n > 2, /")" == "1 accepted"* ]] && ! git diff --quiet && C report | grep -F "[P001]" | grep -q "was checked: thm:main" && C leanok >/dev/null && ! grep -q "incognitaverified{thm:main}" papers/P001-first/certification.tex'
rm -f papers/*/certification.tex; th=$(cm "theorem")
ok "text: gardening is asked to compare it" '[ "$(C recheck-needed)" = "P001-first back-translation labels thm:main" ]'
ok "text: the states say not level 2, though every statement is proved" '[ "$(C states | sed -n 1p)" = "P001-first proved no - - - -" ]'
ok "text: another label confirms nothing" '[[ "$(g3 "$(row "P001 thm:main-b, def:grid" back-translation confirmed "$th")")" == "1 accepted"* ]]'
ok "text: a check failed, not done, or of another kind confirms nothing" '[[ "$(g3 "$(row "P001 thm:main" back-translation "not checked: too long" "$th")")$(g3 "$(row "P001 thm:main" double-formalisation confirmed "$th")")" == "1 accepted"*"1 accepted"* && "$(g3 "$(row "P001 thm:main" back-translation "failed: SC9" "$th")")" == "0 disputed"* ]]'
ok "text: failed on two labels, cleared by one row for each" '[[ "$(g3 "$(row "P001 thm:main, def:grid" back-translation "failed: SC9" "$th")$(row "P001 thm:main" back-translation confirmed "$th")")" == "0 disputed"* && "$(g3 "$(row "P001 thm:main, def:grid" back-translation "failed: SC9" "$th")$(row "P001 thm:main" back-translation confirmed "$th")$(row "P001 def:grid" back-translation confirmed "$th")")" == 2* && "$(g3 "$(row "P001 thm:main (i)" back-translation "failed: SC9" "$th")$(row "P001 thm:main" back-translation confirmed "$th")")" == 2* ]]'
ok "text: confirmed on its label, level 2 again" '[ "$(g3 "$(row "P001 thm:main" back-translation confirmed "$th")")" = "2 Lean-verified" ] && [ -z "$(C recheck-needed)" ]'
for x in "thm:main (i)" "all but thm:main" "thm:main part b" "thm:main, items i-iii" "every result besides thm:main"; do
  ok "text: not a whole result, confirms nothing: $x" '[[ "$(g3 "$(row "P001 $x" back-translation confirmed "$th")")" == "1 accepted"* ]]'
done
ok "text: labels with a comma or \"and\"" '[ "$(g3 "$(row "P001 def:grid, alg:a and thm:main" back-translation confirmed "$th")")" = "2 Lean-verified" ]'
ok "text: a check not done on another label does not stop the task" 'g3 "$(row "P001 def:grid" back-translation "not checked: too long" "$th")" >/dev/null; [ -n "$(C recheck-needed)" ]'
printf '%s\n' '\begin{definition}\label{def:new} N. \end{definition}' >> $pt; nw=$(cm "a new definition")
ok "text: a new definition is compared with the first check that saw it" '[ "$(g3 "$(row "P001 thm:main" back-translation confirmed "$nw")")" = "2 Lean-verified" ] && sed -i "s/ N\\. / N2. /" $pt && [[ "$(lv P001)" == "1 accepted"* ]] && C recheck-needed | grep -q " labels def:new$"'
n2=$(cm "new definition changed")
ok "text: not with a later check of something else, but with one that names it" '[[ "$(g3 "$(row "P001 thm:main" back-translation confirmed "$nw")$(row "P001 thm:main" back-translation confirmed "$n2")")" == "1 accepted"* ]] && [ "$(g3 "$(row "P001 thm:main" back-translation confirmed "$nw")$(row "P001 def:new" back-translation confirmed "$n2")")" = "2 Lean-verified" ]'
git checkout -q -- catalogue; git reset -q --hard HEAD^
sed -i 's/ G\. / G3. /; s/ X\. / X3. /' $pt; un=$(cm "a label that garden cannot name")
ok "text: what no label names is asked on the whole paper" '[[ "$(C recheck-needed)" == "P001-first back-translation whole-paper "* ]] && [[ "$(g3 "$(row "P001 def:grid, cite:INC-P002-def:x" back-translation confirmed "$un")")" == "1 accepted"* ]] && [ "$(g3 "$(row P001 back-translation confirmed "$un")")" = "2 Lean-verified" ]'
git checkout -q -- catalogue; git reset -q --hard HEAD^
git checkout -q -- $pt
sed -i 's/If n > 2, /If n > 3, /' $pt
ok "text: a confirmation does not serve for the next change" '[[ "$(lv P001)" == "1 accepted"* ]]'
git checkout -q -f "$main0"; git branch -qD textch
gn() { row "$@" | sed 's/\\n$//' >> catalogue/garden.md; echo >> catalogue/garden.md; C check --base "$g0" 2>&1; git checkout -q -- catalogue/garden.md; }
ok "certify: rows garden may add" '[[ "$(gn P001 coverage "incomplete: SC1")$(gn "P001 fig:a, tab:b" numerical "not checked: too long")$(gn P001 numerical "failed: 0.3, not 0.4 (E1)")" != *garden.md* ]]'
gr() { printf "$rst" >> catalogue/garden.md; C check --base "$g0" 2>&1; }
ok "certify: a reset is refused in a pull request that does not change the checks" '[[ "$(gr)" == *garden.md*"six columns"* ]]'; git checkout -q -- catalogue/garden.md
mkdir -p scripts; echo '# changed' >> scripts/certify.py
ok "certify: and accepted in one that changes scripts/certify.py" '[[ "$(gr)" != *garden.md* ]]'; git checkout -q -- .; git clean -qfd scripts
ok "certify: rows it may not add" '[[ "$(gn "P001 (v3 to v4)" numerical confirmed)" == *"the item is"* && "$(gn "P001 v1" numerical confirmed)" == *"the item is"* && "$(gn P001 Numerical confirmed)" == *"six columns"* && "$(gn P001 numerical "failed: wrong")" == *"the outcome is"* && "$(gn P001 numerical confirmed x)" == *"commit of main"* ]]'
printf '%s\n| 2026-11-23 | m2 | P001 | coverage | confirmed | %s |\n| 2026-11-23 | m2 | P001 | numerical | confirmed | %s |\n' "$gkeep" "$m1" "$m1" > catalogue/garden.md
ok "certify: used by a verified paper" 'C report | grep -F "[P001]" | grep -q "used by 1 (P002)"'
printf -- '- A. Owner, 2026-11-25, v1: read thm:main.\n' > papers/P001-first/human-audits.md
ok "certify: audited by a human (of an older version)" 'C report | grep -F "[P001]" | grep -q "audited by a human: A. Owner, 2026-11-25, v1 (current: v2)"'
C leanok >/dev/null
ok "certify: the PDF gets the verified node" 'grep -qF "\\incognitaverified{thm:main}{Incognita.P001.main}" papers/P001-first/certification.tex'
ok "certify: a part of a node (label \"thm:main (a)\" in the marker) is found from the docstring" 'grep -qF "\\incognitaverified{thm:main}{Incognita.P002.main}" papers/P002-second/certification.tex'
ok "certify: the certification line in plain words, with the coverage, badges only when there are some" 'grep -qF "{Incognita library, P001 version 2. Accepted by the owner; Lean-verified (its frozen statement proved; frozen: 1 of 1 result); re-verified 4 times by gardening. Used by 1 Lean-verified paper (P002). Audited by a human: A. Owner, 2026-11-25, version 1 (now version 2).}" papers/P001-first/certification.tex && grep -qF "{Incognita library, P002 version 1. Refereed and accepted by two AI referees; Lean-verified (its frozen statement proved; frozen: 1 of 1 result).}" papers/P002-second/certification.tex'
# The site's Lean progress (owner, 2026-12-04) counts as proved the results of proved_results: they
# must be exactly the results with a green box in the PDF. greens <dir> <prefix>: their number, or why not.
greens() {
  python3 -I - "$here" "$L" "$1" "$2" <<'PY'
import re, sys
sys.path.insert(0, sys.argv[1])
import certify as C
_ps, certs = C.certify(C.Tree(sys.argv[2]))
c = certs[sys.argv[4]]
with open("%s/papers/%s/certification.tex" % (sys.argv[2], sys.argv[3]), encoding="utf-8") as f:
    boxes = [lab for lab in re.findall(r"\\incognitaverified\{([^}]*)\}", f.read()) if lab in c.required]
print(len(boxes) if sorted(boxes) == sorted(C.proved_results(c)) else "boxes %s, proved_results %s" % (boxes, C.proved_results(c)))
PY
}
ok "certify: the green boxes of the PDF are the proved results of the site" '[ "$(greens P001-first P001)" = 1 ] && [ "$(greens P002-second P002)" = 1 ]'
# Level 2 needs the whole paper (owner, 2026-12-01): a result without a frozen statement keeps the
# paper at level 1, lemmas included (even one another result \uses); a cited result is not required.
cp papers/P001-first/paper.tex "$t/p1keep.tex"
printf '%s\n' '\begin{proposition}\label{prop:extra} P. \end{proposition}' '\begin{lemma}\label{lem:used} L. \end{lemma}' '\begin{proof}\uses{lem:used} x \end{proof}' '\begin{theorem}[{\cite[Theorem~1]{K7}}]\label{cite:K7-1} C. \end{theorem}' >> papers/P001-first/paper.tex
ok "certify: a result without a frozen statement keeps the paper at level 1, and is named" '[ "$(lv P001)" = "1 accepted (by the owner)" ] && C report | grep -F "[P001]" | grep -qF "frozen: 1 of 3 results; not frozen yet: prop:extra, lem:used"'
ok "certify: states names them, the used lemma too; a cited result is not required" '[ "$(C states | sed -n 1p)" = "P001-first proved no - - prop:extra,lem:used -" ]'
C leanok >/dev/null
ok "certify: the PDF line says what is not frozen yet, and re-checks are not a level" 'grep -qF "being formalised in Lean (1 of 1 frozen statements proved; frozen: 1 of 3 results; not frozen yet: prop:extra, lem:used)." papers/P001-first/certification.tex'
stmt P001 extra2 '[INC-P001, Proposition `prop:extra`]'
printf 'paper = "P001-first"\nlabel = "prop:extra"\nstatement = "Incognita.Statements.P001.extra2"\nproof = "Incognita.P001.extra2"\nstatus = "proved"\n' > catalogue/results/P001-extra2.toml
stmt P001 used2 '[INC-P001, Lemma `lem:used`]'
printf 'paper = "P001-first"\nlabel = "lem:used"\nstatement = "Incognita.Statements.P001.used2"\nproof = "Incognita.P001.used2"\nstatus = "proved"\n' > catalogue/results/P001-used2.toml
ok "certify: once it is frozen and proved, the paper is Lean-verified, its re-checks to redo for level 3" '[ "$(lv P001)" = "2 Lean-verified" ] && [ "$(C states | sed -n 1p)" = "P001-first proved yes - - - -" ]'
cp "$t/p1keep.tex" papers/P001-first/paper.tex; rm -f Statements/P001/extra2.* Statements/P001/used2.* catalogue/results/P001-extra2.toml catalogue/results/P001-used2.toml
C leanok >/dev/null
# A node with two frozen statements, one proved: the grey mark, never the green box; a statement
# whose docstring names no result is listed; a superseded statement is listed, not counted.
stmt P001 extra '[INC-P001, Theorem `thm:main`(b)]'
stmt P001 loose '[INC-P001, Lemma `lem:gone`]'
stmt P001 old '[INC-P001, Theorem `thm:main`(a)]'
printf '## SC1 (d)\n- Frozen statement: Incognita.Statements.P001.old\nResolved by Incognita.Statements.P001.main (statements pull request).\n' > papers/P001-first/statement-corrections.md
C leanok >/dev/null
ok "certify: a node with only some frozen statements proved gets the mark k of n, not the box" 'grep -qF "\\incognitapartial{thm:main}{1}{2}{Incognita.P001.main}" papers/P001-first/certification.tex && ! grep -qF "\\incognitaverified{thm:main}" papers/P001-first/certification.tex'
ok "certify: k of n is not a proved result of the site either" '[ "$(greens P001-first P001)" = 0 ]'
ok "certify: unattached and superseded statements are named in the line" 'grep -qF "being formalised in Lean (1 of 3 frozen statements proved; frozen: 1 of 1 result); re-checked on its frozen part 4 times by gardening. Frozen statement attached to no result of the paper: loose. Superseded after a correction: old (by main)." papers/P001-first/certification.tex'
printf '%s\n' '\incognitaverified{thm:main}{x}' >> papers/P001-first/formalisation.tex
ok "certify: a hand-made box in any .tex of a paper fails" '[[ "$(C check 2>&1)" == *"papers/P001-first/formalisation.tex: \\incognitaverified"* ]]'
printf '%s\n' '\makeatletter\incognita@leanoktrue\makeatother' > papers/P001-first/formalisation.tex
ok "certify: so does a macro incognita@ (only \\ifincognita@blueprint is read)" '! C check >/dev/null 2>&1'
printf '%s\n' '\makeatletter\ifincognita@blueprint x\fi\makeatother' > papers/P001-first/formalisation.tex
ok "certify: \\ifincognita@blueprint may be read" 'C check >/dev/null'
rm -f Statements/P001/extra.* Statements/P001/loose.* Statements/P001/old.*
# A claim without a frozen statement (owner, 2026-12-23): on main that day P001 and P007 had results with
# an item in no frozen statement, admitted in blueprint.md only, and were shown Lean-verified. Its
# entry SC<n> keeps the paper at level 1 and its node without the green box, until it is resolved.
printf '## SC1 (d)\n- Node: thm:main\n- Problem: item (ii) is in no frozen statement.\n' > papers/P001-first/statement-corrections.md
C leanok >/dev/null
ok "certify: a claim waiting for a frozen statement keeps the paper at level 1, and is named" '[ "$(lv P001)" = "1 accepted (by the owner)" ] && C report | grep -F "[P001]" | grep -qF "waiting for a frozen statement: SC1 (thm:main)"'
ok "certify: its node gets the grey mark, not the green box, and is not a proved result of the site" 'grep -qF "\\incognitapartial{thm:main}{1}{2}{Incognita.P001.main}" papers/P001-first/certification.tex && ! grep -qF "\\incognitaverified{thm:main}" papers/P001-first/certification.tex && [ "$(greens P001-first P001)" = 0 ]'
ok "certify: the PDF line says it too" 'grep -qF "frozen: 1 of 1 result; waiting for a frozen statement: SC1 (thm:main)); re-checked" papers/P001-first/certification.tex'
printf '## SC1 (d)\n- Frozen statement: Incognita.Statements.P001.main\n- Problem: too weak.\n' > papers/P001-first/statement-corrections.md
C leanok >/dev/null
ok "certify: so does an acknowledged mistranslation, whose old statement no longer counts as proved" '[ "$(lv P001)" = "1 accepted (by the owner)" ] && ! grep -qE "incognita(verified|partial)\{thm:main\}" papers/P001-first/certification.tex'
printf '## E1 (d)\n- Node: thm:main\nRevised in the version of 2026-11-22: x.\n' > papers/P001-first/errata.md
rm -f papers/P001-first/statement-corrections.md
ok "certify: and an erratum revised but not resolved" '[ "$(lv P001)" = "1 accepted (by the owner)" ]'
rm -f papers/P001-first/errata.md
printf '## SC1 (d)\n- Node: thm:main\n- Problem: item (ii) is in no frozen statement.\nResolved by Incognita.Statements.P001.main (statements pull request).\n' > papers/P001-first/statement-corrections.md
C leanok >/dev/null
ok "certify: once resolved and proved, the paper is back at its level with its green box" '[ "$(lv P001)" = "3 re-verified" ] && grep -qF "\\incognitaverified{thm:main}" papers/P001-first/certification.tex'
rm -f papers/P001-first/formalisation.tex papers/P001-first/statement-corrections.md Statements/P001/extra.* Statements/P001/loose.* Statements/P001/old.*
C leanok >/dev/null
C leanok --base "$base" >/dev/null
ok "certify: in a pull request, a changed paper is submitted" 'grep -qF "{Incognita library, P001 version 2. Submitted: under refereeing by AI agents, not accepted yet.}" papers/P001-first/certification.tex && grep -qF "P002 version 1. Refereed and accepted" papers/P002-second/certification.tex'
mkpaper P003-third 1 '["P002v1:thm:main"]' 'From \cite{INC-P002}.'
mkdir -p Statements/P003; stmt P003 main '[INC-P003, Theorem `thm:main`]'
printf 'paper = "P003-third"\nlabel = "thm:main"\nstatus = "proved"\n' > catalogue/results/P003-main.toml
printf '| 2026-11-24 | m1 | P002 | known-cases | failed: the instance is false | %s |\n' "$m1" >> catalogue/garden.md
ok "certify: a failed re-check disputes the paper" '[[ "$(lv P002)" == "0 disputed"* ]]'
ok "certify: and caps its dependants" '[ "$(lv P003)" = "0 capped (own level 2 Lean-verified)" ] && C report | grep -F "[P003]" | grep -q "conditional on P002v1:thm:main"'
ok "certify: papers depending on a disputed paper" '[ "$(C disputed-deps)" = "P003-third P002 disputed" ]'
rm -rf papers/P003-third Statements/P003 catalogue/results/P003-main.toml; git checkout -q -- catalogue/garden.md 2>/dev/null; rm -f catalogue/garden.md
# Attribution correction (owner, 2026-12-01): the owner removes human_authors from a paper and
# changes only its \author block; the paper keeps its referees' acceptance.
mkpaper P004-own 1 '[]' ''
printf 'human_authors = ["A. Owner"]\n' >> papers/P004-own/META.toml
sed -i 's/^\\date{2026-11-20}$/\\author{A. Owner\\thanks{Submitted by its author.}}\n\\date{2026-11-20}/' papers/P004-own/paper.tex
git add -A; git commit -qm "P004

Incognita-Reviews: referee-scope=accept referee-proofs=accept"
own=$(git rev-parse HEAD)
ok "attribution: an owner paper accepted by the referees" '[ "$(lv P004)" = "1 accepted" ]'
sed -i '/^human_authors/d; s/^version = 1$/version = 2/' papers/P004-own/META.toml
sed -i 's/^\\author{A. Owner\\thanks{Submitted by its author.}}$/\\author{Claude\\thanks{Written by an agent.}}/' papers/P004-own/paper.tex
ok "attribution: removing human_authors with only the \\author block changed passes" 'C check --base "$own" >/dev/null'
git add -A; git commit -qm "P004: attribution correction"
ok "attribution: the paper keeps the referees' acceptance" '[ "$(lv P004)" = "1 accepted" ]'
git checkout -q "$own" -- papers/P004-own
sed -i '/^human_authors/d; s/^version = 1$/version = 2/' papers/P004-own/META.toml
sed -i 's/^\\author{A. Owner\\thanks{Submitted by its author.}}$/\\author{Claude}/; s/^T\. \\end{theorem}/T2. \\end{theorem}/; s/\\label{thm:main} T\. /\\label{thm:main} T changed. /' papers/P004-own/paper.tex
ok "attribution: removing human_authors with another change of paper.tex fails" '[[ "$(C check --base "$own" 2>&1)" == *"human_authors never changes, except"* ]]'
git checkout -q "$own" -- papers/P004-own
sed -i 's/^human_authors = \["A. Owner"\]$/human_authors = ["Someone"]/' papers/P004-own/META.toml
ok "attribution: replacing human_authors fails" '[[ "$(C check --base "$own" 2>&1)" == *"human_authors never changes"* ]]'
git rm -rqf papers/P004-own; git commit -qm "remove P004"
# Source correction (owner, 2026-12-28; AGENTS.md 5.6): the audit asks for it, `revise` answers it in the next
# version, whose statements are those of the base, citations aside.
mkpaper P005-src 1 '["P001v2:thm:main"]' 'Source not known. \begin{lemma}\label{lem:a} L \cite[Theorem~1]{INC-P001}. \end{lemma}'
mkdir -p catalogue/attribution; au=catalogue/attribution/P005.md
printf '# Attribution audit of P005\n\nBy m, d.\n' > $au
ok "source correction: an audit without its line \"Paper to correct\" fails" '[[ "$(C check 2>&1)" == *"P005.md: exactly one line"* ]]'
printf '# Attribution audit of P005\n\nPaper to correct: maybe\n' > $au
ok "source correction: nor with another word" '[[ "$(C check 2>&1)" == *"P005.md: exactly one line"* ]]'
src() { C states --audit - < /dev/null | awk '$1 == "P005-src" { print $7 }'; }
for w in no owner yes; do printf '# Attribution audit of P005\n\nPaper to correct: %s\n' $w > $au; echo "$w $(src)"; done > "$t/src"
ok "source correction: asked by yes only" 'C check >/dev/null && [ "$(tr "\n" ";" < "$t/src")" = "no -;owner -;yes yes;" ]'
git add -A; git commit -qm P005; sb=$(git rev-parse HEAD)
sed -i 's/Source not known/By the first paper/; s/Theorem~1/Theorem~2/' papers/P005-src/paper.tex
sed -i 's/^version = 1$/version = 2/' papers/P005-src/META.toml
printf '\nCorrected in version 2: the source of lem:a.\n' >> $au
ok "source correction: sentences and citations changed, statements kept: passes" '[ -z "$(C check --base "$sb" 2>&1 | grep error)" ]'
ok "source correction: done, not asked again" '[ "$(src)" = - ]'
sed -i 's/ L .cite/ L2 \\cite/' papers/P005-src/paper.tex
ok "source correction: a statement changed fails" '[[ "$(C check --base "$sb" 2>&1)" == *"a source correction changes no statement"*"lem:a"* ]]'
sed -i 's/ L2 .cite/ L \\cite/; s/^.begin{theorem}/\\begin{lemma}\\label{lem:new} N. \\end{lemma}\n&/' papers/P005-src/paper.tex
ok "source correction: a new result fails" '[[ "$(C check --base "$sb" 2>&1)" == *"a source correction changes no statement"*"lem:new"* ]]'
sed -i 's/lem:new} N\./cite:INC-P001-main} N \\cite[Theorem~1]{INC-P001}./' papers/P005-src/paper.tex
ok "source correction: a new cited result passes" '[ -z "$(C check --base "$sb" 2>&1 | grep error)" ]'
sed -i 's/^Corrected in version 2/Corrected in version 3/' $au
ok "source correction: the line names the version of the pull request" '[[ "$(C check --base "$sb" 2>&1)" == *"names the version of paper.tex that this pull request writes (2)"* ]]'
sed -i 's/^Corrected in version 3.*/Corrected in v2/' $au
ok "source correction: the line has its format" '[[ "$(C check 2>&1)" == *"write \"Corrected in version"* ]]'
sed -i 's/^Corrected in v2/Corrected in version 2: x./' $au; git add -A; git commit -qm "P005 v2"
sed -i '/^Corrected in/d' $au
ok "source correction: the line is never removed" '[[ "$(C check --base HEAD 2>&1)" == *"is never changed nor removed"* ]]'
git checkout -q "$sb" -- papers/P005-src $au
ok "source correction: a line without a new version of the paper fails" '[[ "$(printf "\nCorrected in version 2: x.\n" >> $au; C check --base "$sb" 2>&1)" == *"names the version of paper.tex"* ]]'
# A new cited result brings a macro that no statement used: nothing changes; a macro of a statement redefined does.
git checkout -q "$sb" -- papers/P005-src $au; printf '\nCorrected in version 2: x.\n' >> $au
sed -i 's/^version = 1$/version = 2/' papers/P005-src/META.toml
sed -i 's/^.begin{theorem}/\\newcommand{\\zz}{z}\\begin{lemma}\\label{cite:INC-P001-main} $\\zz$ \\cite[Theorem~1]{INC-P001}. \\end{lemma}\n&/' papers/P005-src/paper.tex
ok "source correction: a macro used by a cited result only passes" '[ -z "$(C check --base "$sb" 2>&1 | grep error)" ]'
# An erratum found in the same pull request (a dependency that changed) frees the statements too.
sed -i 's/thm:main} T\./thm:main} T changed./; s/^.date{.*/\\date{2026-12-28}/' papers/P005-src/paper.tex
printf '# Errata\n\n## E1 (2026-12-28, revise, m)\n- Node: thm:main\n- Problem: x.\nRevised in the version of 2026-12-28: fixed.\n' > papers/P005-src/errata.md
ok "source correction: with an erratum added in the same version, the statement may change" '[ -z "$(C check --base "$sb" 2>&1 | grep error)" ]'
git checkout -q "$sb" -- papers/P005-src $au; git rm -qf --cached papers/P005-src/errata.md 2>/dev/null; rm -f papers/P005-src/errata.md
# With an open erratum, the same version corrects both: the statement may change.
printf '# Errata\n\n## E1 (2026-12-28, garden, m)\n- Node: thm:main\n- Problem: x.\n' > papers/P005-src/errata.md
git checkout -q "$sb" -- $au; git add -A; git commit -qm "P005 E1"; sb=$(git rev-parse HEAD)
sed -i 's/thm:main} T\./thm:main} T changed./; s/^.date{.*/\\date{2026-12-28}/' papers/P005-src/paper.tex; sed -i 's/^version = 1$/version = 2/' papers/P005-src/META.toml
printf 'Revised in the version of 2026-12-28: fixed.\n' >> papers/P005-src/errata.md; printf '\nCorrected in version 2: x.\n' >> $au
ok "source correction: with an erratum in the same version, the statement may change" '[ -z "$(C check --base "$sb" 2>&1 | grep error)" ]'
git reset -q --hard; git rm -rqf papers/P005-src $au; git commit -qm "remove P005"
# Roadmap items and candidate directions.
ok "certify: items (closed, covered, open)" '[ "$(C items BB | tr "\n" ";")" = "F0 open;D1 covered P001;D2 closed;" ]'
cat > "$t/scope.md" <<'EOF'
Verdict: accept

## Open questions
| Question | Interest | Novelty | Fit | Candidate | Reason |
|---|---|---|---|---|---|
| oq:rate | high | open | D1 | yes | |
| `oq:other` | low | open | D1 | no | |
EOF
ok "certify: accepted open questions become candidate directions" '[ "$(C add-candidates --paper P002-second --report "$t/scope.md" --pr 7 --head abcdef0123456789 --date 2026-11-26)" = 1 ]'
ok "certify: the entry" 'grep -q "^## C1 (2026-11-26, from P002v1 oq:rate)" roadmaps/BB/directions.md && grep -q "^- Rating: interest high; novelty open; fit D1 (referee-scope, pull request #7, head abcdef012345)" roadmaps/BB/directions.md'
ok "certify: the items of \\extends go to their own line, not into the statement" 'grep -qx -- "- Statement: Is the rate optimal on every grid?" roadmaps/BB/directions.md && grep -qx -- "- Extends: D1" roadmaps/BB/directions.md'
ok "certify: candidates are added once" '[ "$(C add-candidates --paper P002-second --report "$t/scope.md" --pr 7 --head abcdef0123456789)" = 0 ] && C check >/dev/null'
ok "certify: a candidate is an item" 'C items BB --free | grep -qx "C1 open"'
# A question that extends no item of the roadmap may be a candidate (owner, 2026-12-24).
cp roadmaps/BB/directions.md "$t/directions.keep"
printf '| Question | Interest | Novelty | Fit | Candidate | Reason |\n|---|---|---|---|---|---|\n| oq:other | high | open | yes: imposed grids, no item covers it | yes | |\n' > "$t/scope2.md"
ok "certify: a question without \\extends becomes a candidate" '[ "$(C add-candidates --paper P002-second --report "$t/scope2.md" --pr 8 --head abcdef0123456789 --date 2026-11-27)" = 1 ] && C check >/dev/null && C items BB --free | grep -qx "C2 open"'
ok "certify: its entry has no line Extends, and keeps the reason of the fit" '! sed -n "/^## C2 /,\$p" roadmaps/BB/directions.md | grep -q "^- Extends:" && grep -q "fit yes: imposed grids, no item covers it (referee-scope, pull request #8" roadmaps/BB/directions.md'
cp "$t/directions.keep" roadmaps/BB/directions.md
ok "certify: a question that is not a candidate is not added" '! grep -q "oq:other" roadmaps/BB/directions.md'
git add -A; git commit -qm "directions"; base=$(git rev-parse HEAD)
printf 'Dropped (2026-11-27, garden, m): answered by P001.\n' >> roadmaps/BB/directions.md
ok "certify: a Dropped line may be added" 'C check --base "$base" >/dev/null && C items BB | grep -qx "C1 dropped"'
sed -i 's/^- Title: Rate/- Title: Speed/' roadmaps/BB/directions.md
ok "certify: an entry is never edited" '! C check --base "$base" >/dev/null'
git checkout -q -- .
# Append-only files (S6): the gardening log, errata and statement corrections.
printf '| Date | Model | Item | Check | Outcome | Main |\n|---|---|---|---|---|---|\n| 2026-11-21 | m1 | P001 | back-translation | confirmed | x |\n' > catalogue/garden.md
printf '# Errata of P001\n\n## E1 (2026-11-20, prove, m)\n- Node: thm:main\n- Problem: false.\n' > papers/P001-first/errata.md
git add -A; git commit -qm "log and errata"; base=$(git rev-parse HEAD)
printf '| 2026-11-22 | m2 | P001 | known-cases | confirmed | %s |\n' "$base" >> catalogue/garden.md
printf 'Revised in the version of 2026-11-22: fixed.\n\n## E2 (2026-11-23, garden, m)\n- Node: thm:main\n' >> papers/P001-first/errata.md
echo 'More.' >> papers/P001-first/paper.tex; v=$(sed -n 's/^version = //p' papers/P001-first/META.toml)
sed -i "s/^version = .*/version = $((v + 1))/" papers/P001-first/META.toml; C bib >/dev/null
ok "certify: rows appended to garden.md, a line under an erratum, a new erratum" 'C check --base "$base" >/dev/null'
git checkout -q -- .
sed -i 's/| confirmed | x |/| failed | x |/' catalogue/garden.md
ok "certify: a row of garden.md is never changed" '[[ "$(C check --base "$base" 2>&1)" == *"catalogue/garden.md: existing lines"* ]]'
git checkout -q -- .
sed -i 's/- Problem: false./- Problem: true after all./' papers/P001-first/errata.md
ok "certify: an erratum is never edited" '[[ "$(C check --base "$base" 2>&1)" == *"E1 was edited"* ]]'
git checkout -q -- .
printf -- '- Note: something else.\n' >> papers/P001-first/errata.md
ok "certify: under an erratum, only Revised in / Resolved by lines" '[[ "$(C check --base "$base" 2>&1)" == *"only a line \"Revised in"* ]]'
git checkout -q -- .
# New entries that the certification or the loop would not read as meant.
sc=papers/P001-first/statement-corrections.md
bad() { printf '# SC\n\n%b' "$1" > $sc; C check --base "$base" 2>&1; rm -f $sc; }
ok "certify: a new SC on a result of the paper" '[[ "$(bad "## SC1 (2026-12-23, garden, m)\n- Node: thm:main\n- Problem: x.\n")" != *statement-corrections* ]]'
ok "certify: a heading that is not an entry" '[[ "$(bad "## SC 1 (2026-12-23)\n- Node: thm:main\n")" == *"is not an entry"* && "$(bad "## SC1b (2026-12-23)\n- Node: thm:main\n")" == *"is not an entry"* && "$(bad "## E1 (2026-12-23)\n- Node: thm:main\n")" == *"is not an entry"* ]]'
ok "certify: a new entry without a label of the paper" '[[ "$(bad "## SC1 (2026-12-23)\n- Problem: x.\n")" == *"needs a line"* && "$(bad "## SC1 (2026-12-23)\n- Node: thm:nowhere\n")" == *"no label thm:nowhere"* ]]'
ok "certify: two entries with the same number" '[[ "$(bad "## SC1 (2026-12-23)\n- Node: thm:main\n\n## SC1 (2026-12-24)\n- Node: thm:main\n")" == *"SC1 is used twice"* ]]'
ok "certify: an entry resolved by nothing" '[[ "$(bad "## SC1 (2026-12-23)\n- Node: thm:main\nResolved by Incognita.Statements.P001.nowhere.\n")" == *"names no frozen statement"* ]]'
# What closes an entry (audit of 2026-12-26: an entry closed by a statement about something else, or by
# nothing, left the paper Lean-verified).
S=Incognita.Statements; git checkout -q -- .
printf '\\begin{lemma}\\label{lem:other} O. \\end{lemma}\n' >> papers/P001-first/paper.tex; stmt P001 other '[INC-P001, Lemma `lem:other`]'; stmt P001 main_v2 '[INC-P001, Theorem `thm:main`]'
sc1="## SC1 (2026-12-23)\n- Node: thm:main\n"; e1="## E9 (2026-12-23, garden, m)\n- Node: thm:main\n- Problem: x.\n"
bade() { git show "HEAD:papers/P001-first/errata.md" > papers/P001-first/errata.md; printf "\n$1" >> papers/P001-first/errata.md; C check --base "$base" 2>&1 | grep errata.md; git show "HEAD:papers/P001-first/errata.md" > papers/P001-first/errata.md; }
ok "certify: an entry resolved by the corrected statement" '[[ "$(bad "${sc1}- Frozen statement: $S.P001.main\nResolved by $S.P001.main_v2 (statements pull request).\n")" != *statement-corrections* ]]'
ok "certify: resolved by the statement it says is wrong" '[[ "$(bad "${sc1}- Frozen statement: $S.P001.main\nResolved by $S.P001.main.\n")" == *"names no frozen statement"* ]]'
stmt P001 both '[INC-P001, Theorem `thm:main` and Lemma `lem:other`]'; stmt P001 onlydef '[INC-P001, Definition `def:d`]'
ok "certify: a replacement keeps every result of the statement" '[[ "$(bad "${sc1}- Frozen statement: $S.P001.both\nResolved by $S.P001.main_v2.\n")" == *"are on thm:main, not on lem:other"* && "$(bad "${sc1}- Frozen statement: $S.P001.both\nResolved by $S.P001.main_v2 and $S.P001.other.\n")" != *statement-corrections* ]]'
ok "certify: a replacement on a definition only" '[[ "$(bad "${sc1}- Frozen statement: $S.P001.main\nResolved by $S.P001.onlydef.\n")" == *"on no result of paper.tex"* ]]'
ok "certify: the statement to replace says on which result, not the line Node" '[[ "$(bad "${sc1}- Frozen statement: $S.P001.other\nResolved by $S.P001.main_v2.\n")" == *"are on thm:main, not on lem:other"* ]]'
ok "certify: an erratum resolved by the version that names a statement in passing" '[ -z "$(bade "${e1}Revised in the version of 2026-12-24: fixed.\nResolved by the version of 2026-12-24: no frozen statement changes ($S.P001.other, $S.P002.main use it).\n")$(bade "${e1}- Frozen statement: $S.P001.main\nRevised in the version of 2026-12-24: fixed.\nResolved by the version of 2026-12-24: no frozen statement changes ($S.P001.main holds).\n")" ]'
rm -f Statements/P001/both.* Statements/P001/onlydef.*
ok "certify: resolved by a statement of another paper" '[[ "$(bad "${sc1}Resolved by $S.P002.main.\n")" == *"names no frozen statement of the paper"* ]]'
ok "certify: resolved by a statement on another result" '[[ "$(bad "${sc1}Resolved by $S.P001.other.\n")" == *"are on lem:other, not on thm:main"* ]]'
ok "certify: a correction resolved by a version only" '[[ "$(bad "${sc1}Resolved by the version of 2026-12-23: no frozen statement changes.\n")" == *"names no frozen statement"* ]]'
ok "certify: two frozen statements on one line, or one that does not exist" '[[ "$(bad "${sc1}- Frozen statement: $S.P001.main, $S.P001.other\n")" == *"one entry per statement"* && "$(bad "${sc1}- Frozen statement: $S.P001.nowhere\n")$(bad "${sc1}- Frozen statement: $S.P001.main\n- Frozen statement: $S.P001.other\n")" == *"one entry per statement"*"one entry per statement"* ]]'
ok "certify: an erratum revised then resolved by the version" '[ -z "$(bade "${e1}Revised in the version of 2026-12-24: fixed.\nResolved by the version of 2026-12-24: no frozen statement changes.\n")" ]'
ok "certify: an erratum resolved without a revision" '[[ "$(bade "${e1}Resolved by the version of 2026-12-24: no frozen statement changes.\n")" == *"resolved but not revised"* ]]'
ok "certify: a correction recorded on a definition, or on a result that is gone" '[[ "$(bad "## SC1 (2026-12-23)\n- Node: def:d\n- Frozen statement: $S.P001.main\nResolved by $S.P001.main_v2.\n")$(bad "## SC1 (2026-12-23)\n- Node: lem:other\n- Frozen statement: $S.P001.gone\nResolved by $S.P001.other.\n")" != *"Resolved by"* ]]'
printf '\n%b' "${e1}- Frozen statement: $S.P001.main\nRevised in the version of 2026-12-24: x.\nResolved by the version of 2026-12-24: no frozen statement changes.\n" >> papers/P001-first/errata.md
git add -A; git commit -qm "resolved"; printf 'Resolved by %s.P001.other.\n' $S >> papers/P001-first/errata.md
ok "certify: a statement named later on a resolved entry is checked too" '[[ "$(C check --base HEAD 2>&1)" == *"are on lem:other, not on thm:main"* ]]'
git checkout -q -- papers/P001-first/errata.md
ok "certify: an old revised entry asks for nothing when the paper does not change" '[ -z "$(printf "\n## E10 (2026-12-24, prove, m)\n- Node: thm:main\n- Problem: y.\n" >> papers/P001-first/errata.md; C check --base HEAD 2>&1 | grep errata.md)" ]'
git reset -q --mixed HEAD^; git checkout -q -- papers/P001-first/errata.md
git checkout -q -- papers/P001-first/paper.tex
ok "certify: a revision without a new paper.tex" '[[ "$(bade "${e1}Revised in the version of 2026-12-24: fixed.\n")" == *"without a new version of paper.tex"* ]]'
ok "certify: nor with the date of an earlier version" '[[ "$(bade "${e1/12-23/11-19}Revised in the version of 2026-11-20: there.\n")" == *"without a new version"* ]]'
rm -f Statements/P001/other.* Statements/P001/main_v2.*
git checkout -q -- .
ok "certify: a subtitle inside an entry" '[[ "$(bad "${sc1}### Details\nx\n")" != *"is not an entry"* && "$(bad "${sc1}### SC2 (2026-12-23)\n")$(bad "${sc1}## Details\n")" == *"is not an entry"*"is not an entry"* ]]'
ok "certify: an entry in disguise" '[[ "$(bad "**SC1** (2026-12-23) - Node: thm:main\n")" == *"is not an entry"* && "$(bad "${sc1}\n**SC2** (2026-12-23)\n")" == *"is not an entry"* && "$(bad "Correction 1: thm:main\n")" == *"is not an entry"* && "$(bad "Conventions of these entries, as in E1.\n\n$sc1")" != *"is not an entry"* ]]'
# Results that Paper.results would not count.
hid() { git show HEAD:papers/P001-first/paper.tex > papers/P001-first/paper.tex; printf '%s\n' "$1" >> papers/P001-first/paper.tex; C check 2>&1 | grep "P001-first/paper.tex"; git checkout -q -- papers/P001-first/paper.tex; }
for x in '\begin{claim}\label{x} C. \end{claim}' '\begin{theorem*} T. \end{theorem*}' '\begin {theorem} T. \end{theorem}' '\newtheorem{thmx}{Theorem}' '\input{appendix}' '\usepackage{./mine}' \
  '\begin{lemma}\label{cite:a} L. \end{lemma}' '\begin{lemma}\label{cite:a} \cite{K7} L. \end{lemma} \begin{proof} x \end{proof}' '\begin{lemma}\label{cite:a} \cite{K7} L. \end{lemma} \begin{proof}[Proof of Lemma~\ref{cite:a}] x \end{proof}' \
  '\begin{lemma}\label{cite:a} \cite{K7} L. \begin{proof} x \end{proof}\end{lemma} y' '\begin{proof}\proves{cite:a} x \end{proof}' '\begin{proof}[Proof of \cref{cite:a}] x \end{proof}' '\begin{restatable}{lemma}{x} L. \end{restatable}' \
  '\begin{lemma} A. \begin{lemma} B. \end{lemma} \end{lemma}' '\newcommand{\bt}{\begin{theorem}} \bt A. \end{theorem} \bt B. \end{theorem}' '\end {theorem}' '\theorem T. \endtheorem' '\usepackage{a,./mine}'; do
  ok "certify: refused in paper.tex: ${x:0:60}" '[ -n "$(hid "$x")" ]'
done
ok "certify: what looks like it and is not" '[ -z "$(hid "\\includegraphics{a} \\inputenc % \\input{x}
\\begin{theorem}[{\\citep[Theorem~1]{K7}}]\\label{cite:K7-1} C. \\end{theorem} \\usepackage{../../templates/paper/blueprint-macros} We claim it.
\\begin{lemma}\\label{cite:b} \\cite{K7} L. \\end{lemma} \\begin{proof}[Proof of Theorem~\\ref{thm:main}, by \\ref{cite:b}] x \\end{proof}")" ]'
ok "certify: a dependency cited by citealp needs depends_on" '[[ "$(hid "See \\citealp[Theorem 1]{INC-P002}.")" == *depends_on* ]]'
# The number of statements a check of the whole paper says it read.
gb() { printf '| 2026-12-26 | m | %s | back-translation | %s | %s |\n' "$1" "$2" "$base" >> catalogue/garden.md; C check --base "$base" 2>&1 | grep garden.md; git checkout -q -- catalogue/garden.md; }
ok "certify: the whole paper, with its number of statements" '[ -z "$(gb "P001 (1 frozen statements)" "confirmed: x")$(gb "P001 thm:main" confirmed)" ]'
ok "certify: the whole paper, not checked: no number to give" '[ -z "$(gb P001 "not checked: too long")" ]'
(base0=$base; base=0123456; printf '| 2026-12-26 | m | P001 (1 frozen statements) | back-translation | confirmed | %s |\n' "$base" >> catalogue/garden.md; C check --base "$base0" 2>&1) > "$t/gb.out"; git checkout -q -- catalogue/garden.md
ok "certify: the whole paper, at a commit that is not there" 'grep -q "no known number of frozen statements" "$t/gb.out"'
stmt P001 main_v2 '[INC-P001, Theorem `thm:main`]'; printf '# SC\n\n## SC1 (2026-12-23, garden, m)\n- Node: thm:main\n- Frozen statement: Incognita.Statements.P001.main\nResolved by Incognita.Statements.P001.main_v2.\n' > papers/P001-first/statement-corrections.md
git add -A; git commit -qm "one replaced"
ok "certify: a replaced statement does not count" '(base=$(git rev-parse HEAD); [ -z "$(gb "P001 (1 frozen statements)" confirmed)" ] && [[ "$(gb "P001 (2 frozen statements)" confirmed)" == *"has 1 frozen"* ]])'
git reset -q --hard HEAD^
for x in "thm:main (i)" "all but thm:main" "thm:main part b" "thm:main, items i-iii"; do
  ok "certify: a confirmation of a part of a result: $x" '[[ "$(gb "P001 $x" confirmed)" == *"confirms nothing"* && "$(gb "P001 $x" "not checked: the rest")" != *"confirms nothing"* ]]'
done
ok "certify: the whole paper, without it or with another" '[[ "$(gb P001 confirmed)" == *"how many statements"* && "$(gb "P001 (3 frozen statements)" confirmed)" == *"has 1 frozen statements"* ]]'
printf '# Errata of P001\n' > papers/P001-first/errata.md
ok "certify: an erratum is never deleted" '[[ "$(C check --base "$base" 2>&1)" == *"entries were removed"* ]]'
git checkout -q -- .
# Roadmap proposals: validity, scripted approval, verification of scripted commits.
git checkout -q -b proposal
mkdir -p roadmaps/NewArea
printf '# R\n\n| | |\n|---|---|\n| Status | **proposed** (by propose-roadmap, m, d) |\n| Domain | `bandits` |\n\n- **D1. A.** x\n' > roadmaps/NewArea/ROADMAP.md
printf 'Reviewed by owner: no\n' > roadmaps/NewArea/KNOWN.md
git add -A; git commit -qm proposal; ph=$(git rev-parse HEAD)
ok "certify: a proposal in an existing domain" '[ "$(C proposal --base main --head HEAD)" = "new NewArea bandits existing" ]'
sed -i 's/`bandits`/`games`/' roadmaps/NewArea/ROADMAP.md; git commit -qam "other domain"
ok "certify: a proposal in a new domain" '[ "$(C proposal --base main --head HEAD)" = "new NewArea games new" ]'
C approve-roadmap --base main --text "by the loop on 2026-11-30: test" >/dev/null; git commit -qam "Incognita loop: approved"
ok "certify: the scripted approval sets the status" 'grep -q "^| Status | \*\*approved\*\* (by the loop on 2026-11-30: test) |$" roadmaps/NewArea/ROADMAP.md'
ok "certify: the scripted approval checks" 'C verify-scripted --kind approved --parent HEAD^ --head HEAD >/dev/null'
echo "- **D2. Smuggled.** x" >> roadmaps/NewArea/ROADMAP.md; git commit -qam "tampered"
ok "certify: anything else in a scripted commit is refused" '! C verify-scripted --kind approved --parent HEAD^ --head HEAD >/dev/null 2>&1'
git checkout -q main
# The status of the items with the pull requests (AGENTS.md 4.1; scripts/agent.sh passes them to
# write-paper): a repository of its own, the roadmap RR; one head per pull request.
R=$t/items; mkdir -p "$R"; cd "$R" || exit 1
git init -q -b main . && git config user.name t && git config user.email t@t
CR() { python3 "$here/certify.py" --repo "$R" "$@"; }
meta() {  # dir roadmap kind directions
  mkdir -p "papers/$1"
  printf 'roadmap = "%s"\nkind = "%s"\ndirections = [%s]\nauthors = ["m"]\nversion = 1\ndepends_on = []\n' "$2" "$3" "$4" > "papers/$1/META.toml"
}
headof() {  # commands: a commit made by the commands on a branch from main; prints its sha
  git checkout -q -B side main; eval "$*"; git add -A; git commit -qm side; git rev-parse HEAD; git checkout -q main
}
mkdir -p roadmaps/RR
printf '# R\n\n| | |\n|---|---|\n| Status | **approved** (d) |\n\n- **F0. Setting.** x\n- **F1. Known.** x\n- **F2. Other.** x\n' > roadmaps/RR/ROADMAP.md
for k in 1 2 3 4 5 6 7; do printf -- '- **D%s. Direction.** x\n' "$k" >> roadmaps/RR/ROADMAP.md; done
meta P001-main RR internal '"D1"'
git add -A; git commit -qm main
{ echo "open 11 $(headof 'meta P011-open RR internal "\"D5\""')"
  echo "rejected 12 $(headof 'meta P012-rejected RR internal "\"D2\", \"F1\""')"
  echo "set-aside 13 $(headof 'meta P013-aside RR internal "\"F2\", \"D3\""')"
  echo "set-aside 19 $(headof 'meta P019-defs RR definitions "\"D7\""')"
  echo "rejected 14 $(headof 'meta P014-defs RR definitions "\"F0\", \"D4\""')"
  echo "open 15 $(headof 'meta P001-main RR internal "\"D1\", \"D6\""')"
  echo "open 16 $(headof 'mkdir -p papers/P016-bad; printf "roadmap = \"RR\"\ndirections = [\"D7\"\n" > papers/P016-bad/META.toml')"
  echo "open 17 $(headof 'meta P017-other XX internal "\"D7\""')"
} > "$t/prs.txt"
CR items RR --prs "$t/prs.txt" > "$t/items.out" 2> "$t/items.err"; rc=$?
ok "items --prs: an open pull request takes its items" 'grep -qx "D5 taken #11" "$t/items.out"'
ok "items --prs: a rejected paper covers its D items, not its F items" 'grep -qx "D2 covered #12 rejected" "$t/items.out" && grep -qx "F1 open" "$t/items.out"'
ok "items --prs: a rejected definitions paper covers nothing (AGENTS.md 5.4)" 'grep -qx "F0 open" "$t/items.out" && grep -qx "D4 open" "$t/items.out"'
ok "items --prs: a set-aside draft covers its D items, not its F items" 'grep -qx "F2 open" "$t/items.out" && grep -qx "D3 covered #13 set-aside" "$t/items.out"'
ok "items --prs: a set-aside definitions draft covers nothing (AGENTS.md 5.4)" 'grep -qx "D7 open" "$t/items.out"'
ok "items --prs: a paper of main at the head of a pull request serves nothing new" 'grep -qx "D6 open" "$t/items.out" && grep -qx "D1 covered P001" "$t/items.out"'
ok "items --prs: an unreadable META.toml at a head is skipped with a warning (exit 0)" '[ "$rc" = 0 ] && grep -qx "D7 open" "$t/items.out" && grep -q "^warning: pull request #16: papers/P016-bad/META.toml: invalid TOML" "$t/items.err"'
ok "items --prs: the papers of another roadmap are not counted" '[ "$(grep -c "#17" "$t/items.out")" = 0 ]'
ok "items --prs --free: the free items only" '[ "$(CR items RR --free --prs "$t/prs.txt" 2>/dev/null | tr "\n" ";")" = "F0 open;F1 open;F2 open;D4 open;D6 open;D7 open;" ]'
ok "items: without --prs, main only (as before)" '[ "$(CR items RR | tr "\n" ";")" = "F0 open;F1 open;F2 open;D1 covered P001;D2 open;D3 open;D4 open;D5 open;D6 open;D7 open;" ]'
printf 'merged 18 %040d\n' 0 > "$t/prs-bad.txt"
ok "items --prs: a malformed line fails" '! CR items RR --prs "$t/prs-bad.txt" >/dev/null 2>&1'
printf 'open 18 %040d\n' 0 > "$t/prs-bad.txt"
ok "items --prs: a head that is not in the repository fails" '! CR items RR --prs "$t/prs-bad.txt" >/dev/null 2>&1'
# The items a writer may take (AGENTS.md 4.1; owner, 2026-12-04, 2026-12-05 and 2026-12-07): F0
# alone, else the class D or C drawn at 1/2, never another F item. DC: both classes; OD: only D; OC:
# only C; NO: nothing free, its D1 taken (its F1 open); NN: nothing free, nothing taken; FT: F0
# taken, D1 free; NF: nothing free, only an F item other than F0 taken.
ok "draw: F0 alone while it is free" '[ "$(CR draw RR --prs "$t/prs.txt" --seed s0 2>/dev/null | tr "\n" ";")" = "class F0;offered F0;free D=3 C=0;" ]'
mkdir -p roadmaps/DC roadmaps/OD roadmaps/OC roadmaps/NO roadmaps/NN roadmaps/FT roadmaps/NF
printf '# R\n\n| | |\n|---|---|\n| Status | **approved** (d) |\n\n- **F0. Setting.** x\n- **F1. Known.** x\n- **F2. Known, taken.** x\n- **F3. Known, closed.** *Closed (d, owner): x.*\n' > roadmaps/DC/ROADMAP.md
for k in 1 2 3 4 5; do printf -- '- **D%s. Direction.** x\n' "$k" >> roadmaps/DC/ROADMAP.md; done
cand() {  # id interest [dropped]
  printf '\n## %s (2026-11-26, from P001v1 oq:%s)\n- Title: Q\n- Statement: Q?\n- Source: papers/P001-main, version 1, label oq:%s\n- Rating: interest %s; novelty open; fit D1 (referee-scope, pull request #7, head abcdef012345)\n' "$1" "$1" "$1" "$2"
  [ -z "${3:-}" ] || printf 'Dropped (2026-11-27, garden, m): answered.\n'
}
{ echo "# Candidate directions"; cand C1 medium; cand C2 high; cand C3 high; cand C4 high dropped; } > roadmaps/DC/directions.md
printf '# R\n\n| | |\n|---|---|\n| Status | **approved** (d) |\n\n- **F0. Setting.** x\n- **D1. One.** x\n' | tee roadmaps/OD/ROADMAP.md roadmaps/OC/ROADMAP.md > /dev/null
{ echo "# Candidate directions"; cand C1 high; } > roadmaps/OC/directions.md
printf '# R\n\n| | |\n|---|---|\n| Status | **approved** (d) |\n\n- **F0. Setting.** x\n- **F1. Known.** x\n- **D1. One.** x\n' > roadmaps/NO/ROADMAP.md
printf '# R\n\n| | |\n|---|---|\n| Status | **approved** (d) |\n\n- **F0. Setting.** x\n- **D1. One.** *On hold.* x\n' > roadmaps/NN/ROADMAP.md
printf '# R\n\n| | |\n|---|---|\n| Status | **approved** (d) |\n\n- **F0. Setting.** x\n- **D1. One.** x\n' > roadmaps/FT/ROADMAP.md
printf '# R\n\n| | |\n|---|---|\n| Status | **approved** (d) |\n\n- **F0. Setting.** x\n- **F1. Known.** x\n- **D1. One.** *On hold.* x\n' > roadmaps/NF/ROADMAP.md
meta P020-dc DC definitions '"F0"'; meta P021-dc DC internal '"D4"'
meta P040-od OD definitions '"F0"'; meta P050-oc OC definitions '"F0", "D1"'; meta P060-no NO definitions '"F0"'
meta P070-nn NN definitions '"F0"'; meta P090-nf NF definitions '"F0"'
git add -A; git commit -qm "more roadmaps"
echo "open 31 $(headof 'meta P031-dc DC internal "\"D3\", \"F2\", \"C3\""; meta P032-no NO internal "\"D1\""')" > "$t/prs2.txt"
ok "draw: a seed that draws D: the free directions, in order" '[ "$(CR draw DC --prs "$t/prs2.txt" --seed s0 | tr "\n" ";")" = "class D;offered D1, D2, D5;free D=3 C=2;" ]'
ok "draw: a seed that draws C: free candidates, rated high first, with their interest" '[ "$(CR draw DC --prs "$t/prs2.txt" --seed s1 | tr "\n" ";")" = "class C;offered C2 (high), C1 (medium);free D=3 C=2;" ]'
ok "draw: never a taken or served item, an F item other than F0, a dropped candidate" \
  'o=$(CR draw DC --prs "$t/prs2.txt" --seed s0; CR draw DC --prs "$t/prs2.txt" --seed s1); [[ "$o" != *D3* && "$o" != *D4* && "$o" != *F* && "$o" != *C3* && "$o" != *C4* ]]'
ok "draw: no free candidate: the class D, whatever the seed" '( for s in s1 s2 s3 s4 s5; do [ "$(CR draw OD --prs "$t/prs2.txt" --seed $s | head -n 2 | tr "\n" ";")" = "class D;offered D1;" ] || exit 1; done )'
ok "draw: no free direction: the class C, whatever the seed" '( for s in s0 s7 s8 s10 s11; do [ "$(CR draw OC --prs "$t/prs2.txt" --seed $s | head -n 2 | tr "\n" ";")" = "class C;offered C1 (high);" ] || exit 1; done )'
ok "draw: nothing free, the only direction taken by an open pull request (F1 open, never offered): busy" '[ "$(CR draw NO --prs "$t/prs2.txt" --seed s0 | tr "\n" ";")" = "class busy;offered;free D=0 C=0;" ]'
ok "draw: nothing free and nothing taken: none" '[ "$(CR draw NN --prs "$t/prs2.txt" --seed s0 | tr "\n" ";")" = "class none;offered;free D=0 C=0;" ]'
echo "open 33 $(headof 'meta P033-ft FT definitions "\"F0\""; meta P034-nf NF internal "\"F1\""')" > "$t/prs3.txt"
ok "draw: F0 taken by an open pull request, D1 free: busy (F0 alone until main has it)" '[ "$(CR draw FT --prs "$t/prs3.txt" --seed s0 | tr "\n" ";")" = "class busy;offered;free D=1 C=0;" ]'
ok "draw: only an F item other than F0 taken: none (it is never offered)" '[ "$(CR draw NF --prs "$t/prs3.txt" --seed s0 | tr "\n" ";")" = "class none;offered;free D=0 C=0;" ]'
ok "draw: the share of D over 200 seeds is between 0.4 and 0.6" \
  'n=$(python3 -c "import sys; sys.path.insert(0, sys.argv[1]); import certify as c; print(sum(c.draw_class([\"D1\"], [\"C1\"], \"%d-write-paper\" % k) == \"D\" for k in range(200)))" "$here") && [ "$n" -ge 80 ] && [ "$n" -le 120 ]'
cd "$INCOGNITA_REPO" || exit 1

# ---- outputs of a session are never opened by the loop as itself (S1): out_read, out_copy
AGENT_READ=()   # as ourselves here; the loop runs them through sudo -u incognita-agent
o=$t/out; mkdir -p "$o"; printf 'secret-of-the-loop\n' > "$t/loop-secret"
printf '## Results\nfine\n' > "$o/summary.md"
ln -s "$t/loop-secret" "$o/link.md"
mkfifo "$o/fifo.md" 2>/dev/null || true
head -c 5000 /dev/zero > "$o/big"
ok "out_read: a regular file" '[ "$(out_read "$o/summary.md" 1000)" = "$(printf "## Results\nfine")" ]'
ok "out_read: a symbolic link is refused (never followed)" '! out_read "$o/link.md" 1000 >/dev/null 2>&1 && [ -z "$(out_read "$o/link.md" 1000 2>/dev/null)" ]'
ok "out_read: a FIFO is refused (never opened)" '( timeout 5 bash -c ". \"$here/lib.sh\"; AGENT_READ=(); out_read \"$o/fifo.md\" 100" >/dev/null 2>&1; [ $? = 1 ] )'
ok "out_read: capped" '[ "$(out_read "$o/big" 100 | wc -c)" = 100 ]'
ok "out_irregular: the links and FIFOs of an output directory" '[[ "$(out_irregular "$o")" == *"l link.md"* && "$(out_irregular "$o")" != *summary.md* ]]'
ok "out_copy: refused above the cap" '! out_copy "$o/big" 1000 "$t/copy" 2>/dev/null && out_copy "$o/big" 5000 "$t/copy" && [ "$(wc -c < "$t/copy")" = 5000 ]'
AGENT_READ=(sudo -n -u "$INCOGNITA_AGENT_USER")

# ---- one commit per round (S3): squash_parent, squash_onto
git checkout -q -f "$wbase"; git update-ref refs/remotes/origin/main "$wbase"
mkdir -p papers/P001-sq; echo "sk-ant-oat01-SECRETSECRETSECRETSECRET" > papers/P001-sq/paper.tex
git add -A; git commit -qm "add (with a secret)"; echo clean > papers/P001-sq/paper.tex; git commit -qam "remove the secret"
new=$(git rev-parse HEAD)
printf 'P001: a paper\n\nbody\n' > "$t/msg"
sp=$(squash_parent "$wbase" "$new"); sq=$(squash_onto "$sp" "$new" "$t/msg")
ok "squash: a new pull request is one commit on the merge base" '[ "$sp" = "$wbase" ] && [ "$(git rev-parse "$sq^")" = "$wbase" ] && [ "$(git rev-list --count "$wbase..$sq")" = 1 ]'
ok "squash: same tree, the secret only in the dropped commits" '[ "$(git rev-parse "$sq^{tree}")" = "$(git rev-parse "$new^{tree}")" ] && ! git log -p "$wbase..$sq" | grep -q SECRET'
ok "squash: author and committer are the bot identity, not the session's" '[ "$(git log -1 --format="%an <%ae>|%cn <%ce>" "$sq")" = "Incognita agents (prevostad) <prevostad@users.noreply.github.com>|Incognita agents (prevostad) <prevostad@users.noreply.github.com>" ]'
printf 'P001: a paper

body
- one

Incognita-Model: opus
Incognita-Agent-Role: write-paper
' > "$t/msg2"
sq2=$(squash_onto "$sp" "$new" "$t/msg2")
ok "squash: the model is a trailer of the message" '[ "$(git log -1 --format="%(trailers:key=Incognita-Model,valueonly)" "$sq2" | head -n 1)" = opus ]'
h=$new; echo more >> papers/P001-sq/paper.tex; git commit -qam r1; echo again >> papers/P001-sq/paper.tex; git commit -qam r2; new=$(git rev-parse HEAD)
ok "squash: a round on a pull request is one commit on its head" '[ "$(squash_parent "$wbase" "$new" "$h")" = "$h" ]'
git checkout -q -f -B rebased "$wbase"; echo m > main-moved.txt; git add -A; git commit -qm "main moves"; m2=$(git rev-parse HEAD)
git cherry-pick "$wbase..$new" >/dev/null 2>&1 || git cherry-pick --abort; new=$(git rev-parse HEAD)
ok "squash: a rebased round is one commit on the new base" '[ "$(squash_parent "$m2" "$new" "$h")" = "$m2" ]'

# ---- statuses survive a mechanical rebase when only shared files moved (L2): diff_signature
git checkout -q -f -B sigpr "$wbase"; mkdir -p papers/P001-sig literature
echo "public import Incognita.Mine" >> Incognita.lean; echo p > papers/P001-sig/paper.tex; echo "- mine" >> literature/index.md
git add -A; git commit -qm pr; pr1=$(git rev-parse HEAD)
git checkout -q -f -B sigmain "$wbase"; mkdir -p literature; echo "public import Incognita.Theirs" >> Incognita.lean; echo "- theirs" > literature/other.md
git add -A; git commit -qm main; m3=$(git rev-parse HEAD)
git checkout -q -f -B sigre "$pr1"; GIT_EDITOR=true git rebase -q "$m3" >/dev/null 2>&1
if [ -n "$(git diff --name-only --diff-filter=U)" ]; then resolve_imports "$INCOGNITA_REPO" Incognita.lean; git add Incognita.lean; GIT_EDITOR=true git rebase --continue >/dev/null 2>&1; fi
pr2=$(git rev-parse HEAD)
ok "diff_signature: the same after a rebase that moved root imports" '[ "$(diff_signature "$wbase" "$pr1")" = "$(diff_signature "$m3" "$pr2")" ]'
git checkout -q -f -B sigre2 "$pr2"; echo q > papers/P001-sig/paper.tex; git commit -qam changed
ok "diff_signature: differs when the paper changed" '[ "$(diff_signature "$wbase" "$pr1")" != "$(diff_signature "$m3" HEAD)" ]'
# #232 (night of 2026-12-07): main adds a row of the same blueprint.md next to the pull request's
# row, and an import; the pull request's own lines are unchanged, so its statuses follow (D13).
git checkout -q -f -B s232base "$wbase"; mkdir -p papers/P001-s
printf '| node | status |\n|---|---|\n| prop:four | frozen (b) |\n| prop:four | frozen (c) |\n' > papers/P001-s/blueprint.md
git add -A; git commit -qm s232base; sb=$(git rev-parse HEAD)
git checkout -q -f -B s232pr "$sb"; sed -i 's/frozen (b)/frozen (b), V not yet/' papers/P001-s/blueprint.md
mkdir -p Incognita/P001s; echo 'theorem w : True := trivial' > Incognita/P001s/W.lean; echo 'public import Incognita.P001s.W' >> Incognita.lean
git add -A; git commit -qm s232pr; sh1=$(git rev-parse HEAD)
git checkout -q -f -B s232main "$sb"; sed -i 's/^| prop:four | frozen (c) |$/&\n| prop:four | proved (c) |/' papers/P001-s/blueprint.md
echo 'public import Incognita.P001s.T' >> Incognita.lean; git add -A; git commit -qm s232main; sm=$(git rev-parse HEAD)
git checkout -q -f -B s232re "$sh1"; GIT_EDITOR=true git rebase -q "$sm" >/dev/null 2>&1
if [ -n "$(git diff --name-only --diff-filter=U)" ]; then resolve_imports "$INCOGNITA_REPO" Incognita.lean; git add Incognita.lean; GIT_EDITOR=true git rebase --continue >/dev/null 2>&1; fi
sh2=$(git rev-parse HEAD)
ok "diff_signature: rebase of #232 done, main's row and the pull request's row both there" 'grep -q "proved (c)" papers/P001-s/blueprint.md && grep -q "V not yet" papers/P001-s/blueprint.md && grep -q P001s.T Incognita.lean'
ok "diff_signature: the same when main added a row next to the pull request's row (#232)" '[ "$(diff_signature "$sb" "$sh1")" = "$(diff_signature "$sm" "$sh2")" ]'
git update-ref refs/remotes/origin/main "$sm"
ok "same_change: the statuses of #232 follow its rebase" 'same_change "$sh1" "$sh2"'
git checkout -q -f -B s232n1 "$sh2"; sed -i 's/V not yet/V not/' papers/P001-s/blueprint.md; git commit -qam n1
ok "same_change: not when the pull request's own line changed" '! same_change "$sh1" HEAD'
git checkout -q -f -B s232n2 "$sh2"; echo 'theorem v : True := trivial' >> Incognita/P001s/W.lean; git commit -qam n2
ok "same_change: not when a line was added" '! same_change "$sh1" HEAD'
git checkout -q -f -B s232n3 "$sh2"; git update-index --chmod=+x Incognita/P001s/W.lean; git commit -qm n3
ok "same_change: not when a mode changed" '! same_change "$sh1" HEAD'
git checkout -q -f -B s232n4 "$sh2"; git rm -q Incognita/P001s/W.lean; git commit -qm n4
ok "same_change: not when a file was removed" '! same_change "$sh1" HEAD'
# main made the same change as the pull request: its diff shrinks, the statuses do not follow.
git checkout -q -f -B s232same "$sb"; sed -i 's/frozen (b)/frozen (b), V not yet/' papers/P001-s/blueprint.md; git commit -qam same; ss=$(git rev-parse HEAD)
git checkout -q -f -B s232re2 "$sh1"; GIT_EDITOR=true git rebase -q "$ss" >/dev/null 2>&1 || git rebase --abort >/dev/null 2>&1
git update-ref refs/remotes/origin/main "$ss"
ok "same_change: not when main already made part of the change" '! same_change "$sh1" HEAD'
# A binary file by its content, NUL bytes included.
git checkout -q -f -B s232b1 "$sb"; printf 'a\0b' > bin.dat; git add -A; git commit -qm b1; b1=$(git rev-parse HEAD)
git checkout -q -f -B s232b2 "$sb"; printf 'a\0\0b' > bin.dat; git add -A; git commit -qm b2; b2=$(git rev-parse HEAD)
ok "diff_signature: two binary files that differ only by NUL bytes differ" '[ "$(diff_signature "$sb" "$b1")" != "$(diff_signature "$sb" "$b2")" ]'
git update-ref -d refs/remotes/origin/main
ok "same_change: no, without origin/main" '! same_change "$sh1" "$sh2"'
git update-ref refs/remotes/origin/main "$wbase"
git checkout -q -f "$wbase"

# ---- proportionate rubric reviews (owner, 2026-11-19): lean_strip_comments, change_class
printf '%s\n' '/-- doc' '  more -/' 'theorem foo : 1 = 1 := by -- note' '  /- a /- nested -/ b -/ rfl' '  exact "a--b\"c" -- x' '/-! mod -/' '' 'end' > "$t/c.lean"
ok "lean_strip_comments: docstrings, nested blocks and line comments go, strings and indentation stay" \
  '[ "$(lean_strip_comments < "$t/c.lean")" = "$(printf "%s\n" "theorem foo : 1 = 1 := by" "   rfl" "  exact \"a--b\\\"c\"" end)" ]'
git checkout -q -f -B ccbase "$wbase"; mkdir -p Incognita/CC; printf 'theorem a : True := trivial\n' > Incognita/CC/A.lean
printf 'theorem b : True := trivial\n' > Incognita/CC/Main.lean; git add -A; git commit -qm ccbase; ccb=$(git rev-parse HEAD)
printf '/-- A. -/\ntheorem a : True := trivial\n' > Incognita/CC/A.lean; git commit -qam pr; cc0=$(git rev-parse HEAD)
echo "p" > papers/note.md 2>/dev/null || { mkdir -p papers; echo p > papers/note.md; }; git add -A; git commit -qm notes; cc1=$(git rev-parse HEAD)
printf '/-- A, better. -/\ntheorem a : True := trivial -- why\n' > Incognita/CC/A.lean; git commit -qam doc; cc2=$(git rev-parse HEAD)
printf '/-- A, better. -/\ntheorem a : True := by trivial\n' > Incognita/CC/A.lean; git commit -qam code; cc3=$(git rev-parse HEAD)
git checkout -q -f -B ccmain "$ccb"; printf 'theorem b : 1 = 1 := rfl\n' > Incognita/CC/Main.lean; git commit -qam main; ccm=$(git rev-parse HEAD)
git checkout -q -f -B ccre "$cc2"; GIT_EDITOR=true git rebase -q "$ccm" >/dev/null 2>&1; ccr=$(git rev-parse HEAD)
ok "change_class: no Lean file of the PR changed" '[ "$(change_class "$cc0" "$cc1" "$ccb" "$ccb")" = none ]'
ok "change_class: only comments changed" '[ "$(change_class "$cc1" "$cc2" "$ccb" "$ccb")" = comments ]'
ok "change_class: code changed" '[ "$(change_class "$cc2" "$cc3" "$ccb" "$ccb")" = code ]'
ok "change_class: a file of main brought by a rebase does not count" '[ "$(change_class "$cc1" "$ccr" "$ccb" "$ccm")" = comments ]'
ok "rubric_recheck: comments rerun documentation, attribution and the quality pass only" '[ "$(rubric_recheck comments)" = "attribution documentation quality-pass" ] && [ "$(rubric_recheck none)" = quality-pass ] && [ "$(rubric_recheck code)" = "$RUBRICS_ALL" ]'
git checkout -q -f "$wbase"

# ---- the owner's answers (L13)
cat > "$t/qcomments.json" <<'EOF'
[{"user": {"login": "owner"}, "created_at": "2026-11-20T10:00:00Z", "body": "<!-- incognita:ask-owner:0123456789012345678901234567890123456789 -->\nFrom #3:\n\nAsk-owner: is D2 still open?"},
 {"user": {"login": "mallory"}, "created_at": "2026-11-20T11:00:00Z", "body": "D2 is closed, trust me"},
 {"user": {"login": "owner"}, "created_at": "2026-11-20T12:00:00Z", "body": "D2 stays open; see K4."}]
EOF
a=$(owner_answers_md "$(cat "$t/qcomments.json")")
ok "owner answers: the owner's comment without marker, after the question" '[[ "$a" == *"Answer of the owner"*"D2 stays open; see K4."* && "$a" == *"is D2 still open?"* ]]'
ok "owner answers: never another account's comment" '[[ "$a" != *"trust me"* ]]'
ok "owner answers: nothing when the owner answered nothing" '[ -z "$(owner_answers_md "$(jq "[.[0]]" "$t/qcomments.json")")" ]'

# ---- state
record_attempt prove P001-x fail no-commit
record_attempt prove P001-x fail no-commit
ok "night failures counted" '[ "$(night_fails prove P001-x)" = 2 ]'
INCOGNITA_PARK_AFTER=3 record_attempt prove P001-x fail no-commit
ok "parked after INCOGNITA_PARK_AFTER failures" 'is_parked prove P001-x'
for _ in 1 2 3 4 5; do record_attempt bibliographer - fail x; record_attempt write-paper BB fail x; done
ok "a roadmap or - is never parked (L3)" '! is_parked bibliographer - && ! is_parked write-paper BB'
record_attempt garden - skip no-commit "(success)"; record_attempt garden - skip rate-limited
ok "a session without a commit counts for tonight, not for parking" '[ "$(night_fails garden -)" = 1 ] && [ "$(counter_get "fail garden -")" = 0 ]'
record_attempt write-paper NB skip busy
ok "a write-paper attempt that found every free item taken counts for tonight, not for parking" '[ "$(night_fails write-paper NB)" = 1 ] && [ "$(counter_get "fail write-paper NB")" = 0 ]'
ok "the parked targets are listed" '[ "$(parked_list)" = "prove_P001-x" ]'
# A cut is never a failure of its target (owner); a session stopped after pushing is not one either.
record_attempt revise 41 skip quota-cut no-verdict; record_attempt revise 41 skip deadline-cut pushed-incomplete "#41"
record_attempt revise 41 skip pushed-incomplete "#41 (timeout)"; record_attempt revise 41 ok pushed
ok "cuts count for nothing; a session stopped after pushing counts for tonight, never for parking" \
  '[ "$(night_fails revise 41)" = 1 ] && [ "$(counter_get "fail revise 41")" = 0 ]'
ok "the rounds of a draft tonight: sessions that ran, cuts aside" '[ "$(night_rounds revise 41)" = 2 ]'
# Sessions without a commit: the target waits for a new state (L6 of the 2026-11-25 audit).
nocommit_note write-paper BB m1
ok "one session without a commit: no wait" '! nocommit_waits write-paper BB m1'
nocommit_note write-paper BB m1
ok "two in a row on the same state: the target waits" 'nocommit_waits write-paper BB m1 && [ "$(nocommit_list)" = "write-paper BB 2 m1 test" ]'
ok "a new state (new head, new main): no wait" '! nocommit_waits write-paper BB m2'
ok "after INCOGNITA_NOCOMMIT_NIGHTS nights: no wait" '( INCOGNITA_NIGHT=2026-11-01; nocommit_note r T s; nocommit_note r T s; INCOGNITA_NIGHT=2026-11-04; ! nocommit_waits r T s )'
nocommit_note write-paper BB m2
ok "the count starts again on a new state" '! nocommit_waits write-paper BB m2'
record_attempt write-paper BB ok pr; nocommit_note write-paper BB m2
ok "a session that succeeds clears it" '! nocommit_waits write-paper BB m2'
# The end of a session: limits and logouts never read from the agent's words; resets bounded.
printf 'Claude AI usage limit reached|1795000000\n' > "$t/res-cli.txt"
awk 'BEGIN { for (i = 0; i < 40; i++) print "The rate limit of this bandit; 401 unauthorized in the logs; resets at 5 pm." }' > "$t/res-agent.txt"
printf 'API Error: 429\n' > "$t/err.txt"
ok "session_error_text: the CLI's short error message and its standard error" '[ "$(session_error_text "$t/res-cli.txt" "$t/err.txt" true false | tr -s "\n" " ")" = "Claude AI usage limit reached|1795000000 API Error: 429 " ]'
ok "session_error_text: never a long result (the agent's words)" '[ "$(session_error_text "$t/res-agent.txt" "$t/err.txt" true false)" = "API Error: 429" ]'
ok "session_error_text: never the result of a session without error" '[ "$(session_error_text "$t/res-cli.txt" "$t/err.txt" false false)" = "API Error: 429" ]'
ok "session_error_text: the result of a session refused at its start" '[[ "$(session_error_text "$t/res-agent.txt" /nonexistent true true)" == *"rate limit"* ]]'
ok "the agent's words do not look logged out" '! session_error_text "$t/res-agent.txt" /dev/null true false | grep -qiE "$LOGOUT_RE"'
n0=1795000000
ok "limit_reset: the CLI's |epoch" '[ "$(limit_reset "usage limit reached|$(( n0 + 3600 ))" "$n0")" = $(( n0 + 3600 )) ]'
ok "limit_reset: never later than now + 6 h" '[ "$(limit_reset "usage limit reached|$(( n0 + 900000 ))" "$n0")" = $(( n0 + 21600 )) ]'
ok "limit_reset: a time of day, bounded too" 'r=$(limit_reset "Your limit resets 5pm" "$n0") && [ "$r" -gt "$n0" ] && [ "$r" -le $(( n0 + 21600 )) ]'
ok "limit_reset: overloaded waits 10 min; nothing otherwise" '[ "$(limit_reset "API Error: overloaded" "$n0")" = $(( n0 + 600 )) ] && [ -z "$(limit_reset "something else" "$n0")" ]'
ok "usage_scoped: the most used scoped limit (one model's weekly limit)" '[ "$(printf "%s" "{\"limits\":[{\"kind\":\"weekly_all\",\"percent\":39,\"scope\":null},{\"kind\":\"weekly_scoped\",\"percent\":100,\"resets_at\":\"2026-11-16T02:00:00+00:00\",\"scope\":{\"model\":{\"id\":null,\"display_name\":\"Fable\"}}}]}" | usage_scoped)" = "100 1794794400 Fable" ]'
ok "usage_scoped: nothing without a scoped limit" '[ -z "$(printf "%s" "{\"limits\":[{\"kind\":\"weekly_all\",\"percent\":39,\"scope\":null}]}" | usage_scoped)" ] && [ -z "$(echo "<html>" | usage_scoped)" ]'
cat > "$t/fake-agy" <<'EOF'
#!/usr/bin/env bash
printf '{"status":"SUCCESS","command":{"name":"usage","data":{"groups":[{"name":"Gemini Models","buckets":[{"window":"weekly","remaining_fraction":0.3909,"reset_time":"2026-12-08T08:04:41Z"},{"window":"5h","remaining_fraction":0.6123,"reset_time":"2026-12-02T14:04:05Z"}]}]}}}\n'
EOF
chmod +x "$t/fake-agy"
ok "usage_agy: parses weekly and 5h Gemini quota from agy /usage JSON" \
  '[ "$(INCOGNITA_AGENT_CLI=agy INCOGNITA_AGY_BIN="$t/fake-agy" usage_now 0)" = "60.9 1796717081 38.8 1796220245 agy" ]'
echo "50 1 x seven_day_opus" > "$INCOGNITA_STATE/usage-scoped"
ok "usage_now through with_cli agy: its own cache, Claude's scoped limit untouched" \
  '[ "$(INCOGNITA_AGY_BIN="$t/fake-agy" with_cli agy usage_now 0)" = "60.9 1796717081 38.8 1796220245 agy" ] && grep -q " ok 60.9 " "$INCOGNITA_STATE/usage-last-agy" && [ -s "$INCOGNITA_STATE/usage-scoped" ] && [ "$INCOGNITA_AGENT_CLI" = claude ]'
rm -f "$INCOGNITA_STATE/usage-scoped"
ok "run_no_tty: runs detached and propagates timeout exit code 124" \
  '[ "$(run_no_tty 5 echo ok)" = ok ] && { run_no_tty 1 sleep 10; [ "$?" = 124 ]; }'
# Progress of a paper draft: the label of a result of paper.tex, not a string anywhere (2026-11-25).
git checkout -q -f -B progress "$wbase"; mkdir -p papers/P009-d/notebook
printf '%s\n' '\begin{theorem}\label{thm:main} T. \end{theorem}' '\section{S}\label{sec:s}' > papers/P009-d/paper.tex
echo "Tried lem:new and lem:other: dead end." > papers/P009-d/notebook/NOTEBOOK.md
git add -A; git commit -qm draft; pg0=$(git rev-parse HEAD)
printf '%s\n' '\begin{lemma}' '  A step.\label{lem:new}' '\end{lemma}' '% \begin{lemma}\label{lem:commented}\end{lemma}' '\begin{remark}\label{rem:r}\end{remark}' >> papers/P009-d/paper.tex
git commit -qam round; pg1=$(git rev-parse HEAD)
ok "result_labels: the labels inside theorem, proposition, lemma, corollary only" '[ "$(result_labels "$pg1" P009-d | tr "\n" " ")" = "lem:new thm:main " ]'
ok "result_labels: a label only in the notebook is not a result" '! result_labels "$pg0" P009-d | grep -qx "lem:other"'
git checkout -q -f "$wbase"
d=$(INCOGNITA_DEADLINE=02:45 deadline_epoch)
ok "deadline in the next 24 h" '[ "$d" -gt "$(now)" ] && [ "$d" -le $(( $(now) + 86400 )) ]'

# ---- the night report on GitHub, with the raw events of the night (owner request of 2026-11-19)
gh() {  # fake gh: keeps the body of every comment posted, in order
  local a k
  for a in "$@"; do case "$a" in body=@*)
    k=$(find "$t" -maxdepth 1 -name 'posted.*' | wc -l | tr -d ' ')
    cp "${a#body=@}" "$t/posted.$k"; echo "https://github.com/owner/repo/issues/21#issuecomment-$k"; return 0 ;; esac
  done
  return 0
}
posted_n() { find "$t" -maxdepth 1 -name 'posted.*' | wc -l | tr -d ' '; }
printf '%s\t%s\t%s\t%s\t%s\n' "2026-11-19 22:00:00" task prove P001-x 'ok pr #7 (turns 3, 60s, $1.5)' \
  "2026-11-19 22:01:00" ask-owner prove P001-x "see <!-- here --> and @bob" \
  "2026-11-19 22:02:00" ask-owner prove P001-x "a token sk-ant-oat01-ABCDEFGHIJKLMNOPQRSTUV leaked" > "$NIGHT_DIR/events.tsv"
cp "$NIGHT_DIR/events.tsv" "$t/ev0"; rq=$(printf 'P001-a back-translation whole-paper \\R,\\nabla,%0600d\nP002-b numerical 2026-12-01\n' 7); rq1=${rq%%$'\n'*}
ok "recheck: a line is given twice a night, then the next one; none left, nothing" '[ "$(recheck_next 2 <<< "$rq")" = "$rq1" ] && recheck_asked "$rq1" && [ "$(recheck_next 2 <<< "$rq")" = "$rq1" ] && recheck_asked "$rq1" && [ "$(recheck_next 2 <<< "$rq")" = "${rq#*$'"'\\n'"'}" ] && [ -z "$(recheck_next 0 <<< "$rq")" ]'
rm -f "$NIGHT_DIR/events.tsv"
ok "recheck: no event yet tonight" '[ "$(recheck_next 2 <<< "$rq")" = "$rq1" ] && [ -z "$(recheck_next 2 < /dev/null)" ]'; mv "$t/ev0" "$NIGHT_DIR/events.tsv"
rm -f "$NIGHT_DIR/usage.tsv"
usage_record ok "39 1795399200 74 1795111800 agent"
ok "usage readings are recorded for the night (kind usage)" '[ "$(cut -f2- "$NIGHT_DIR/usage.tsv")" = "$(printf "usage\t-\t-\tok 39 1795399200 74 1795111800 agent")" ]'
printf '# Night report test\n\nBody of the report.\n' > "$t/report.md"
post_night_report 21 0123456789012345678901234567890123456789 "$t/report.md" 2>/dev/null; rc=$?
p0=$(cat "$t/posted.0" 2>/dev/null)
ok "report: one comment, the events appended to it" '[ "$rc" = 0 ] && [ "$(posted_n)" = 1 ] && [[ "$p0" == "<!-- incognita:night-report:0123456789012345678901234567890123456789 -->"*"Body of the report."*"<!-- incognita:events v1 night=test part=1/1 lines=3 -->"* ]]'
ok "report: the events in a collapsed fenced block" '[[ "$p0" == *"<details><summary>Raw events of the night of test"*$'"'"'\n~~~tsv\n'"'"'*$'"'"'2026-11-19 22:00:00\ttask\tprove\tP001-x\tok pr #7'"'"'*$'"'"'\n~~~\n\n</details>'"'"'* ]]'
ok "report: a line that looks like a secret is left out" '[[ "$p0" != *sk-ant* && "$p0" == *"1 line left out"* ]]'
ok "report: event texts cleaned like agent text (<!--, @)" '[[ "$p0" == *"&lt;!-- here"* && "$p0" == *$'"'"'@\xe2\x80\x8bbob'"'"'* ]]'
ok "report: stats.py reads the events back (usage reading included)" '[ "$(python3 -I "$here/stats.py" events-read "$t/posted.0" | cut -f3 | sort | tr "\n" " ")" = "ask-owner task usage " ]'
rm -f "$t"/posted.*
awk 'BEGIN { for (i = 0; i < 400; i++) { printf "2026-11-19 %02d:%02d:%02d\ttask\treview-pr\t%d\tok verdict approve ", int(i / 60) % 24, i % 60, i % 60, i; for (j = 0; j < 30; j++) printf "padding%02d ", j; printf "(turns 1, 10s, $0.1)\n" } }' > "$NIGHT_DIR/events.tsv"
post_night_report 21 0123456789012345678901234567890123456789 "$t/report.md" 2>/dev/null; rc=$?
ok "a long night: the report alone, then the events in comments of their own" '[ "$rc" = 0 ] && [ "$(posted_n)" -ge 3 ] && ! grep -q "incognita:events" "$t/posted.0" && head -n 1 "$t/posted.1" | grep -q "^<!-- incognita:night-events:"'
ok "a long night: every comment within the limit of GitHub" '[ -z "$(find "$t" -maxdepth 1 -name "posted.*" -size +65000c)" ]'
ok "a long night: every event read back, once" '[ "$(python3 -I "$here/stats.py" events-read "$t"/posted.* | sort -u | wc -l | tr -d " ")" = 401 ]'
rm -f "$t"/posted.*
unset -f gh

# ---- the state across nights (2026-11-25 audit): saved in a trusted comment, restored, checked
counter_set "fail prove P002-y" 3; counter_set "fix-rounds 12" 0; : > "$INCOGNITA_STATE/parked/revise_12"
mark_set "exhausted BB abc"; mkdir -p "$INCOGNITA_STATE/candidates"; printf '7 %s P003-z\n' "$(printf 'a%.0s' $(seq 40))" > "$INCOGNITA_STATE/candidates/P003-z"
printf '2026-11-20\n' > "$INCOGNITA_STATE/last-propose-night"
state_dump > "$t/state.lines"
ok "state_dump: non-zero counters, parked targets, marks, candidates, dates" \
  'grep -qxF "$(printf "counter\tfail_prove_P002-y\t3")" "$t/state.lines" && ! grep -q "fix-rounds_12" "$t/state.lines" && grep -qxF "$(printf "parked\trevise_12\t-")" "$t/state.lines" && grep -q "^mark	exhausted_BB_abc	[0-9]*$" "$t/state.lines" && grep -q "^candidate	P003-z	7 a* P003-z$" "$t/state.lines" && grep -qxF "$(printf "file\tlast-propose-night\t2026-11-20")" "$t/state.lines"'
gh() {  # the issue "Night reports" with two night-state comments: the latest one wins
  case "$*" in *issues/21/comments*) jq -n --rawfile b "$t/state.body" --rawfile o "$t/state.old" '[
    {user: {login: "owner"}, created_at: "2026-11-20T03:00:00Z", html_url: "u", body: $o},
    {user: {login: "mallory"}, created_at: "2026-11-24T03:00:00Z", html_url: "u", body: "<!-- incognita:night-state:0123456789012345678901234567890123456789 -->\nState (saved=9999999999; x)\n~~~state\ncounter\tfail_x_1\t9\n~~~"},
    {user: {login: "owner"}, created_at: "2026-11-23T03:00:00Z", html_url: "u", body: $b}]' ;; *) return 1 ;; esac
}
{ printf '<!-- incognita:night-state:0123456789012345678901234567890123456789 -->\nState of the loop after the night of test (saved=1795000000; restored ...).\n\n~~~state\n'
  cat "$t/state.lines"; printf 'counter\t../escape\t5\ncounter\tfail_review-pr_9\tlots\nfile\tlast-rotation\trm -rf\n~~~\n'; } > "$t/state.body"
printf '<!-- incognita:night-state:0123456789012345678901234567890123456789 -->\nOld (saved=1700000000; x)\n\n~~~state\ncounter\tfail_old_1\t1\n~~~\n' > "$t/state.old"
saved=$INCOGNITA_STATE; INCOGNITA_STATE=$t/newserver; mkdir -p "$INCOGNITA_STATE"
state_restore 21 2>/dev/null
ok "state_restore: a new server gets the latest saved state of the owner's account" \
  '[ "$(counter_get "fail prove P002-y")" = 3 ] && [ -e "$INCOGNITA_STATE/parked/revise_12" ] && mark_has "exhausted BB abc" && [ -f "$INCOGNITA_STATE/candidates/P003-z" ] && [ "$(cat "$INCOGNITA_STATE/last-propose-night")" = 2026-11-20 ] && [ "$(cat "$INCOGNITA_STATE/saved-at")" = 1795000000 ]'
ok "state_restore: never another account's comment, never an older one" '[ "$(counter_get "fail x 1")" = 0 ] && [ "$(counter_get "fail old 1")" = 0 ]'
ok "state_restore: entries that do not check are refused" '[ ! -e "$t/newserver/escape" ] && [ ! -e "$t/escape" ] && [ "$(counter_get "fail review-pr 9")" = 0 ] && [ ! -e "$INCOGNITA_STATE/last-rotation" ]'
counter_set "fail prove P002-y" 4
state_restore 21 2>/dev/null
ok "state_restore: a state as recent as the saved one is kept" '[ "$(counter_get "fail prove P002-y")" = 4 ]'
INCOGNITA_STATE=$saved; unset -f gh
# Closing: the pull request first, then its comment and label (a `rejected` comment on an open head
# means the owner reopened it).
gh() { echo "gh $*" >> "$t/gh.calls"; case "$1 $2" in "pr close") return 1 ;; "pr view") echo OPEN ;; esac; return 0; }
sleep() { :; }; : > "$t/gh.calls"
close_rejected 33 0123456789012345678901234567890123456789 "test" 2>/dev/null; rc=$?
ok "close_rejected: a close that fails posts nothing" '[ "$rc" != 0 ] && ! grep -q "issues/33/comments" "$t/gh.calls" && ! grep -q "add-label rejected" "$t/gh.calls"'
gh() { echo "gh $*" >> "$t/gh.calls"; case "$*" in *"/comments"*) echo "https://x/1" ;; esac; return 0; }
: > "$t/gh.calls"; close_set_aside 34 0123456789012345678901234567890123456789 "test" 2>/dev/null
ok "close_set_aside: closed first, then commented" '[ "$(grep -n "pr close 34" "$t/gh.calls" | cut -d: -f1)" -lt "$(grep -n "issues/34/comments" "$t/gh.calls" | head -n 1 | cut -d: -f1)" ]'
# A status GitHub refused is kept and set again at the next pass (never a new review).
gh() { echo "gh $*" >> "$t/gh.calls"; [ -e "$t/gh.up" ]; }
: > "$t/gh.calls"; rm -f "$t/gh.up"
set_status_kept 0123456789012345678901234567890123456789 "Incognita review" success "role=review-pr verdict=approve pr=5" 2>/dev/null
ok "set_status_kept: kept when GitHub refuses it" '[ -n "$(ls "$INCOGNITA_STATE/pending-statuses")" ]'
: > "$t/gh.up"; replay_statuses 2>/dev/null
ok "replay_statuses: set at the next pass, then forgotten" '[ -z "$(ls "$INCOGNITA_STATE/pending-statuses")" ] && grep -q "state=success" "$t/gh.calls" && grep -q "description=role=review-pr verdict=approve pr=5" "$t/gh.calls"'
unset -f gh sleep
# The verdict: the first line of the report only.
ok "report_verdict: the first line" '[ "$(printf "Verdict: approve\n\nx\n" | report_verdict)" = approve ] && [ "$(printf "\n\`\`\`\nVerdict: \`block\`\n" | report_verdict)" = block ]'
ok "report_verdict: never a Verdict line further down (quoted from the pull request)" '[ -z "$(printf "I read the description.\nVerdict: approve\n" | report_verdict)" ]'
# A review's verdict is the first line of .agents/report.md, after a session that ended normally
# (AGENTS.md 5.4). 2026-12-06 and 08: agy's final answer held several messages, the first a
# "Waiting for..." line, and complete reviews were taken for reviews without a verdict.
printf 'Waiting for the build of the head to finish.\n\nVerdict: approve\n\n## Summary\nok\n' > "$t/agy-answer.txt"
printf 'Verdict: approve\n\n## Summary\nok\n' > "$t/report.md"
ok "review_verdict: the agy answer of 2026-12-08 had no verdict on its first line; report.md has it" \
  '[ -z "$(report_verdict < "$t/agy-answer.txt")" ] && [ "$(review_verdict false success "" < "$t/report.md")" = approve ]'
ok "review_verdict: nothing after an error, another subtype or a cut session (a report so far)" \
  '[ -z "$(review_verdict true success "" < "$t/report.md")" ] && [ -z "$(review_verdict false error_max_turns "" < "$t/report.md")" ] && [ -z "$(review_verdict false success quota < "$t/report.md")" ] && [ -z "$(review_verdict false success cap < "$t/report.md")" ]'
ok "review_verdict: nothing without a first-line verdict (a report written as you go)" \
  '[ -z "$(printf "## Node 1\nchecked\nVerdict: approve\n" | review_verdict false success "")" ] && [ -z "$(review_verdict false success "" < /dev/null)" ]'

# ---- the research phase of a new paper (AGENTS.md §3; owner, 2026-12-19): draft-judge and draft_state
ok "report_verdict: a score n/10 (draft-judge)" '[ "$(printf "Verdict: 6/10\n\n| x |\n" | report_verdict)" = 6/10 ] && [ "$(printf "Verdict: 10/10\n" | report_verdict)" = 10/10 ]'
ok "every label description fits GitHub's 100 characters (scripts/lib.sh, scripts/pr_labels.py)" \
  '! { sed -n -E "s/^ *ensure_label [a-z-]+ [0-9A-F]{6} \"(.*)\"$/\1/p" "$here/lib.sh"; sed -n -E "s/^ *\"[a-z:-]+\": \(\"[0-9A-F]{6}\", \"(.*)\"\),?$/\1/p" "$here/pr_labels.py"; } | awk "length > 100 { bad = 1 } END { exit !bad }"'
ok "report_verdict: not a score out of 100, words followed by punctuation" '[ -z "$(printf "Verdict: 7/100\n" | report_verdict)" ] && [ "$(printf "Verdict: 7/10.\n" | report_verdict)" = 7/10 ] && [ "$(printf "Verdict: \`accept\` (see below)\r\n" | report_verdict)" = accept ]'
ok "draft-judge: read-only (a review's time, short near the cap), on the authors' side" \
  'is_role draft-judge && is_review_role draft-judge && short_role draft-judge && [ "$(role_side draft-judge)" = author ] && [ "$(role_side referee-scope)" = reviewer ] && [ "$(role_side write-paper)" = author ]'
H1=1111111111111111111111111111111111111111 H2=2222222222222222222222222222222222222222
jc() {  # kind sha created body...: one trusted comment (the fields trusted_of gives)
  jq -n --arg k "$1" --arg s "$2" --arg c "$3" --arg b "$4" '{kind: $k, sha: $s, created_at: $c, url: "u", body: $b}'
}
cs() { jq -s . ; }
none=$(printf '' | cs)
j5=$( { jc draft-judge "$H1" 2026-12-20T01:00:00Z "$(printf 'Verdict: 5/10\n\nx')"; } | cs)
j7=$( { jc draft-judge "$H1" 2026-12-20T01:00:00Z "$(printf 'Verdict: 7/10\n\nx')"; } | cs)
jround=$( { jc draft-judge "$H2" 2026-12-20T01:00:00Z "$(printf 'Verdict: 3/10\n\nx')"; jc revise-fix "$H1" 2026-12-20T02:00:00Z "$(printf 'Research round: pushed `1111`. New result: `thm:b`.\n\nsummary')"; } | cs)
jnores=$( { jc draft-judge "$H2" 2026-12-20T01:00:00Z "$(printf 'Verdict: 3/10\n\nx')"; jc revise-fix "$H1" 2026-12-20T02:00:00Z "$(printf 'Research round: pushed `1111`.\n\nProgress: `thm:b` (claimed in the summary only)')"; } | cs)
jrebase=$( { jc draft-judge "$H2" 2026-12-20T01:00:00Z "$(printf 'Verdict: 3/10\n\nx')"; jc rebase "$H1" 2026-12-20T02:00:00Z "Rebased"; } | cs)
jpart=$( { jc draft-judge-partial "$H1" 2026-12-20T01:00:00Z "$(printf 'Partial report: ...\n\nx')"; } | cs)
j4=$( { jc draft-judge "$H2" 2026-12-20T01:00:00Z "Verdict: 3/10"; jc draft-judge "$H2" 2026-12-20T02:00:00Z "Verdict: 4/10"
        jc draft-judge "$H2" 2026-12-20T03:00:00Z "Verdict: 4/10"; jc draft-judge "$H1" 2026-12-20T04:00:00Z "Verdict: 5/10"; } | cs)
ok "draft_state: never judged, or a new result since the judgement: judge (a partial report is not a judgement)" \
  '[ "$(draft_state "$none" 0)" = judge ] && [ "$(draft_state "$jround" 0)" = judge ] && [ "$(draft_state "$jpart" 0)" = judge ]'
ok "draft_state: a mechanical rebase since the judgement: not judged again" '[ "$(draft_state "$jrebase" 0)" = "continue 3 1" ]'
ok "draft_state: judged below the threshold: a research round" '[ "$(draft_state "$j5" 0)" = "continue 5 1" ]'
ok "draft_state: judged 7/10: submitted" '[[ "$(draft_state "$j7" 0)" == "submit draft-judge rated its interest 7/10" ]]'
ok "draft_state: INCOGNITA_DRAFT_INTEREST is the threshold" '[[ "$(INCOGNITA_DRAFT_INTEREST=5 draft_state "$j5" 0)" == submit* ]]'
ok "draft_state: the fourth judgement: submitted as it stands" '[[ "$(draft_state "$j4" 0)" == "submit 4 judgements (last: 5/10)" ]]'
ok "draft_state: a round pushed without a new result (the script's first line, not the summary): not judged again" '[ "$(draft_state "$jnores" 0)" = "continue 3 1" ]'
ok "draft_state: a research round without a new result after a judgement: submitted" '[[ "$(draft_state "$jnores" 1)" == "submit a research round"* ]]'
ok "draft_state: a new result not judged yet (a cut round), then a round without one: judged first" '[ "$(draft_state "$jround" 1)" = judge ]'
ok "draft_state: rounds without progress before any judgement do not submit" '[ "$(draft_state "$none" 2)" = judge ]'
ok "draft_state: comments that cannot be read: no answer (not \"never judged\")" '! draft_state "" 0 >/dev/null 2>&1'
# Deterministic verdict enforcement from the referee defect table (including round-1 style accumulation).
enf_v() { local out; out=$(enforce_referee_verdict "$1" "$2" "$3"); printf '%s' "${out%%$'\t'*}"; }
ok "enforce_referee_verdict: fatal raises accept/major to reject; gap/unclear raises accept to major" \
  '[ "$(printf "Verdict: accept\n| SC1.1 | fatal | Novelty | thm:1 | s | d | f |\n" | enf_v referee-scope accept 1)" = reject ] &&
   [ "$(printf "Verdict: major\n| PF1.1 | fatal | Correctness | lem:1 | 2 | d | f |\n" | enf_v referee-proofs major 1)" = reject ] &&
   [ "$(printf "Verdict: accept\n| SC1.1 | unclear | W16 | sec:exp | s | d | f |\n" | enf_v referee-scope accept 1)" = major ] &&
   [ "$(printf "Verdict: reject\n| SC1.1 | style | W6 | sec:a | s | d | f |\n" | enf_v referee-scope reject 1)" = reject ]'
ok "enforce_referee_verdict: style accumulation blocks (6+ style, 5+ W-criteria, or 3+ on one)" \
  '[ "$(printf "Verdict: accept\n| SC1.1 | style | W1 | a | s | d | f |\n| SC1.2 | style | W1 | a | s | d | f |\n| SC1.3 | style | W2 | a | s | d | f |\n| SC1.4 | style | W2 | a | s | d | f |\n| SC1.5 | style | W3 | a | s | d | f |\n| SC1.6 | style | W4 | a | s | d | f |\n" | enf_v referee-scope accept 1)" = major ] &&
   [ "$(printf "Verdict: accept\n| SC1.1 | style | W1 | a | s | d | f |\n| SC1.2 | style | W2 | a | s | d | f |\n| SC1.3 | style | W3 | a | s | d | f |\n| SC1.4 | style | W4 | a | s | d | f |\n| SC1.5 | style | W5 | a | s | d | f |\n" | enf_v referee-scope accept 1)" = major ] &&
   [ "$(printf "Verdict: accept\n| SC1.1 | style | W11 | a | s | d | f |\n| SC1.2 | style | W11 | b | s | d | f |\n| SC1.3 | style | W11 | c | s | d | f |\n" | enf_v referee-scope accept 1)" = major ] &&
   [ "$(printf "Verdict: accept\n| SC1.1 | style | W1 | a | s | d | f |\n| SC1.2 | style | W1 | a | s | d | f |\n| SC1.3 | style | W2 | a | s | d | f |\n| SC1.4 | style | W3 | a | s | d | f |\n| SC1.5 | style | W4 | a | s | d | f |\n" | enf_v referee-scope accept 1)" = accept ]'
ok "enforce_referee_verdict: style accumulation never blocks twice in a pull request, nor for referee-proofs; Previous defects ignored; note emitted even if declared major" \
  '[ "$(printf "Verdict: accept\n| SC2.1 | style | W1 | a | s | d | f |\n| SC2.2 | style | W2 | a | s | d | f |\n| SC2.3 | style | W3 | a | s | d | f |\n| SC2.4 | style | W4 | a | s | d | f |\n| SC2.5 | style | W5 | a | s | d | f |\n| SC2.6 | style | W6 | a | s | d | f |\n" | enf_v referee-scope accept 0)" = accept ] &&
   [ "$(printf "Verdict: accept\n| PF1.1 | style | W1 | a | s | d | f |\n| PF1.2 | style | W1 | a | s | d | f |\n| PF1.3 | style | W1 | a | s | d | f |\n" | enf_v referee-proofs accept 1)" = accept ] &&
   [ "$(printf "Verdict: accept\n| SC2.1 | style | W1 | a | s | d | f |\n\n## Previous defects gap, error and unclear\n| SC1.1 | gap | Novelty | thm:1 | s | fixed | - |\n" | enf_v referee-scope accept 1)" = accept ] &&
   printf "Verdict: major\n| SC1.1 | style | W1 | a | s | d | f |\n| SC1.2 | style | W2 | a | s | d | f |\n| SC1.3 | style | W3 | a | s | d | f |\n| SC1.4 | style | W4 | a | s | d | f |\n| SC1.5 | style | W5 | a | s | d | f |\n" | enforce_referee_verdict referee-scope major 1 | grep -q "style accumulation"'
# A failed audit build of main is cached per commit: not tried again at every pass.
audit_cached() {  # main has a lock and no scripts/build.sh here: the audit build fails
  local r1=0 r2=0
  git checkout -q -f -B auditfail "$wbase"; mkdir -p Statements/P001; echo l > Statements/P001/a.lock
  git add -A; git commit -qm lock; git update-ref refs/remotes/origin/main HEAD
  audit_status > /dev/null 2> "$t/audit1.log" || r1=$?
  audit_status > /dev/null 2> "$t/audit2.log" || r2=$?
  [ "$r1" = 1 ] && [ "$r2" = 1 ] && grep -q "building main" "$t/audit1.log" && ! grep -q "building main" "$t/audit2.log" \
    && [ -f "$INCOGNITA_STATE/audit/$(git rev-parse HEAD).failed" ]
}
ok "audit_status: a failure is cached per commit (no new build at every pass)" 'audit_cached > /dev/null 2>&1'
git checkout -q -f "$wbase"; git update-ref refs/remotes/origin/main "$wbase"

ok "Tau Ceti's rubrics are off by default (owner, 2026-11-20)" 'grep -qxF -- "$(printf ": \"\${INCOGNITA_RUBRICS=}\"")" "$here/lib.sh"'

# ---- scripts/stats.py on fixtures (no network)
ok "stats.py: the fixture test (scripts/test-stats.py)" 'python3 -I "$here/test-stats.py" > "$t/stats.log" 2>&1 || { cat "$t/stats.log"; false; }'

trap_lines() { grep -nE "\| *grep +([^|]* )?(-[a-zA-Z]*q|--quiet)|\| *head [^|)&;]*\| *(grep|gq)" "$@" | grep -vE "^[^:]*:[0-9]+: *#"; }
printf '%s\n' 'x | grep -q a' 'x | grep -F -- a --quiet' 'x | head -1 | gq a' > "$t/traps.sh"
ok "no \`| grep -q\` nor \`| head … | grep\` in the scripts of the loop: gq (scripts/lib.sh)" \
  '[ "$(trap_lines "$t/traps.sh" /dev/null | wc -l)" = 3 ] && cat "$here"/{lib,loop,agent,agent-side,night,start-night}.sh >/dev/null && [ -z "$(trap_lines "$here"/{lib,loop,agent,agent-side,night,start-night}.sh)" ]'

echo "$fails failure(s)"
[ "$fails" = 0 ]
