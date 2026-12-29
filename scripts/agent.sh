#!/usr/bin/env bash
# Run one agent task: one `claude -p` session as the isolated user incognita-agent. See
# agents/README.md ("How a task runs").
#
# Usage: scripts/agent.sh <role> [target]
#   write-paper <Roadmap>          formalize-statements <Paper>     prove <Paper>
#   draft-judge <PR>               referee-scope <PR>               referee-proofs <PR>
#   review-statements <PR>
#   review-pr <PR>                 revise <PR> | revise <Paper>     fix-pr <PR> | fix-pr main
#   bibliographer [<Paper>|-]      garden                           propose-roadmap <Roadmap> | -
#   review-roadmap <PR>             rubric-<name> <PR> (Tau Ceti's rubric <name>, a Lean PR)
#
# Run by the user `lean` in its clone of main (never edited by hand), normally from scripts/loop.sh.
# The loop never runs git or lake inside the agent's clone, and never opens a file the agent wrote
# as itself: inputs go in as a git bundle, outputs come back as files of the agent user, read
# through `sudo -u incognita-agent` (out_read), then are checked here (path whitelist), squashed
# into one commit and pushed with the loop's own GitHub token.
#
# Environment from the loop: INCOGNITA_HEAD (the PR head the task was chosen for), INCOGNITA_TASK_TIMEOUT
# (seconds), INCOGNITA_NOTE (extra situation line for task.md), and the variables of scripts/lib.sh.
# Exit: 0 task done (whatever the outcome; recorded in the state), 1 error, 2 usage,
# 3 the session's CLI is logged out (stop the night; the CLI in state/logged-out), 4 rate limited
# (the CLI blocked until the reset: state/blocked-<cli>, cli_block in scripts/lib.sh),
# 5 the infrastructure failed before the session (not counted against the target), 7 the agent's
# ~/work could not be prepared even after one repair (stop the night).
set -u -o pipefail
umask 022
# shellcheck source=scripts/lib.sh
. "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
die() { log "fatal: $*"; exit 5; }   # before the session: an infrastructure failure

role=${1:-}
target=${2:--}
is_role "$role" || { echo "usage: scripts/agent.sh <role> [target]; roles: $ROLES" >&2; exit 2; }
# The CLI of this session: the one of the role's side (INCOGNITA_CLI_AUTHOR or INCOGNITA_CLI_REVIEWER;
# owner, 2026-12-18). Everything below (is_agy, agent_cli_bin, usage_now) reads it.
INCOGNITA_AGENT_CLI=$(role_cli "$role")
cli_valid "$INCOGNITA_AGENT_CLI" || { echo "unknown CLI $INCOGNITA_AGENT_CLI for $role (claude or agy)" >&2; exit 2; }
init_state || die "cannot create $INCOGNITA_STATE"
owner_login >/dev/null || die "gh is not logged in (gh api user failed)"
DEADLINE=$(deadline_epoch) || exit 2
# Hard requirement: a session never runs without the isolation of D11 (its tools run LaTeX, Python
# and Lean code written by the agent).
if ! is_dry; then
  id -u "$INCOGNITA_AGENT_USER" >/dev/null 2>&1 \
    || die "no user $INCOGNITA_AGENT_USER: run scripts/server/setup-agent-user.sh first"
  [ "$(id -un)" != "$INCOGNITA_AGENT_USER" ] || die "run this as the loop's user, not as $INCOGNITA_AGENT_USER"
  command -v systemd-run >/dev/null || die "systemd-run is missing"
  sudo -n true 2>/dev/null || die "the loop's user needs sudo without password (systemd-run, rsync)"
  [ -d "$INCOGNITA_EXCHANGE/in" ] && [ -d "$INCOGNITA_EXCHANGE/out" ] \
    || die "$INCOGNITA_EXCHANGE/{in,out} missing: run scripts/server/setup-agent-user.sh"
  cli_bin=$(agent_cli_bin)
  [ -x "$cli_bin" ] && [ "$(stat -c %U "$cli_bin" 2>/dev/null)" = root ] \
    || die "no root-owned $cli_bin: run scripts/server/setup-agent-user.sh"
fi

# ---------------------------------------------------------------- parameters of the role
upper=$(printf '%s' "$role" | tr 'a-z-' 'A-Z_')
# The model is its side's (draft-judge: the authors'); the time, a review's for every read-only role.
if [ "$role" = review-statements ]; then
  # The freeze: the statements Lean will hold the paper to (INCOGNITA_MODEL_FREEZE, the reviewers' model).
  model=$INCOGNITA_MODEL_FREEZE
elif [ "$(role_side "$role")" = reviewer ]; then
  model=$INCOGNITA_MODEL_REVIEWER
else
  model=$INCOGNITA_MODEL_AUTHOR
fi
if is_review_role "$role"; then timeout_s=$INCOGNITA_TIMEOUT_REVIEW; else timeout_s=$INCOGNITA_TIMEOUT_WRITE; fi
v=INCOGNITA_MODEL_$upper; [ -n "${!v:-}" ] && model=${!v}
v=INCOGNITA_TIMEOUT_$upper; [ -n "${!v:-}" ] && timeout_s=${!v}
nominal_s=$timeout_s   # the role's own time; a session given less (the deadline is near) is "short"
[ -n "${INCOGNITA_TASK_TIMEOUT:-}" ] && [ "$INCOGNITA_TASK_TIMEOUT" -lt "$timeout_s" ] && timeout_s=$INCOGNITA_TASK_TIMEOUT
if [ "$(role_side "$role")" = reviewer ]; then effort=$INCOGNITA_EFFORT_REVIEWER; else effort=$INCOGNITA_EFFORT_AUTHOR; fi
turns=$INCOGNITA_MAX_TURNS

web="WebSearch,WebFetch"
read_tools="Read,Glob,Grep,$web,Bash(ls:*),Bash(grep:*),Bash(wc:*),Bash(git diff:*),Bash(git log:*),Bash(git show:*),Bash(git status:*)"
lean_tools="Bash(lake build:*),Bash(lake env lean:*),Bash(lake lint:*),Bash(lake exe audit:*),Bash(lake exe mk_all:*),Bash(bash scripts/build.sh:*),Bash(bash scripts/check-build.sh:*),Bash(scripts/build.sh:*),Bash(scripts/check-build.sh:*)"
# LaTeX and Python (numerical experiments) run arbitrary code: acceptable ONLY because every session
# runs as incognita-agent under systemd-run (scripts/lib.sh, run_sandboxed). Never give these tools
# to a session that is not isolated.
exec_tools="Bash(latexmk:*),Bash(pdflatex:*),Bash(bibtex:*),Bash(pdftotext:*),Bash(python3:*)"
write_tools="$read_tools,Edit,Write,$lean_tools,$exec_tools,Bash(git add:*),Bash(git commit:*),Bash(git rm:*),Bash(git mv:*),Bash(mkdir:*)"
rebase_tools="Bash(git rebase origin/main),Bash(git rebase --continue),Bash(git rebase --abort),Bash(git merge-base:*)"
# Reviewers may write files in their sandbox (Write, and Edit to put the verdict line on top of their
# report at the end): only .agents/report.md is ever read back (their report, AGENTS.md 5.4); nothing
# of theirs is committed.
case "$role" in
  # The scope referee compiles the reader build and reads its text (pdftotext); its files are never
  # collected.
  # draft-judge reads the draft as the scope referee does.
  referee-scope|draft-judge) tools="$read_tools,$exec_tools,Write,Edit" ;;
  # Numerical experiments in .agents/scratch/ (a reviewer's files are never collected).
  referee-proofs) tools="$read_tools,$exec_tools,Write,Edit,Bash(mkdir:*)" ;;
  review-statements|review-pr) tools="$read_tools,$lean_tools,Write,Edit" ;;
  # Tau Ceti's rubrics judge from the sources (its reviewers are read-only, without a shell); CI
  # has built the head.
  rubric-*) tools="$read_tools,Write,Edit" ;;
  fix-pr|revise) tools="$write_tools,$rebase_tools" ;;
  *) tools=$write_tools ;;
esac

stamp=$(date +%Y%m%d-%H%M%S)
task="$stamp-$role"
if is_dry; then
  in=$(mktemp -d); out=$(mktemp -d)
else
  in=$INCOGNITA_EXCHANGE/in/$task; out=$INCOGNITA_EXCHANGE/out/$task
fi
tmp=$(mktemp -d)
CAP_WATCH_PID=""
cleanup() {
  [ -n "$CAP_WATCH_PID" ] && kill "$CAP_WATCH_PID" 2>/dev/null
  stop_sandbox
  rm -rf "$tmp"
  if is_dry; then rm -rf "$in" "$out"
  else
    rm -rf "$in" 2>/dev/null
    [[ "$task" =~ ^[0-9]{8}-[0-9]{6}-[a-z-]+$ ]] && sudo -n rm -rf "$INCOGNITA_EXCHANGE/out/$task" 2>/dev/null
    repo_git update-ref -d "refs/incognita/tasks/$task" 2>/dev/null
    repo_git update-ref -d "refs/incognita/bundle/$task-main" 2>/dev/null
    repo_git update-ref -d "refs/incognita/bundle/$task-head" 2>/dev/null
  fi
  return 0
}
trap cleanup EXIT
trap 'log "interrupted"; exit 130' INT TERM

finish() {  # ok|fail|skip <outcome...>: record and exit 0 (4 after a quota cut)
  local kind=$1; shift
  # A session cut by a quota, the weekly cap or the deadline is never a failure of its target (owner;
  # see cut_reason below): `skip quota-cut ...` or `skip deadline-cut ...`.
  if [ -n "${cut_reason:-}" ] && [ "$kind" != ok ]; then
    kind=skip
    case "$cut_reason" in
      quota) set -- quota-cut "$@" ;;
      cap) set -- quota-cut weekly-cap "$@" ;;
      *) set -- deadline-cut "$@" ;;
    esac
  fi
  record_attempt "$role" "$target" "$kind" "$@"
  record_event task "$role" "$target" "$kind $* ${session_info:-}"
  log "== $role $target: $kind $*"
  [ "${quota_cut:-false}" = true ] && exit 4
  exit 0
}
session_info="" cut_reason="" quota_cut=false

# ---------------------------------------------------------------- what the task works on
M=$(sync_main) || die "cannot update the loop's clone of main"
prs_json=$tmp/prs.json
fetch_open_prs > "$prs_json" || die "cannot list the open pull requests (unknown, not empty)"

pr="" H="" branch="" pr_role="" pr_target="" kind="" paper="" roadmap="" base="$M" eff_role=$role
pr_title="" pr_labels="" pr_draft=false
paper_of_ref() {  # ref: the paper directories a PR adds or changes (merge-base(main, ref)..ref)
  repo_git diff --name-only --no-renames "$(repo_git merge-base "$M" "$1")" "$1" -- papers \
    | sed -n -E 's#^papers/([^/]+)/.*#\1#p' | sort -u
}
case "$role:$target" in
  fix-pr:main)
    eff_role=fix-main ;;
  referee-*:*|review-*:*|rubric-*:*|draft-judge:*|fix-pr:*|revise:[0-9]*)
    [[ "$target" =~ ^[0-9]+$ ]] || { echo "$role needs a pull request number" >&2; exit 2; }
    pr=$target
    info=$(ghr pr view "$pr" --json number,title,body,headRefName,headRefOid,isCrossRepository,state,isDraft,labels,author,baseRefName) \
      || die "cannot read pull request #$pr"
    [ "$(jq -r .state <<<"$info")" = OPEN ] || finish skip "not-open"
    [ "$(jq -r .isCrossRepository <<<"$info")" = false ] || finish skip "fork"
    [ "$(jq -r .author.login <<<"$info")" = "$OWNER" ] || finish skip "not-opened-by-the-loop"
    [ "$(jq -r .baseRefName <<<"$info")" = main ] || finish skip "base-not-main"
    branch=$(jq -r .headRefName <<<"$info")
    # owner/*: a paper of the owner (role write-paper) or a presentation revision of an accepted paper
    # (role revise, AGENTS.md 5.6), refereed and revised like an agent's paper (CONTRIBUTING.md).
    case "$branch:$role" in
      agent/*) ;;
      owner/*:referee-scope|owner/*:referee-proofs|owner/*:revise) ;;
      *) finish skip "not-an-agent-branch" ;;
    esac
    H=$(jq -r .headRefOid <<<"$info")
    if [ -n "${INCOGNITA_HEAD:-}" ] && [ "$INCOGNITA_HEAD" != "$H" ]; then finish skip "moved"; fi
    fetch_pr_head "$pr" "$H" || finish skip "head-moved-or-fetch-failed"
    pr_title=$(jq -r .title <<<"$info")
    pr_draft=$(jq -r .isDraft <<<"$info")
    pr_labels=$(jq -r '[.labels[].name] | join(",")' <<<"$info")
    line=$(jq -r '.body // "" | split("\n")[0]' <<<"$info")
    pr_role=$(printf '%s' "$line" | sed -n -E 's/^Role: `([a-z-]+)`\. Target: `([^`]*)`\..*/\1/p')
    pr_target=$(printf '%s' "$line" | sed -n -E 's/^Role: `([a-z-]+)`\. Target: `([^`]*)`\..*/\2/p')
    [ -n "$pr_role" ] || finish skip "no-role-line"
    kind=$(pr_kind "$pr_role")
    [ "$kind" = scripted ] && finish skip "a-scripted-pull-request-of-the-loop"
    case "$role" in
      referee-scope|referee-proofs|revise) [ "$kind" = paper ] || finish skip "not-a-paper-pr" ;;
      draft-judge) [ "$pr_role" = write-paper ] && [ "$pr_draft" = true ] || finish skip "not-a-paper-draft" ;;
      review-statements) [ "$kind" = statements ] || finish skip "not-a-statements-pr" ;;
      review-roadmap) [ "$kind" = roadmap ] || finish skip "not-a-roadmap-pr" ;;
      review-pr) [ "$kind" = generic ] || finish skip "not-a-generic-pr" ;;
      rubric-*)
        is_lean_pr "$pr_role" "$(repo_git merge-base "$M" "$H")" "$H" || finish skip "not-a-lean-pr"
        in_list "${role#rubric-}" "$(rubrics_enabled | tr '\n' ' ')" || finish skip "rubric-not-in-INCOGNITA_RUBRICS" ;;
    esac
    paper=$(paper_of_ref "$H" | head -n 1)
    case "$pr_role" in
      prove|formalize-statements) paper=$(paper_of_num "$(paper_num "$pr_target")") || paper=$pr_target ;;
      revise) [[ "$pr_target" =~ ^P[0-9]+- ]] && paper=$pr_target ;;
      bibliographer) [[ "$pr_target" =~ ^P[0-9]{3}- ]] && paper=$pr_target ;;
    esac
    base=$H
    if [ "$role" = fix-pr ]; then
      case "$pr_role" in
        fix-pr) eff_role=fix-main ;;
        revise) eff_role=revise ;;
        *) eff_role=$pr_role ;;
      esac
    fi
    [ "$role" = revise ] && eff_role=revise
    [ "$kind" = paper ] && [ "$pr_role" = write-paper ] && roadmap=$pr_target
    # A proof PR: Lean already checks the frozen type, so its review is a search for duplicates and
    # unused lemmas (AGENTS.md 6.8), on a cheaper model unless the role's own model is set.
    if [ "$role" = review-pr ] && [ "$pr_role" = prove ] && [ -z "${INCOGNITA_MODEL_REVIEW_PR:-}" ]; then
      model=$INCOGNITA_MODEL_REVIEW_PROOFS
    fi
    ;;
  revise:*)   # a disputed paper on main: a new version in a new PR
    [[ "$target" =~ ^P[0-9]+-[A-Za-z0-9-]+$ ]] || { echo "revise needs a PR number or a paper" >&2; exit 2; }
    paper=$target ;;
  write-paper:*)
    [[ "$target" =~ ^[A-Za-z0-9_-]+$ ]] || { echo "write-paper needs a roadmap" >&2; exit 2; }
    roadmap=$target ;;
  propose-roadmap:*)
    [ "$target" = - ] || [[ "$target" =~ ^[A-Za-z0-9_-]+$ ]] || { echo "propose-roadmap needs a roadmap or -" >&2; exit 2; }
    [ "$target" = - ] || roadmap=$target ;;
  formalize-statements:*|prove:*)
    [[ "$target" =~ ^[A-Za-z0-9_-]+$ ]] || { echo "$role needs a paper" >&2; exit 2; }
    paper=$(paper_of_num "$(paper_num "$target")") || paper=$target ;;
  bibliographer:*)
    # A paper that waits for the bibliographer (its source notes, or its attribution audit).
    if [ "$target" != - ]; then
      [[ "$target" =~ ^P[0-9]{3}-[A-Za-z0-9-]+$ ]] && [ -n "$(ls_main "papers/$target")" ] \
        || { echo "bibliographer needs a paper on main or -" >&2; exit 2; }
      paper=$target
    fi ;;
esac
[ -z "$roadmap" ] && [ -n "$paper" ] && roadmap=$(meta_get "$paper" roadmap)
if [ -z "$roadmap" ] && [ -n "$paper" ] && [ -n "$H" ]; then
  roadmap=$(repo_git show "$H:papers/$paper/META.toml" 2>/dev/null \
    | sed -n -E 's/^roadmap[[:space:]]*=[[:space:]]*"([^"]*)".*/\1/p' | head -n 1)
fi
# A roadmap name goes into paths: only a roadmap directory of main (S4).
if [ -n "$roadmap" ] && ! valid_roadmap "$roadmap"; then
  log "the roadmap \"$(printf '%s' "$roadmap" | one_line 80)\" is not a roadmap of main: ignored"
  case "$role" in write-paper|propose-roadmap) finish skip "not-a-roadmap" ;; esac
  roadmap=""
fi

# The agent's .lake follows main's toolchain and manifest (it may rebuild main: before the context
# files, so that the deadline written in task.md holds).
if ! is_dry; then
  set_activity "prepare $role $target"
  sync_agent_lake || log "warning: the agent's .lake could not be re-synced; the session may rebuild"
fi

# ---------------------------------------------------------------- context files (.agents/)
ctx=$in/agents
if ! is_dry; then
  mkdir -p "$in" || die "cannot create $in (run scripts/server/setup-agent-user.sh)"
fi
mkdir -p "$ctx"
open_prs_md "$prs_json" > "$ctx/open-prs.md"
files="task.md open-prs.md"

meta_lines_at() {  # ref roadmap: "paper<TAB>directions<TAB>kind" of the papers of a roadmap at ref
  local ref=$1 r=$2 p m
  for p in $(repo_git ls-tree --name-only "$ref:papers" 2>/dev/null | grep -E '^P[0-9]+-'); do
    m=$(repo_git show "$ref:papers/$p/META.toml" 2>/dev/null) || continue
    printf '%s\n' "$m" | gq -E "^roadmap[[:space:]]*=[[:space:]]*\"$r\"" || continue
    printf '%s\t%s\t%s\n' "$p" "$(printf '%s\n' "$m" | sed -n -E 's/^directions[[:space:]]*=[[:space:]]*(.*)/\1/p' | head -n 1)" \
      "$(printf '%s\n' "$m" | sed -n -E 's/^kind[[:space:]]*=[[:space:]]*"([a-z]+)".*/\1/p' | head -n 1)"
  done
}

rounds=0 fixes=0
if [ -n "$pr" ]; then
  mb=$(repo_git merge-base "$M" "$H")
  repo_git diff --no-renames "$mb" "$H" | head -c 3000000 > "$ctx/pr.diff"
  { printf '%s\n\n' "$pr_title"; jq -r '.body // ""' <<<"$info"; } > "$ctx/pr.txt"
  files="$files pr.diff pr.txt"
  if comments=$(trusted_comments "$pr"); then
    if [ "$(jq 'length' <<<"$comments")" -gt 0 ]; then
      { echo "# Earlier reports on this pull request (written by the loop's sessions, oldest first)"
        echo
        # The referees judge a paper from scratch: draft-judge's reports are for the authors (AGENTS.md §3).
        jq -r --arg h "$H" --argjson rev "$([ "$(role_side "$role")" = reviewer ] && echo true || echo false)" \
          '.[] | select(($rev and (.kind | startswith("draft-judge"))) | not)
           | "## \(.kind) on `\(.sha[0:12])`\(if .sha == $h then " (the current head)" else "" end), \(.created_at)\n\n\(.body)\n"' <<<"$comments"
      } | head -c 400000 > "$ctx/reports.md"
      files="$files reports.md"
    fi
    # A referee re-checks what changed since its last report (D2): for a paper, its directory only
    # (a rebase on main changes much more).
    if is_review_role "$role"; then
      prev=$(jq -r --arg k "$role" --arg h "$H" '[.[] | select(.kind == $k and .sha != $h)] | last | .sha // empty' <<<"$comments")
      if [ -n "$prev" ] && { repo_git cat-file -e "$prev^{commit}" 2>/dev/null || repo_git fetch -q origin "$prev" 2>/dev/null; }; then
        if [ "$kind" = paper ] && [ -n "$paper" ]; then
          repo_git diff --no-renames "$prev" "$H" -- "papers/$paper/" | head -c 2000000 > "$ctx/revision.diff"
        else
          repo_git diff --no-renames "$prev" "$H" | head -c 2000000 > "$ctx/revision.diff"
        fi
        files="$files revision.diff"
      fi
    fi
  else
    die "cannot read the comments of #$pr"
  fi
  # Rounds since the owner last reopened the pull request (after its last `rejected` comment).
  rounds=$(jq "$SINCE_REJECTED_JQ"' since_rejected | [.[] | select(.kind == "revise")] | length' <<<"$comments")
  fixes=$(jq "$SINCE_REJECTED_JQ"' since_rejected | [.[] | select(.kind == "fix-pr" or .kind == "fix-pr-nochange" or .kind == "revise-fix" or .kind == "revise-fix-nochange")] | length' <<<"$comments")
fi
# A Lean pull request (scripts/lib.sh, is_lean_pr): reviewed by Tau Ceti's rubrics too; its
# description carries Tau Ceti's quality pass (agents/rubrics/README.md).
lean_pr=0
[ -n "$pr" ] && is_lean_pr "$pr_role" "$mb" "$H" && lean_pr=1
# Tau Ceti's pull request template (its "Quality pass:" block and the checks behind it), from main:
# for the writing roles that change Lean, and for the rubric quality-pass.
case "$role" in
  prove|formalize-statements|garden|fix-pr|rubric-quality-pass)
    if repo_git show "$M:agents/rubrics/tauceti/pull_request_template.md" > "$ctx/quality-pass.md" 2>/dev/null; then
      files="$files quality-pass.md"
    else rm -f "$ctx/quality-pass.md"; fi ;;
esac
# The library index (scripts/library-index.py, without compiling): the declarations of Incognita/
# and Statements/ at main and of LMLExplore, LML and Statlib in the loop's .lake/packages, with its
# "Possible duplicates", for the roles that write or review Lean: they search it, then the sources of
# TauCeti and Mathlib, before defining or proving anything general (AGENTS.md section 6.7).
idx=0
case "$role" in
  formalize-statements|review-statements|prove|garden) idx=1 ;;
  review-pr) [ "$lean_pr" = 1 ] && idx=1 ;;
esac
if [ "$idx" = 1 ]; then
  # LMLExplore's newest main too (owner, 2026-11-25: search LMLExplore first, also what a newer pin
  # would bring): its main is fetched into a remote-tracking ref of the package's clone (the
  # checked-out, pinned version is untouched); without network, the index has the pinned one only.
  up=() lx=$INCOGNITA_REPO/.lake/packages/LMLExplore
  if [ -d "$lx/.git" ] && timeout -k 5 60 git -C "$lx" fetch -q --no-tags origin \
      '+refs/heads/main:refs/remotes/incognita-upstream/main' 2>/dev/null; then
    up=(--upstream-lmlexplore "$lx:refs/remotes/incognita-upstream/main")
  fi
  if timeout -k 10 300 python3 -I "$INCOGNITA_SCRIPTS/library-index.py" --repo "$INCOGNITA_REPO" \
      --ref "$M" --packages "$INCOGNITA_REPO/.lake/packages" "${up[@]}" \
      ${INCOGNITA_LIBRARY_INDEX_BYTES:+--max-bytes "$INCOGNITA_LIBRARY_INDEX_BYTES"} \
      --out "$ctx/library-index.md" 2>"$tmp/index.err"; then
    files="$files library-index.md"
    [ -s "$tmp/index.err" ] && log "warning: $(tail -n 1 "$tmp/index.err")"
  else
    rm -f "$ctx/library-index.md"; log "warning: the library index could not be written: $(tail -n 1 "$tmp/index.err")"
  fi
fi
# revise on a paper PR: a revision round answers a referee's `major` on the head (it counts towards
# INCOGNITA_REVISION_ROUNDS, comment kind `revise`); otherwise it is a repair (failed build,
# conflict, incomplete draft: kind `revise-fix`, counted as a fix round). A `reject` on the head
# of a pull request the owner reopened is answered like a `major`.
referee_round=0
if [ "$role" = revise ] && [ -n "$pr" ]; then
  sts=$(statuses_of "$H") || sts=""
  case "$(verdict_in "$sts" "Referee scope" referee-scope) $(verdict_in "$sts" "Referee proofs" referee-proofs)" in
    *major*|*minor*|*reject*) referee_round=1 ;;
  esac
fi
ci_state=""
if [ -n "$H" ]; then
  ci_state=$(jq -r --argjson n "$pr" --arg role "$pr_role" "$CI_JQ"'
    .[] | select(.number == $n) | ci_of($role)' "$prs_json")
  case "$ci_state" in
    FAILURE|TIMED_OUT|STARTUP_FAILURE|ERROR)
      ci_failed_log "$H" | tail -c 150000 > "$ctx/ci-log.txt" && files="$files ci-log.txt" ;;
  esac
elif [ "$eff_role" = fix-main ]; then
  ci_failed_log "$M" | tail -c 150000 > "$ctx/ci-log.txt" && files="$files ci-log.txt"
fi
# closed_prs <label>: "<number> <head>" of the pull requests closed with the label `rejected` or
# `set-aside` (a draft too hard for now, owner 2026-11-23), heads fetched (cached per task). Fails
# when GitHub cannot be read or a head cannot be fetched: the list is then unknown, never empty (an
# item covered would look free; 2026-11-25 audit).
closed_prs() {
  local f=$tmp/closed-$1.txt list n h
  if [ ! -f "$f" ]; then
    list=$(ghr pr list --state closed --label "$1" --limit 200 --json number,headRefOid,isCrossRepository \
      --jq '.[] | select(.isCrossRepository == false) | "\(.number) \(.headRefOid)"') || return 1
    while read -r n h; do
      [ -n "$n" ] || continue
      repo_git cat-file -e "$h^{commit}" 2>/dev/null \
        || { repo_git fetch -q origin "+refs/pull/$n/head:refs/incognita/pr/$n" 2>/dev/null \
             && repo_git cat-file -e "$h^{commit}" 2>/dev/null; } || return 1
      echo "$n $h"
    done <<< "$list" > "$f.part" || return 1
    mv "$f.part" "$f"
  fi
  cat "$f"
}
# rejected_reports <roadmap>: the trusted reports on the rejected papers of the roadmap (D2: their
# D and C items count as covered; writers and scope referees read why they failed).
rejected_reports() {
  local n h c
  closed_prs rejected | while read -r n h; do
    [ -n "$(meta_lines_at "$h" "$1")" ] || continue
    c=$(trusted_comments "$n") || continue
    printf '## Rejected pull request #%s (%s)\n\n' "$n" "$(meta_lines_at "$h" "$1" | cut -f1 | tr '\n' ' ')"
    jq -r '.[] | select(.kind == "referee-scope" or .kind == "referee-proofs" or .kind == "rejected")
      | "### \(.kind) on `\(.sha[0:12])`, \(.created_at)\n\n\(.body)\n"' <<<"$c" | head -c 100000
  done
}
if [ "$role" = write-paper ]; then
  # The pull requests that may serve items, "<open|rejected|set-aside> <number> <head>", heads
  # fetched: for papers.md and for the status of the items (certify.py items --prs, AGENTS.md 4.1).
  # A failed read stops the task: an item taken would look free. It is a failure of the task,
  # counted against the roadmap (INCOGNITA_MAX_FAILS), not of the infrastructure: a head that cannot
  # be fetched may fail at every try, and the loop would retry this task all night (exit 5).
  prs_unreadable() { log "$1"; finish fail prs-unreadable; }
  jq -r '.[] | select(.isCrossRepository == false) | "\(.number) \(.headRefOid)"' "$prs_json" > "$tmp/open.txt" \
    || prs_unreadable "cannot read the open pull requests"
  while read -r n h; do
    fetch_pr_head "$n" "$h" || prs_unreadable "cannot fetch the head of the open pull request #$n"
    echo "open $n $h"
  done < "$tmp/open.txt" > "$tmp/prs.txt"
  for l in rejected set-aside; do
    closed_prs "$l" > "$tmp/closed.txt" || prs_unreadable "cannot read the pull requests closed with the label $l"
    sed "s/^/$l /" "$tmp/closed.txt" >> "$tmp/prs.txt"
  done
  : > "$tmp/taken"
  papers_on_main >> "$tmp/taken"
  pr_papers_md() {  # <state>: the papers of the roadmap at the heads of the pull requests in that state
    awk -v s="$1" '$1 == s { print $2, $3 }' "$tmp/prs.txt" | while read -r n h; do
      repo_git ls-tree --name-only "$h:papers" 2>/dev/null | grep -E '^P[0-9]+-' >> "$tmp/taken"
      meta_lines_at "$h" "$roadmap" | awk -F'\t' -v n="$n" '{print "- #" n " " $1 " (" $3 "): " $2}'
    done
  }
  { echo "# Papers of the roadmap $roadmap and the directions they serve"
    echo
    echo "## On main"
    meta_lines_at origin/main "$roadmap" | awk -F'\t' '{print "- " $1 " (" $3 "): " $2}'
    echo
    echo "## In open pull requests"
    pr_papers_md open
    echo
    echo "## Rejected (closed with the label rejected)"
    echo
    echo "Their D and C items count as covered (no new paper on them unless the owner reopens one)."
    echo "Their F items (known results to formalise), and the items of a rejected \`definitions\` paper,"
    echo "stay open: a new paper on one of them answers the reports of the rejected paper (\`reports.md\`)."
    echo
    pr_papers_md rejected
    echo
    echo "## Set aside (closed with the label set-aside)"
    echo
    echo "Drafts still incomplete after their attempts: the question looked too hard for now. As for a"
    echo "rejected paper, their D and C items count as covered unless the owner reopens the pull request;"
    echo "their F items, and the items of a \`definitions\` draft, stay open."
    echo
    pr_papers_md set-aside
  } > "$ctx/papers.md" 2>/dev/null
  files="$files papers.md"
  # The number of the new paper: one more than every number on main, in open PRs and rejected.
  last=$(awk "$AWK_NUM"' num($0) >= 0 { print num($0) }' "$tmp/taken" | sort -n | tail -n 1)
  paper_number=$(printf 'P%03d' $(( ${last:--1} + 1 )))
fi
# The items of the roadmap (directions, known results, candidate directions) and their status,
# computed by scripts/certify.py items: for writers, from main and the pull requests (AGENTS.md
# 4.1); for proposers, from main.
if { [ "$role" = write-paper ] || [ "$role" = propose-roadmap ]; } && [ -n "$roadmap" ]; then
  if [ "$role" = write-paper ]; then
    from="from main and the pull requests"
    states="open (free), taken (#N: an open pull request serves it), covered (the papers on main that serve it; #N rejected: a rejected paper serves this D or C item; #N set-aside: a set-aside draft serves it)"
    # The writer takes only an item marked open: a failure ends the task, never an items.md without
    # the statuses. certify.py reads only the clone, so a failure is not transient: it counts against
    # the roadmap (INCOGNITA_MAX_FAILS), not as an infrastructure failure the loop would retry. A
    # warning (a META.toml unreadable at a head) is logged.
    if ! certify_py items "$roadmap" --prs "$tmp/prs.txt" > "$tmp/items.txt" 2> "$tmp/items.err"; then
      log "certify.py items $roadmap --prs failed: $(one_line 300 < "$tmp/items.err")"
      finish fail items-failed
    fi
    [ -s "$tmp/items.err" ] && log "certify.py items $roadmap: $(one_line 300 < "$tmp/items.err")"
  else
    from="on main"
    states="open (no paper on main serves it), covered (the papers on main that serve it)"
    certify_py items "$roadmap" > "$tmp/items.txt" 2>&1
  fi
  { echo "# Items of the roadmap $roadmap, $from (computed by scripts/certify.py items)"
    echo
    echo "One line per item: $states, closed (pending owner decision, on hold, closed, or in a proposed extension), dropped (a candidate direction)."
    echo
    sed 's/^/- /' "$tmp/items.txt"
  } > "$ctx/items.md"
  files="$files items.md"
fi
# The items the writer may take, named in task.md (AGENTS.md 4.1; owner, 2026-12-04 and 2026-12-05):
# F0 alone until a paper on main serves it, otherwise every free item of the class D or C drawn
# with probability 1/2 (scripts/certify.py draw, seeded by the task id: reproducible). No item: no
# session; the roadmap is busy (an open pull request takes an item: tried again later) or exhausted
# until its items change (the loop then proposes an extension, §4.2).
item_note=""
if [ "$role" = write-paper ]; then
  drawn=$(certify_py draw "$roadmap" --prs "$tmp/prs.txt" --seed "$task" 2> "$tmp/draw.err") \
    || { log "certify.py draw $roadmap failed: $(one_line 300 < "$tmp/draw.err")"; finish fail draw-failed; }
  [ -s "$tmp/draw.err" ] && log "certify.py draw $roadmap: $(one_line 300 < "$tmp/draw.err")"
  cls=$(sed -n 's/^class //p' <<< "$drawn")
  offered=$(sed -n 's/^offered *//p' <<< "$drawn")
  nd=$(sed -n -E 's/^free D=([0-9]+) C=[0-9]+$/\1/p' <<< "$drawn")
  nc=$(sed -n -E 's/^free D=[0-9]+ C=([0-9]+)$/\1/p' <<< "$drawn")
  how=drawn
  [ "${nd:-0}" = 0 ] || [ "${nc:-0}" = 0 ] && how=only
  case "$cls" in
    busy)
      # Nothing free, but an open pull request takes an item: not exhausted (the item is free again if
      # the pull request closes without serving it, and items-hash would not see it). The attempt
      # counts as one of the roadmap's attempts of the night (night_fails, AGENTS.md 3 and 4.1).
      log "no free item in $roadmap, but an open pull request takes one: no session, not exhausted"
      finish skip busy ;;
    none)
      if is_dry; then log "dry run: no free item in $roadmap: no session (the roadmap would be marked exhausted)"
      elif h=$(certify_py items-hash "$roadmap" 2>/dev/null); then
        mark_set "exhausted $roadmap $h"
        record_event exhausted "$role" "$roadmap" "no free item"
      fi
      finish skip no-free-item ;;
    F0) how="F0 free"
      item_note="Item (AGENTS.md §4.1): the setting paper \`F0\` is free: your paper serves \`F0\`." ;;
    D|C)
      if [ "$how" = drawn ]; then item_note="Item (AGENTS.md §4.1): the script drew the class $cls."
      else item_note="Item (AGENTS.md §4.1): only the class $cls has free items."; fi
      item_note="$item_note Choose one as agents/roles/write-paper.md says (Choose the item): $offered." ;;
    *) log "certify.py draw $roadmap: unreadable output: $(printf '%s' "$drawn" | one_line 300)"
       finish fail draw-failed ;;
  esac
  record_event draw "$role" "$roadmap" "class $cls ($how; free D $nd, C $nc); offered $offered; seed $task"
fi
# The roadmaps, for a proposer: status, domain, KNOWN.md reviewed or not, free items.
if [ "$role" = propose-roadmap ]; then
  { echo "# Roadmaps on main"
    echo
    echo "| Roadmap | Status | Domain | KNOWN.md | Extensions | Free items |"
    echo "|---|---|---|---|---|---|"
    for r in $(ls_main roadmaps); do
      valid_roadmap "$r" || continue
      rm_text=$(show_main "roadmaps/$r/ROADMAP.md") || continue
      st=$(printf '%s\n' "$rm_text" | sed -n -E 's/^\| Status \| \*\*([a-z]+)\*\*.*/\1/p' | head -n 1)
      dom=$(printf '%s\n' "$rm_text" | sed -n -E 's/^\| Domain \| `?([a-z0-9-]+)`?.*/\1/p' | head -n 1)
      kn=$(show_main "roadmaps/$r/KNOWN.md" | sed -n 1p)
      ext=$(ls_main "roadmaps/$r/extensions" | tr '\n' ' ')
      fr=$(certify_py items "$r" --free 2>/dev/null | cut -d' ' -f1 | tr '\n' ' ')
      echo "| $r | ${st:-?} | ${dom:-?} | ${kn:-?} | ${ext:--} | ${fr:-none} |"
    done
    echo
    echo "Domains of the approved roadmaps (a proposal inside one of them is approved after a veto"
    echo "window; a new domain needs the owner's explicit approval): $(for r in $(ls_main roadmaps); do
        roadmap_approved "$r" || continue
        show_main "roadmaps/$r/ROADMAP.md" | sed -n -E 's/^\| Domain \| `?([a-z0-9-]+)`?.*/\1/p' | head -n 1
      done | sort -u | tr '\n' ' ')"
  } > "$ctx/roadmaps.md"
  files="$files roadmaps.md"
fi
if [ "$role" = write-paper ] || [ "$role" = referee-scope ] || [ "$role" = draft-judge ]; then
  if [ -n "$roadmap" ]; then
    # write-paper has read the list already (or stopped); for referee-scope, a list that cannot be
    # read gives no reports of rejected papers, logged.
    if closed_prs rejected > /dev/null; then
      rejected_reports "$roadmap" > "$tmp/rejected.md" 2>/dev/null
    else
      log "warning: the rejected pull requests could not be read: no reports of rejected papers in reports.md"
      : > "$tmp/rejected.md"
    fi
    if [ -s "$tmp/rejected.md" ]; then
      { [ -s "$ctx/reports.md" ] && { cat "$ctx/reports.md"; echo; }
        echo "# Reports on the rejected papers of the roadmap $roadmap"
        echo
        cat "$tmp/rejected.md"
      } | head -c 600000 > "$tmp/reports-all.md"
      mv "$tmp/reports-all.md" "$ctx/reports.md"
      in_list reports.md "$files" || files="$files reports.md"
    fi
  fi
fi
# The bibliographer's paper: the scope referees' reports on the pull request that added it (its
# merge commit on main ends with "(#<n>)").
if [ "$role" = bibliographer ] && [ -n "$paper" ]; then
  merged_pr=$(repo_git log --diff-filter=A --format=%s origin/main -- "papers/$paper/META.toml" | tail -n 1 \
    | sed -n -E 's/.*\(#([0-9]+)\)$/\1/p')
  if [ -n "$merged_pr" ] && c=$(trusted_comments "$merged_pr"); then
    { echo "# Reports of referee-scope on pull request #$merged_pr, which added \`$paper\` (oldest first)"
      echo
      jq -r '.[] | select(.kind == "referee-scope") | "## referee-scope on `\(.sha[0:12])`, \(.created_at)\n\n\(.body)\n"' <<<"$c"
    } | head -c 400000 > "$ctx/reports.md"
    files="$files reports.md"
  fi
fi
# Entries of KNOWN.md kept outside the repository (CONTRIBUTING.md §2): the owner's private file
# $INCOGNITA_PRIVATE_KNOWN/<Roadmap>.md, if any, given to the sessions of that roadmap.
if [ -n "$roadmap" ] && [ -n "${INCOGNITA_PRIVATE_KNOWN:-}" ] && [ -f "$INCOGNITA_PRIVATE_KNOWN/$roadmap.md" ]; then
  head -c 400000 "$INCOGNITA_PRIVATE_KNOWN/$roadmap.md" > "$ctx/known-private.md" && files="$files known-private.md"
fi
# The owner's answers on the issue "Questions for the owner" (L13): the same questions are not
# asked again.
qn=$(ghr issue list --state open --limit 200 --author "$OWNER" --json number,title \
  --jq 'map(select(.title == "Questions for the owner")) | first | .number // empty' 2>/dev/null) || qn=""
if [ -n "$qn" ] && raw=$(ghr api --paginate "repos/$GH_REPO/issues/$qn/comments?per_page=100" 2>/dev/null); then
  owner_answers_md "$raw" | tail -c 200000 > "$ctx/owner-answers.md"
  if [ -s "$ctx/owner-answers.md" ]; then files="$files owner-answers.md"; else rm -f "$ctx/owner-answers.md"; fi
fi

situation=""
add_situation() { situation="$situation- $*
"; }
[ -n "${INCOGNITA_NOTE:-}" ] && add_situation "$INCOGNITA_NOTE"
[ -n "$item_note" ] && add_situation "$item_note"
[ "$role" = write-paper ] && add_situation "Your paper opens in its research phase (AGENTS.md section 3): \`draft-judge\`, an independent judge, will rate the interest of what it proves out of 10. At $INCOGNITA_DRAFT_INTEREST/10 or more it goes straight to the referees; below, research rounds continue it, for at most $INCOGNITA_DRAFT_JUDGEMENTS judgements, and a round without a new result ends the phase. Write the strongest paper you can now: the strong statement of your item first."
case "$ci_state" in FAILURE|TIMED_OUT|STARTUP_FAILURE|ERROR) add_situation "The build failed on the head (check \"Build and check\" of the workflow CI, or \"Compile papers\" of the workflow Papers): see \`ci-log.txt\`." ;; esac
if [ -n "$H" ] && ! is_review_role "$role" && ! repo_git merge-base --is-ancestor "$M" "$H"; then
  add_situation "The branch is behind \`origin/main\`. If it conflicts, or for a Lean change, rebase it: \`git rebase origin/main\`."
fi
case ",$pr_labels," in *,incomplete,*) add_situation "This pull request is a draft labelled \`incomplete\`: an earlier session stopped before the end. Continue its work." ;; esac
if is_review_role "$role" && [ -n "$pr" ] && [ -n "${comments:-}" ] \
    && [ "$(jq --arg k "$role-partial" --arg h "$H" '[.[] | select(.kind == $k and .sha == $h)] | length' <<<"$comments" 2>/dev/null || echo 0)" -gt 0 ]; then
  add_situation "An earlier \`$role\` session on this head stopped before its verdict: its report so far is in \`.agents/reports.md\` (kind \`$role-partial\`; if there are several, the latest is the most complete). Continue from it: do not check again what it covers unless you find it wrong, check the rest, and give the complete report with the verdict, including its findings that still hold. Copy it into \`.agents/report.md\` first, without its first line (\`Partial report: ...\`) and without a \`Verdict:\` line at its top, and extend it there; the verdict line comes last, once your review is complete."
fi
if [ "$role" = revise ] && [ -n "$pr" ]; then
  if [ "$referee_round" = 1 ]; then
    add_situation "Revision round $(( rounds + 1 )) of $INCOGNITA_REVISION_ROUNDS: address the referees' latest reports (\`reports.md\`)."
  elif [ "$pr_draft" = true ] && [[ ",$pr_labels," == *",research,"* ]] && [[ ",$pr_labels," != *",incomplete,"* ]]; then
    add_situation "Research round of a new paper (AGENTS.md section 3), before the referees: the draft-judge reports are in \`reports.md\` (kind \`draft-judge\`)."
  else
    add_situation "Repair of a paper pull request (failed build, conflict with \`main\`, or an incomplete draft), not a revision round: no referee asked for changes on this head."
  fi
fi
# A source correction (AGENTS.md 5.6): the pull request of `revise` that adds to the attribution audit of
# its paper the line "Corrected in version".
audit=catalogue/attribution/${paper%%-*}.md source_correction=0
corrected_lines() { grep -c '^Corrected in version'; }
if [ -n "$pr" ] && [ "$pr_role" = revise ] && [ -n "$paper" ] \
    && [ "$(repo_git show "$H:$audit" 2>/dev/null | corrected_lines)" -gt "$(show_main "$audit" | corrected_lines)" ]; then
  source_correction=1
  add_situation "This pull request makes a **source correction** of the accepted paper \`$paper\` (AGENTS.md section 5.6), asked by its attribution audit \`$audit\`. For it, only what the paper says of its sources changes: no statement, definition nor proof. An erratum, if the pull request also answers one, changes what its entry says. The version on \`main\`: \`git show origin/main:papers/$paper/paper.tex\`."
  case "$role" in
    referee-scope) add_situation "As scope referee: check each correction against the audit and its source, that the audit's findings are all answered (corrected, or the reason given), and that no claim of novelty is left that the audit refutes; novelty and interest are not judged again." ;;
    referee-proofs) add_situation "As proof referee: check on the diff with \`main\` that no statement, definition nor proof changed, except for an erratum (CI compares the statements when there is none, never the proofs)." ;;
  esac
fi
# A presentation revision of an accepted paper (AGENTS.md 5.6): a pull request of the owner (branch
# owner/*, role revise) that rewrites a paper on main as its next version, every node unchanged.
if [ "$source_correction" = 0 ] && [ -n "$pr" ] && [ "$pr_role" = revise ] && [ "${branch#owner/}" != "$branch" ] && [ -n "$paper" ] \
    && [ -n "$(ls_main "papers/$paper")" ]; then
  mv_=$(show_main "papers/$paper/META.toml" | sed -n -E 's/^version[[:space:]]*=[[:space:]]*([0-9]+).*/\1/p' | head -n 1)
  mv_=${mv_:-1}
  add_situation "This pull request is a **presentation revision** of the accepted paper \`$paper\` (AGENTS.md section 5.6): its version $mv_ on \`main\` rewritten for presentation as version $(( mv_ + 1 )). The mathematical content of every node must be unchanged (the same labels, hypotheses and conclusions; no node removed; new nodes only for restated cited results or lemmas that were inline steps). The version on \`main\`: \`git show origin/main:papers/$paper/paper.tex\`."
  case "$role" in
    referee-scope) add_situation "As scope referee: judge the presentation with the eighteen criteria on the reader build, and check against the version on \`main\` that nothing else changed in scope (main results, claims, comparison with prior work, attribution, open questions and their labels); novelty and interest are not judged again." ;;
    referee-proofs) add_situation "As proof referee: check node by node, against the version on \`main\`, that every statement's mathematical content is unchanged, that no node was removed, and that every proof is still complete (your role file, step 7)." ;;
    revise) add_situation "Answer the reports by changes of presentation only: never change the mathematics of a node." ;;
  esac
fi
[ "$role" = fix-pr ] && [ -n "$pr" ] && add_situation "Fix round $(( fixes + 1 )); the pull request was opened by the role \`$pr_role\` (target \`$pr_target\`): keep its purpose, and its paths (AGENTS.md §2, line \`$eff_role\`)."
# Tau Ceti's rubrics and its quality pass (owner, 2026-11-17).
if is_rubric_role "$role"; then
  add_situation "You are the rubric \`${role#rubric-}\` of Tau Ceti's review (one independent session per rubric; the other rubrics, the Incognita review \`$( [ "$kind" = statements ] && echo review-statements || echo review-pr )\` and CI cover the other angles). Runner-verified CI status: the check \"Build and check\" (workflow CI) succeeded on the head \`${H:0:12}\` (the loop schedules reviews only then)."
  [ "$role" = rubric-quality-pass ] && add_situation "The PR template whose \`Quality pass:\` block you check is \`.agents/quality-pass.md\` (Tau Ceti's \`.github/pull_request_template.md\`); the description is \`.agents/pr.txt\` (its section \`## Quality pass\`)."
fi
[ -n "$(rubrics_enabled)" ] && case "$role" in
  prove|formalize-statements)
    add_situation "Your pull request changes Lean: Tau Ceti's rubrics review it after the Incognita review. Run Tau Ceti's quality pass (\`.agents/quality-pass.md\`) over every declaration you add or change, and report it in \`.agents/summary.md\`, section \`## Quality pass\` (AGENTS.md section 1)." ;;
  garden)
    add_situation "If your pull request changes a \`.lean\` file under \`Incognita/\` or \`Statements/\`, Tau Ceti's rubrics review it too: run Tau Ceti's quality pass (\`.agents/quality-pass.md\`) and report it in \`.agents/summary.md\`, section \`## Quality pass\` (AGENTS.md section 1)." ;;
  fix-pr)
    if [ "$lean_pr" = 1 ] || [ "$eff_role" = fix-main ]; then
      add_situation "This is a Lean pull request (Tau Ceti's rubrics review it): run Tau Ceti's quality pass (\`.agents/quality-pass.md\`) again over what you add or change, and write the whole block, as the pull request will stand, in \`.agents/summary.md\`, section \`## Quality pass\`; the script replaces the section \`## Quality pass\` of the description with it$( [ -z "$pr" ] && echo " (here: it goes in the description of the new pull request)")."
    fi ;;
esac
[ "$eff_role" = fix-main ] && [ -z "$pr" ] && add_situation "The build of \`main\` is red (see \`ci-log.txt\`): repair it with the smallest change; a new pull request \"fix main\" is opened."
STATES=""
if [ -n "$paper" ] && { [ "$role" = revise ] || [ "$role" = formalize-statements ]; }; then
  STATES=$(paper_states 2>/dev/null) || log "warning: certify.py states failed: the entries of $paper are not in task.md"
fi
if [ "$role" = revise ] && [ -z "$pr" ]; then
  cur_version=$(show_main "papers/$paper/META.toml" | sed -n -E 's/^version[[:space:]]*=[[:space:]]*([0-9]+).*/\1/p' | head -n 1)
  de=$(state_of "$paper" disputed)
  [ -n "$de" ] && add_situation "The paper \`$paper\` is disputed: write its next version for the errata entries $de (\`papers/$paper/errata.md\`), on a new pull request: \`version = $(( ${cur_version:-1} + 1 ))\` in META.toml."
  dc=$(certify_py depchecks 2>/dev/null | awk -v p="$paper" '$1 == p { printf "%s ", $2 }')
  [ -n "$dc" ] && add_situation "Dependency check (AGENTS.md section 5.6): library papers this paper depends on have a new version since it cited them: $dc. For each, compare the nodes this paper uses (\`depends_on\` in META.toml) with the new version. Not affected: add a line to \`papers/$paper/dependency-checks.md\` and update \`depends_on\` to the new version (paper.tex unchanged, same version). Affected: add an entry \`E<k>\` to \`papers/$paper/errata.md\` and write the next version (\`version = $(( ${cur_version:-1} + 1 ))\`), with the line \`Revised in …\` under it."
fi
# The source correction that the attribution audit asks for (AGENTS.md 5.6), unless it was refused: in the new
# version, or in an open one of the loop that does not have it yet (a session cut before that).
if [ "$role" = revise ] && [ "$source_correction" = 0 ] && { [ -z "$pr" ] || [ "${branch#owner/}" = "$branch" ]; } \
    && [ -n "$(state_of "$paper" sources)" ]; then
  correction_refused "$paper"
  [ $? = 1 ] && add_situation "Source correction (AGENTS.md section 5.6): the attribution audit \`$audit\` finds sources that \`$paper\` does not give, or gives wrongly. Correct them in the next version (\`version = $(( $(show_main "papers/$paper/META.toml" | sed -n -E 's/^version[[:space:]]*=[[:space:]]*([0-9]+).*/\1/p' | head -n 1) + 1 ))\` in META.toml; the same version and pull request as for an erratum or a dependency check), as step 6 of your role file says, and add the line \`Corrected in version <k>: …\` to the audit."
fi
if [ "$role" = write-paper ] || [ "$role" = revise ]; then
  add_situation "Before compiling, \`python3 scripts/certify.py bib\` writes \`papers/library.bib\` (generated, never committed: the keys \`INC-P<nnn>\` of the library); compile both builds, the reader's and the blueprint (AGENTS.md section 5.2); before the last commit, \`python3 scripts/certify.py check --base origin/main\` (it also checks what never appears in a new or changed \`paper.tex\`, and its \`DOSSIER.md\`)."
fi
if [ "$role" = write-paper ]; then
  add_situation "A new paper has \`version = 1\` and lists in \`depends_on\` the results of library papers it uses (each cited as \`\\cite[...]{INC-P<nnn>}\`)."
fi
if [ "$role" = bibliographer ] && [ -n "$paper" ]; then
  add_situation "The paper \`$paper\` waits for you: its source notes (an external paper), or its attribution audit (a verified internal paper)$( in_list reports.md "$files" && echo "; the scope referees' reports on it are in \`reports.md\` (read them only at step 3.4)")."
fi
if [ "$role" = formalize-statements ] && [ -n "$paper" ]; then
  fe=$(state_of "$paper" to-freeze)
  if [ -n "$fe" ]; then
    add_situation "Entries to resolve: $fe (\`papers/$paper/errata.md\` revised in a new version, or \`statement-corrections.md\`): freeze the corrected or missing statements under new names and add the \`Resolved by\` lines (AGENTS.md §6.6)."
  fi
  if [ -n "$(locks_of "$paper")" ]; then   # also with entries to resolve: one must not hide the other
    # The results still without a frozen statement (owner, 2026-12-01: Lean-verified means the whole
    # paper), from scripts/certify.py states on main. Its list is by result: "only those" made the
    # agents leave out the missing items of the other results (P001, P007; owner, 2026-12-23).
    um=$(state_of "$paper" missing)
    if [ -n "$um" ]; then
      add_situation "The paper already has frozen statements. Freeze the results that have none yet: $um. Do not freeze again what is frozen; but a claim of a result that no frozen statement says (an item, a sentence \"Hence...\") is frozen too, or gets its entry \`SC<n>\` if it does not fit in this pull request (AGENTS.md §6.1, §6.6 (a) and §9: the paper is Lean-verified only when every claim is frozen and proved)."
    elif [ -z "$fe" ]; then
      add_situation "The paper already has frozen statements: freeze only what is missing."
    fi
  fi
fi
if [ "$role" = prove ] || [ "$role" = formalize-statements ]; then
  st=$(audit_status 2>/dev/null | awk -v n="$(paper_num "$paper")" "$AWK_NUM"' num($1) == n + 0')
  [ -n "$st" ] && add_situation "Frozen statements of this paper (\`lake exe audit --status\` on main):
$(printf '%s\n' "$st" | sed 's/^/  - /')"
fi
in_list owner-answers.md "$files" && add_situation "The owner's answers to earlier questions are in \`owner-answers.md\`: never ask again what is answered there."
[ -n "$situation" ] || situation="- Nothing special.
"
if is_review_role "$role"; then
  case "$role" in
    referee-*) vline='Verdict: <accept|major|reject>' ;;
    rubric-*) vline='Verdict: <approve|request_changes|block>' ;;
    draft-judge) vline='Verdict: <n>/10' ;;   # n: the interest score, 1 to 10 (agents/roles/draft-judge.md)
    *) vline='Verdict: <approve|request_changes|reject>' ;;
  esac
  stat_note="sets the commit status of the head \`${H:0:12}\` from its verdict"
  [ "$role" = draft-judge ] && stat_note="gives its score to the loop, which decides whether the draft goes to the referees (no commit status)"
  vrule=""
  case "$role" in referee-*) vrule="
- The verdict is computed from your defect table: \`reject\` if any \`fatal\`, \`major\` if any \`gap\`, \`error\` or \`unclear\` (or, for \`referee-scope\`, once per pull request, style accumulation: 6+ \`style\` defects, 5+ W1–W18 criteria, or 3+ on one criterion), otherwise \`accept\`. The script checks the defect table and raises the verdict if needed." ;; esac
  scratch=""
  [ "$role" = referee-proofs ] && scratch=" (numerical experiments only in \`.agents/scratch/\`, never collected)"
  contract="- You change no file of the repository and make no commit$scratch.
- **Your report is the file \`.agents/report.md\`** (not in the repository; AGENTS.md 5.4): the script posts it on pull request #$pr as a comment and $stat_note. Your final answer is never read.
- Write it as you go: after each node, section or check, add what you checked and what you found. The session is stopped at its deadline; then the script posts the file as a partial report (no verdict) and the next \`$role\` session on this head continues from it.
- When your review is complete, make the file your final report (remove the notes and defects that no longer hold: the script reads its defect table), and only then make its first line exactly \`$vline\`; the script reads that first line only (a \`Verdict:\` line further down is never read), and only when the session ended normally.$vrule
- A question only the owner can answer goes on its own line of the report, starting with \`Ask-owner: \`; the script forwards it."
else
  contract="- Commit your work on the current branch (\`incognita-task\`). You cannot push: the script pushes.
- The script pushes your commits as ONE commit (their sum): what a commit adds and a later one removes is never published.
- Then write \`.agents/summary.md\` (not committed): it becomes $( [ -n "$pr" ] && echo "the comment of this round on the pull request" || echo "the description of the new pull request" ).
- The script refuses the whole result if a commit changes a path your role may not change (see AGENTS.md;
  human-owned paths, dot-files, \`CLAUDE*.md\`/\`AGENTS*.md\`/\`GEMINI*.md\`, symbolic links, files over 1 MB, a frozen
  statement that is not an addition, generated files such as \`papers/library.bib\`), and keeps nothing that is not committed."
fi
# The session ends at task_end: the role's timeout from now, and never later than 2 minutes before
# the deadline; the preparation below eats into it, so that task.md stays true.
task_end=$(( $(now) + timeout_s ))
# short_budget: the session has less than its role's own timeout (the night's deadline is near): if
# it runs out of time, the deadline cut it (cut_reason, below), and no draft round without progress
# is counted.
short_budget=false
[ "$timeout_s" -lt "$nominal_s" ] && short_budget=true
[ "$DEADLINE" != 0 ] && [ "$task_end" -gt $(( DEADLINE - 120 )) ] && { task_end=$(( DEADLINE - 120 )); short_budget=true; }
end_local=$(date -d "@$task_end" '+%H:%M' 2>/dev/null || echo "?")
{
  echo "# Task (written by scripts/agent.sh)"
  echo
  echo "- Role: \`$role\`"
  echo "- Target: \`$target\`"
  [ -n "$pr" ] && echo "- Pull request: #$pr, head \`$H\` (branch \`$branch\`), opened by the role \`$pr_role\` for \`$pr_target\`"
  [ -n "$paper" ] && echo "- Paper: \`$paper\` (\`papers/$paper/\`, Lean prefix \`$(printf '%s' "$paper" | sed -E 's/^(P[0-9]+).*/\1/')\`)"
  [ -n "${paper_number:-}" ] && echo "- Paper: \`$paper_number\`, a new directory \`papers/$paper_number-<slug>/\` (choose the slug; Lean prefix \`$paper_number\`)"
  [ -n "$roadmap" ] && echo "- Roadmap: \`$roadmap\` (\`roadmaps/$roadmap/ROADMAP.md\`; KNOWN.md: \`roadmaps/$roadmap/KNOWN.md\`$( [ -f "$ctx/known-private.md" ] && echo ", and the private entries in \`.agents/known-private.md\`"))"
  echo "- Base of your branch: \`$base\`; \`origin/main\` is \`$M\`"
  echo "- Deadline for this task: $end_local (server time), about $(( (task_end - $(now)) / 60 )) minutes from the start; the session is stopped then."
  echo "- Model: \`$model\`, effort \`$effort\`, at most $turns turns"
  echo "- Context files in \`.agents/\`: $(for f in $files; do printf '`%s` ' "$f"; done)"
  echo
  echo "## Situation"
  printf '%s' "$situation"
  echo
  echo "## Output (enforced by the script)"
  echo "$contract"
} > "$ctx/task.md"

# ---------------------------------------------------------------- prompt
prompt=$in/prompt.md
if is_rubric_role "$role"; then
  # Tau Ceti's prompt (rubrics/README.md): the shared protocol, then the pull request, then the angle
  # last; Incognita's adaptations right after the protocol; for `naming`, Mathlib's naming conventions
  # after the angle, as in Tau Ceti. All from main, verbatim (agents/rubrics/README.md).
  rn=${role#rubric-}
  rd=agents/rubrics/tauceti
  ref=/dev/null
  [ "$rn" = naming ] && ref=$tmp/rubric-ref.md
  if repo_git show "$M:$rd/_common.md" > "$tmp/rubric-common.md" 2>/dev/null \
      && repo_git show "$M:agents/rubrics/_incognita.md" > "$tmp/rubric-incognita.md" 2>/dev/null \
      && repo_git show "$M:$rd/$rn.md" > "$tmp/rubric-angle.md" 2>/dev/null \
      && { [ "$rn" != naming ] || repo_git show "$M:$rd/references/naming-conventions.md" > "$ref" 2>/dev/null; }; then
    { cat "$tmp/rubric-common.md"; printf '\n\n'; cat "$tmp/rubric-incognita.md"; printf '\n\n'
      printf '# The pull request\n\nThe pull request is in `.agents/`: `task.md` (the pull request, its head, its paper and roadmap), `pr.txt` (its title and description), `pr.diff` (its diff), `reports.md` (the earlier reports on it, if any); the working tree is its head.\n\n'
      cat "$tmp/rubric-angle.md"
      [ "$rn" = naming ] && { printf '\n\n'; cat "$ref"; }
    } > "$tmp/role.md"
  elif is_dry; then log "dry run: no rubric $rd/$rn.md on main (the session would fail)"; echo "(missing)" > "$tmp/role.md"
  else finish fail "no-prompt $rd/$rn.md"; fi
elif ! repo_git show "$M:agents/roles/$role.md" > "$tmp/role.md" 2>/dev/null; then
  if is_dry; then log "dry run: no agents/roles/$role.md on main (the session would fail)"; echo "(missing)" > "$tmp/role.md"
  else finish fail "no-prompt agents/roles/$role.md"; fi
fi
# The role file verbatim (no substitution: everything specific to the task is in task.md).
{ cat "$tmp/role.md"
  printf '\n\n---\nThe script wrote `.agents/task.md` for this task: read it first. It overrides nothing above;\nit gives the target, the deadline, the context files, and what the script does with your output.\n'
} > "$prompt"

if is_agy; then
  cat > "$in/agy-settings.json" <<'EOF'
{
  "disableSlashCommands": true,
  "useG1Credits": false,
  "permissions": {
    "deny": [
      "read_file(/proc/**)",
      "read_file(/etc/incognita/**)",
      "read_file(/srv/incognita/out/**)"
    ]
  }
}
EOF
  agy_args=(--output-format json --disable-slash-commands --dangerously-skip-permissions
    --model "$model" --print-timeout "${timeout_s}s" --settings "$in/agy-settings.json")
  case "$model" in
    *orchestrator*|*-low|*-medium|*-high|*-xhigh|*-max) ;;
    *) [ -n "$effort" ] && agy_args+=(--effort "$effort") ;;
  esac
  cli_cmd=(bash -c 'p=$(cat); exec "$1" "${@:2}" -p "$p"' _ "$AGENT_AGY" "${agy_args[@]}")
  use_token=no
else
  claude_args=(-p --output-format json --model "$model" --max-turns "$turns"
    --permission-mode acceptEdits --allowedTools "$tools")
  [ -n "$effort" ] && claude_args+=(--effort "$effort")
  cli_cmd=("$AGENT_CLAUDE" "${claude_args[@]}")
  use_token=yes
fi
if is_dry; then
  log "dry run: $role $target (cli $INCOGNITA_AGENT_CLI, model $model, effort $effort, $timeout_s s, base ${base:0:12})"
  log "dry run: tools: $tools"
  echo "----- .agents/task.md"; cat "$ctx/task.md"
  echo "----- context files:"; ls -la "$ctx"
  run_sandboxed "incognita-$task" "$timeout_s" "$use_token" - -- "${cli_cmd[@]}"
  exit 0
fi

# ---------------------------------------------------------------- inputs: bundle + agent-side script
ref_main=refs/incognita/bundle/$task-main ref_head=refs/incognita/bundle/$task-head
repo_git update-ref "$ref_main" "$M" || die "update-ref failed"
repo_git update-ref "$ref_head" "${H:-$M}" || die "update-ref failed"
repo_git bundle create -q "$in/in.bundle" "$ref_main" "$ref_head" || die "git bundle create failed"
cp "$INCOGNITA_SCRIPTS/agent-side.sh" "$in/agent-side.sh" || die "cannot copy agent-side.sh"
chmod -R a+rX,go-w "$in"
# The agent's ~/work: no process of the agent left, .lake from the loop's (trusted) one, then a new
# repository from the bundle (agent-side.sh prepare); nothing of an earlier session survives. A
# failed preparation repairs the agent's home once; if it still fails, the night stops (exit 7).
rc=0; prepare_agent_work "$in" "$base" "$ref_main" "$ref_head" "$tmp/prep.log" || rc=$?
case "$rc" in
  0) ;;
  5) die "a process of $INCOGNITA_AGENT_USER still runs: no preparation" ;;
  *) log "the agent's ~/work could not be prepared, even after a repair:"; tail -n 20 "$tmp/prep.log" >&2
     record_attempt "$role" "$target" skip agent-work-broken
     exit 7 ;;
esac
if is_agy; then
  install_agent_agy_auth || die "cannot install agy auth in $INCOGNITA_AGENT_HOME/.gemini"
fi
# What is left of the announced time (task.md), after the preparation.
timeout_s=$(( task_end - $(now) ))
if [ "$timeout_s" -lt 300 ]; then
  log "less than 5 minutes left after the preparation: no session"
  exit 5
fi

# ---------------------------------------------------------------- the session
set_activity "$role $target ($INCOGNITA_AGENT_CLI, until $end_local)"
log "== session: $role $target, model $model, ${timeout_s}s${pr:+, PR #$pr head ${H:0:12}}"
t0=$(now)
# In the background, then `wait`: a TERM (night.sh stopping) runs our trap at once, which stops the
# unit (stop_sandbox), instead of waiting for the end of the session. Both outputs are capped (and
# drained beyond the cap, so that the session never gets a broken pipe).
SANDBOX_UNIT="incognita-$task"
{ run_sandboxed "incognita-$task" "$timeout_s" "$use_token" - -- "${cli_cmd[@]}" \
    < "$prompt" 2> >(head -c 2000000 > "$tmp/session.err"; cat > /dev/null; : > "$tmp/err.done")
  echo $? > "$tmp/rc"
} | { head -c 8000000 > "$tmp/result.json"; cat > /dev/null; } &
session_pid=$!
# The weekly cap during the session (a task may last hours): a reading every INCOGNITA_CAP_WATCH
# seconds; at the cap the unit is stopped, and the session ends as a stopped one (its commits are
# kept as an `incomplete` draft); then the loop sees the cap and ends the night.
if [ -n "$INCOGNITA_WEEKLY_CAP" ] && [ "${INCOGNITA_CAP_WATCH:-0}" -gt 0 ]; then
  ( while sleep "$INCOGNITA_CAP_WATCH"; do
      u=$(usage_now 0) || continue
      read -r w _ <<< "$u"
      if [ "$(cap_decision "$w" "$INCOGNITA_WEEKLY_CAP")" = stop ]; then
        log "weekly usage $w % reached the cap ($INCOGNITA_WEEKLY_CAP %) during the session: stopping it"
        : > "$tmp/cap-stop"
        sudo -n systemctl stop "incognita-$task.service" >/dev/null 2>&1
        exit 0
      fi
    done ) &
  CAP_WATCH_PID=$!
fi
wait "$session_pid"
[ -n "$CAP_WATCH_PID" ] && { kill "$CAP_WATCH_PID" 2>/dev/null; wait "$CAP_WATCH_PID" 2>/dev/null; CAP_WATCH_PID=""; }
SANDBOX_UNIT=""
for _ in $(seq 1 20); do [ -e "$tmp/err.done" ] && break; sleep 0.5; done
rc=$(cat "$tmp/rc" 2>/dev/null || echo 1)
elapsed=$(( $(now) - t0 ))
counter_inc tasks-total >/dev/null

# The model of the session in its task event, for scripts/stats.py (owner request of 2026-11-19):
# "(turns N, Ss, $C, model M, rev R)", one word whatever INCOGNITA_MODEL_* holds. For agy, include
# the reasoning effort suffix (e.g. gemini-4-neon-high) so effort levels stay separate in stats.py,
# and read agy's transcript even when a session was cut by timeout or quota.
model_tag=${model//[^A-Za-z0-9._:-]/}; model_tag=${model_tag:-unknown}
if is_agy && [ -n "$effort" ]; then
  case "$model_tag" in
    *orchestrator*|*-low|*-medium|*-high|*-xhigh|*-max) ;;
    *) model_tag="$model_tag-$effort" ;;
  esac
fi
rev_tag=""
[ -n "${M:-}" ] && rev_tag=", rev ${M:0:12}"
agy_turns="" agy_tok=""
if is_agy && ! is_dry; then
  # agy reports no cost, and its num_turns counts the prompt only: the steps and tokens of the session
  # come from agy's own transcripts (owner request of 2026-12-01, so that scripts/stats.py computes
  # API-equivalent costs and never counts Gemini sessions as free). Read before branching on JSON so
  # sessions cut by timeout or quota keep their token counts too.
  agy_use=$(cd / && "${AGENT_READ[@]}" find "$INCOGNITA_AGENT_HOME/.gemini/antigravity-cli/brain" -type f \
      -path '*/.system_generated/logs/transcript.jsonl' -newermt "@$t0" -exec cat -- {} + 2>/dev/null \
    | jq -R -r -n '[inputs | fromjson? | select(type == "object" and .type == "PLANNER_RESPONSE")]
        | if length == 0 then empty else
            "\(length) \([.[].input_tokens | numbers | floor] | add // 0) \([.[].cache_read_tokens | numbers | floor] | add // 0) \([.[].output_tokens | numbers | floor] | add // 0)"
          end' 2>/dev/null)
  if [[ "$agy_use" =~ ^([0-9]+)\ ([0-9]+)\ ([0-9]+)\ ([0-9]+)$ ]]; then
    agy_turns=${BASH_REMATCH[1]}
    agy_tok=", tokens in ${BASH_REMATCH[2]} cached ${BASH_REMATCH[3]} out ${BASH_REMATCH[4]}"
  fi
fi
if is_agy && jq -e 'type == "object" and has("status")' "$tmp/result.json" >/dev/null 2>&1; then
  agy_status=$(jq -r '.status // "ERROR"' "$tmp/result.json")
  if [ "$agy_status" = SUCCESS ]; then
    is_error=false subtype=success
    jq -r '.response // ""' "$tmp/result.json" > "$tmp/result.txt"
  else
    is_error=true subtype=$(printf '%s' "$agy_status" | tr 'A-Z' 'a-z')
    jq -r 'if (.error // "") != "" then .error else (.response // "") end' "$tmp/result.json" > "$tmp/result.txt"
  fi
  [ -n "$agy_turns" ] || agy_turns=$(jq -r '.num_turns // "?"' "$tmp/result.json")
  session_info="(turns $agy_turns, ${elapsed}s, \$?, model $model_tag$agy_tok$rev_tag)"
elif ! is_agy && jq -e 'type == "object"' "$tmp/result.json" >/dev/null 2>&1; then
  is_error=$(jq -r '.is_error // false' "$tmp/result.json")
  subtype=$(jq -r '.subtype // "unknown"' "$tmp/result.json")
  jq -r '.result // ""' "$tmp/result.json" > "$tmp/result.txt"
  session_info="(turns $(jq -r '.num_turns // "?"' "$tmp/result.json"), ${elapsed}s, \$$(jq -r '.total_cost_usd // "?"' "$tmp/result.json"), model $model_tag$rev_tag)"
else
  is_error=true subtype=no-json
  [ "$elapsed" -ge $(( timeout_s - 30 )) ] && subtype=timeout
  [ -e "$tmp/cap-stop" ] && subtype=weekly-cap
  : > "$tmp/result.txt"
  session_info="(exit $rc, ${elapsed}s, model $model_tag$agy_tok$rev_tag)"
fi
log "session ended: is_error=$is_error subtype=$subtype $session_info"
sturns=$(jq -r '.num_turns // 0' "$tmp/result.json" 2>/dev/null || echo 0)
[[ "$sturns" =~ ^[0-9]+$ ]] || sturns=0
refused_at_start=false
[ "$is_error" = true ] && [ "$sturns" -le 1 ] && [ "$elapsed" -lt 60 ] && refused_at_start=true
# Limits and logouts are read from the CLI's standard error and its own error message only, never
# from the agent's words (session_error_text, scripts/lib.sh).
errtext=$(session_error_text "$tmp/result.txt" "$tmp/session.err" "$is_error" "$refused_at_start")

# cut_reason: the session was cut, not failed (owner: a cut is never a failure of its target): no
# failed attempt, no repair round, no review without a verdict, no draft round without progress is
# counted. `quota`: a quota stopped it or refused it (five-hour window, weekly or scoped limit, rate
# limit; the loop waits for the reset: exit 4); `cap`: the watcher of INCOGNITA_WEEKLY_CAP stopped it
# (the loop then ends the night); `deadline`: it ran out of time with less than its role's own
# timeout (the night's deadline was near). The commits of a cut session are still kept (an
# `incomplete` draft). (2026-11-15: such sessions ended in 1 s with a text the old pattern missed;
# they were counted as failures, and the loop stayed idle for four hours with quota left.)
quota_cut=false
[ -e "$tmp/cap-stop" ] && cut_reason=cap
if [ "$is_error" = true ] && [ -z "$cut_reason" ]; then
  log "session error text: $(printf '%s' "$errtext" | one_line 300)"
  if printf '%s' "$errtext" | gq -iE "$LOGOUT_RE"; then
    record_event stop "$role" "$target" "$INCOGNITA_AGENT_CLI logged out"
    printf '%s\n' "$INCOGNITA_AGENT_CLI" > "$INCOGNITA_STATE/logged-out"   # read by loop.sh and night.sh
    if is_agy; then
      log "Antigravity CLI (agy) is logged out: run \`agy\` as the loop user to sign in again"
    else
      log "Claude is logged out (or the token in $INCOGNITA_AGENT_ENV is invalid)"
    fi
    record_attempt "$role" "$target" skip logged-out
    exit 3
  fi
  limited=false reset=""
  if printf '%s' "$errtext" | gq -iE "$LIMIT_RE"; then
    limited=true reset=$(limit_reset "$errtext")
  elif [ "$refused_at_start" = true ]; then
    # Refused at the start without a recognised message: a scoped limit at 100 % (one model's weekly
    # limit, usage_scoped) is a limit; otherwise the first refusal in a row waits 10 min, and from
    # the second the refusal is a failure (an invalid model or option would loop all night).
    usage_now 0 >/dev/null 2>&1
    if ! is_agy && read -r sp srs sn 2>/dev/null < "$INCOGNITA_STATE/usage-scoped" && [[ "$sp" =~ ^[0-9.]+$ ]] \
        && awk -v s="$sp" 'BEGIN { exit !(s + 0 >= 100) }'; then
      limited=true
      [[ "$srs" =~ ^[0-9]+$ ]] && reset=$srs
      log "refused at the start: the scoped limit $sn is at $sp %"
    elif [ "$(counter_inc "refused-start $INCOGNITA_AGENT_CLI")" -lt 2 ]; then
      limited=true reset=$(( $(now) + 600 ))
    else
      log "refused at the start again, without a recognised limit (an invalid model or option?): counted as a failure"
      record_event refused-start "$role" "$target" "$(printf '%s' "$errtext" | one_line 300)"
      finish fail "refused-at-start ($(counter_get "refused-start $INCOGNITA_AGENT_CLI") in a row, $subtype)"
    fi
  fi
  if [ "$limited" = true ]; then
    [ -n "$reset" ] || reset=$(( $(now) + 1800 ))
    [ "$reset" -gt $(( $(now) + INCOGNITA_RESET_MAX )) ] && reset=$(( $(now) + INCOGNITA_RESET_MAX ))
    cli_block "$INCOGNITA_AGENT_CLI" "$reset" "rate limit"
    record_event quota "$role" "$target" "rate limited until $(date -d "@$reset" '+%H:%M') ($INCOGNITA_AGENT_CLI)"
    log "rate limited until $(date -d "@$reset" '+%F %T'): no task of $INCOGNITA_AGENT_CLI starts before"
    quota_cut=true cut_reason=quota
    if [ "$refused_at_start" = true ]; then
      record_attempt "$role" "$target" skip rate-limited
      exit 4
    fi
  fi
fi
[ "$refused_at_start" = true ] || counter_set "refused-start $INCOGNITA_AGENT_CLI" 0
# Out of time with less than the role's own timeout: the deadline cut it (not a failure; see above).
[ -z "$cut_reason" ] && [ "$subtype" = timeout ] && [ "$short_budget" = true ] && cut_reason=deadline
# A repair of a paper pull request's failed build (not a referee's round): counted, in a row, for
# INCOGNITA_PAPER_BUILD_REPAIRS (the loop resets it when the build is green; scripts/loop.sh).
if [ -z "$cut_reason" ] && [ "$role" = revise ] && [ -n "$pr" ] && [ "$referee_round" != 1 ]; then
  case "$ci_state" in FAILURE|TIMED_OUT|STARTUP_FAILURE|ERROR) counter_inc "build-repairs $pr" >/dev/null ;; esac
fi

# forward_questions <file> <origin> <sha>: the lines "Ask-owner: ..." of a report or summary go to the
# pinned issue "Questions for the owner" (AGENTS.md §1, §5.4).
forward_questions() {
  grep -qE '^(- )?Ask-owner:' "$1" 2>/dev/null || return 0
  local q
  q=$(pinned_issue "Questions for the owner") || return 1
  { printf 'From %s (`%s` on `%s`):\n\n' "$2" "$role" "${3:0:12}"
    grep -E '^(- )?Ask-owner:' "$1" | sed -E 's/^- //' | sanitize 20000; } > "$tmp/ask.md"
  post_comment "$q" ask-owner "$3" "$tmp/ask.md" >/dev/null
  record_event ask-owner "$role" "$target" "$(grep -E '^(- )?Ask-owner:' "$1" | head -n 3 | one_line 400)"
}

footer() {  # the line under every comment
  printf '\n---\n:robot: `%s` (role `%s`, head `%s`, scripts/agent.sh)%s\n' "$model" "$role" "${1:0:12}" "${2:-}"
}

# ---------------------------------------------------------------- reviewers: verdict, comment, statuses
if is_review_role "$role"; then
  # The report is the file .agents/report.md, read as the agent user (AGENTS.md 5.4); the final
  # answer is never read. (2026-12-06 and 08: agy puts every command longer than 10 s in the
  # background and wakes the model when it ends, so its answer held several messages, the first a
  # "Waiting for..." line: complete reviews were taken for reviews without a verdict.)
  report=$tmp/report.md
  : > "$report"
  if sudo -n install -d -o "$INCOGNITA_AGENT_USER" -g "$(id -gn)" -m 750 "$out" \
      && run_sandboxed "incognita-$task-notes" 120 no "$out" -- bash "$in/agent-side.sh" notes "$out" \
           </dev/null >"$tmp/notes.log" 2>&1 \
      && [ -z "$(out_irregular "$out")" ]; then
    out_read "$out/report.md" 200000 > "$report" || : > "$report"
  else
    log "could not read .agents/report.md: $(tail -n 3 "$tmp/notes.log" 2>/dev/null | one_line 300)"
  fi
  # Its verdict is its first line (blank lines and a code fence before it are skipped: a
  # `Verdict:` line further down, quoted from the pull request for example, is never read;
  # 2026-11-25 audit), and only for a session that ended normally.
  verdict=$(review_verdict "$is_error" "$subtype" "$cut_reason" < "$report")
  case "$role:$verdict" in
    referee-*:accept|referee-*:major|referee-*:reject) ;;
    referee-*:minor) verdict=major ;;   # reject if any fatal, major if any gap/error/unclear, accept if style only
    review-*:approve|review-*:request_changes|review-*:reject) ;;
    rubric-*:approve|rubric-*:request_changes|rubric-*:block) ;;
    draft-judge:[1-9]/10|draft-judge:10/10) ;;
    *)
      log "no verdict: session $subtype${cut_reason:+ (cut: $cut_reason)}; .agents/report.md: $(wc -c < "$report") bytes; first line: \"$(awk 'NF { print; exit }' "$report" | one_line 200)\"; final answer (not read): $(wc -c < "$tmp/result.txt") bytes"
      # A review stopped before its verdict hands its report so far to the next session of the
      # same role on this head (AGENTS.md 5.4).
      partial=""
      sanitize 60000 < "$report" > "$tmp/partial.md"
      grep -q '[^[:space:]]' "$tmp/partial.md" 2>/dev/null && partial=yes
      # A cut session (cut_reason) counts towards neither limit: its report so far is still posted.
      if [ -n "$partial" ]; then
        if [ -z "$cut_reason" ]; then n=$(counter_inc "review-partial $pr"); else n=$(counter_get "review-partial $pr"); fi
        { printf 'Partial report: this `%s` session stopped before its verdict (%s). The next `%s` session on this head continues from it; this is not a verdict.\n\n' \
            "$role" "$subtype${cut_reason:+, cut: $cut_reason}" "$role"
          cat "$tmp/partial.md"; footer "$H"; } > "$tmp/body.md"
        post_comment "$pr" "$role-partial" "$H" "$tmp/body.md" >/dev/null || finish fail "comment-failed"
        log "no verdict ($subtype${cut_reason:+, cut: $cut_reason}); report so far posted ($n stopped sessions on #$pr)"
        [ -z "$cut_reason" ] && [ "$n" -ge "$INCOGNITA_REVIEW_PARTIAL_LIMIT" ] && escalate "$pr" "$n review sessions stopped before their verdict"
        finish skip "partial ($subtype)"
      fi
      if [ -z "$cut_reason" ]; then
        n=$(counter_inc "review-fail $pr")
        log "no valid verdict (\"$verdict\"; $subtype); $n reviews of #$pr without a verdict"
        [ "$n" -ge "$INCOGNITA_REVIEW_FAIL_LIMIT" ] && escalate "$pr" "$n reviews without a verdict"
      fi
      finish fail "no-verdict ($subtype)" ;;
  esac
  verdict_note=""
  # Style accumulation raises (or confirms) the verdict at most once per pull request (one revision
  # round spent on it is enough, docs/writing.md section 4), and that round does not count toward
  # INCOGNITA_REVISION_ROUNDS (owner, 2026-12-01): check earlier scope reports on this paper PR
  # (since the owner last reopened it) for the script's style-accumulation note.
  accum_done=0
  if [ "$kind" = paper ] && [ -n "${comments:-}" ]; then
    accum_done=$(jq "$SINCE_REJECTED_JQ"' since_rejected | [.[] | select(.kind == "referee-scope")
      | select(.body | test("Note \\(scripts/agent\\.sh\\):[^\\n]*style accumulation"))] | length' <<<"$comments" 2>/dev/null) || accum_done=0
  fi
  accum=1
  [ "${accum_done:-0}" -gt 0 ] 2>/dev/null && accum=0
  case "$role" in
    referee-scope|referee-proofs)
      if enforced=$(enforce_referee_verdict "$role" "$verdict" "$accum" < "$report" 2>/dev/null); then
        nv=${enforced%%$'\t'*}
        nr=${enforced#*$'\t'}
        if [ -n "$nv" ] && { [ "$nv" != "$verdict" ] || [ -n "$nr" ]; }; then
          if [ "$nv" != "$verdict" ]; then
            log "verdict raised for $role on #$pr: $verdict -> $nv ($nr)"
          else
            log "verdict note for $role on #$pr: $nr"
          fi
          verdict=$nv
          verdict_note=$nr
        fi
      fi ;;
  esac
  sanitize 60000 < "$report" > "$tmp/body.md"
  if [ -n "$verdict_note" ]; then
    python3 -I -c '
import re, sys
path, v, note = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(path, encoding="utf-8").read()
out, done = [], False
for line in s.splitlines(True):
    if not done and re.match(r"^Verdict:\s*`?[a-z_]+", line):
        out.append(f"Verdict: {v}\n\n> **Note (scripts/agent.sh):** {note}\n")
        done = True
    else:
        out.append(line)
open(path, "w", encoding="utf-8").write("".join(out))
' "$tmp/body.md" "$verdict" "$verdict_note"
  fi
  footer "$H" >> "$tmp/body.md"
  url=$(post_comment "$pr" "$role" "$H" "$tmp/body.md") || finish fail "comment-failed"
  desc="role=$role verdict=$verdict pr=$pr"
  case "$role" in
    review-pr|review-statements|review-roadmap)
      if [ "$verdict" = approve ]; then st=success; else st=failure; fi
      set_status_kept "$H" "Incognita review" "$st" "$desc" ;;
    # Tau Ceti's rubrics: one status each; the loop reads them (rubrics_state) for the next rubric,
    # a fix round, a block, and the merge.
    rubric-*)
      if [ "$verdict" = approve ]; then st=success; else st=failure; fi
      set_status_kept "$H" "$(rubric_context "${role#rubric-}")" "$st" "$desc" ;;
    referee-scope)
      if [ "$verdict" = accept ]; then st=success; else st=failure; fi
      set_status_kept "$H" "Referee scope" "$st" "$desc"
      if [ "$verdict" = accept ]; then
        set_status_kept "$H" "Incognita review" pending "role=referees verdict=pending pr=$pr (referee-proofs next)"
      else
        set_status_kept "$H" "Incognita review" failure "role=referees verdict=$verdict pr=$pr"
      fi ;;
    referee-proofs)
      if [ "$verdict" = accept ]; then st=success; else st=failure; fi
      set_status_kept "$H" "Referee proofs" "$st" "$desc"
      sts=$(statuses_of "$H") || sts=""
      if [ "$verdict" = accept ] && [ "$(verdict_in "$sts" "Referee scope" referee-scope)" = accept ]; then
        set_status_kept "$H" "Incognita review" success "role=referees verdict=accept pr=$pr"
      else
        set_status_kept "$H" "Incognita review" failure "role=referees verdict=$verdict pr=$pr"
      fi ;;
  esac
  counter_set "review-fail $pr" 0
  counter_set "review-partial $pr" 0
  # A judgement of a draft starts the count of research rounds without a new result again (draft_state).
  [ "$role" = draft-judge ] && counter_set "stall $pr" 0
  # Questions for the owner.
  forward_questions "$report" "#$pr" "$H"
  # Papers: a rejection, or a major after the last revision round, closes the PR (D2). The round
  # asked for an accumulation of style defects (once per PR) does not count: style never closes a paper.
  if [ "$kind" = paper ]; then
    why=""
    accum_used=0
    [ "${accum_done:-0}" -gt 0 ] 2>/dev/null && accum_used=1
    case "$verdict_note" in *"style accumulation"*) accum_used=1 ;; esac
    lim=$(( INCOGNITA_REVISION_ROUNDS + accum_used ))
    [ "$verdict" = reject ] && why="$role: reject"
    [ "$verdict" = major ] && [ "$rounds" -ge "$lim" ] && why="$role: major after $rounds revision rounds"
    [ -n "$why" ] && close_rejected "$pr" "$H" "$why" "$(printf '%s' "$pr_title" | one_line 120)"
  elif [ "$verdict" = reject ] && [ "$kind" = roadmap ]; then
    close_rejected "$pr" "$H" "$role: reject" "$(printf '%s' "$pr_title" | one_line 120)"
  elif [ "$verdict" = reject ]; then
    escalate "$pr" "$role: reject"
  fi
  finish ok "verdict $verdict $url"
fi

# ---------------------------------------------------------------- writers: collect, check, push
sudo -n install -d -o "$INCOGNITA_AGENT_USER" -g "$(id -gn)" -m 750 "$out" || finish fail "no-output-dir"
if ! run_sandboxed "incognita-$task-collect" 900 no "$out" -- bash "$in/agent-side.sh" collect "$out" "$M" "${H:--}" \
    </dev/null >"$tmp/collect.log" 2>&1; then
  log "the collection failed:"; tail -n 20 "$tmp/collect.log" >&2
  finish fail "collect-failed ($subtype)"
fi
# Every output is read as the agent user, regular files only (out_read): never opened by the loop.
# The collection writes regular files only: anything else there is an attack, and nothing is kept.
odd=$(out_irregular "$out")
if [ -n "$odd" ]; then
  log "refused: entries that are not regular files in $out: $(printf '%s' "$odd" | tr '\n' ' ')"
  record_event refused "$role" "$target" "non-regular entries in the output directory"
  finish fail "non-regular-output"
fi
count=$(out_read "$out/count" 20 | tr -dc 0-9)
newhead=$(out_read "$out/head" 41 | tr -dc 0-9a-f)
untracked=$(out_read "$out/untracked" 4000 | head -n 20 | tr '\n' ' ')
[ -n "$untracked" ] && log "untracked files left by the session (dropped): $(printf '%s' "$untracked" | one_line 300)"
summary=$tmp/summary.md
out_read "$out/summary.md" 200000 | sanitize 60000 > "$summary"
[ -s "$summary" ] || echo "(The agent wrote no summary.)" > "$summary"
# Questions of a writing session, whatever its outcome (a writer may stop without a commit to ask).
forward_questions "$summary" "$( [ -n "$pr" ] && echo "#$pr" || echo "the task $task ($role $target)" )" "${H:-$M}"

failed_session=false
[ "$is_error" = true ] || [ "$subtype" != success ] && failed_session=true

# Comment kind of this round on a PR: `revise` (a revision round, counted by the loop), `revise-fix`
# (a repair of a paper PR) or `fix-pr`; `<kind>-nochange` when nothing was pushed.
ckind=$role
[ "$role" = revise ] && [ "$referee_round" != 1 ] && ckind=revise-fix
# A cut round (quota, weekly cap, deadline: cut_reason) is not counted as a repair round.
is_fix_round() { [ -z "$cut_reason" ] && { [ "$ckind" = fix-pr ] || [ "$ckind" = revise-fix ]; }; }
# A continuation round of a new paper still incomplete (owner, 2026-11-23): no limit on the rounds,
# but a draft that makes no progress in INCOGNITA_SET_ASIDE_AFTER rounds in a row is set aside by
# the loop. Progress: a line "Progress: <label>" in the summary naming the label of a result
# (theorem, proposition, lemma, corollary) of the paper's paper.tex that is new at the pushed head
# (result_labels: a `\label` inside a result environment, not the string anywhere in the directory,
# notebook included: 2026-11-25 audit). A round without a commit, refused, or without such a line
# counts as no progress, unless it was cut or given less than its role's timeout (short_budget).
is_draft_round() {   # a continuation of an incomplete draft, or a research round (AGENTS.md §3)
  [ "$ckind" = revise-fix ] && [ "$pr_role" = write-paper ] && [ "$pr_draft" = true ] \
    && [[ ",$pr_labels," == *",incomplete,"* || ",$pr_labels," == *",research,"* ]]
}
# progress_label: the result this round newly proved, when note_progress found one (the first line of
# the round's comment then says `New result:`, which draft_state reads in scripts/lib.sh).
progress_label=""
note_progress() {  # [new head]: updates the counter "stall <pr>" of a draft round
  is_draft_round || return 0
  local l d
  d=$(paper_of_ref "$H" | head -n 1)
  l=$(sed -n -E 's/^(- )?Progress: *`?([a-z]+:[A-Za-z0-9_.:-]+)`?.*/\2/p' "$summary" | head -n 1)
  if [ -n "${1:-}" ] && [ -n "$l" ] && [ -n "$d" ] \
      && result_labels "$1" "$d" | gq -xF -e "$l" \
      && ! result_labels "$H" "$d" | gq -xF -e "$l"; then
    counter_set "stall $pr" 0
    progress_label=$l
    record_event progress "$role" "$pr" "$l"
  elif [ -z "$cut_reason" ] && [ "$short_budget" != true ] \
      && ! { [ "$failed_session" = true ] && [ -z "${1:-}" ] && [[ ",$pr_labels," == *",research,"* ]]; }; then
    # A research round that failed with nothing pushed (an error, not a judgement of the work) does
    # not end the research phase (draft_state): such failures park as any task. One that failed after
    # pushing counts (the draft is then `incomplete`, and three such rounds bound it, as before).
    counter_inc "stall $pr" >/dev/null
  fi
}

if [ "${count:-0}" -eq 0 ] || ! [[ "$newhead" =~ ^[0-9a-f]{40}$ ]]; then
  if [ -n "$pr" ]; then
    { printf '%s round: no change (%s).\n\n' "$( [ "$ckind" = revise ] && echo Revision || echo Fix )" "$subtype"; cat "$summary"; footer "$H"; } > "$tmp/body.md"
    post_comment "$pr" "$ckind-nochange" "$H" "$tmp/body.md" >/dev/null
    is_fix_round && counter_inc "fix-rounds $pr" >/dev/null
    note_progress
    # A repair that changed nothing and asked the owner (an `Ask-owner:` line, forwarded above): the
    # same failure would get the same answer, so the pull request waits for the owner (needs-human;
    # he answers, then removes the label; 2026-11-25 audit).
    if [ -z "$cut_reason" ] && { [ "$ckind" = fix-pr ] || [ "$ckind" = revise-fix ]; } \
        && grep -qE '^(- )?Ask-owner:' "$summary"; then
      escalate "$pr" "a repair round changed nothing and asked the owner (pinned issue \"Questions for the owner\")"
    fi
  fi
  # A session that ended normally without a commit is not a failure of its target (never parked);
  # repeated on the same state, the target waits for a change (nocommit_note, scripts/lib.sh).
  [ "$failed_session" = true ] && finish fail "no-commit ($subtype)"
  nocommit_note "$role" "$target" "${H:-$M}"
  finish skip no-commit "($subtype)"
fi

out_copy "$out/out.bundle" "$INCOGNITA_BUNDLE_MAX" "$tmp/out.bundle" || finish fail "bundle-unreadable-or-too-large"
repo_git -c transfer.fsckObjects=true -c fetch.fsckObjects=true fetch -q --no-tags "$tmp/out.bundle" \
  "+refs/incognita/out:refs/incognita/tasks/$task" || finish fail "bundle-fetch-failed"
new=$(repo_git rev-parse "refs/incognita/tasks/$task") || finish fail "bundle-without-ref"
[ "$new" = "$newhead" ] || finish fail "bundle-head-mismatch"
nb=$(repo_git rev-list --count "$new" "^$M" ${H:+"^$H"})
[ "$nb" -le 300 ] || finish fail "too-many-commits ($nb)"
cbase=$(repo_git merge-base "$M" "$new") || finish fail "no-merge-base"
paths_ok() {
  check_paths "$eff_role" "$paper" "$cbase" "$new" || return 1
  # The authors of a paper of the owner, on main and on the pull request's head (AGENTS.md 5.1).
  # Against cbase: an open owner PR (not yet on main) is allowed to keep the human_authors already on H.
  human_authors_kept "$cbase" "$new" "${H:-}" || return 1
  # Against the head: what main brought in since the head (an attribution correction) is not the agent's.
  if [ -n "${H:-}" ]; then human_authors_kept "$H" "$new" "$M" || return 1; fi
  # write-paper: the new directory has the number given in task.md.
  if [ -n "${paper_number:-}" ]; then
    local d
    d=$(repo_git diff --name-only --no-renames "$cbase" "$new" -- papers | sed -n -E 's#^papers/([^/]+)/.*#\1#p' | sort -u)
    case "$d" in "$paper_number"-*) ;; *) log "refused: the paper directory must be papers/$paper_number-<slug>/, not papers/$d/"; return 1 ;; esac
  fi
  return 0
}
if ! paths_ok 2> "$tmp/paths.log"; then
  cat "$tmp/paths.log" >&2
  record_event refused "$role" "$target" "$(one_line 400 < "$tmp/paths.log")"
  repo_git update-ref "refs/incognita/refused/$task" "$new"   # kept for inspection (never pushed)
  if [ -n "$pr" ]; then
    { echo "The script refused this session's commits (not pushed):"; echo; sed 's/^/    /' "$tmp/paths.log" | sanitize 10000; footer "$H"; } > "$tmp/body.md"
    post_comment "$pr" "$ckind-nochange" "$H" "$tmp/body.md" >/dev/null
    is_fix_round && counter_inc "fix-rounds $pr" >/dev/null
    note_progress
  fi
  finish fail "refused-paths (kept as refs/incognita/refused/$task)"
fi

# One commit per round (S3): the checked sum of the session's commits, on top of the PR head (or,
# when the round rebased the branch, of its base), so that no intermediate commit is published.
sq_parent=$(squash_parent "$M" "$new" "$H") || finish fail "no-squash-parent"
{ repo_git log -1 --format=%s "$new"
  echo
  echo "One commit for the session's commits (scripts/agent.sh):"
  repo_git log --reverse --format='- %s' "$sq_parent..$new" | head -n 100
} | sanitize 20000 > "$tmp/squash-msg"
# The author is the bot identity (squash_onto); the session in trailers.
printf '\nIncognita-Model: %s\nIncognita-Agent-Role: %s\n' "$model" "$role" >> "$tmp/squash-msg"
sq=$(squash_onto "$sq_parent" "$new" "$tmp/squash-msg") || finish fail "squash-failed"
[ "$(repo_git rev-parse "$sq^{tree}")" = "$(repo_git rev-parse "$new^{tree}")" ] || finish fail "squash-tree-mismatch"

if [ -n "$pr" ]; then
  # fix-pr / revise: push to the PR branch, only if it is still at H.
  if ! repo_git push -q --force-with-lease="refs/heads/$branch:$H" origin "$sq:refs/heads/$branch"; then
    finish fail "push-rejected (the branch moved)"
  fi
  if [ "$ckind" = revise ]; then
    title="Revision round $(( rounds + 1 )) of $INCOGNITA_REVISION_ROUNDS: pushed \`${sq:0:12}\`."
  else
    title="Fix round: pushed \`${sq:0:12}\`."
    is_draft_round && [[ ",$pr_labels," == *",research,"* ]] && title="Research round: pushed \`${sq:0:12}\`."
    is_fix_round && counter_inc "fix-rounds $pr" >/dev/null
    note_progress "$sq"
    [ -n "$progress_label" ] && title="$title New result: \`$progress_label\`."
  fi
  [ "$failed_session" = true ] && title="$title The session stopped before the end ($subtype): the pull request is marked \`incomplete\`."
  { printf '%s\n\n' "$title"; cat "$summary"; footer "$sq"; } > "$tmp/body.md"
  post_comment "$pr" "$ckind" "$sq" "$tmp/body.md" >/dev/null
  # A Lean pull request: the quality pass of the round replaces the one of the description (Tau
  # Ceti's rubric quality-pass judges the block as the pull request now stands).
  if [ "$role" = fix-pr ] && grep -qx '## Quality pass' "$summary"; then
    jq -r '.body // ""' <<<"$info" > "$tmp/prbody-old.md"
    if replace_section "$tmp/prbody-old.md" "$summary" "Quality pass" > "$tmp/prbody-new.md" \
        && ! cmp -s "$tmp/prbody-old.md" "$tmp/prbody-new.md"; then
      gh pr edit "$pr" --body-file "$tmp/prbody-new.md" >/dev/null 2>&1 \
        || log "could not update the quality pass of the description of #$pr"
    fi
  fi
  if [ "$failed_session" = true ]; then
    ensure_labels
    gh pr edit "$pr" --add-label incomplete >/dev/null 2>&1
    [ "$pr_draft" = true ] || gh pr ready "$pr" --undo >/dev/null 2>&1
    # Its work is kept and continued (as a new draft is): not a failure of the pull request (it
    # counts for tonight's limit, never for parking; a cut one counts for nothing).
    finish skip pushed-incomplete "#$pr ($subtype)"
  fi
  if [ "$pr_draft" = true ] && [[ ",$pr_labels," == *",research,"* ]]; then
    # A new paper in its research phase (label set only when write-paper opened it): it stays a
    # draft; draft-judge rates the new work next and the loop decides (draft_state; AGENTS.md §3).
    # A paper already with the referees, made a draft by a cut round, goes back to them below.
    [[ ",$pr_labels," == *",incomplete,"* ]] && gh pr edit "$pr" --remove-label incomplete >/dev/null 2>&1
  else
    case ",$pr_labels," in
      *,incomplete,*) gh pr edit "$pr" --remove-label incomplete >/dev/null 2>&1; gh pr ready "$pr" >/dev/null 2>&1 ;;
    esac
  fi
  finish ok "pushed #$pr ${sq:0:12}"
fi

# A new pull request.
if [ "$eff_role" = fix-main ]; then bname="agent/fix-main-$stamp"; else bname="agent/$role-$stamp"; fi
repo_git push -q origin "$sq:refs/heads/$bname" || finish fail "push-failed"
title=$(repo_git log -1 --format=%s "$new" | one_line 120)
[ -n "$title" ] || title="$role $target"
{ printf 'Role: `%s`. Target: `%s`. Model: `%s`.\n\n' "$role" "$target" "$model"
  if [ "$failed_session" = true ]; then
    printf '> **Incomplete**: the session stopped before the end (`%s`). Its work is kept in this draft; an agent continues it.\n\n' "$subtype"
  elif [ "$role" = write-paper ]; then
    printf '> **Research phase** (AGENTS.md section 3): `draft-judge` rates this draft before the referees; research rounds continue it until it goes to them.\n\n'
  fi
  cat "$summary"
  printf '\n\nOpened by `scripts/agent.sh` (see agents/README.md).\n\n🤖 Generated with [Claude Code](https://claude.com/claude-code)\n'
} > "$tmp/prbody.md"
draft=()
# A new paper starts its research phase (AGENTS.md §3): a draft labelled `research`, judged before
# the referees; a session cut before the end makes it `incomplete` too (continued first).
if [ "$role" = write-paper ]; then ensure_labels; draft=(--draft --label research)
  [ "$failed_session" = true ] && draft+=(--label incomplete)
elif [ "$failed_session" = true ]; then ensure_labels; draft=(--draft --label incomplete); fi
# Not retried blindly: a creation that timed out may have worked (then the PR of the branch is used).
create_pr() {
  local i url
  for i in 1 2 3; do
    url=$(gh pr create --base main --head "$bname" --title "$title" --body-file "$tmp/prbody.md" "${draft[@]}") \
      && { printf '%s\n' "$url"; return 0; }
    sleep $(( i * 5 ))
    url=$(gh pr list --state open --head "$bname" --json url --jq '.[0].url // empty' 2>/dev/null) \
      && [ -n "$url" ] && { printf '%s\n' "$url"; return 0; }
  done
  return 1
}
url=$(create_pr) || finish fail "pr-create-failed (branch $bname pushed)"
n=${url##*/}
if [ "$failed_session" = true ]; then finish ok "draft #$n ($subtype)"; fi
finish ok "pr #$n"
