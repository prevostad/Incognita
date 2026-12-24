#!/usr/bin/env bash
# The Incognita loop: until the deadline, pass after pass, merge what is ready (one PR per pass),
# rebase mechanically what conflicts, then run the most useful agent task (scripts/agent.sh).
# Normally started (and restarted) by scripts/night.sh. See agents/README.md ("The loop").
#
# Usage: scripts/loop.sh            in the loop's clone of main (on branch main, never edited by hand)
#        INCOGNITA_DRY_RUN=1 scripts/loop.sh    one pass: print what would be done, change nothing
#
# Exit: 0 deadline reached (or dry run done), 3 a CLI is logged out (state/logged-out), 6 the weekly
# usage of every CLI of the night reached INCOGNITA_WEEKLY_CAP, 7 the agent's ~/work could not be prepared even after a repair, 1 fatal
# error. Never exits on its own otherwise: no `set -e`; every call is
# checked.
set -u -o pipefail
# shellcheck source=scripts/lib.sh
. "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

init_state || { echo "cannot create $INCOGNITA_STATE" >&2; exit 1; }
DEADLINE=$(deadline_epoch) || exit 1
export INCOGNITA_DEADLINE_EPOCH=$DEADLINE
LOG=$INCOGNITA_LOGS/$INCOGNITA_NIGHT.log
if ! is_dry && [ -z "${INCOGNITA_LOGGING:-}" ]; then exec > >(tee -a "$LOG") 2>&1; fi
trap 'log "error: exit $? at line $LINENO: $BASH_COMMAND"' ERR

# Heartbeat: one line a minute with the current activity (read by night.sh and by the owner).
# Detached from our output, so that nothing waits for its sleep.
HB=""
if ! is_dry; then
  ( while kill -0 "$$" 2>/dev/null; do
      printf '%s %s pid=%s %s\n' "$(now)" "$(date '+%F %T')" "$$" "$(cat "$INCOGNITA_HOME/activity" 2>/dev/null)" \
        > "$INCOGNITA_HOME/heartbeat" 2>/dev/null
      sleep 60
    done ) </dev/null >/dev/null 2>&1 &
  HB=$!
fi
work=$(mktemp -d)
trap '[ -n "$HB" ] && kill "$HB" 2>/dev/null; rm -rf "$work"; set_activity stopped' EXIT
AGENT_PID=""
on_term() {
  log "== loop terminated by a signal"
  if [ -n "$AGENT_PID" ]; then kill -TERM "$AGENT_PID" 2>/dev/null; wait "$AGENT_PID" 2>/dev/null; fi
  exit 143
}
trap on_term TERM INT

PRS=$work/prs.json ROWS=$work/rows.tsv BUSY=$work/busy.txt
declare -A STS=()

until owner_login >/dev/null; do
  log "gh api user failed: retrying in 2 min"
  [ "$(remaining)" -le 120 ] && exit 0
  sleep 120
done
log "== loop start (pid $$), owner $OWNER, authors $INCOGNITA_CLI_AUTHOR, reviewers $INCOGNITA_CLI_REVIEWER, deadline $([ "$DEADLINE" = 0 ] && echo none || date -d "@$DEADLINE" '+%F %T'), pace ${INCOGNITA_PACE:-default}, weekly cap ${INCOGNITA_WEEKLY_CAP:-none}${INCOGNITA_WEEKLY_CAP:+ %}, automerge ${INCOGNITA_AUTOMERGE:-none}"

# ---------------------------------------------------------------- quota
# The weekly cap, the five-hour window and the limits that cut a session: one state per CLI
# (cli_block, usage_gate in scripts/lib.sh), read by pick; when every task that could start is
# blocked, the pass returns 13 and the loop sleeps (main loop, below).
# INCOGNITA_PACE=0:100 (the owner's rule) or off: no pacing. Otherwise, v1's Tau Ceti pacer
# (`tauceti status --json`, Claude's quota only), before every task.
tauceti_conf=${INCOGNITA_TAUCETI_CONF:-https://raw.githubusercontent.com/LeanMachineLearning/LMLExplore/main/tauceti.toml}
wait_for_quota() {
  case "${INCOGNITA_PACE:-}" in 0:100|off) return 0 ;; esac
  local q ok next s
  while [ "$(remaining)" -gt 0 ]; do
    if [ -n "${INCOGNITA_PACE:-}" ]; then
      q=$(TAUCETI_PACE="$INCOGNITA_PACE" run_no_tty 120 tauceti --conf "$tauceti_conf" status --json 2>/dev/null \
        | jq -c '.quota.claude' 2>/dev/null) || q=""
    else
      q=$(run_no_tty 120 tauceti --conf "$tauceti_conf" status --json 2>/dev/null | jq -c '.quota.claude' 2>/dev/null) || q=""
    fi
    ok=$(printf '%s' "${q:-null}" | jq -r '
      if . == null or (.windows | length) == 0 then "unknown (\(.error // "no reading"))"
      elif .rate_limited then "rate limited"
      elif ([.windows[].status] | all(. == "under-pace" or . == "idle")) then "yes"
      else "over pace" end' 2>/dev/null || echo "unknown")
    [ "$ok" = yes ] && return 0
    next=$(printf '%s' "${q:-null}" | jq -r '.next_eligible // empty' 2>/dev/null || true)
    if [ -n "$next" ]; then s=$(( ${next%.*} - $(now) + 60 )); else s=900; fi
    [ "$s" -lt 300 ] && s=300
    [ "$s" -gt 3600 ] && s=3600
    log "== quota: $ok; waiting ${s}s"
    set_activity "quota: $ok"
    record_event quota-wait - - "${s}s ($ok)"
    sleep_bounded "$s"
  done
  return 1
}

# ---------------------------------------------------------------- helpers on rows
load_sts() {  # sha: STS_CUR = its statuses (cached for the pass)
  if [ -z "${STS[$1]+x}" ]; then
    STS[$1]=$(statuses_of "$1") || { STS_CUR=""; return 1; }
  fi
  STS_CUR=${STS[$1]}
}
has_label() { case ",$1," in *",$2,"*) return 0 ;; *) return 1 ;; esac; }
# lean_row <pr> <H> <role>: 0 if the pull request is a Lean pull request (is_lean_pr: Tau Ceti's
# rubrics review it too), 1 if not, 2 if unknown (its head could not be fetched). Cached for the pass.
declare -A LEAN=()
lean_row() {
  local k="$1 $2" mb
  if [ -z "${LEAN[$k]+x}" ]; then
    case "$3" in
      prove|formalize-statements) LEAN[$k]=1 ;;
      *) case "$(pr_kind "$3")" in
           paper|roadmap|scripted) LEAN[$k]=0 ;;
           *) if { repo_git cat-file -e "$2^{commit}" 2>/dev/null || fetch_pr_head "$1" "$2"; } \
                  && mb=$(repo_git merge-base origin/main "$2"); then
                if is_lean_pr "$3" "$mb" "$2"; then LEAN[$k]=1; else LEAN[$k]=0; fi
              else LEAN[$k]=unknown; fi ;;
         esac ;;
    esac
  fi
  case "${LEAN[$k]}" in 1) return 0 ;; 0) return 1 ;; *) return 2 ;; esac
}
# carry_rubrics <pr> <H>: proportionate rubric reviews (owner, 2026-11-19). On a new head of a Lean
# pull request no rubric has judged yet, the approvals of the previous head the rubrics judged (h0,
# the head of their latest report) are carried over when the change h0..H is "none" or "comments"
# (change_class), except for the rubrics of rubric_recheck; a "code" change is judged by all. Once
# per head (mark). 0 if a status was carried (STS is refreshed for H).
carry_rubrics() {
  local n=$1 H=$2 h0 mb0 mb cls sts0 r carried=""
  [ "$INCOGNITA_RUBRIC_CARRY" = proportionate ] || return 1
  mark_has "carried $H" && return 1
  is_dry || mark_set "carried $H"
  h0=$(trusted_comments "$n" | jq -r --arg h "$H" \
         '[.[] | select((.kind | test("^rubric-[a-z-]+$")) and .sha != $h)] | last | .sha // empty') || return 1
  [ -n "$h0" ] || return 1
  { repo_git cat-file -e "$H^{commit}" 2>/dev/null || fetch_pr_head "$n" "$H"; } || return 1
  { repo_git cat-file -e "$h0^{commit}" 2>/dev/null || repo_git fetch -q origin "$h0" 2>/dev/null; } || return 1
  mb0=$(repo_git merge-base origin/main "$h0") && mb=$(repo_git merge-base origin/main "$H") || return 1
  cls=$(change_class "$h0" "$H" "$mb0" "$mb") || return 1
  case "$cls" in none|comments) ;; *) return 1 ;; esac
  sts0=$(statuses_of "$h0") || return 1
  for r in $(rubrics_enabled); do
    in_list "$r" "$(rubric_recheck "$cls")" && continue
    [ "$(verdict_in "$sts0" "$(rubric_context "$r")" "rubric-$r")" = approve ] || continue
    set_status "$H" "$(rubric_context "$r")" success \
      "role=rubric-$r verdict=approve pr=$n carried-from=${h0:0:12} change=$cls" && carried="$carried $r"
  done
  [ -n "$carried" ] || return 1
  log "#$n: rubric approvals carried from ${h0:0:12} to ${H:0:12} (change: $cls):$carried"
  record_event carry - "$n" "change $cls, carried$carried"
  unset "STS[$H]"
  return 0
}
is_busy() {  # role target (target "*" = any)
  if [ "$2" = "*" ]; then grep -q "^$1 " "$BUSY"; else grep -qxF "$1 $2" "$BUSY"; fi
}
garden_running() {  # a pull request of garden is open and does not wait for the owner
  awk -F'\t' '$6 == "garden" && $8 !~ /(^|,)needs-human(,|$)/ { f = 1 } END { exit !f }' "$ROWS"
}
can_try() {  # role target [head]: not parked, fewer than INCOGNITA_MAX_FAILS failures tonight, not
             # waiting after sessions without a commit on this state (its head, or main: nocommit_waits)
  is_parked "$1" "$2" && return 1
  [ "$(night_fails "$1" "$2")" -lt "$INCOGNITA_MAX_FAILS" ] || return 1
  ! nocommit_waits "$1" "$2" "${3:-$MAIN_SHA}"
}
task_budget() {  # role: seconds a task of this role may take now (0 if it does not fit)
  local b max min v
  b=$(( $(remaining) - 300 ))
  if is_review_role "$1"; then max=$INCOGNITA_TIMEOUT_REVIEW min=$INCOGNITA_MIN_REVIEW
  else max=$INCOGNITA_TIMEOUT_WRITE min=$INCOGNITA_MIN_WRITE; fi
  v=INCOGNITA_TIMEOUT_$(printf '%s' "$1" | tr 'a-z-' 'A-Z_')   # per-role override, as in agent.sh
  [ -n "${!v:-}" ] && max=${!v}
  # Per-role minimum (INCOGNITA_MIN_<ROLE>, e.g. INCOGNITA_MIN_REFEREE_PROOFS): a 4 h session does not
  # start with 15 min left (2026-11-25 audit).
  v=INCOGNITA_MIN_$(printf '%s' "$1" | tr 'a-z-' 'A-Z_')
  [ -n "${!v:-}" ] && min=${!v}
  [ "$b" -lt "$min" ] && { echo 0; return; }
  [ "$b" -gt "$max" ] && b=$max
  echo "$b"
}
T_ROLE="" T_TARGET="" T_HEAD="" T_NOTE="" T_BUDGET=0
# QUOTA_SKIP: "<until>\t<cli>\t<reason>" of the earliest blocked CLI whose task pick refused in this
# choice (empty: none); one_pass returns 13 when nothing else could start.
QUOTA_SKIP=""
pick() {  # role target head note: select this task if allowed and it fits before the deadline
  local b c q
  c=$(role_cli "$1")
  # Near the weekly cap of its CLI (usage_gate), only short tasks: the reviews and the referees.
  [ "$(cap_short "$c")" = 1 ] && ! short_role "$1" && return 1
  can_try "$1" "$2" "$3" || return 1
  b=$(task_budget "$1")
  [ "$b" -gt 0 ] || return 1
  # Its CLI is blocked (quota): the next task is looked at, so that the other CLI of a crossed night
  # keeps working (owner, 2026-12-18).
  if q=$(cli_blocked "$c"); then
    if [ -z "$QUOTA_SKIP" ] || [ "${q%% *}" -lt "${QUOTA_SKIP%%$'\t'*}" ]; then
      QUOTA_SKIP="${q%% *}"$'\t'"$c"$'\t'"${q#* }"
    fi
    return 1
  fi
  T_ROLE=$1 T_TARGET=$2 T_HEAD=$3 T_NOTE=$4 T_BUDGET=$b
  return 0
}
revise_rounds() {  # pr: "<rounds pushed> <rounds without change> <style accumulation used: 0|1>" (trusted
                   # comments, since the owner last reopened it)
  trusted_comments "$1" | jq -r "$SINCE_REJECTED_JQ"' since_rejected
    | "\([.[] | select(.kind == "revise")] | length) \([.[] | select(.kind == "revise-nochange")] | length) \(
       if any(.[]; .kind == "referee-scope" and (.body | test("Note \\(scripts/agent\\.sh\\):[^\\n]*style accumulation")))
       then 1 else 0 end)"'
}

# ---------------------------------------------------------------- scripted commits (D13)
# scripted_commit <pr> <H> <branch> <kind> <message> <certify.py args...>: one commit of the loop on
# top of the reviewed head H ("scripted edits after a verdict"), written by scripts/certify.py in a
# worktree (kind `approved`: the status of a roadmap proposal), pushed with a lease on H. The
# trusted statuses of H are copied to the new head, with the status "Incognita loop"
# (role=loop verdict=<kind>); the merge, at a later pass after CI, checks the scripted commit apart
# (certify.py verify-scripted). 0 pushed, 3 nothing to commit, 2 error. (Candidate directions are
# not added this way, but by a pull request of their own after the paper is merged: directions_pr.)
scripted_commit() {
  local n=$1 h=$2 br=$3 kind=$4 msg=$5; shift 5
  local wt=$INCOGNITA_HOME/work/scripted-$n newh ctx state trusted desc d rc=0
  fetch_pr_head "$n" "$h" || return 2
  repo_git worktree remove --force "$wt" >/dev/null 2>&1; rm -rf "$wt"; repo_git worktree prune
  repo_git worktree add -q --detach "$wt" "$h" || return 2
  local g=(git -C "$wt" -c core.hooksPath=/dev/null -c core.fsmonitor=false
           -c "user.name=$INCOGNITA_BOT_NAME" -c "user.email=$INCOGNITA_BOT_EMAIL")
  if ! certify_py --repo "$wt" "$@" > "$work/scripted.out" 2>&1; then
    log "#$n: scripts/certify.py $1 failed: $(tail -n 3 "$work/scripted.out" | tr '\n' ' ')"; rc=2
  elif [ -z "$("${g[@]}" status --porcelain -- roadmaps)" ]; then rc=3
  elif is_dry; then log "dry run: would push a scripted commit ($kind) to #$n: $(head -c 300 "$work/scripted.out" | tr '\n' ' ')"
  elif ! { "${g[@]}" add -A -- roadmaps && "${g[@]}" commit -qm "$msg"; }; then rc=2
  else newh=$("${g[@]}" rev-parse HEAD); fi
  repo_git worktree remove --force "$wt" >/dev/null 2>&1
  [ "$rc" = 0 ] || return "$rc"
  is_dry && return 0
  if ! repo_git push -q --force-with-lease="refs/heads/$br:$h" origin "$newh:refs/heads/$br"; then
    log "#$n: push of the scripted commit refused (the branch moved)"; return 2
  fi
  load_sts "$h"
  while IFS=$'\t' read -r ctx state trusted desc; do
    [ "$trusted" = yes ] || continue
    case "$ctx" in "Referee scope"|"Referee proofs"|"Incognita review") ;; *) continue ;; esac
    d=${desc%% copied-from=*}; d=${d%% scripted-from=*}
    set_status_kept "$newh" "$ctx" "$state" "$d scripted-from=${h:0:12}"
  done <<< "$STS_CUR"
  set_status_kept "$newh" "Incognita loop" success "role=loop verdict=$kind pr=$n parent=${h:0:12}"
  { printf 'Scripted commit of the loop (`%s`, no agent) on the reviewed head `%s` → `%s`: %s. ' "$kind" "${h:0:12}" "${newh:0:12}" "$msg"
    printf 'The pull request is merged after CI on the new head.\n\n```\n'; head -c 3000 "$work/scripted.out"; printf '\n```\n'
  } > "$work/scripted.md"
  post_comment "$n" scripted "$newh" "$work/scripted.md" >/dev/null
  log "== scripted commit ($kind) on #$n: ${h:0:12} -> ${newh:0:12}"
  return 0
}
# ---------------------------------------------------------------- candidate directions (AGENTS.md 4.1)
# When a paper is merged, a job "<pr> <H> <paper>" is recorded in state/candidates/. directions_pr
# then opens a pull request of the loop itself (role `loop`, branch agent/loop-directions-*): one
# scripted commit on top of main that appends the open questions the scope referee rated as
# candidates (all its reports on the paper's pull request, the latest rating of each question
# winning) to roadmaps/<R>/directions.md. No agent reviews or repairs it: try_merge merges it once CI
# is green (certify.py verify-scripted); a conflict closes it, and the job makes it again on the new
# main. The paper's own pull request is never touched after its review.
candidates_job() {  # pr H paper: record the job (after the merge of the paper)
  is_dry && return 0
  mkdir -p "$INCOGNITA_STATE/candidates"
  printf '%s %s %s\n' "$1" "$2" "$3" > "$INCOGNITA_STATE/candidates/$(key_of "$3")"
}
# directions_pr <pr> <H> <paper>: 0 opened, 3 nothing to add, 2 error.
directions_pr() {
  local n=$1 h=$2 p=$3 rep=$work/scope-$1.md wt=$INCOGNITA_HOME/work/directions-$1 newh br url k i rc=0
  [[ "$p" =~ ^P[0-9]{3}-[A-Za-z0-9-]+$ ]] || return 2
  trusted_comments "$n" | jq -r '[.[] | select(.kind == "referee-scope") | .body] | join("\n\n")' > "$rep" || return 2
  [ -s "$rep" ] || return 3
  # The paper may have been merged in this very pass: origin/main must include it.
  sync_main >/dev/null || return 2
  repo_git worktree remove --force "$wt" >/dev/null 2>&1; rm -rf "$wt"; repo_git worktree prune
  repo_git worktree add -q --detach "$wt" origin/main || return 2
  local g=(git -C "$wt" -c core.hooksPath=/dev/null -c core.fsmonitor=false
           -c "user.name=$INCOGNITA_BOT_NAME" -c "user.email=$INCOGNITA_BOT_EMAIL")
  if ! certify_py --repo "$wt" add-candidates --paper "$p" --report "$rep" --pr "$n" --head "$h" > "$work/scripted.out" 2>&1; then
    log "candidates of $p (#$n): scripts/certify.py add-candidates failed: $(tail -n 3 "$work/scripted.out" | tr '\n' ' ')"; rc=2
  elif [ -z "$("${g[@]}" status --porcelain -- roadmaps)" ]; then rc=3
  elif is_dry; then log "dry run: would open a pull request of candidate directions from $p (#$n): $(head -c 200 "$work/scripted.out" | tr '\n' ' ')"
  elif ! { "${g[@]}" add -A -- roadmaps && "${g[@]}" commit -qm "Incognita loop: candidate directions from $p (#$n)"; }; then rc=2
  else newh=$("${g[@]}" rev-parse HEAD); fi
  k=$(tail -n 1 "$work/scripted.out" 2>/dev/null | tr -dc 0-9)
  repo_git worktree remove --force "$wt" >/dev/null 2>&1
  [ "$rc" = 0 ] || return "$rc"
  is_dry && return 0
  br="agent/loop-directions-$(date +%Y%m%d-%H%M%S)"
  repo_git push -q origin "$newh:refs/heads/$br" || return 2
  set_status_kept "$newh" "Incognita loop" success "role=loop verdict=directions pr=$n paper=${p:0:4}"
  # The ruleset of main requires "Incognita review": no agent reviews this pull request (it is
  # checked by certify.py verify-scripted at merge time), so the loop sets it, as role loop.
  set_status_kept "$newh" "Incognita review" success "role=loop verdict=directions pr=$n paper=${p:0:4}"
  { printf 'Role: `loop`. Target: `%s`. Model: `-`.\n\n' "$p"
    printf 'Scripted by the loop (no agent): the open questions of `%s` that the scope referee rated as candidates ' "$p"
    printf '(its reports on pull request #%s, reviewed head `%s`) become %s candidate directions of the roadmap ' "$n" "${h:0:12}" "${k:-?}"
    printf '(AGENTS.md section 4.1). Checked by `scripts/certify.py verify-scripted` and merged by the loop once CI is green; '
    printf 'closed and made again on the new `main` if it conflicts.\n\n```\n'
    head -c 3000 "$work/scripted.out"; printf '\n```\n'
  } > "$work/directions-pr.md"
  for i in 1 2 3; do
    url=$(gh pr create --base main --head "$br" --title "Candidate directions from $p (#$n)" --body-file "$work/directions-pr.md") && break
    sleep $(( i * 5 ))
    url=$(gh pr list --state open --head "$br" --json url --jq '.[0].url // empty' 2>/dev/null) && [ -n "$url" ] && break
    url=""
  done
  [ -n "$url" ] || { log "candidates of $p: the pull request could not be opened (branch $br pushed)"; return 2; }
  log "== candidate directions from $p (#$n): ${k:-?} entries, pull request ${url##*/}"
  record_event directions - "$n" "$p: ${k:-?} candidate directions (pull request #${url##*/})"
  return 0
}
# candidates_pass: the jobs without an open pull request get one; a conflicting one is closed (made
# again at the next pass); one whose CI failed after a rerun waits for the owner. 0 if it acted.
candidates_pass() {
  local f n h p rc did=1 r_n r_h br draft mg role target labels ci
  while IFS=$'\t' read -r r_n r_h br draft mg role target labels ci; do
    [ "$role" = loop ] || continue
    has_label "$labels" needs-human && continue
    if [ "$mg" = CONFLICTING ]; then
      if is_dry; then log "dry run: would close the conflicting pull request #$r_n of candidate directions"; continue; fi
      printf 'Closed by the loop: it conflicts with `main`. The candidate directions of `%s` are made again on the new `main`.\n' "$target" > "$work/close.md"
      post_comment "$r_n" scripted-closed "$r_h" "$work/close.md" >/dev/null
      gh pr close "$r_n" --delete-branch >/dev/null 2>&1 && { log "#$r_n (candidate directions) conflicts: closed"; did=0; }
      grep -vxF "loop $target" "$BUSY" > "$BUSY.tmp"; mv "$BUSY.tmp" "$BUSY"
    elif [ "$(ci_effective "$r_h" "$ci")" = failed ]; then
      escalate "$r_n" "the CI of a scripted pull request of candidate directions failed"
    fi
  done < "$ROWS"
  for f in "$INCOGNITA_STATE/candidates"/*; do
    [ -f "$f" ] || continue
    read -r n h p < "$f" || continue
    grep -qxF "loop $p" "$BUSY" && continue
    rc=0; directions_pr "$n" "$h" "$p" || rc=$?
    case "$rc" in
      0) did=0; is_dry && return 0 ;;
      3) is_dry || rm -f "$f" ;;
      *) if [ "$(counter_inc "candidates-fail $p")" -ge 3 ]; then
           rm -f "$f"; record_event needs-human - "$n" "candidate directions of $p could not be added (3 failures)"
         fi ;;
    esac
  done
  return $did
}
# merge_trailers <role> <target> <H> <statuses>: the trailers of a merge commit, read by
# scripts/certify.py (which referees accepted a paper).
merge_trailers() {
  local reviews rb
  case "$(pr_kind "$1")" in
    paper) reviews="referee-scope=$(verdict_in "$4" "Referee scope" referee-scope) referee-proofs=$(verdict_in "$4" "Referee proofs" referee-proofs)" ;;
    statements) reviews="review-statements=$(verdict_in "$4" "Incognita review" review-statements)" ;;
    roadmap) reviews="review-roadmap=$(verdict_in "$4" "Incognita review" review-roadmap) loop=$(verdict_in "$4" "Incognita loop" loop)" ;;
    scripted) reviews="loop=$(verdict_in "$4" "Incognita loop" loop)" ;;
    *) reviews="review-pr=$(verdict_in "$4" "Incognita review" review-pr)" ;;
  esac
  # Tau Ceti's rubrics, for a Lean pull request: rubrics=<rubric>:<verdict>,...
  rb=$(rubric_verdicts "$4" | awk '$2 != "none" { printf "%s%s:%s", s, $1, $2; s = "," }')
  [ -n "$rb" ] && reviews="$reviews rubrics=$rb"
  printf 'Incognita-Role: %s\nIncognita-Target: %s\nIncognita-Head: %s\nIncognita-Reviews: %s\n' "$1" "$2" "$3" "$reviews"
}

# ---------------------------------------------------------------- merge (D13, D15): one per pass
NEEDS_REBASE=""
try_merge() {
  local n H br draft mg role target labels ci kind mb cats c bad eff paper title scr ah raw words
  while IFS=$'\t' read -r n H br draft mg role target labels ci; do
    [ "$draft" = ready ] || continue
    has_label "$labels" needs-human || has_label "$labels" incomplete || has_label "$labels" rejected \
      || has_label "$labels" veto && continue
    [ "$mg" = MERGEABLE ] || continue
    [ "$ci" = SUCCESS ] || continue
    if [ "$MAIN_RED" = 1 ] && ! { [ "$role" = fix-pr ] && [ "$target" = main ]; }; then continue; fi
    kind=$(pr_kind "$role")
    load_sts "$H" || continue
    scr=$(verdict_in "$STS_CUR" "Incognita loop" loop)
    case "$kind" in
      paper)
        [ "$(verdict_in "$STS_CUR" "Referee scope" referee-scope)" = accept ] \
          && [ "$(verdict_in "$STS_CUR" "Referee proofs" referee-proofs)" = accept ] \
          && [ "$(verdict_in "$STS_CUR" "Incognita review" referees)" = accept ] || continue ;;
      statements) [ "$(verdict_in "$STS_CUR" "Incognita review" review-statements)" = approve ] || continue ;;
      # A roadmap proposal merges only after the scripted approval (roadmap_approvals), and never
      # after a veto of the owner, even one written after the approval (S5).
      roadmap)
        [ "$(verdict_in "$STS_CUR" "Incognita review" review-roadmap)" = approve ] && [ "$scr" = approved ] || continue
        raw=$(ghr api --paginate "repos/$GH_REPO/issues/$n/comments?per_page=100") || continue
        words=$(owner_words "$raw")
        if [ "${words%% *}" = veto ]; then
          mark_has "vetoed $H" || { log "#$n: vetoed by the owner after its approval: not merged"; is_dry || mark_set "vetoed $H"
            record_event roadmap-vetoed - "$n" "vetoed after the scripted approval"; }
          continue
        fi ;;
      # The loop's own pull request of candidate directions: its status, then verify-scripted below.
      scripted) [ "$scr" = directions ] || continue ;;
      *) [ "$(verdict_in "$STS_CUR" "Incognita review" review-pr)" = approve ] || continue ;;
    esac
    fetch_pr_head "$n" "$H" || continue
    mb=$(repo_git merge-base origin/main "$H") || continue
    # A Lean pull request: every rubric of INCOGNITA_RUBRICS approves this very head (owner,
    # 2026-11-17: as in LMLExplore); a verdict on an older head is stale and does not count.
    if is_lean_pr "$role" "$mb" "$H" && [ "$(rubrics_state "$STS_CUR")" != approve ]; then continue; fi
    # Lean changes merge only on top of main (D13); checked first, so that a pull request that waits
    # for the owner is kept rebased too.
    if repo_git diff --name-only --no-renames "$mb" "$H" | grep -qE '\.(lean|lock)$' \
        && ! repo_git merge-base --is-ancestor origin/main "$H"; then
      NEEDS_REBASE="$NEEDS_REBASE $n"
      continue
    fi
    # A scripted commit of the loop on top of the reviewed head is checked apart; the agent's part
    # is merge-base..its parent. A scripted pull request is checked whole.
    ah=$H
    if [ "$kind" = scripted ]; then
      if ! certify_py verify-scripted --kind directions --parent "$mb" --head "$H" > "$work/scr.log" 2>&1; then
        log "#$n: the scripted pull request does not check: $(tail -n 2 "$work/scr.log" | tr '\n' ' ')"
        escalate "$n" "scripted pull request refused at merge time"
        continue
      fi
    elif [ "$scr" = approved ]; then
      ah=$(repo_git rev-parse "$H^") || continue
      if ! certify_py verify-scripted --kind "$scr" --parent "$ah" --head "$H" > "$work/scr.log" 2>&1; then
        log "#$n: the scripted commit does not check: $(tail -n 2 "$work/scr.log" | tr '\n' ' ')"
        escalate "$n" "scripted commit refused at merge time"
        continue
      fi
    fi
    # Categories: every path the agent changed in an enabled category (a scripted approval merges
    # the category `roadmap`; a scripted pull request of candidate directions is `directions`).
    bad=""
    if [ "$kind" = scripted ]; then cats=directions
    else
      cats=$(repo_git diff --raw --no-renames --no-abbrev "$mb" "$ah" \
        | awk -F'\t' '{ split($1, m, " "); print m[5] "\t" $2 }' \
        | while IFS=$'\t' read -r st path; do path_category "$kind" "$path" "$st"; done | sort -u | tr '\n' ' ')
    fi
    for c in $cats; do
      [ "$c" = roadmap ] && [ "$kind" = roadmap ] && [ "$scr" = approved ] && continue
      { [ "$c" != other ] && [ "$c" != roadmap ] && automerge_enabled "$c"; } || bad="$bad $c"
    done
    if [ -n "$bad" ]; then
      mark_has "owner-merge $H" || { log "#$n is ready but waits for the owner (categories:$bad)"; mark_set "owner-merge $H"
        record_event owner-merge - "$n" "categories:$bad"; }
      continue
    fi
    # A proof/garden PR may never sneak in new Lean definitions; a statements PR (reviewed by
    # review-statements) is explicitly allowed to add definitions once `statements` is in
    # INCOGNITA_AUTOMERGE (owner, 2026-12-01).
    if [ "$kind" != statements ] && in_list proofs "$cats" && ! adds_only_theorems "$mb" "$ah"; then
      mark_has "owner-merge $H" || { log "#$n adds definitions: waits for the owner"; mark_set "owner-merge $H"
        record_event owner-merge - "$n" "adds definitions"; }
      continue
    fi
    # Defence in depth: the whitelist of the role that opened the PR, again, on the agent's part.
    case "$role" in fix-pr) eff=fix-main ;; *) eff=$role ;; esac
    paper=$(repo_git diff --name-only --no-renames "$mb" "$ah" -- papers | sed -n -E 's#^papers/(P[^/]+)/.*#\1#p' | head -n 1)
    case "$role" in
      formalize-statements|prove) paper=$(paper_of_num "$(paper_num "$target")" || echo "$target") ;;
      # A new version of an accepted paper (an erratum, a dependency check, or a presentation
      # revision of the owner, AGENTS.md 5.6): the paper named by the target, as in agent.sh.
      revise) if [[ "$target" =~ ^P[0-9]+-[A-Za-z0-9-]+$ ]]; then paper=$target; fi ;;
      loop) paper=$target ;;
    esac
    if [ "$kind" != scripted ] && ! check_paths "$eff" "$paper" "$mb" "$ah" 2>"$work/paths.log"; then
      log "#$n: paths refused at merge time:"; cat "$work/paths.log" >&2
      escalate "$n" "paths refused at merge time"
      continue
    fi
    title=$(jq -r --argjson n "$n" '.[] | select(.number == $n) | .title' "$PRS" | one_line 200)
    if is_dry; then log "dry run: would merge #$n ($kind, categories: $(echo $cats)) at ${H:0:12}"; return 0; fi
    set_activity "merging #$n"
    if ghr api -X PUT "repos/$GH_REPO/pulls/$n/merge" -f sha="$H" -f merge_method=squash \
        -f commit_title="$title (#$n)" \
        -f commit_message="Merged by the Incognita loop: role $role, target $target, categories $(echo $cats), reviews on $H.

$(merge_trailers "$role" "$target" "$H" "$STS_CUR")" >/dev/null; then
      log "== merged #$n ($kind: $(echo $cats)) $title"
      record_event merge "$role" "$n" "$kind $(echo $cats) — $title"
      gh api -X DELETE "repos/$GH_REPO/git/refs/heads/$br" >/dev/null 2>&1 || true
      # An accepted paper: its accepted open questions become candidate directions, by a scripted
      # pull request of their own (directions_pr), now that the paper is on main.
      [ "$kind" = paper ] && [ -n "$paper" ] && candidates_job "$n" "$H" "$paper"
      return 0
    fi
    log "merge of #$n failed"
  done < "$ROWS"
  return 1
}

# ---------------------------------------------------------------- roadmap proposals (AGENTS.md section 4)
# A proposal that review-roadmap approved is approved by the loop (a scripted commit sets its status
# to `approved`, with the dates; then try_merge merges it): at once if the owner comments
# `approve`; inside an existing domain, after INCOGNITA_VETO_NIGHTS nights without veto (the label
# `veto`, or a comment of the owner starting with `veto`). A new domain needs the owner's comment.
open_window() {  # pr H kind text: post a trusted comment of this kind, once per head
  mark_has "$3 $2" && return 0
  printf '%s\n' "$4" > "$work/window.md"
  post_comment "$1" "$3" "$2" "$work/window.md" >/dev/null || return 1
  is_dry || mark_set "$3 $2"
  record_event "$3" - "$1" "$(head -n 1 "$work/window.md")"
}
roadmap_approvals() {
  local n H br draft mg role target labels ci raw tc prop words win end text mb rc today=$INCOGNITA_NIGHT
  while IFS=$'\t' read -r n H br draft mg role target labels ci; do
    [ "$role" = propose-roadmap ] && [ "$draft" = ready ] && [ "$ci" = SUCCESS ] && [ "$mg" = MERGEABLE ] || continue
    has_label "$labels" needs-human || has_label "$labels" rejected && continue
    load_sts "$H" || continue
    [ "$(verdict_in "$STS_CUR" "Incognita review" review-roadmap)" = approve ] || continue
    [ "$(verdict_in "$STS_CUR" "Incognita loop" loop)" = none ] || continue
    fetch_pr_head "$n" "$H" || continue
    mb=$(repo_git merge-base origin/main "$H") || continue
    if ! prop=$(certify_py proposal --base "$mb" --head "$H" 2>"$work/prop.log"); then
      log "#$n: not a valid roadmap proposal: $(tr '\n' ' ' < "$work/prop.log")"
      escalate "$n" "invalid roadmap proposal"; continue
    fi
    set -- $prop   # new <Name> <domain> existing|new, or extension <R>/X<k> <domain> existing
    raw=$(ghr api --paginate "repos/$GH_REPO/issues/$n/comments?per_page=100") || continue
    tc=$(trusted_of "$raw") || continue
    words=$(owner_words "$raw")
    if has_label "$labels" veto || [ "${words%% *}" = veto ]; then
      mark_has "vetoed $H" || { log "#$n: vetoed by the owner"; is_dry || mark_set "vetoed $H"
        record_event roadmap-vetoed - "$n" "$1 $2"; }
      continue
    fi
    # The veto window of this content: the latest `veto-window` comment, unless an agent pushed
    # (a fix round) after it.
    win=$(jq -r '([.[] | select(.kind == "veto-window")] | last) as $w
      | if $w == null then ""
        elif ([.[] | select(.kind == "fix-pr" and .created_at > $w.created_at)] | length) > 0 then ""
        else ($w.body | capture("Window: (?<s>[0-9]{4}-[0-9]{2}-[0-9]{2}) to (?<e>[0-9]{4}-[0-9]{2}-[0-9]{2})") | "\(.s) \(.e)") // "" end' <<< "$tc")
    # An approval of the owner counts only for the content he saw and that review-roadmap approved:
    # not before the last fix round, nor before the latest review-roadmap report (S5).
    if [ "${words%% *}" = approve ] && [ -n "$(jq -r --arg d "${words#* }" '[.[] | select((.kind == "fix-pr" or .kind == "review-roadmap") and .created_at > $d)] | first | .created_at // empty' <<< "$tc")" ]; then
      words=""
    fi
    if [ "${words%% *}" = approve ]; then
      text="by the owner's comment of ${words#* }, after review-roadmap approved pull request #$n; scripted by the loop on $today"
    elif [ "$4" = new ]; then
      open_window "$n" "$H" owner-approval "Review-roadmap approved this proposal ($1 $2), in the new domain \`$3\`: a new domain needs the owner's approval. Comment \`approve\` to approve it (the loop then sets its status and merges it), or \`veto\`."
      continue
    elif [ -z "$win" ]; then
      end=$(date -d "$today + $INCOGNITA_VETO_NIGHTS days" +%F)
      mark_has "veto-window $H" && continue
      open_window "$n" "$H" veto-window "Veto window: review-roadmap approved this proposal ($1 $2, domain \`$3\`). Unless the owner vetoes it (a comment starting with \`veto\`, or the label \`veto\`), the loop approves and merges it on the night of $end: a scripted commit sets its status to \`approved\`, with these dates. A comment starting with \`approve\` approves it at once.
Window: $today to $end"
      continue
    else
      end=${win#* }
      [ "$(days_between "$end" "$today")" -ge 0 ] || continue
      text="by the loop on $today: review-roadmap approved pull request #$n; veto window ${win% *} to $end without veto"
    fi
    rc=0
    scripted_commit "$n" "$H" "$br" approved "Incognita loop: roadmap proposal approved (#$n)" \
      approve-roadmap --base "$mb" --text "$text" || rc=$?
    if [ "$rc" = 0 ]; then record_event roadmap-approved - "$n" "$1 $2 ($3): approved $text"; return 0; fi
  done < "$ROWS"
  return 1
}

# ---------------------------------------------------------------- mechanical rebase (D13)
mech_rebase() {  # pr H branch: 0 rebased and pushed, 1 needs an agent, 2 error, 3 nothing to do
  local n=$1 h=$2 br=$3 wt=$INCOGNITA_HOME/work/rebase-$1 gd newh i conflicted f
  fetch_pr_head "$n" "$h" || return 2
  repo_git merge-base --is-ancestor origin/main "$h" && return 3
  if is_dry; then log "dry run: would rebase #$n on main"; return 3; fi
  set_activity "rebasing #$n"
  repo_git worktree remove --force "$wt" >/dev/null 2>&1; rm -rf "$wt"; repo_git worktree prune
  repo_git worktree add -q --detach "$wt" "$h" || return 2
  local g=(git -C "$wt" -c core.hooksPath=/dev/null -c core.fsmonitor=false
           -c "user.name=$INCOGNITA_BOT_NAME" -c "user.email=$INCOGNITA_BOT_EMAIL")
  gd=$("${g[@]}" rev-parse --absolute-git-dir)
  GIT_EDITOR=true "${g[@]}" rebase -q origin/main >/dev/null 2>&1
  for i in $(seq 1 300); do
    [ -d "$gd/rebase-merge" ] || [ -d "$gd/rebase-apply" ] || break
    conflicted=$("${g[@]}" -c core.quotePath=false diff --name-only --diff-filter=U)
    # One path per line (a path may contain spaces: never split on them).
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      if in_list "$f" "$ROOT_FILES" && resolve_imports "$wt" "$f"; then
        "${g[@]}" add -- "$f"
      else
        log "#$n: conflict on $f: left to fix-pr"
        "${g[@]}" rebase --abort >/dev/null 2>&1
        repo_git worktree remove --force "$wt" >/dev/null 2>&1
        mark_set "rebase-failed $h"
        return 1
      fi
    done <<< "$conflicted"
    GIT_EDITOR=true "${g[@]}" rebase --continue >/dev/null 2>&1 \
      || { [ -z "$("${g[@]}" diff --name-only --diff-filter=U)" ] && GIT_EDITOR=true "${g[@]}" rebase --skip >/dev/null 2>&1; }
  done
  if [ -d "$gd/rebase-merge" ] || [ -d "$gd/rebase-apply" ]; then
    "${g[@]}" rebase --abort >/dev/null 2>&1; repo_git worktree remove --force "$wt" >/dev/null 2>&1
    mark_set "rebase-failed $h"; return 1
  fi
  newh=$("${g[@]}" rev-parse HEAD)
  repo_git worktree remove --force "$wt" >/dev/null 2>&1
  [ "$newh" = "$h" ] && return 3
  if ! repo_git push -q --force-with-lease="refs/heads/$br:$h" origin "$newh:refs/heads/$br"; then
    log "#$n: push of the rebase refused (the branch moved)"; return 2
  fi
  local copied=no
  # Statuses follow the rebase only if the pull request adds and removes the same lines (D13).
  if same_change "$h" "$newh" && load_sts "$h"; then
    local ctx state trusted desc
    while IFS=$'\t' read -r ctx state trusted desc; do
      [ "$trusted" = yes ] || continue
      # The rubrics' statuses too: the pull request adds and removes the same lines.
      case "$ctx" in "Referee scope"|"Referee proofs"|"Incognita review"|"Incognita loop"|"Incognita rubric/"*) ;; *) continue ;; esac
      set_status_kept "$newh" "$ctx" "$state" "${desc%% copied-from=*} copied-from=${h:0:12}"; copied=yes
    done <<< "$STS_CUR"
  fi
  printf 'Rebased on `main` by the script (no agent): `%s` → `%s`. Reviews copied: %s.\n' \
    "${h:0:12}" "${newh:0:12}" "$copied" > "$work/rebase.md"
  post_comment "$n" rebase "$newh" "$work/rebase.md" >/dev/null
  log "== rebased #$n: ${h:0:12} -> ${newh:0:12} (statuses copied: $copied)"
  record_event rebase - "$n" "statuses copied: $copied"
  return 0
}

# ---------------------------------------------------------------- what to do (SPEC 3.4, D5, D6)
paper_open_errata() {  # paper: disputed, not yet revised (an errata entry with neither "Revised in" nor "Resolved by")
  [ -n "$(disputed_entries "$1")" ]
}
needs_statements() {  # paper: no frozen statement yet, entries waiting for corrected statements, or
                      # results of the paper without a frozen statement (owner, 2026-12-01)
  [ -z "$(locks_of "$1")" ] || [ -n "$(freeze_entries "$1")" ] || has_unfrozen "$1"
}
# has_unfrozen <paper>: some result of the paper has no frozen statement yet (certify.py unfrozen,
# read once per pass). Non-zero when unknown: no task is started on an unknown.
has_unfrozen() {
  [ "$UNFROZEN_OK" = 1 ] && printf '%s\n' "$UNFROZEN" | awk -v p="$1" '$1 == p { f = 1 } END { exit !f }'
}
# unfrozen_results <paper>: those results, space-separated (empty if none or unknown).
unfrozen_results() {
  [ "$UNFROZEN_OK" = 1 ] && printf '%s\n' "$UNFROZEN" | awk -v p="$1" '$1 == p { $1 = ""; sub(/^ /, ""); print }'
}
# lean_verified <paper>: level 2 (AGENTS.md section 9): every frozen statement proved, every result of
# the paper frozen and no entry waiting for a statement. Unknown counts as not verified.
lean_verified() {
  [ "$(statements_state "$1")" = verified ] && [ "$UNFROZEN_OK" = 1 ] && ! has_unfrozen "$1" \
    && [ -z "$(freeze_entries "$1")" ]
}
# statements_state <paper>: none | open | verified | settled, from the audit status of main. Frozen
# statements superseded by a resolved erratum or correction (papers/README.md) do not count.
# open: some statement is still open (prove has work); verified: all proved; settled: none open,
# some refuted (the paper is disputed or its corrected statements are frozen).
statements_state() {
  local n locks sup
  locks=$(locks_of "$1")
  [ -n "$locks" ] || { echo none; return; }
  n=$(paper_num "$1")
  if [ "$AUDIT_OK" != 1 ]; then echo open; return; fi
  sup=$(superseded "$1" | tr '\n' ' ')
  printf '%s\n' "$AUDIT" | awk -v n="$n" -v sup=" $sup " "$AWK_NUM"'
    num($1) == n + 0 && index(sup, " " $2 " ") == 0 { seen = 1; if ($3 == "open") o = 1; else if ($3 == "refuted") r = 1 }
    END { if (o || !seen) print "open"; else if (r) print "settled"; else print "verified" }'
}
# definitions_papers <roadmap>: the `definitions` papers of the roadmap on main.
definitions_papers() {
  local p
  for p in $(papers_on_main); do
    [ "$(meta_get "$p" roadmap)" = "$1" ] && [ "$(meta_get "$p" kind)" = definitions ] && echo "$p"
  done
}
# statements_ready <paper>: formalize-statements may start (L6): no other statements pull request
# open in its roadmap; the roadmap's definitions paper on main with frozen statements (unless this
# is it); every paper it depends on with frozen statements.
statements_ready() {
  local p=$1 r k d t dp
  r=$(meta_get "$p" roadmap); k=$(meta_get "$p" kind)
  for t in $(awk -F'\t' '$6 == "formalize-statements" { print $7 }' "$ROWS"); do
    d=$(paper_of_num "$(paper_num "$t")") || d=$t
    [ "$(meta_get "$d" roadmap)" = "$r" ] && return 1
  done
  if [ "$k" != definitions ]; then
    d=$(definitions_papers "$r")
    [ -n "$d" ] || return 1
    for t in $d; do [ -n "$(locks_of "$t")" ] || return 1; done
  fi
  for dp in $(show_main "papers/$p/META.toml" | grep -oE '"P[0-9]{3}v[0-9]+:' | tr -d '"' | sort -u); do
    d=$(paper_of_num "$(paper_num "$dp")") || return 1
    [ -n "$(locks_of "$d")" ] || return 1
  done
  return 0
}
pick_statements() {  # paper: a formalize-statements task on it, if it is not disputed and may start (one
                     # statements pull request per roadmap, the dependencies first: statements_ready)
  paper_open_errata "$1" && return 1
  is_busy formalize-statements "$1" && return 1
  statements_ready "$1" || return 1
  pick formalize-statements "$1" "" ""
}
accepted_unverified() {  # roadmap: papers on main not verified yet (D5 cap)
  local r=$1 p c=0
  for p in $(papers_on_main); do
    [ "$(meta_get "$p" roadmap)" = "$r" ] || continue
    [ "$(meta_get "$p" kind)" = definitions ] && continue
    paper_open_errata "$p" && continue
    lean_verified "$p" || c=$(( c + 1 ))
  done
  echo "$c"
}
in_review() { grep -cxF "write-paper $1" "$BUSY"; }
has_material() {  # something to garden: a Lean-verified paper on main (level 2: every result frozen,
  # every frozen statement proved; owner, 2026-11-17: no gardening before a paper is entirely
  # Lean-verified; 2026-12-01: entirely means the whole paper)
  local p
  for p in $(papers_on_main); do lean_verified "$p" && return 0; done
  return 1
}
bib_targets() {  # the papers that wait for the bibliographer: external papers without source notes,
                 # verified internal papers without an attribution audit. Non-zero (nothing
                 # printed) if main cannot be read: a failed read is never "missing".
  local p src notes attr
  repo_git rev-parse -q --verify origin/main >/dev/null || return 1
  notes=$(repo_git ls-tree --name-only origin/main literature/notes/ 2>/dev/null) || return 1
  attr=$(repo_git ls-tree --name-only origin/main catalogue/attribution/ 2>/dev/null) || return 1
  for p in $(papers_on_main); do
    if [ "$(meta_get "$p" kind)" = external ]; then
      src=$(meta_get "$p" source | tr -d '[]')
      [ -n "$src" ] && [[ "$src" =~ ^[A-Za-z0-9_.-]+$ ]] \
        && ! grep -qxF "literature/notes/$src.md" <<< "$notes" && { echo "$p"; continue; }
    fi
    # Novelty lives in catalogue/attribution/<prefix>.md (proof markers are additions only).
    [ "$AUDIT_OK" = 1 ] && [ "$(meta_get "$p" kind)" = internal ] \
      && lean_verified "$p" \
      && ! grep -qxF "catalogue/attribution/$(printf '%s' "$p" | sed -E 's/^(P[0-9]+).*/\1/').md" <<< "$attr" \
      && echo "$p"
  done
  return 0
}
pick_rotation() {  # garden / bibliographer, alternately
  local first second r
  if [ "$(cat "$INCOGNITA_STATE/last-rotation" 2>/dev/null)" = garden ]; then first=bibliographer second=garden
  else first=garden second=bibliographer; fi
  for r in $first $second; do
    is_busy "$r" "*" && continue
    [ "$r" = garden ] && ! has_material && continue
    pick "$r" - "" "Regular $r pass (rotation)." && return 0
  done
  return 1
}
# exhausted <roadmap>: no free item (D, F, C) on main (scripts/certify.py items --free), or the
# draw of a write-paper task found none since the items last changed (scripts/certify.py draw; mark
# set by scripts/agent.sh).
# 0 exhausted, 1 not, 2 unknown: a failing certify.py is never "no free item" (2026-11-25 audit).
exhausted() {
  local h free
  if ! free=$(certify_py items "$1" --free 2>/dev/null); then
    log "certify.py items $1 failed: its items are unknown (neither exhausted nor writable)"; return 2
  fi
  [ -z "$free" ] && return 0
  h=$(certify_py items-hash "$1" 2>/dev/null) && mark_has "exhausted $1 $h"
}
# roadmaps_waiting: approved roadmaps whose KNOWN.md the owner has not reviewed yet.
roadmaps_waiting() {
  local r c=0
  for r in $(ls_main roadmaps); do
    show_main "roadmaps/$r/ROADMAP.md" | grep -q '^| Status | \*\*approved' || continue
    show_main "roadmaps/$r/KNOWN.md" | head -n 1 | grep -Eq '^Reviewed by owner:[[:space:]]*[0-9]' || c=$(( c + 1 ))
  done
  echo "$c"
}
propose_note() {  # why: the situation line of a propose-roadmap task
  local w
  w=$(roadmaps_waiting)
  if [ "$w" -ge "$INCOGNITA_ROADMAPS_WAITING_MAX" ]; then
    printf '%s Only an extension of an approved roadmap may be proposed now: %s approved roadmaps already wait for the owner to review their KNOWN.md.' "$1" "$w"
  else
    printf '%s A new roadmap or an extension of an approved roadmap may be proposed.' "$1"
  fi
}
propose_due() {  # the periodic proposal: INCOGNITA_PROPOSE_EVERY nights since the last one
  local last
  [ "$INCOGNITA_PROPOSE_EVERY" -gt 0 ] || return 1
  last=$(cat "$INCOGNITA_STATE/last-propose-night" 2>/dev/null || cat "$INCOGNITA_STATE/first-night" 2>/dev/null || echo "$INCOGNITA_NIGHT")
  [ "$(days_between "$last" "$INCOGNITA_NIGHT")" -ge "$INCOGNITA_PROPOSE_EVERY" ]
}
pick_write_paper() {  # cap: fewer than this many papers in review in the roadmap
  local cap=$1 r best="" bestc=999 c rcap rc
  for r in $(roadmaps_writable); do
    rc=0; exhausted "$r" || rc=$?; [ "$rc" = 1 ] || continue   # exhausted, or its items unknown
    c=$(in_review "$r")
    # One paper at a time while the roadmap's definitions paper is not on main (L6).
    rcap=$cap; [ -n "$(definitions_papers "$r")" ] || rcap=1
    [ "$c" -lt "$rcap" ] || continue
    [ "$(accepted_unverified "$r")" -lt "$INCOGNITA_ACCEPTED_UNVERIFIED_MAX" ] || continue
    can_try write-paper "$r" || continue
    [ "$c" -lt "$bestc" ] && { best=$r; bestc=$c; }
  done
  [ -n "$best" ] && pick write-paper "$best" "" ""
}

choose_task() {
  T_ROLE="" T_TARGET="" T_HEAD="" T_NOTE="" T_BUDGET=0 QUOTA_SKIP=""
  local n H br draft mg role target labels ci kind cie sc pv rv rounds fixes fixer reopened lean rb lr bh ds tc
  local fixes_list="" reviews_list=""
  # 1. main is red: one fix-main task. Until it is green again, no other task starts but the work on
  #    the pull request that fixes main (its repairs, its review): a red main would make every
  #    other build fail, and every writing task start from a broken base.
  if [ "$MAIN_RED" = 1 ] && ! is_busy fix-pr main; then
    pick fix-pr main "" "The build of main is red." && return 0
  fi
  # 2-3. Agents' PRs: fixes and revisions first, then reviews (oldest PR first).
  while IFS=$'\t' read -r n H br draft mg role target labels ci; do
    has_label "$labels" needs-human || has_label "$labels" rejected && continue
    if [ "$MAIN_RED" = 1 ] && ! { [ "$role" = fix-pr ] && [ "$target" = main ]; }; then continue; fi
    in_list "$n" "${REBASED:-}" && continue   # rebased in this pass: its new head is not read yet
    kind=$(pr_kind "$role")
    [ "$kind" = scripted ] && continue   # the loop's own pull requests: candidates_pass, try_merge
    fixes=$(counter_get "fix-rounds $n")
    # Repairs (failed build, conflict, incomplete draft): `revise` for a paper PR (a repair round,
    # not a revision round), `fix-pr` for any other.
    fixer=fix-pr
    [ "$kind" = paper ] && fixer=revise
    # A paper is never closed for repairs (owner, 2026-11-15: P001 was closed after a conflict made by
    # other merges): only referees reject a paper. Real failures still park it (INCOGNITA_PARK_AFTER).
    if [ "$draft" = draft ]; then
      # A new paper in its research phase (AGENTS.md §3; owner, 2026-12-19): draft-judge rates each
      # new head, a research round (revise) answers it, until draft_state (scripts/lib.sh) submits it.
      # A draft also labelled `incomplete` (a round stopped before the end) is continued first, below.
      if [ "$role" = write-paper ] && has_label "$labels" research && ! has_label "$labels" incomplete; then
        tc=$(trusted_comments "$n") || continue   # unknown, not "never judged"
        ds=$(draft_state "$tc" "$(counter_get "stall $n")") || continue
        case "$ds" in
          judge) reviews_list="$reviews_list draft-judge:$n:$H:-" ;;
          submit*) submit_draft "$n" "$H" "${ds#submit }" ;;   # refereed from the next pass on
          continue*)
            [ "$(night_rounds revise "$n")" -ge "$INCOGNITA_DRAFT_ROUNDS_NIGHT" ] && continue
            ds=${ds#continue }   # "<score> <judgements>"
            fixes_list="$fixes_list revise:$n:$H:judged-${ds% *}-${ds#* }" ;;
        esac
        continue
      fi
      has_label "$labels" incomplete || continue
      if [ "$kind" != paper ] && [ "$fixes" -ge "$INCOGNITA_FIX_LIMIT" ]; then
        escalate "$n" "still incomplete after $fixes rounds"
        continue
      fi
      # A new paper is continued as long as it progresses (owner, 2026-11-23: no limit on the rounds,
      # a hard question needs many); after INCOGNITA_SET_ASIDE_AFTER rounds in a row without progress
      # (scripts/agent.sh, note_progress) it is set aside. Cuts by the quota do not count.
      if [ "$role" = write-paper ] && [ "$(counter_get "stall $n")" -ge "$INCOGNITA_SET_ASIDE_AFTER" ]; then
        # A draft that draft-judge has rated has a paper: it goes to the referees as it stands; a draft
        # never rated is set aside (AGENTS.md §3).
        if has_label "$labels" research; then
          tc=$(trusted_comments "$n") || continue   # unknown: decided at a later pass
        else tc='[]'; fi
        if jq -e 'any(.[]; .kind == "draft-judge")' <<<"$tc" >/dev/null; then
          submit_draft "$n" "$H" "$(counter_get "stall $n") rounds in a row without a new result after a judgement"
        else
          close_set_aside "$n" "$H" "$(counter_get "stall $n") continuation rounds in a row without progress" "$(pr_title_of "$n")"
        fi
        continue
      fi
      # At most INCOGNITA_DRAFT_ROUNDS_NIGHT rounds of one paper draft per night (cut rounds aside).
      if [ "$role" = write-paper ] && [ "$(night_rounds "$fixer" "$n")" -ge "$INCOGNITA_DRAFT_ROUNDS_NIGHT" ]; then
        continue
      fi
      fixes_list="$fixes_list $fixer:$n:$H:incomplete"
      continue
    fi
    cie=$(ci_effective "$H" "$ci")
    # Repairs of a paper's failed build, in a row: reset by a green build.
    if [ "$cie" = success ] && [ "$kind" = paper ] && ! is_dry && [ "$(counter_get "build-repairs $n")" != 0 ]; then
      counter_set "build-repairs $n" 0
    fi
    if [ "$cie" = failed ] || { [ "$mg" = CONFLICTING ] && mark_has "rebase-failed $H"; }; then
      if [ "$kind" != paper ] && [ "$fixes" -ge "$INCOGNITA_FIX_LIMIT" ]; then
        escalate "$n" "$fixes fix rounds without success"
        continue
      fi
      # A paper is never closed for repairs, but a build that stays red after
      # INCOGNITA_PAPER_BUILD_REPAIRS repair rounds in a row (an external cause, a broken tool) goes
      # to the owner: needs-human, its count starting again when he removes the label.
      if [ "$kind" = paper ] && [ "$cie" = failed ] \
          && [ "$(counter_get "build-repairs $n")" -ge "$INCOGNITA_PAPER_BUILD_REPAIRS" ]; then
        escalate "$n" "the build is still red after $(counter_get "build-repairs $n") repair rounds in a row" \
          && { is_dry || counter_set "build-repairs $n" 0; }
        continue
      fi
      fixes_list="$fixes_list $fixer:$n:$H:$([ "$cie" = failed ] && echo build || echo conflict)"
      continue
    fi
    load_sts "$H" || continue
    lean=0 rb=approve
    if [ "$kind" = generic ] || [ "$kind" = statements ]; then
      lr=0; lean_row "$n" "$H" "$role" || lr=$?
      case "$lr" in
        0) lean=1; rb=$(rubrics_state "$STS_CUR")
           # A head no rubric judged yet: approvals of the previous head carried over when proportionate.
           if [ "$rb" = "next $(rubrics_enabled | head -1)" ] && ! rubric_verdicts "$STS_CUR" | grep -qv ' none$'                && carry_rubrics "$n" "$H"; then
             load_sts "$H" || continue
             rb=$(rubrics_state "$STS_CUR")
           fi ;;
        1) ;; *) continue ;; esac
    fi
    if [ "$kind" = paper ]; then
      sc=$(verdict_in "$STS_CUR" "Referee scope" referee-scope)
      pv=$(verdict_in "$STS_CUR" "Referee proofs" referee-proofs)
      reopened=0
      if [ "$sc" = reject ] || [ "$pv" = reject ]; then
        # Closed already for this head and reopened by the owner: one more revision instead (L10).
        if trusted_comments "$n" | jq -e --arg h "$H" 'any(.[]; .kind == "rejected" and .sha == $h)' >/dev/null 2>&1; then
          sc=major reopened=1
        else
          close_rejected "$n" "$H" "a referee rejected the paper"; continue
        fi
      fi
      # The proofs are refereed before a revision even when scope asked for changes, so that one
      # revision round answers both reports (owner, 2026-11-14); only a scope `reject` skips them
      # (and a paper the owner reopened goes to its revision at once).
      if [ "$reopened" = 0 ] && { [ "$sc" = major ] || [ "$sc" = minor ]; } && [ "$pv" = none ]; then
        :   # falls through to the reviews below: referee-proofs on this head
      elif [ "$sc" = major ] || [ "$sc" = minor ] || [ "$pv" = major ] || [ "$pv" = minor ]; then
        rounds=$(revise_rounds "$n") || continue
        set -- $rounds
        # D2: at most INCOGNITA_REVISION_ROUNDS rounds; rounds that changed nothing count half. The round
        # asked for an accumulation of style defects (once per pull request, docs/writing.md section 4)
        # does not count: style never closes a paper (owner, 2026-12-01).
        lim=$(( INCOGNITA_REVISION_ROUNDS + ${3:-0} ))
        if [ "${1:-0}" -ge "$lim" ] \
            || [ $(( ${1:-0} + ${2:-0} )) -ge $(( 2 * lim )) ]; then
          close_rejected "$n" "$H" "gaps remain after ${1:-0} revision rounds (${2:-0} without change)"; continue
        fi
        fixes_list="$fixes_list revise:$n:$H:referees"
        continue
      fi
    else
      case "$kind" in statements) rv=$(verdict_in "$STS_CUR" "Incognita review" review-statements) ;;
                      roadmap) rv=$(verdict_in "$STS_CUR" "Incognita review" review-roadmap) ;;
                      *) rv=$(verdict_in "$STS_CUR" "Incognita review" review-pr) ;; esac
      if [ "$rv" = reject ] && [ "$kind" = roadmap ]; then
        close_rejected "$n" "$H" "review-roadmap rejected the proposal"; continue
      fi
      if [ "$rv" = reject ]; then escalate "$n" "review verdict reject"; continue; fi
      # A Lean pull request (Tau Ceti's rubrics, owner 2026-11-17): a `block` stops the round on this
      # head: a fix round answers it (Tau Ceti: the author narrows or repairs the pull request, or
      # contests the finding); a block on INCOGNITA_BLOCK_LIMIT heads goes to the owner.
      if [ "${rb%% *}" = block ]; then
        bh=$(trusted_comments "$n" | rubric_blocked_heads) && [[ "$bh" =~ ^[0-9]+$ ]] || continue
        if [ "$bh" -ge "$INCOGNITA_BLOCK_LIMIT" ]; then
          escalate "$n" "the rubric ${rb#block } blocked it (a block on $INCOGNITA_BLOCK_LIMIT heads)"; continue
        fi
        if [ "$fixes" -ge "$INCOGNITA_FIX_LIMIT" ]; then escalate "$n" "$fixes fix rounds without approval"; continue; fi
        fixes_list="$fixes_list fix-pr:$n:$H:block-${rb#block }"
        continue
      fi
      # Otherwise every rubric judges the head before a fix round, so that one round answers all the
      # reports (as in Tau Ceti, where only a block stops the round).
      if { [ "$rv" = request_changes ] || [ "$rb" = changes ]; } && [ "$rv" != none ] && [ "${rb%% *}" != next ]; then
        if [ "$fixes" -ge "$INCOGNITA_FIX_LIMIT" ]; then escalate "$n" "$fixes fix rounds without approval"; continue; fi
        fixes_list="$fixes_list fix-pr:$n:$H:review"
        continue
      fi
    fi
    # Reviews: build green, no conflict, no trusted verdict on H for the needed role.
    [ "$cie" = success ] && [ "$mg" != CONFLICTING ] || continue
    if [ "$MAIN_RED" = 1 ] && ! { [ "$role" = fix-pr ] && [ "$target" = main ]; }; then continue; fi
    case "$kind" in
      paper)
        if [ "$sc" = none ]; then reviews_list="$reviews_list referee-scope:$n:$H:-"
        elif [ "$pv" = none ] && { [ "$sc" = accept ] || [ "$sc" = major ] || [ "$sc" = minor ]; }; then reviews_list="$reviews_list referee-proofs:$n:$H:-"; fi ;;
      statements) [ "$rv" = none ] && reviews_list="$reviews_list review-statements:$n:$H:-" ;;
      roadmap) [ "$rv" = none ] && reviews_list="$reviews_list review-roadmap:$n:$H:-" ;;
      *) [ "$rv" = none ] && reviews_list="$reviews_list review-pr:$n:$H:-" ;;
    esac
    # A Lean pull request: its Incognita review first, then Tau Ceti's rubrics, one session each, in
    # order, on the same head.
    if [ "$lean" = 1 ] && [ "$rv" != none ] && [ "${rb%% *}" = next ]; then
      reviews_list="$reviews_list rubric-${rb#next }:$n:$H:-"
    fi
  done < "$ROWS"
  local it r t h why note jd
  for it in $fixes_list $reviews_list; do
    IFS=: read -r r t h why <<< "$it"
    case "$why" in
      build) note="The build failed on the head (after one automatic rerun)." ;;
      conflict) note="The branch conflicts with main and the mechanical rebase failed: rebase it (\`git rebase origin/main\`)." ;;
      judged-*) jd=${why#judged-}   # <score>-<judgements>
        note="Research round of a new paper (AGENTS.md section 3): \`draft-judge\` rated the interest of this draft ${jd%-*}/10, judgement ${jd#*-} of at most $INCOGNITA_DRAFT_JUDGEMENTS (its report: the latest \`draft-judge\` in \`reports.md\`). The research phase ends when \`draft-judge\` rates the paper $INCOGNITA_DRAFT_INTEREST/10 or more, after its judgement $INCOGNITA_DRAFT_JUDGEMENTS, or after a round without a new result; the paper then goes to the referees as it stands, who judge it from scratch. Read the report, decide yourself how to raise the interest of the paper (the strong statement of its item first), and prove it: end the summary with \`Progress: <label>\` (the \`\\label\` of a theorem, proposition, lemma or corollary new in \`paper.tex\`) or \`No progress: <why>\`." ;;
      incomplete) note="Continue the incomplete work of this draft. A new paper: end the summary with \`Progress: <label>\` (a result newly proved: the \`\\label\` of a theorem, proposition, lemma or corollary new in \`paper.tex\`) or \`No progress: <why>\` (AGENTS.md section 3)." ;;
      review) note="The reviewers requested changes on the head: address the latest report of each (for a Lean pull request, its Incognita review and every rubric, \`rubric-<name>\`, in \`reports.md\`)." ;;
      block-*) note="The rubric \`${why#block-}\` (Tau Ceti's review) blocked the head: answer its latest report (\`reports.md\`, kind \`rubric-${why#block-}\`). Fix the problem within the purpose of the pull request; if it cannot be fixed there, or the finding is wrong, change nothing it concerns and say why in the summary (an \`Ask-owner:\` line if the owner must decide)." ;;
      referees) note="The referees found gaps on the head: address their latest reports." ;;
      *) note="" ;;
    esac
    pick "$r" "$t" "$h" "$note" && return 0
  done
  # main is red: no writing task (see 1).
  [ "$MAIN_RED" = 1 ] && return 1
  # 3b. Priority gardening: a Lean-verified paper disputed only by an earlier failed re-check
  #     (after its fix landed, no open errata or statement corrections) is re-verified first so its
  #     dependants are uncapped.
  local p deps dchecks
  if [ "$AUDIT_OK" = 1 ] && ! is_busy garden "*"; then
    local recheck rlist
    recheck=$(certify_py recheck-needed 2>/dev/null) || { log "certify.py recheck-needed failed: skipped"; recheck=""; }
    rlist=""
    for p in $(printf '%s\n' "$recheck" | cut -d' ' -f1); do
      lean_verified "$p" || continue
      rlist="${rlist:+$rlist, }$p ($(printf '%s\n' "$recheck" | awk -v p="$p" '$1 == p { print $2; exit }'))"
    done
    if [ -n "$rlist" ]; then
      pick garden - "" "Priority re-verification after fix: $rlist (every frozen statement is proved, no open errata or statement corrections, still disputed only on an earlier failed re-check: do that check again first, on the same item or the whole paper)." && return 0
    fi
  fi
  # 4. Rotation: garden and bibliographer, regularly (D6, D7).
  if [ "$(counter_get since-rotation)" -ge "$INCOGNITA_ROTATION_EVERY" ]; then
    pick_rotation && return 0
  fi
  # 5. Corrections of accepted papers, before any new proof (owner, 2026-12-22: an erratum may change
  #    statements that `prove` would still work on; AGENTS.md section 3, item 6).
  #    5a. revise: disputed papers (an errata entry neither revised nor resolved).
  for p in $(papers_on_main); do
    paper_open_errata "$p" || continue
    is_busy revise "$p" && continue
    pick revise "$p" "" "The paper is disputed: write its next version." && return 0
  done
  #    5b. formalize-statements: corrected statements to freeze (an erratum revised in a new version,
  #    a statement correction). The definitions papers come first in 5b and 7, not only while they
  #    have no frozen statement (owner, 2026-12-10: P007 waited behind P001 and P004).
  local defs="" rest=""
  for p in $(papers_on_main); do
    if [ "$(meta_get "$p" kind)" = definitions ]; then defs="$defs $p"; else rest="$rest $p"; fi
  done
  for p in $defs $rest; do
    [ -n "$(freeze_entries "$p")" ] || continue
    pick_statements "$p" && return 0
  done
  #    5c. revise: dependency checks, for papers that depend on a library paper revised since they
  #    cited it (an erratum propagates: AGENTS.md section 5.6).
  local dc
  dchecks=$(certify_py depchecks 2>/dev/null) || { log "certify.py depchecks failed: no dependency check in this pass"; dchecks=""; }
  for p in $(printf '%s\n' "$dchecks" | cut -d' ' -f1 | sort -u); do
    paper_open_errata "$p" && continue
    is_busy revise "$p" && continue
    dc=$(printf '%s\n' "$dchecks" | awk -v p="$p" '$1 == p { printf "%s ", $2 }')
    pick revise "$p" "" "Dependency check: ${dc}changed since this paper cited them." && return 0
  done
  # 6. prove: frozen, unproved statements (D5: formalisation first); the papers that more library
  #    papers depend on first, then the oldest (AGENTS.md section 5.6).
  # (A failing certify.py is logged and skips its step: never read as an empty list.)
  if [ "$AUDIT_OK" = 1 ]; then
    deps=$(certify_py dependants 2>/dev/null) || { log "certify.py dependants failed: no prove task in this pass"; deps=""; }
    for p in $(printf '%s\n' "$deps" | sort -k2,2nr -k1,1 | cut -d' ' -f1); do
      [ "$(statements_state "$p")" = open ] || continue
      is_busy prove "$p" && continue
      pick prove "$p" "" "" && return 0
    done
  fi
  # 7. formalize-statements: accepted papers without frozen statements, or with results not frozen
  #    yet (corrected statements: 5b).
  for p in $defs $rest; do
    needs_statements "$p" || continue
    pick_statements "$p" && return 0
  done
  # 8. bibliographer when a paper waits for it (its source notes, or its attribution audit).
  if ! is_busy bibliographer "*"; then
    for p in $(bib_targets); do
      pick bibliographer "$p" "" "The paper $p waits for its source notes or its attribution audit." && return 0
    done
  fi
  #    8b. garden on a Lean-verified paper that lacks a check for level 3 (owner, 2026-12-24: the
  #    rotation alone, one garden every 160 tasks, would leave the papers at level 2). One at a time.
  #    The paper is the target: when its pass fails or waits for the owner, the other papers go on.
  if [ "$AUDIT_OK" = 1 ] && ! garden_running; then
    local l3 checks
    l3=$(certify_py level3-needed 2>/dev/null) || { log "certify.py level3-needed failed: skipped"; l3=""; }
    while read -r p checks; do
      [ -n "$p" ] && lean_verified "$p" && ! is_busy garden "$p" || continue
      pick garden "$p" "" "Level 3 of $p: it still needs ${checks// /, } on the whole paper (agents/roles/garden.md, step 3). Do these checks, on this paper only, one after the other: a commit after each one, as many as the session allows." && return 0
    done <<< "$l3"
  fi
  # 9. propose-roadmap for an approved roadmap with no free item left (AGENTS.md section 4).
  if ! is_busy propose-roadmap "*"; then
    for r in $(roadmaps_writable); do
      exhausted "$r" || continue
      pick propose-roadmap "$r" "" "$(propose_note "The roadmap $r has no free item (direction, known result or candidate direction).")" && return 0
    done
  fi
  # 10. write-paper, below INCOGNITA_PAPERS_IN_REVIEW papers in review per roadmap (the only limit:
  #     the second one, 6 papers when nothing else was ready, is gone; owner, 2026-12-07).
  pick_write_paper "$INCOGNITA_PAPERS_IN_REVIEW" && return 0
  # 11. propose-roadmap every INCOGNITA_PROPOSE_EVERY nights (0, the default: never).
  if ! is_busy propose-roadmap "*" && propose_due; then
    pick propose-roadmap - "" "$(propose_note "Periodic proposal (every $INCOGNITA_PROPOSE_EVERY nights).")" && return 0
  fi
  # Nothing to do: the loop sleeps INCOGNITA_IDLE_SLEEP and looks again (owner, 2026-12-07). No
  # fallback task: garden and bibliographer run when a paper waits for them (3b, 8, 8b) and in the
  # rotation (4). An untargeted pass always finds something to do (garden logs every pass; a
  # bibliographer searched an unpublished manuscript eight times) and cost up to 13 $ while Lean
  # pull requests waited for CI.
  return 1
}

# ---------------------------------------------------------------- one pass
MAIN_RED=0 AUDIT="" AUDIT_OK=0 MAIN_SHA="" UNFROZEN="" UNFROZEN_OK=0
one_pass() {  # 0 did something, 10 idle, 13 every possible task waits for its CLI's quota (QUOTA_SKIP), 11 GitHub unknown, 12 infrastructure failure, 3 logged out, 6 weekly cap
  STS=() LEAN=()
  NEEDS_REBASE=""
  set_activity "pass: reading GitHub"
  local M rc did=0 n H br draft mg role target labels ci k
  M=$(sync_main) || return 11
  MAIN_SHA=$M
  fetch_open_prs > "$PRS" || return 11
  agent_rows "$PRS" | sort -n > "$ROWS" || return 11
  busy_pairs "$PRS" > "$BUSY" || return 11
  # Statuses GitHub refused earlier (set_status_kept): set before anything reads them.
  is_dry || replay_statuses || log "some kept statuses could not be set yet"
  if main_red "$M"; then
    [ "$MAIN_RED" = 1 ] || { log "== main is red (${M:0:12}): no task, no review, no merge but those of fix-main"; record_event main-red - - "${M:0:12}"; }
    MAIN_RED=1
  else MAIN_RED=0; fi
  if AUDIT=$(audit_status); then AUDIT_OK=1; else AUDIT_OK=0; log "audit status of main unknown"; fi
  # Results of accepted papers without a frozen statement (owner, 2026-12-01: Lean-verified means
  # the whole paper). Unknown when certify.py fails: never read as "nothing missing".
  if UNFROZEN=$(certify_py unfrozen 2>/dev/null); then UNFROZEN_OK=1; else UNFROZEN_OK=0; log "certify.py unfrozen failed: results to freeze unknown in this pass"; fi
  # Merge one PR (or add the scripted commit an accepted paper needs first).
  try_merge && did=1
  # Roadmap proposals: veto windows, scripted approvals.
  [ "$MAIN_RED" = 1 ] || { roadmap_approvals && did=1; }
  # Candidate directions of merged papers: the loop's own pull requests.
  [ "$MAIN_RED" = 1 ] || { candidates_pass && did=1; }
  # Mechanical rebases: conflicting agent PRs, ready Lean PRs behind main, and PRs whose build failed
  # on a head behind main (main may have fixed it, or the failure may come from the old base: once
  # per head, before any repair agent; 2026-11-25 audit). At most 2 per pass; a rebased PR waits
  # for its new CI (REBASED: no task on its old head in this pass).
  k=0 REBASED=""
  while IFS=$'\t' read -r n H br draft mg role target labels ci; do
    [ "$k" -lt 2 ] || break
    has_label "$labels" needs-human || has_label "$labels" rejected && continue
    [ "$role" = loop ] && continue   # never rebased: closed and made again (candidates_pass)
    if [ "$mg" = CONFLICTING ] && ! mark_has "rebase-failed $H"; then :
    elif in_list "$n" "$NEEDS_REBASE"; then :
    elif [ "$MAIN_RED" != 1 ] && [ "$mg" = MERGEABLE ] && ! mark_has "ci-rebase $H" \
        && case "$ci" in FAILURE|TIMED_OUT|STARTUP_FAILURE|ERROR) true ;; *) false ;; esac \
        && [ "$(ci_effective "$H" "$ci")" = failed ] \
        && { repo_git cat-file -e "$H^{commit}" 2>/dev/null || fetch_pr_head "$n" "$H"; } \
        && ! repo_git merge-base --is-ancestor origin/main "$H"; then
      is_dry || mark_set "ci-rebase $H"
      log "#$n: the build failed on a head behind main: rebased first"
    else continue; fi
    rc=0; mech_rebase "$n" "$H" "$br" || rc=$?
    k=$(( k + 1 ))
    [ "$rc" = 0 ] && { did=1; REBASED="$REBASED $n"; }
  done < "$ROWS"
  # The weekly cap and the five-hour window of every CLI, read before every task (never waits).
  rc=0; usage_gate || rc=$?
  [ "$rc" = 6 ] && return 6
  if ! is_dry && [ "${INCOGNITA_MAX_TASKS:-0}" -gt 0 ]; then
    local done_tasks
    done_tasks=$(awk -F'\t' '$2 == "task" && $5 !~ /^skip /' "$NIGHT_DIR/events.tsv" 2>/dev/null | wc -l | tr -d ' ')
    if [ "${done_tasks:-0}" -ge "$INCOGNITA_MAX_TASKS" ]; then
      log "== task limit reached ($done_tasks / $INCOGNITA_MAX_TASKS): stopping"
      return 8
    fi
  fi
  # One agent task.
  if ! choose_task; then
    [ "$did" = 1 ] && return 0
    [ -n "$QUOTA_SKIP" ] && return 13
    return 10
  fi
  log "== task: $T_ROLE $T_TARGET${T_HEAD:+ (head ${T_HEAD:0:12})}, budget ${T_BUDGET}s${T_NOTE:+ — $T_NOTE}"
  if is_dry; then
    INCOGNITA_HEAD=$T_HEAD INCOGNITA_TASK_TIMEOUT=$T_BUDGET INCOGNITA_NOTE=$T_NOTE \
      bash "$INCOGNITA_SCRIPTS/agent.sh" "$T_ROLE" "$T_TARGET"
    return 0
  fi
  wait_for_quota || return 0
  [ "$(task_budget "$T_ROLE")" -gt 0 ] || return 0
  T_BUDGET=$(task_budget "$T_ROLE")
  rc=0
  counter_inc since-rotation >/dev/null
  # A check for level 3 (its target is a paper) does not take the turn of the rotation.
  case "$T_ROLE:$T_TARGET" in garden:-|bibliographer:*)
    counter_set since-rotation 0; printf '%s\n' "$T_ROLE" > "$INCOGNITA_STATE/last-rotation" ;;
  esac
  [ "$T_ROLE" = propose-roadmap ] && printf '%s\n' "$INCOGNITA_NIGHT" > "$INCOGNITA_STATE/last-propose-night"
  # In the background, then `wait`: a TERM reaches our trap at once, which stops agent.sh (and its unit).
  INCOGNITA_HEAD=$T_HEAD INCOGNITA_TASK_TIMEOUT=$T_BUDGET INCOGNITA_NOTE=$T_NOTE \
    bash "$INCOGNITA_SCRIPTS/agent.sh" "$T_ROLE" "$T_TARGET" &
  AGENT_PID=$!
  wait "$AGENT_PID" || rc=$?
  AGENT_PID=""
  with_cli "$(role_cli "$T_ROLE")" usage_forget   # the next task reads this CLI's usage again
  case "$rc" in
    0) ;;
    3) return 3 ;;
    4) log "rate limited: the next pass waits for the reset" ;;
    # The agent's ~/work could not be prepared even after one repair: the night stops.
    7) return 7 ;;
    # The infrastructure failed before the session (GitHub, git, the sandbox's preparation): not a
    # failure of the target; the loop backs off.
    5) log "agent.sh $T_ROLE $T_TARGET: infrastructure failure before the session"
       record_event task "$T_ROLE" "$T_TARGET" "skip infrastructure failure before the session"
       return 12 ;;
    *) log "agent.sh $T_ROLE $T_TARGET exited with $rc"; record_attempt "$T_ROLE" "$T_TARGET" fail "agent.sh exit $rc"
       record_event task "$T_ROLE" "$T_TARGET" "fail agent.sh exit $rc" ;;
  esac
  return 0
}

# ---------------------------------------------------------------- main loop
backoff=60 pass=0
while :; do
  if [ "$DEADLINE" != 0 ] && [ "$(remaining)" -le 0 ]; then
    log "== deadline reached: loop ends"; record_event stop - - "deadline"; exit 0
  fi
  pass=$(( pass + 1 ))
  rc=0; one_pass || rc=$?
  is_dry && { log "dry run: one pass done (rc $rc)"; exit 0; }
  case "$rc" in
    0) backoff=60 ;;
    3) lo=$(cat "$INCOGNITA_STATE/logged-out" 2>/dev/null || echo "a CLI")
       log "== $lo is logged out: the loop stops"; record_event stop - - "$lo logged out"; exit 3 ;;
    6) log "== the weekly cap is reached: the loop stops"; record_event stop - - "weekly cap"; exit 6 ;;
    7) log "== the agent's ~/work could not be prepared, even after a repair: the loop stops"
       record_event stop - - "agent work broken"; exit 7 ;;
    8) log "== task limit reached ($INCOGNITA_MAX_TASKS): the loop stops"; record_event stop - - "task limit ($INCOGNITA_MAX_TASKS)"; exit 8 ;;
    10) log "== nothing to do: sleeping $(( INCOGNITA_IDLE_SLEEP / 60 )) min"; set_activity "idle"
        record_event idle - - "${INCOGNITA_IDLE_SLEEP}s"; sleep_bounded "$INCOGNITA_IDLE_SLEEP" ;;
    # Every task that could start waits for the quota of its CLI: sleep until the first reset, at
    # most INCOGNITA_IDLE_SLEEP (a task of a free CLI may become possible meanwhile: a CI run ends).
    # The reason starts as before (stats.py classifies it by its start), the CLI at its end.
    13) IFS=$'\t' read -r qu qc qr <<< "$QUOTA_SKIP"
        qs=$(( qu - $(now) + 30 )); [ "$qs" -gt "$INCOGNITA_IDLE_SLEEP" ] && qs=$INCOGNITA_IDLE_SLEEP
        [ "$qs" -lt 30 ] && qs=30
        log "== quota: every task that could start waits ($qc: $qr, until $(date -d "@$qu" '+%F %T')): sleeping ${qs}s"
        set_activity "quota of $qc: waiting until $(date -d "@$qu" '+%H:%M')"
        record_event quota-wait - - "${qs}s ($qr, $qc)"; sleep_bounded "$qs" ;;
    11|12) log "$([ "$rc" = 11 ] && echo "GitHub or git unknown" || echo "infrastructure failure"): retrying in ${backoff}s"; set_activity "backoff"
        sleep_bounded "$backoff"; backoff=$(( backoff * 2 )); [ "$backoff" -gt 1200 ] && backoff=1200 ;;
    *) sleep_bounded 60 ;;
  esac
done
