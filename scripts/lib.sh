#!/usr/bin/env bash
# Shared functions of the Incognita loop: scripts/night.sh, scripts/loop.sh, scripts/agent.sh.
# Sourced, never executed. No `set -e`: callers check every call. See agents/README.md.
#
# Conventions: functions print their result on stdout and log on stderr; a failed `gh` call
# returns non-zero and means "unknown", never "empty".

# ---------------------------------------------------------------- configuration
INCOGNITA_SCRIPTS=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
: "${INCOGNITA_REPO:=$(git -C "$INCOGNITA_SCRIPTS" rev-parse --show-toplevel 2>/dev/null || dirname "$INCOGNITA_SCRIPTS")}"
: "${INCOGNITA_HOME:=$HOME/.incognita}"
INCOGNITA_STATE=$INCOGNITA_HOME/state
INCOGNITA_LOGS=$INCOGNITA_HOME/logs
: "${INCOGNITA_AGENT_USER:=incognita-agent}"
: "${INCOGNITA_AGENT_HOME:=/home/$INCOGNITA_AGENT_USER}"
: "${INCOGNITA_EXCHANGE:=/srv/incognita}"
: "${INCOGNITA_AGENT_ENV:=/etc/incognita/agent.env}"
: "${INCOGNITA_AGY_AUTH:=/etc/incognita/agy-auth}"
# The two sides of a night (owner, 2026-12-18: crossed nights, to compare the model families): the
# authors (every role that is not a reviewer role) and the reviewers (every REVIEWER_ROLES, below, the
# freeze review-statements included; owner, 2026-12-18 17:15) each run with one CLI, claude (Claude Code) or agy
# (Antigravity CLI, Gemini). Both the same: a night of one family. role_cli gives the CLI of a role; INCOGNITA_AGENT_CLI is only the CLI of the current
# session or reading (agent.sh sets it from the role; with_cli sets it for one call), never a setting.
: "${INCOGNITA_CLI_AUTHOR:=claude}"
: "${INCOGNITA_CLI_REVIEWER:=$INCOGNITA_CLI_AUTHOR}"
unset INCOGNITA_AGENT_CLI   # never inherited from the environment (it is not a setting)
INCOGNITA_AGENT_CLI=$INCOGNITA_CLI_AUTHOR
: "${INCOGNITA_AGENT_MEMORY:=6G}"
: "${INCOGNITA_MAX_TASKS:=0}"                  # 0: unlimited; >0: stop the night after this many tasks
# The model of each side, by default the strongest of its family at the high level, whatever the
# task (owner, 2026-12-18: Opus high or Gemini 4 Neon high, unless given). review-statements freezes
# the statements that Lean will hold the paper to, and review-pr of a proof PR: the reviewers' family,
# like every review (owner, 2026-12-18 17:15). A per-role variable of agent.sh
# (INCOGNITA_MODEL_REVIEW_STATEMENTS, INCOGNITA_MODEL_REVIEW_PR...), when set, wins.
cli_default_model() { case "$1" in agy) echo gemini-4-neon ;; *) echo opus ;; esac; }
: "${INCOGNITA_MODEL_AUTHOR:=$(cli_default_model "$INCOGNITA_CLI_AUTHOR")}"
: "${INCOGNITA_MODEL_REVIEWER:=$(cli_default_model "$INCOGNITA_CLI_REVIEWER")}"
: "${INCOGNITA_MODEL_FREEZE:=$INCOGNITA_MODEL_REVIEWER}"
: "${INCOGNITA_MODEL_REVIEW_PROOFS:=$INCOGNITA_MODEL_REVIEWER}"
# The reasoning level of each side; empty: none passed (an agy model whose slug holds the level).
: "${INCOGNITA_EFFORT:=high}"
: "${INCOGNITA_EFFORT_AUTHOR=$INCOGNITA_EFFORT}"
: "${INCOGNITA_EFFORT_REVIEWER=$INCOGNITA_EFFORT}"
: "${INCOGNITA_MAX_TURNS:=1000}"
# Time per task (seconds): long on purpose (owner, 2026-11-14), capped by the night's end; the
# weekly cap is also checked during a session (INCOGNITA_CAP_WATCH). A per-role override is
# INCOGNITA_TIMEOUT_<ROLE> (for example INCOGNITA_TIMEOUT_WRITE_PAPER).
: "${INCOGNITA_TIMEOUT_REVIEW:=3600}"       # reviews
: "${INCOGNITA_TIMEOUT_WRITE:=14400}"       # writing roles
: "${INCOGNITA_TIMEOUT_REFEREE_SCOPE:=7200}"   # the referees read a whole paper (up to 150 pages) and its sources
: "${INCOGNITA_TIMEOUT_REFEREE_PROOFS:=14400}"
: "${INCOGNITA_CAP_WATCH:=600}"             # seconds between two readings of the weekly usage during a session (0: never)
: "${INCOGNITA_AGENT_BIN:=/opt/incognita/bin}"   # Claude Code for the sessions: root-owned, outside the agent's home
: "${INCOGNITA_BUNDLE_MAX:=50000000}"       # bytes: the largest output bundle of a session
: "${INCOGNITA_MIN_REVIEW:=900}"            # a task is started only with at least this much time...
: "${INCOGNITA_MIN_WRITE:=1800}"            # ...left before the deadline (seconds; owner, 2026-12-19: 30 min, not 40)
: "${INCOGNITA_MIN_REFEREE_SCOPE:=1800}"    # per role (INCOGNITA_MIN_<ROLE>): the referees read a whole
: "${INCOGNITA_MIN_REFEREE_PROOFS:=3600}"   # paper; a shorter session mostly re-reads (2026-11-25 audit)
: "${INCOGNITA_AUTOMERGE=papers,literature,proofs,exploration,directions,statements,corrections}"   # D15; statements since 2026-11-17, corrections since 2026-11-25 (owner)
: "${INCOGNITA_PAPERS_IN_REVIEW:=1}"         # papers in open pull requests per roadmap: one at a time, so that two never compete (owner, 2026-12-24)
# The research phase of a new paper (AGENTS.md §3; owner, 2026-12-19): its draft goes to the referees
# once draft-judge rates its interest at least INCOGNITA_DRAFT_INTEREST out of 10, after
# INCOGNITA_DRAFT_JUDGEMENTS judgements, or after a research round without a new result.
: "${INCOGNITA_DRAFT_INTEREST:=7}"
: "${INCOGNITA_DRAFT_JUDGEMENTS:=4}"
: "${INCOGNITA_ACCEPTED_UNVERIFIED_MAX:=1}"   # 1: formalise what is accepted before writing more (owner, 2026-11-17)
: "${INCOGNITA_MAX_FAILS:=2}"               # failed attempts per (role, target) per night
: "${INCOGNITA_FIX_LIMIT:=10}"              # fix rounds on a non-paper PR, then needs-human (3 until 2026-11-17: Lean needs more)
: "${INCOGNITA_REVIEW_FAIL_LIMIT:=3}"       # reviews without a verdict on a PR, then needs-human
: "${INCOGNITA_REVIEW_PARTIAL_LIMIT:=4}"    # review sessions stopped with a partial report, then needs-human
: "${INCOGNITA_REVISION_ROUNDS:=4}"         # revision rounds of a paper, then rejected (owner, 2026-11-14)
# Tau Ceti's review rubrics for the Lean pull requests (owner, 2026-11-17; agents/rubrics/): the ones
# that run, comma-separated (always in the order of RUBRICS_ALL below); empty: none.
: "${INCOGNITA_RUBRICS=}"
# Off since 2026-11-20 (owner: Incognita advances research, LMLExplore builds the library; one
# review per pull request, review-pr or review-statements, carries the criteria that matter for
# the truth of the results). For a one-off audit of the library, set the list, for example
# correctness,reuse,scope,attribution,api-design,generality,placement,naming,documentation,proof-quality,quality-pass
# Proportionate rubric reviews (owner, 2026-11-19): after a fix round that changed only comments of
# the Lean files, or no Lean file, the rubrics that approved the previous head keep their approval
# (rubric_recheck says which run again); "off": every rubric judges every head.
: "${INCOGNITA_RUBRIC_CARRY:=proportionate}"
: "${INCOGNITA_BLOCK_LIMIT:=2}"             # heads of a Lean PR blocked by a rubric, then needs-human (1: the first block)
: "${INCOGNITA_PARK_AFTER:=4}"              # failed attempts on a target (all nights), then parked
: "${INCOGNITA_SET_ASIDE_AFTER:=3}"         # continuation rounds in a row without progress of a paper draft, then set aside (owner, 2026-11-23)
: "${INCOGNITA_DRAFT_ROUNDS_NIGHT:=2}"      # continuation rounds of one paper draft per night (one draft never takes the whole night)
: "${INCOGNITA_PAPER_BUILD_REPAIRS:=3}"     # repairs of a paper PR's failed build in a row (no green build between), then needs-human (never closed)
: "${INCOGNITA_NOCOMMIT_AFTER:=2}"          # sessions in a row without a commit on the same state of a target, then it waits...
: "${INCOGNITA_NOCOMMIT_NIGHTS:=3}"         # ...for a new head (a PR), a new main (other targets), or this many nights
: "${INCOGNITA_ROTATION_EVERY:=40}"         # every n tasks, one garden or bibliographer task (1 garden every 80 tasks; owner, 2026-12-25)
: "${INCOGNITA_IDLE_SLEEP:=300}"            # nothing to do: sleep, then look again (5 min: a Lean CI run; owner, 2026-12-07)
: "${INCOGNITA_VETO_NIGHTS:=2}"             # nights of veto before a roadmap proposal is approved
: "${INCOGNITA_PROPOSE_EVERY:=0}"           # nights between two periodic roadmap proposals (0: never, the default)
: "${INCOGNITA_ROADMAPS_WAITING_MAX:=2}"    # approved roadmaps whose KNOWN.md waits for the owner
: "${INCOGNITA_DRY_RUN:=0}"
: "${INCOGNITA_WEEKLY_CAP:=}"               # weekly usage (percent, as on claude.ai) at which no task starts; empty: none
INCOGNITA_WEEKLY_CAP=${INCOGNITA_WEEKLY_CAP%\%}
: "${INCOGNITA_CAP_MARGIN:=3}"              # within this many points of the cap, only short tasks start
: "${INCOGNITA_USAGE_TTL:=300}"             # seconds a reading of the usage serves between two tasks
: "${INCOGNITA_USAGE_URL:=https://api.anthropic.com/api/oauth/usage}"
: "${INCOGNITA_TAUCETI_CONF:=https://raw.githubusercontent.com/LeanMachineLearning/LMLExplore/main/tauceti.toml}"
: "${INCOGNITA_TAUCETI_BIN:=}"              # the Tau Ceti CLI (default: tauceti in PATH or ~/.local/bin)
# The bot identity: author and committer of every commit the loop pushes (the squashed commits of
# the sessions, the scripted commits of the loop); the model goes in a trailer.
: "${INCOGNITA_BOT_NAME:=Incognita agents (prevostad)}"
: "${INCOGNITA_BOT_EMAIL:=prevostad@users.noreply.github.com}"

if [ -z "${INCOGNITA_GH_REPO:-}" ]; then
  INCOGNITA_GH_REPO=$(git -C "$INCOGNITA_REPO" remote get-url origin 2>/dev/null \
    | sed -n -E 's#^(https://github\.com/|git@github\.com:)([^/]+/[^/.]+)(\.git)?/?$#\2#p')
  : "${INCOGNITA_GH_REPO:=prevostad/Incognita}"
fi
export GH_REPO=$INCOGNITA_GH_REPO
export GH_PROMPT_DISABLED=1 GH_NO_UPDATE_NOTIFIER=1

# Tau Ceti's rubrics (TauCetiProject/TauCetiReview, rubrics/README.md), in its review order: the
# angles that may block first. Each one is the review role rubric-<name>: one session of its own per
# head of a Lean pull request, status "Incognita rubric/<name>" (agents/rubrics/README.md).
RUBRICS_ALL="correctness reuse scope attribution api-design generality placement naming documentation proof-quality quality-pass"
RUBRIC_ROLES=$(for r in $RUBRICS_ALL; do printf 'rubric-%s ' "$r"; done)
ROLES="write-paper draft-judge referee-scope referee-proofs revise formalize-statements review-statements prove review-pr fix-pr bibliographer garden propose-roadmap review-roadmap ${RUBRIC_ROLES% }"
# REVIEWER_ROLES: the reviews of the reviewers' side (role_side). REVIEW_ROLES: every read-only role (a
# report, no commit, a review's time): those, and draft-judge, which rates the interest of a new
# paper's draft for its authors during its research phase (AGENTS.md §3), on the authors' side (owner,
# 2026-12-19: on their quota; the referees of the other side judge the paper afterwards).
REVIEWER_ROLES="referee-scope referee-proofs review-statements review-pr review-roadmap ${RUBRIC_ROLES% }"
REVIEW_ROLES="$REVIEWER_ROLES draft-judge"
ROOT_FILES="Incognita.lean Statements.lean Exploration.lean"

# ---------------------------------------------------------------- small helpers
log() { printf '%s %s\n' "$(date '+%F %T')" "$*" >&2; }
die() { log "fatal: $*"; exit 1; }
now() { date +%s; }
is_dry() { [ "$INCOGNITA_DRY_RUN" = 1 ]; }
is_agy() { [ "${INCOGNITA_AGENT_CLI:-claude}" = agy ]; }
agent_cli_bin() { if is_agy; then printf '%s\n' "$AGENT_AGY"; else printf '%s\n' "$AGENT_CLAUDE"; fi; }
# The CLI of each side of the night (INCOGNITA_CLI_AUTHOR, INCOGNITA_CLI_REVIEWER, at the top).
cli_valid() { case "$1" in claude|agy) return 0 ;; *) return 1 ;; esac; }
# role_side <role>: author or reviewer. The second family does every review, the freeze of the
# statements (review-statements) included (owner, 2026-12-18 17:15); draft-judge is the authors'.
role_side() { if in_list "$1" "$REVIEWER_ROLES"; then echo reviewer; else echo author; fi; }
# role_cli <role>: the CLI that runs this role tonight.
role_cli() { if [ "$(role_side "$1")" = reviewer ]; then echo "$INCOGNITA_CLI_REVIEWER"; else echo "$INCOGNITA_CLI_AUTHOR"; fi; }
# night_clis: the CLIs of the night, each once (the authors' first).
night_clis() {
  if [ "$INCOGNITA_CLI_AUTHOR" = "$INCOGNITA_CLI_REVIEWER" ]; then echo "$INCOGNITA_CLI_AUTHOR"
  else echo "$INCOGNITA_CLI_AUTHOR $INCOGNITA_CLI_REVIEWER"; fi
}
# with_cli <cli> <command...>: run a function of this file for this CLI (is_agy, usage_now, auth_set,
# reset_auth, agent_cli_bin read INCOGNITA_AGENT_CLI; bash scopes the local to the call).
with_cli() { local INCOGNITA_AGENT_CLI=$1; shift; "$@"; }
# cli_model <cli> / cli_effort <cli>: the model and level of the side that uses this CLI (the
# authors' when both do): for the startup probe of the CLI.
cli_model() { if [ "$INCOGNITA_CLI_AUTHOR" = "$1" ]; then echo "$INCOGNITA_MODEL_AUTHOR"; else echo "$INCOGNITA_MODEL_REVIEWER"; fi; }
cli_effort() { if [ "$INCOGNITA_CLI_AUTHOR" = "$1" ]; then echo "$INCOGNITA_EFFORT_AUTHOR"; else echo "$INCOGNITA_EFFORT_REVIEWER"; fi; }
# model_fits <cli> <model>: the model is one of this CLI's (agy: Gemini models and Orchestrator;
# claude: the others). A Claude model sent to agy, or the reverse, would be refused at every start.
model_fits() {
  case "$2" in
    gemini*|*orchestrator*) [ "$1" = agy ] ;;
    "") return 1 ;;
    *) [ "$1" = claude ] ;;
  esac
}
# cli_name <cli>: for the owner and the reports.
cli_name() { case "$1" in agy) echo "Gemini (agy)" ;; *) echo "Claude" ;; esac; }
in_list() { case " $2 " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }
is_review_role() { in_list "$1" "$REVIEW_ROLES"; }
is_role() { in_list "$1" "$ROLES"; }
is_rubric_role() { in_list "$1" "$RUBRIC_ROLES"; }
key_of() { printf '%s' "$*" | tr -c 'A-Za-z0-9._-' '_'; }
# quotePath: a path with an accent is given as it is, not between quotes (the tests on paths missed it).
repo_git() { git -C "$INCOGNITA_REPO" -c core.hooksPath=/dev/null -c core.fsmonitor=false -c core.quotePath=false "$@"; }

# Write the current activity for the heartbeat.
set_activity() { mkdir -p "$INCOGNITA_HOME" && printf '%s\n' "$*" > "$INCOGNITA_HOME/activity" 2>/dev/null; }

# ---------------------------------------------------------------- deadline
# INCOGNITA_DEADLINE_EPOCH wins (scripts/start-night.sh sets it); else INCOGNITA_DEADLINE (HH:MM,
# server time) is its next occurrence. Without either there is no deadline (manual runs).
deadline_epoch() {
  if [ -n "${INCOGNITA_DEADLINE_EPOCH:-}" ]; then
    [[ "$INCOGNITA_DEADLINE_EPOCH" =~ ^[0-9]+$ ]] || { log "INCOGNITA_DEADLINE_EPOCH must be a number of seconds"; return 1; }
    echo "$INCOGNITA_DEADLINE_EPOCH"; return 0
  fi
  if [ -z "${INCOGNITA_DEADLINE:-}" ]; then echo 0; return 0; fi
  case "$INCOGNITA_DEADLINE" in
    [0-2][0-9]:[0-5][0-9]) ;;
    *) log "INCOGNITA_DEADLINE must be HH:MM, not $INCOGNITA_DEADLINE"; return 1 ;;
  esac
  local t
  t=$(date -d "today $INCOGNITA_DEADLINE" +%s) || return 1
  [ "$t" -le "$(now)" ] && { t=$(date -d "tomorrow $INCOGNITA_DEADLINE" +%s) || return 1; }
  echo "$t"
}
remaining() {  # seconds left before the deadline (a large number without deadline)
  local d=${DEADLINE:-0}
  if [ "$d" = 0 ]; then echo 999999999; else echo $(( d - $(now) )); fi
}
sleep_bounded() {  # sleep $1 seconds, but never past the deadline
  local s=$1 r
  r=$(remaining)
  [ "$r" -lt "$s" ] && s=$r
  [ "$s" -gt 0 ] && sleep "$s"
  return 0
}

# ---------------------------------------------------------------- the end of a night, in Paris time
# scripts/start-night.sh takes the end as the owner thinks of it (Paris time, changes of hour
# included); the server runs in UTC. All conversions go through `TZ=Europe/Paris date`.
PARIS_TZ=Europe/Paris
# end_epoch <spec> [now]: the epoch of the end of a night. <spec> is either a time HH:MM (or H:MM):
# its next occurrence in Paris strictly after <now>; or a duration: 8h, 6h45, 6h45m, 45m, 90m (more
# than 0, at most 24 h). Non-zero, with the reason on stderr, otherwise, and for a time that does not
# exist that day in Paris (the spring change of hour: give a duration instead).
end_epoch() {
  local spec t h m d0 day e i
  spec=$(printf '%s' "$1" | tr 'HM' 'hm'); t=${2:-$(now)}
  if [[ "$spec" =~ ^([0-9]{1,2}):([0-9]{2})$ ]]; then
    h=$(( 10#${BASH_REMATCH[1]} )); m=$(( 10#${BASH_REMATCH[2]} ))
    { [ "$h" -le 23 ] && [ "$m" -le 59 ]; } || { log "not a time of day: $1"; return 1; }
    d0=$(TZ=$PARIS_TZ date -d "@$t" +%F) && d0=$(date -u -d "$d0" +%s) || return 1
    for i in 0 1 2; do
      day=$(date -u -d "@$(( d0 + i * 86400 + 43200 ))" +%F) || return 1
      # (Older versions of date refuse a time that does not exist; newer ones move it by an hour.)
      e=$(TZ=$PARIS_TZ date -d "$day $(printf '%02d:%02d' "$h" "$m")" +%s 2>/dev/null) \
        || { log "$1 does not exist on $day in Paris (change of hour): give a duration instead"; return 1; }
      [ "$e" -gt "$t" ] || continue
      if [ "$(TZ=$PARIS_TZ date -d "@$e" +%H:%M)" != "$(printf '%02d:%02d' "$h" "$m")" ]; then
        log "$1 does not exist on $day in Paris (change of hour): give a duration instead"; return 1
      fi
      echo "$e"; return 0
    done
    log "no next occurrence of $1"; return 1
  fi
  if [[ "$spec" =~ ^([0-9]{1,2})h([0-9]{1,2})?m?$ ]]; then
    h=$(( 10#${BASH_REMATCH[1]} )); m=$(( 10#${BASH_REMATCH[2]:-0} ))
    [ "$m" -le 59 ] || { log "not a duration: $1 (minutes above 59)"; return 1; }
  elif [[ "$spec" =~ ^([0-9]{1,4})m$ ]]; then
    h=0; m=$(( 10#${BASH_REMATCH[1]} ))
  else
    log "neither a time HH:MM nor a duration (8h, 6h45, 6h45m, 45m): $1"; return 1
  fi
  m=$(( h * 60 + m ))
  { [ "$m" -gt 0 ] && [ "$m" -le 1440 ]; } || { log "a night lasts more than 0 and at most 24 h: $1"; return 1; }
  echo $(( t + m * 60 ))
}
# paris_time <epoch>: "lundi 16/11 à 02:45" (Paris time, French day names whatever the locale).
paris_time() {
  local days=(lundi mardi mercredi jeudi vendredi samedi dimanche) u dm hm
  read -r u dm hm <<< "$(TZ=$PARIS_TZ date -d "@$1" '+%u %d/%m %H:%M')"
  printf '%s %s à %s\n' "${days[$(( u - 1 ))]}" "$dm" "$hm"
}
# describe_end <epoch> [now]: "lundi 16/11 à 02:45 (heure de Paris), dans 6 h 47" (for the owner).
describe_end() {
  local e=$1 t=${2:-$(now)} left
  left=$(( (e - t + 30) / 60 ))
  if [ "$left" -lt 60 ]; then left="$left min"
  elif [ $(( left % 60 )) = 0 ]; then left="$(( left / 60 )) h"
  else left=$(printf '%d h %02d' $(( left / 60 )) $(( left % 60 ))); fi
  printf '%s (heure de Paris), dans %s\n' "$(paris_time "$e")" "$left"
}
# parse_cap <88%|88>: the weekly cap, an integer from 1 to 100.
parse_cap() {
  local c=${1%\%}
  [[ "$c" =~ ^[0-9]{1,3}$ ]] && [ $(( 10#$c )) -ge 1 ] && [ $(( 10#$c )) -le 100 ] \
    || { log "the weekly cap is a percentage from 1 to 100 (e.g. 88%), not $1"; return 1; }
  echo $(( 10#$c ))
}

# ---------------------------------------------------------------- the agents' token (agent.env)
# The long-lived token of the owner's subscription (claude setup-token), in INCOGNITA_AGENT_ENV (root,
# mode 600): written by scripts/start-night.sh, removed by scripts/night.sh at the end of every
# night. It is read only by systemd-run (the sessions) and, through sudo, by usage_fetch (the weekly
# cap). It never appears in an argument, a log or another file. AS_ROOT and AGENT_ENV_READ are the
# command prefixes (tests run them as themselves).
AS_ROOT=(sudo -n)
AGENT_ENV_READ=(sudo -n cat --)
TOKEN_RE='sk-ant-oat01-[A-Za-z0-9_-]+'
# token_set: a token is in the env file.
token_set() { "${AGENT_ENV_READ[@]}" "$INCOGNITA_AGENT_ENV" 2>/dev/null | gq -E '^CLAUDE_CODE_OAUTH_TOKEN=sk-ant-'; }
# root_install <dest> < content: the content becomes <dest>, mode 600 (owner root under sudo).
root_install() {
  local own=()
  [ "${#AS_ROOT[@]}" -gt 0 ] && own=(-o root -g root)
  "${AS_ROOT[@]}" install -m 600 "${own[@]}" /dev/null "$1" && "${AS_ROOT[@]}" tee "$1" >/dev/null
}
# write_agent_token < token: the env file gets this token (one line sk-ant-oat01-..., read on stdin).
write_agent_token() {
  local tok
  IFS= read -r tok || [ -n "$tok" ]
  [[ "$tok" =~ ^${TOKEN_RE}$ ]] || { log "not a Claude token (sk-ant-oat01-...): nothing written"; return 1; }
  printf '%s\n' "# Long-lived Claude token of the owner for the agents (claude setup-token, by scripts/start-night.sh). Root only." \
    "# scripts/night.sh puts REPLACE_ME back at the end of every night: a new token before each launch." \
    "CLAUDE_CODE_OAUTH_TOKEN=$tok" | root_install "$INCOGNITA_AGENT_ENV"
}
# reset_token: the env file gets the placeholder again (the owner's choice: no token is kept).
reset_token() {
  if printf '%s\n' "# Long-lived Claude token of the owner for the agents (claude setup-token). Root only." \
      "# scripts/night.sh puts REPLACE_ME back at the end of every night: a new token before each launch." \
      "CLAUDE_CODE_OAUTH_TOKEN=REPLACE_ME" | root_install "$INCOGNITA_AGENT_ENV" && ! token_set; then
    log "token: removed from $INCOGNITA_AGENT_ENV (placeholder REPLACE_ME); create a new one before the next night"
  else
    log "WARNING: could not reset $INCOGNITA_AGENT_ENV: remove the token by hand (sudo nano $INCOGNITA_AGENT_ENV)"
    return 1
  fi
}

# ---------------------------------------------------------------- Antigravity CLI (agy) auth staging
# Headless `agy` uses the cached OAuth session created by an interactive `agy` login as the loop
# user (~/.gemini/). Because the sandboxed agent cannot read the loop user's home, start-night-gemini.sh
# copies the minimal auth/state files into INCOGNITA_AGY_AUTH (root, mode 700), agent.sh installs a
# copy into the agent's ~/.gemini before each session, and night.sh wipes both at the end of every
# night (same token hygiene as agent.env: no credential stays on the server or in snapshots).
agy_auth_set() {
  "${AS_ROOT[@]}" test -d "$INCOGNITA_AGY_AUTH/antigravity-cli" \
    && "${AS_ROOT[@]}" test -s "$INCOGNITA_AGY_AUTH/antigravity-cli/jetski_state.pbtxt"
}
# stage_agy_auth [src-gemini-dir]: copy auth/config files from the loop user's ~/.gemini to INCOGNITA_AGY_AUTH.
stage_agy_auth() {
  local src=${1:-$HOME/.gemini}
  [ -d "$src/antigravity-cli" ] || { log "no $src/antigravity-cli directory (run \`agy\` to sign in first)"; return 1; }
  "${AS_ROOT[@]}" rm -rf -- "$INCOGNITA_AGY_AUTH" || return 1
  "${AS_ROOT[@]}" install -d -o root -g root -m 700 "$INCOGNITA_AGY_AUTH" "$INCOGNITA_AGY_AUTH/antigravity-cli" || return 1
  # Copy top-level files of antigravity-cli (state, installation_id, auth/token files) and config/,
  # excluding bulky logs, caches, crashes, conversations, brain and updater directories.
  "${AS_ROOT[@]}" rsync -a --chown=root:root \
    --exclude='brain/' --exclude='builtin/' --exclude='cache/' --exclude='conversations/' \
    --exclude='crashes/' --exclude='implicit/' --exclude='log/' --exclude='updater/' \
    --exclude='cli.log' --exclude='conversation_summaries.db*' --exclude='*.tmp' \
    "$src/antigravity-cli/" "$INCOGNITA_AGY_AUTH/antigravity-cli/" || return 1
  if [ -d "$src/config" ]; then
    "${AS_ROOT[@]}" install -d -o root -g root -m 700 "$INCOGNITA_AGY_AUTH/config" || return 1
    "${AS_ROOT[@]}" rsync -a --chown=root:root --exclude='projects/' \
      "$src/config/" "$INCOGNITA_AGY_AUTH/config/" || return 1
  fi
  "${AS_ROOT[@]}" chmod -R go-rwx -- "$INCOGNITA_AGY_AUTH" || return 1
  agy_auth_set
}
# install_agent_agy_auth: copy the staged agy auth into the isolated agent's ~/.gemini before a session.
install_agent_agy_auth() {
  is_dry && return 0
  agy_auth_set || { log "no staged agy auth in $INCOGNITA_AGY_AUTH"; return 1; }
  local dst=$INCOGNITA_AGENT_HOME/.gemini
  "${AS_ROOT[@]}" rm -rf -- "$dst" || return 1
  "${AS_ROOT[@]}" install -d -o "$INCOGNITA_AGENT_USER" -g "$INCOGNITA_AGENT_USER" -m 700 "$dst" || return 1
  "${AS_ROOT[@]}" rsync -a --chown="$INCOGNITA_AGENT_USER:$INCOGNITA_AGENT_USER" \
    "$INCOGNITA_AGY_AUTH/" "$dst/" || return 1
  "${AS_ROOT[@]}" chmod -R go-rwx -- "$dst" || return 1
}
# reset_agy_auth: wipe the staged agy auth and the agent's ~/.gemini at the end of every night.
reset_agy_auth() {
  local rc=0
  "${AS_ROOT[@]}" rm -rf -- "$INCOGNITA_AGY_AUTH" "$INCOGNITA_AGENT_HOME/.gemini" || rc=1
  if [ "$rc" = 0 ]; then
    log "agy auth: removed from $INCOGNITA_AGY_AUTH and $INCOGNITA_AGENT_HOME/.gemini"
  else
    log "WARNING: could not remove $INCOGNITA_AGY_AUTH or $INCOGNITA_AGENT_HOME/.gemini"
  fi
  return "$rc"
}
auth_set() { if is_agy; then agy_auth_set; else token_set; fi; }
reset_auth() { if is_agy; then reset_agy_auth; else reset_token; fi; }
# reset_night_auth: the credentials of every CLI of the night are removed (night.sh, at its end).
reset_night_auth() { local c rc=0; for c in $(night_clis); do with_cli "$c" reset_auth || rc=1; done; return "$rc"; }
# tauceti_running: the Tau Ceti worker of this user runs (never at the same time as a night).
tauceti_running() { pgrep -u "$(id -u)" -f 'tauceti .*work' >/dev/null; }

# ---------------------------------------------------------------- usage of the subscription (weekly cap)
# The usage of the owner's subscription as claude.ai shows it (Settings, Usage), read from the endpoint
# of the Tau Ceti pacer (tauceti_worker/quota.py: same URL and headers) with the agents' token. The
# weekly figure is the unscoped weekly limit (`limits[]` of kind weekly_all, else
# `seven_day.utilization`); the session figure is the five-hour window (kind session, else
# `five_hour`); both in percent. A token of `claude setup-token` has the scope user:inference only:
# if the endpoint refuses it, the same figures are read through the Tau Ceti pacer itself
# (`tauceti status --json`, with lean's own Claude login: usage_tauceti).
#
# usage_fetch <out-file>: GET the endpoint; prints the HTTP status (000: no answer; none: no token in
# the env file). The token goes to curl on its standard input, never in an argument or a file.
usage_fetch() {
  local out=$1 tok code
  tok=$("${AGENT_ENV_READ[@]}" "$INCOGNITA_AGENT_ENV" 2>/dev/null \
    | sed -n -E 's/^CLAUDE_CODE_OAUTH_TOKEN=(sk-ant-[A-Za-z0-9_-]+)[[:space:]]*$/\1/p' | tail -n 1)
  if [ -z "$tok" ]; then echo none; return 1; fi
  code=$(printf 'header = "Authorization: Bearer %s"\n' "$tok" \
    | curl -sS --max-time 20 -K - -H 'anthropic-beta: oauth-2025-04-20' -H 'User-Agent: claude-code/2.1' \
        -H 'Accept: application/json' -o "$out" -w '%{http_code}' "$INCOGNITA_USAGE_URL" 2>/dev/null)
  tok=""
  [[ "$code" =~ ^[0-9]{3}$ ]] || code=000
  echo "$code"
  [ "$code" = 200 ]
}
# usage_parse < answer: "<weekly %> <weekly reset> <session %> <session reset>" (resets in epoch
# seconds, `-` if none; an explicit null window is 0 %); non-zero without a weekly figure.
usage_parse() {
  python3 -I -c '
import json, sys
from datetime import datetime
try:
    p = json.load(sys.stdin)
except ValueError:
    sys.exit(1)
if not isinstance(p, dict):
    sys.exit(1)
def record(kind, group, flat):
    limits = p.get("limits")
    for l in limits if isinstance(limits, list) else []:
        if isinstance(l, dict) and not l.get("scope") and (l.get("kind") == kind or (not l.get("kind") and l.get("group") == group)):
            return True, l, "percent"
    if flat in p:
        return True, p[flat], "utilization"
    return False, None, None
def figure(present, r, key):
    if not present or (r is not None and not isinstance(r, dict)):
        return None
    if r is None:
        return "0", "-"
    u, t = r.get(key), r.get("resets_at")
    if u is None:
        u = 0
    if isinstance(u, bool) or not isinstance(u, (int, float)) or u != u or u < 0:
        return None
    reset = "-"
    if isinstance(t, str) and t:
        try:
            reset = str(int(datetime.fromisoformat(t.replace("Z", "+00:00")).timestamp()))
        except ValueError:
            pass
    return "%g" % u, reset
w = figure(*record("weekly_all", "weekly", "seven_day"))
s = figure(*record("session", "session", "five_hour")) or ("-", "-")
if w is None:
    sys.exit(1)
print(w[0], w[1], s[0], s[1])
'
}
# usage_scoped < answer: "<percent> <reset|-> <scope>" of the most used scoped limit of `limits[]`
# (a weekly limit of one model, for example), nothing if there is none. The weekly cap is the
# unscoped figure (usage_parse); a scoped limit at 100 % refuses the sessions of its model at their
# start, which scripts/agent.sh then recognises as a limit (and does not count as a failure).
usage_scoped() {
  python3 -I -c '
import json, sys
from datetime import datetime
try:
    p = json.load(sys.stdin)
except ValueError:
    sys.exit(0)
best = None
for l in (p.get("limits") if isinstance(p, dict) and isinstance(p.get("limits"), list) else []):
    if not isinstance(l, dict) or not l.get("scope"):
        continue
    u = l.get("percent", l.get("utilization"))
    if isinstance(u, bool) or not isinstance(u, (int, float)) or u != u or u < 0:
        continue
    reset, t = "-", l.get("resets_at")
    if isinstance(t, str) and t:
        try:
            reset = str(int(datetime.fromisoformat(t.replace("Z", "+00:00")).timestamp()))
        except ValueError:
            pass
    sc = l["scope"]
    name = ((sc.get("model") or {}).get("display_name") if isinstance(sc, dict) and isinstance(sc.get("model"), dict) else None) or l.get("kind") or "scoped"
    name = "".join(c for c in str(name) if c.isalnum() or c in "._-")[:40] or "scoped"
    if best is None or u > best[0]:
        best = (u, reset, name)
if best:
    print("%g %s %s" % best)
'
}
# run_no_tty <seconds> <cmd...>: run <cmd...> detached from any controlling terminal (`setsid -w`
# OUTSIDE `timeout`, so `timeout` owns the process group and kills the command on expiry) with
# stdin from /dev/null. Prevents background probes (such as `tauceti status` invoking `agy -p /usage`)
# from hanging in state T on SIGTTIN/SIGTTOU when launched from a TTY (2026-12-02).
run_no_tty() {
  local secs=$1; shift
  if command -v setsid >/dev/null 2>&1; then
    setsid -w timeout -k 10 "$secs" "$@" </dev/null
  else
    timeout -k 10 "$secs" "$@" </dev/null
  fi
}
# usage_tauceti: the same four figures from `tauceti status --json` (windows `weekly` and `session`
# of .quota.claude, read by the pacer with lean's own Claude login and cached by it up to 20 min);
# non-zero if tauceti is missing or has no weekly figure (lean's login expired, for example).
usage_tauceti() {
  local bin=${INCOGNITA_TAUCETI_BIN:-$(command -v tauceti || echo "$HOME/.local/bin/tauceti")}
  [ -x "$bin" ] || return 1
  run_no_tty 120 "$bin" --conf "$INCOGNITA_TAUCETI_CONF" status --json 2>/dev/null | python3 -I -c '
import json, sys
try:
    q = json.load(sys.stdin)["quota"]["claude"]
    w = {x["name"]: x for x in q["windows"] if isinstance(x, dict)}
except (ValueError, KeyError, TypeError):
    sys.exit(1)
def num(x):
    return isinstance(x, (int, float)) and not isinstance(x, bool) and x == x and x >= 0
def figure(name):
    x = w.get(name) or {}
    if not num(x.get("used")) or x.get("status") in ("malformed", "absent", "unknown"):
        return None
    return "%g" % x["used"], str(int(x["resets_at"])) if num(x.get("resets_at")) else "-"
week, session = figure("weekly"), figure("session") or ("-", "-")
if week is None:
    sys.exit(1)
print(week[0], week[1], session[0], session[1])
'
}
# usage_agy: the same four figures (<weekly %> <weekly reset> <5h %> <5h reset>) from
# `agy -p /usage --output-format json` (group "Gemini Models", remaining_fraction -> used %);
# non-zero if agy is missing or cannot report the weekly bucket. stdin is /dev/null (no SIGTTIN).
usage_agy() {
  local bin=${INCOGNITA_AGY_BIN:-$(command -v agy 2>/dev/null || echo "$HOME/.local/bin/agy")}
  [ -x "$bin" ] || return 1
  run_no_tty 30 "$bin" -p /usage --output-format json 2>/dev/null | python3 -I -c '
import datetime, json, sys
try:
    groups = json.load(sys.stdin)["command"]["data"]["groups"]
except (ValueError, KeyError, TypeError):
    sys.exit(1)
g = next((x for x in groups if isinstance(x, dict) and "gemini" in (x.get("name") or "").lower()), None)
if not g:
    sys.exit(1)
buckets = {b.get("window"): b for b in (g.get("buckets") or []) if isinstance(b, dict)}
def parse_iso(s):
    try:
        return str(int(datetime.datetime.fromisoformat(str(s).replace("Z", "+00:00")).timestamp()))
    except (ValueError, TypeError):
        return "-"
def figure(win):
    b = buckets.get(win) or {}
    rem = b.get("remaining_fraction")
    if not isinstance(rem, (int, float)) or isinstance(rem, bool) or rem != rem or not (0.0 <= rem <= 1.0):
        return None
    used = round((1.0 - float(rem)) * 100.0, 1)
    return "%g" % used, parse_iso(b.get("reset_time"))
week, session = figure("weekly"), figure("5h") or ("-", "-")
if week is None:
    sys.exit(1)
print(week[0], week[1], session[0], session[1])
'
}
# usage_now [max-age]: "<weekly %> <weekly reset> <session %> <session reset> <source>" (usage_parse;
# source `agent`: the agents' token, `lean`: the Tau Ceti pacer, `agy`: agy /usage), from a reading
# at most max-age seconds old (default 0: a new one; failures are cached too). Non-zero, with the
# reason on stdout ("HTTP 403", "no token"...), when it cannot be read either way.
usage_file() { if is_agy; then echo "$INCOGNITA_STATE/usage-last-agy"; else echo "$INCOGNITA_STATE/usage-last"; fi; }
# usage_forget: the next reading of this CLI's usage is a new one (after one of its tasks).
usage_forget() { rm -f "$(usage_file)"; }
usage_now() {
  local age=${1:-0} f t kind rest tmp code line
  f=$(usage_file)
  if [ "$age" -gt 0 ] && read -r t kind rest 2>/dev/null < "$f" && [[ "$t" =~ ^[0-9]+$ ]] \
      && [ $(( $(now) - t )) -le "$age" ]; then
    echo "$rest"
    [ "$kind" = ok ]; return
  fi
  if is_agy; then
    if rest=$(usage_agy); then kind=ok line="$rest agy"
    else kind=err line="unreadable answer of agy /usage"; fi
  else
    # usage-scoped (one model's weekly limit) is Claude's only: an agy reading never touches it.
    rm -f "$INCOGNITA_STATE/usage-scoped"
    tmp=$(mktemp) || return 1
    code=$(usage_fetch "$tmp")
    if [ "$code" = 200 ] && line=$(usage_parse < "$tmp"); then kind=ok line="$line agent"
      { usage_scoped < "$tmp" > "$INCOGNITA_STATE/usage-scoped"; } 2>/dev/null
    elif [ "$code" = none ]; then kind=err line="no token in $INCOGNITA_AGENT_ENV"
    else
      if [ "$code" = 200 ]; then line="unreadable answer of the usage endpoint"; else line="HTTP $code"; fi
      if rest=$(usage_tauceti); then kind=ok line="$rest lean"
      else kind=err line="$line (and none through tauceti status)"; fi
    fi
    rm -f "$tmp"
  fi
  { printf '%s %s %s\n' "$(now)" "$kind" "$line" > "$f"; } 2>/dev/null
  usage_record "$kind" "$line"
  echo "$line"
  [ "$kind" = ok ]
}
# usage_record <ok|err> <reading>: every new reading of the usage during a night, in its usage.tsv
# (the columns of events.tsv, kind `usage`), posted with the night report for scripts/stats.py (owner
# request of 2026-11-19). Never the token: the reading is the figures or the reason of a failure.
usage_record() {
  [ -n "${NIGHT_DIR:-}" ] && [ -d "$NIGHT_DIR" ] && ! is_dry || return 0
  { printf '%s\tusage\t-\t-\t%s %s\n' "$(date '+%F %T')" "$1" "$(printf '%s' "$2" | tr '\t\n\r' '   ' | cut -c1-300)" \
      >> "$NIGHT_DIR/usage.tsv"; } 2>/dev/null
  return 0
}
# usage_persistent <reason>: a failure that waiting does not cure (the token refused, a missing token).
usage_persistent() {
  case "$1" in
    "HTTP 000"*|"HTTP 408"*|"HTTP 429"*|"HTTP 5"*) return 1 ;;
    "HTTP "*|"no token"*) return 0 ;;
    *) return 1 ;;
  esac
}
# cap_decision <weekly %> [cap]: stop (the weekly usage reached the cap), short (within
# INCOGNITA_CAP_MARGIN points of it: only short tasks), go. Without a cap: go.
cap_decision() {
  [ -n "${2:-}" ] || { echo go; return 0; }
  awk -v w="$1" -v c="$2" -v m="$INCOGNITA_CAP_MARGIN" \
    'BEGIN { if (w + 0 >= c + 0) print "stop"; else if (w + 0 >= c - m) print "short"; else print "go" }'
}
# short_role <role>: may start near the cap: the reviews and the referees. The others are long
# (write-paper, prove, revise, formalize-statements, fix-pr, propose-roadmap, and bibliographer and
# garden, whose sessions may last hours: 2026-12-04, a bibliographer at 95 % of the cap spent 10 $).
short_role() { is_review_role "$1"; }
# The quota of each CLI of the night (owner, 2026-12-18: in a crossed night, one family waiting for
# its quota never stops the other). One state per CLI, state/blocked-<cli> ("<until> <reason>"): no
# task of this CLI starts before <until>. It is written by usage_gate (the five-hour window is
# exhausted; the usage cannot be read while a cap is set; the weekly cap is reached, until the end of
# the night) and by agent.sh (a session cut or refused by a limit). pick (scripts/loop.sh) reads it;
# when every task it could start is blocked, the loop sleeps (one_pass, exit 13). A dry run blocks
# nothing.
cli_block() {  # cli until reason
  if is_dry; then log "dry run: $1 would be blocked until $(date -d "@$2" '+%F %T') ($3)"; return 0; fi
  printf '%s %s\n' "$2" "$3" > "$INCOGNITA_STATE/blocked-$1"
}
# cli_blocked <cli>: 0, and "<until> <reason>" on stdout, while this CLI is blocked.
cli_blocked() {
  local u r
  read -r u r 2>/dev/null < "$INCOGNITA_STATE/blocked-$1" || return 1
  if [[ "$u" =~ ^[0-9]+$ ]] && [ "$u" -gt "$(now)" ]; then echo "$u $r"; return 0; fi
  rm -f "$INCOGNITA_STATE/blocked-$1"
  return 1
}
# cap_short <cli>: 1 when this CLI's weekly usage is within INCOGNITA_CAP_MARGIN points of the cap
# (usage_gate): pick then takes its short roles only.
cap_short() { local v=CAP_SHORT_$1; echo "${!v:-0}"; }
# usage_gate: before every task of the loop, for every CLI of the night: reads its usage (at most
# INCOGNITA_USAGE_TTL seconds old) and updates its state. INCOGNITA_WEEKLY_CAP applies to each CLI's
# own weekly figure (claude.ai, Settings, Usage; agy /usage). Never sleeps. 0: go on (pick reads the
# states); 6: every CLI of the night reached the cap (the night stops).
USAGE_NOTE_claude="" USAGE_NOTE_agy="" SCOPED_NOTE=""
usage_note() {  # cli message: logged once while it stays the same
  local v=USAGE_NOTE_$1
  [ "${!v}" = "$2" ] || { printf -v "$v" '%s' "$2"; log "== $2"; }
}
usage_gate() {
  local c u rc w wr s sr src until n=0 capped=0 b
  for c in $(night_clis); do
    n=$(( n + 1 ))
    printf -v "CAP_SHORT_$c" 0
    if b=$(cli_blocked "$c"); then
      night_long "$b" && capped=$(( capped + 1 ))
      continue
    fi
    rc=0; u=$(with_cli "$c" usage_now "$INCOGNITA_USAGE_TTL") || rc=$?
    if [ "$rc" != 0 ]; then
      if [ -z "$INCOGNITA_WEEKLY_CAP" ]; then
        usage_note "$c" "usage of $c: cannot be read ($u); no weekly cap is set: its tasks start anyway"
        continue
      fi
      usage_note "$c" "usage of $c: cannot be read ($u): the weekly cap cannot be checked; its tasks wait, looking again every 10 min"
      cli_block "$c" $(( $(now) + 600 )) "usage unknown: $u"
      continue
    fi
    read -r w wr s sr src <<< "$u"
    if [[ "$s" =~ ^[0-9.]+$ ]] && awk -v s="$s" 'BEGIN { exit !(s + 0 >= 100) }'; then
      until=$(( $(now) + 600 ))
      [[ "$sr" =~ ^[0-9]+$ ]] && [ "$sr" -gt "$(now)" ] && until=$(( sr + 60 ))
      log "== quota: the five-hour window of $c is exhausted ($s %): its tasks wait until $(date -d "@$until" '+%F %T')"
      cli_block "$c" "$until" "five-hour window exhausted"
      with_cli "$c" usage_forget
      continue
    fi
    # The weekly limit itself (100 %), with or without a cap (Gemini's review of #383): its sessions
    # would be refused at their start; the CLI waits for its weekly reset, at most until the end.
    if [[ "$w" =~ ^[0-9.]+$ ]] && awk -v w="$w" 'BEGIN { exit !(w + 0 >= 100) }'; then
      until=$(( ${DEADLINE:-0} > 0 ? ${DEADLINE:-0} : $(now) + 86400 ))
      [[ "$wr" =~ ^[0-9]+$ ]] && [ "$wr" -gt "$(now)" ] && [ $(( wr + 60 )) -lt "$until" ] && until=$(( wr + 60 ))
      log "== quota: the weekly limit of $c is exhausted ($w %): its tasks wait until $(date -d "@$until" '+%F %T')"
      cli_block "$c" "$until" "weekly limit exhausted"
      with_cli "$c" usage_forget
      night_long "$until weekly limit exhausted" && capped=$(( capped + 1 ))
      continue
    fi
    case "$(cap_decision "$w" "$INCOGNITA_WEEKLY_CAP")" in
      stop)
        log "== weekly usage of $c $w % reached the cap $INCOGNITA_WEEKLY_CAP %: no task of $c starts any more tonight"
        cli_block "$c" $(( ${DEADLINE:-0} > 0 ? ${DEADLINE:-0} : $(now) + 86400 )) cap   # until the end of the night
        capped=$(( capped + 1 ))
        continue ;;
      short)
        printf -v "CAP_SHORT_$c" 1
        usage_note "$c" "weekly usage of $c $w %, within $INCOGNITA_CAP_MARGIN points of the cap $INCOGNITA_WEEKLY_CAP %: only its reviews and referees start" ;;
      *) usage_note "$c" "weekly usage of $c $w % (cap ${INCOGNITA_WEEKLY_CAP:-none}), five-hour window ${s} %, read with $(usage_source "$src")" ;;
    esac
    # A scoped limit (one model's weekly limit, Claude only) at 100 %: its sessions are refused at
    # their start (scripts/agent.sh blocks the CLI until its reset); logged here, once.
    local sp srs sn
    if [ "$c" = claude ] && read -r sp srs sn 2>/dev/null < "$INCOGNITA_STATE/usage-scoped" && [[ "$sp" =~ ^[0-9.]+$ ]] \
        && awk -v s="$sp" 'BEGIN { exit !(s + 0 >= 100) }' && [ "$SCOPED_NOTE" != "$sn $srs" ]; then
      SCOPED_NOTE="$sn $srs"
      log "== the scoped limit $sn is at $sp %$([[ "$srs" =~ ^[0-9]+$ ]] && date -d "@$srs" '+ (reset %F %H:%M)'): the sessions it covers are refused until its reset"
    fi
  done
  if [ "$n" -gt 0 ] && [ "$capped" -ge "$n" ]; then
    log "== every CLI of the night reached the weekly cap ${INCOGNITA_WEEKLY_CAP:-100} % until the end of the night: the night stops"
    record_event weekly-cap - - "weekly usage >= cap ${INCOGNITA_WEEKLY_CAP:-100} % ($(night_clis | tr ' ' '+'))"
    return 6
  fi
  return 0
}
# night_long "<until> <reason>": a CLI out of the night: at its weekly cap or its weekly limit, until
# the end of the night (a weekly reset before the end is not).
night_long() {
  case "${1#* }" in cap) return 0 ;; "weekly limit exhausted") [ "${1%% *}" -ge "${DEADLINE:-0}" ] && [ "${DEADLINE:-0}" -gt 0 ] ;; *) return 1 ;; esac
}
usage_source() { case "$1" in lean) echo "lean's Claude login (tauceti status)" ;; agy) echo "lean's Gemini login (agy /usage)" ;; *) echo "the agents' token" ;; esac; }
# usage_text <usage_now line or reason>: "39 %", "53 % (lean's Claude login...)" or "unknown (HTTP
# 403)", for the night report.
usage_text() {
  local w wr s sr src
  read -r w wr s sr src <<< "$1"
  if ! [[ "$w" =~ ^[0-9.]+$ ]]; then echo "unknown (${1:-not read})"
  elif [ "$src" = lean ] || [ "$src" = agy ]; then echo "$w % (read with $(usage_source "$src"))"
  else echo "$w %"; fi
}

# ---------------------------------------------------------------- state (~/.incognita/state)
init_state() {
  mkdir -p "$INCOGNITA_STATE/lifetime" "$INCOGNITA_STATE/parked" "$INCOGNITA_STATE/marks" \
    "$INCOGNITA_STATE/nocommit" "$INCOGNITA_STATE/audit" "$INCOGNITA_LOGS" "$INCOGNITA_HOME/work" || return 1
  : "${INCOGNITA_NIGHT:=$(date +%F)}"
  export INCOGNITA_NIGHT
  NIGHT_DIR=$INCOGNITA_STATE/nights/$INCOGNITA_NIGHT
  mkdir -p "$NIGHT_DIR/attempts"
  # The first night, for the periodic roadmap proposals (a dry run records nothing).
  is_dry || [ -f "$INCOGNITA_STATE/first-night" ] || printf '%s\n' "$INCOGNITA_NIGHT" > "$INCOGNITA_STATE/first-night"
}
# days_between <YYYY-MM-DD> <YYYY-MM-DD>: whole days from the first date to the second.
days_between() {
  local a b
  a=$(date -u -d "$1" +%s 2>/dev/null) && b=$(date -u -d "$2" +%s 2>/dev/null) || { echo 0; return; }
  echo $(( (b - a) / 86400 ))
}
counter_get() { cat "$INCOGNITA_STATE/lifetime/$(key_of "$1")" 2>/dev/null || echo 0; }
counter_inc() {
  local f n
  f=$INCOGNITA_STATE/lifetime/$(key_of "$1")
  n=$(( $(counter_get "$1") + ${2:-1} ))
  printf '%s\n' "$n" > "$f"
  echo "$n"
}
counter_set() { printf '%s\n' "$2" > "$INCOGNITA_STATE/lifetime/$(key_of "$1")"; }
mark_set() { : > "$INCOGNITA_STATE/marks/$(key_of "$1")"; }
mark_has() { [ -e "$INCOGNITA_STATE/marks/$(key_of "$1")" ]; }
is_parked() { [ -e "$INCOGNITA_STATE/parked/$(key_of "$1 $2")" ]; }

# record_attempt <role> <target> <ok|fail|skip> <outcome...>. A failure counts towards parking
# (INCOGNITA_PARK_AFTER failures in all nights), but only for a paper or a pull request target: a
# roadmap (write-paper, propose-roadmap) or `-` (garden, bibliographer) is never parked. A session
# that ended normally without a commit is a `skip no-commit`, one that pushed but stopped before its
# end a `skip pushed-incomplete`: they count for tonight's limit (night_fails), never for parking. A
# session cut by a quota, the weekly cap or the deadline is a `skip quota-cut` or `skip
# deadline-cut`: it counts for nothing (owner: a cut is never a failure of its target).
record_attempt() {
  local role=$1 target=$2 kind=$3; shift 3
  is_dry && return 0   # a dry run leaves the state alone
  printf '%s %s %s\n' "$(now)" "$kind" "$*" >> "$NIGHT_DIR/attempts/$(key_of "$role $target")"
  if [ "$kind" = fail ]; then
    local n
    n=$(counter_inc "fail $role $target")
    if [ "$n" -ge "$INCOGNITA_PARK_AFTER" ] && parkable "$target"; then
      : > "$INCOGNITA_STATE/parked/$(key_of "$role $target")"
      log "parked: $role $target ($n failed attempts in all; remove $INCOGNITA_STATE/parked/$(key_of "$role $target") to retry)"
      record_event parked "$role" "$target" "$n failures"
    fi
  elif [ "$kind" = ok ]; then
    counter_set "fail $role $target" 0
    rm -f "$INCOGNITA_STATE/nocommit/$(key_of "$role $target")"
  fi
}
parkable() { [[ "$1" =~ ^P[0-9]{3}-[A-Za-z0-9-]+$ ]] || [[ "$1" =~ ^[0-9]+$ ]]; }
# night_fails <role> <target>: failed attempts tonight, sessions that ended without a commit, and
# write-paper attempts that found every free item taken (skip busy, AGENTS.md 4.1).
night_fails() {
  local f
  f=$NIGHT_DIR/attempts/$(key_of "$1 $2")
  [ -f "$f" ] || { echo 0; return; }
  awk '$2 == "fail" || ($2 == "skip" && ($3 == "no-commit" || $3 == "pushed-incomplete" || $3 == "busy"))' "$f" | wc -l | tr -d ' '
}
# night_rounds <role> <target>: sessions tonight that ran and were not cut (ok, fail, no-commit,
# pushed-incomplete): the continuation rounds of a paper draft (INCOGNITA_DRAFT_ROUNDS_NIGHT).
night_rounds() {
  local f
  f=$NIGHT_DIR/attempts/$(key_of "$1 $2")
  [ -f "$f" ] || { echo 0; return; }
  awk '$2 == "ok" || $2 == "fail" || ($2 == "skip" && ($3 == "no-commit" || $3 == "pushed-incomplete"))' "$f" | wc -l | tr -d ' '
}
# Sessions that end normally without a commit (`skip no-commit`) are not failures, so they never
# park their target; but a target that ends so INCOGNITA_NOCOMMIT_AFTER times in a row on the same
# state (the head of a pull request; main for any other target) waits for that state to change, or
# for INCOGNITA_NOCOMMIT_NIGHTS nights (listed in the night report). A session that succeeds clears it.
# nocommit_note <role> <target> <state>: one more session without a commit on this state.
nocommit_note() {
  is_dry && return 0
  local f st c night
  f=$INCOGNITA_STATE/nocommit/$(key_of "$1 $2")
  mkdir -p "$INCOGNITA_STATE/nocommit"
  read -r st c night _ 2>/dev/null < "$f" || st=""
  if [ "$st" = "$3" ] && [[ "${c:-}" =~ ^[0-9]+$ ]]; then c=$(( c + 1 )); else c=1 night=$INCOGNITA_NIGHT; fi
  printf '%s %s %s %s %s\n' "$3" "$c" "$night" "$1" "$2" > "$f"
  if [ "$c" = "$INCOGNITA_NOCOMMIT_AFTER" ]; then
    record_event nocommit-wait "$1" "$2" "$c sessions in a row without a commit on ${3:0:12}: waits for a change (or $INCOGNITA_NOCOMMIT_NIGHTS nights)"
  fi
  return 0
}
# nocommit_waits <role> <target> <state>: 0 if the target waits (see above).
nocommit_waits() {
  local f st c night
  f=$INCOGNITA_STATE/nocommit/$(key_of "$1 $2")
  read -r st c night _ 2>/dev/null < "$f" || return 1
  [ "$st" = "$3" ] && [[ "$c" =~ ^[0-9]+$ ]] && [ "$c" -ge "$INCOGNITA_NOCOMMIT_AFTER" ] \
    && [ "$(days_between "$night" "$INCOGNITA_NIGHT")" -lt "$INCOGNITA_NOCOMMIT_NIGHTS" ]
}
# nocommit_list: "role target count state night" of the targets that wait so (the night report).
nocommit_list() {
  local f st c night r tg
  for f in "$INCOGNITA_STATE/nocommit"/*; do
    [ -f "$f" ] || continue
    read -r st c night r tg < "$f" || continue
    [[ "$c" =~ ^[0-9]+$ ]] && [ "$c" -ge "$INCOGNITA_NOCOMMIT_AFTER" ] || continue
    [ "$(days_between "$night" "$INCOGNITA_NIGHT")" -lt "$INCOGNITA_NOCOMMIT_NIGHTS" ] || continue
    printf '%s %s %s %s %s\n' "$r" "$tg" "$c" "${st:0:12}" "$night"
  done
}

# ---------------------------------------------------------------- the end of a session (agent.sh)
# session_error_text <result.txt> <session.err> <is_error> <refused_at_start>: the text in which a
# session's limits and logouts are recognised: the end of the CLI's standard error, and the result
# only when it is the CLI's own error message (is_error with at most 3 lines and 600 bytes, or a
# session refused at its start), never the agent's own words (a report may say "rate limit" or
# "401 unauthorized": 2026-11-25 audit).
session_error_text() {
  if [ "$3" = true ] && [ -f "$1" ] \
      && { [ "$4" = true ] || { [ "$(wc -c < "$1")" -le 600 ] && [ "$(wc -l < "$1")" -le 3 ]; }; }; then
    head -c 4000 "$1"; echo
  fi
  tail -c 4000 "$2" 2>/dev/null
  return 0
}
LIMIT_RE='usage limit|rate.?limit|limit reached|hit your|session limit|weekly limit|5-hour|five-hour|resets? (at )?[0-9]|too many requests|\b429\b|overloaded|\b529\b|resource_exhausted|quota exceeded|quota exhausted'
LOGOUT_RE='invalid api key|not logged in|please run /login|oauth token (has )?expired|authentication_error|401 unauthorized|invalid bearer token|credit balance|authentication required|authentication failed|please sign in|unauthenticated'
INCOGNITA_RESET_MAX=21600   # a reset time read from a message is never later than now + 6 h
# limit_reset <text> [now]: the reset (epoch) of a recognised limit message: `|<epoch>` (the CLI's
# "usage limit reached|<epoch>"), else "resets 5pm" / "resets at 14:30" (the next such time), else
# now + 10 min for an overloaded API; empty if none. Never later than now + INCOGNITA_RESET_MAX.
limit_reset() {
  local text=$1 t=${2:-$(now)} reset when
  reset=$(printf '%s' "$text" | grep -oE '\|[0-9]{10}' | head -n 1 | tr -d '|')
  if [ -z "$reset" ]; then
    when=$(printf '%s' "$text" | grep -oiE 'resets? (at )?[0-9]{1,2}(:[0-9]{2})? ?(am|pm)?' | head -n 1 | sed -E 's/^[Rr][Ee][Ss][Ee][Tt][Ss]? ([Aa][Tt] )?//')
    [ -n "$when" ] && reset=$(date -d "$when" +%s 2>/dev/null)
    [ -n "$reset" ] && [ "$reset" -le "$t" ] && reset=$(( reset + 86400 ))
  fi
  [ -z "$reset" ] && printf '%s' "$text" | gq -iE 'overloaded|\b529\b' && reset=$(( t + 600 ))
  [ -n "$reset" ] || return 0
  [ "$reset" -gt $(( t + INCOGNITA_RESET_MAX )) ] && reset=$(( t + INCOGNITA_RESET_MAX ))
  echo "$reset"
}
# report_verdict < report: the word of the report's first line `Verdict: <word>` (blank lines and a
# code fence before it skipped); nothing if the first line is not a verdict.
report_verdict() {   # a word, or a score n/10 (draft-judge)
  awk 'NF && $0 !~ /^[[:space:]]*```/ { print; exit }' | sed -n -E 's#^Verdict: *`?([a-z_]+|[0-9]+/10)([^0-9a-z_].*)?$#\1#p'
}
# review_verdict <is_error> <subtype> <cut_reason> < .agents/report.md: the verdict of a review
# (AGENTS.md 5.4), only for a session that ended normally (no error, subtype `success`, not cut);
# nothing otherwise: the file is then a report so far, whatever its first line says.
review_verdict() {
  if [ "$1" = false ] && [ "$2" = success ] && [ -z "$3" ]; then report_verdict; else cat > /dev/null; fi
}
# enforce_referee_verdict <role> <declared_verdict> <accumulation 1|0> < report: "<verdict>	<reason>"
# (reason empty when unchanged). The verdict computed from the report's defect table, only ever raised:
# any `fatal` -> reject; any `gap`, `error` or `unclear` -> major; for referee-scope, when the third
# argument is 1, an accumulation of `style` defects -> major (docs/writing.md section 4; once per
# pull request). One implementation, shared with the statistics: scripts/stats.py verdict-check.
enforce_referee_verdict() {
  python3 -I "$INCOGNITA_SCRIPTS/stats.py" verdict-check "$1" "$2" "${3:-1}"
}
# result_labels <ref> <paper-dir>: the labels of the results (theorem, proposition, lemma,
# corollary) of papers/<paper-dir>/paper.tex at <ref>, one per line: what counts as the progress of
# a paper draft (a label that is new there, not just a string anywhere in its directory).
result_labels() {
  repo_git show "$1:papers/$2/paper.tex" 2>/dev/null | sed 's/%.*//' | awk '
    { line = $0
      while (match(line, /\\(begin|end)\{(theorem|proposition|lemma|corollary)\*?\}|\\label\{[^}]*\}/)) {
        tok = substr(line, RSTART, RLENGTH); line = substr(line, RSTART + RLENGTH)
        if (tok ~ /^\\begin/) depth++
        else if (tok ~ /^\\end/) { if (depth > 0) depth-- }
        else if (depth > 0) { sub(/^\\label\{/, "", tok); sub(/\}$/, "", tok); print tok }
      } }' | sort -u
}
# parked_list: "role target" of the parked targets (all nights), for the night report.
parked_list() { ls "$INCOGNITA_STATE/parked" 2>/dev/null; }
# record_event <kind> <role> <target> <detail...>   (TSV, for the night report)
record_event() {
  is_dry && return 0
  local kind=$1 role=${2:--} target=${3:--}; shift 3 || shift $#
  local detail
  detail=$(printf '%s' "$*" | tr '\t\n\r' '   ' | cut -c1-500)
  printf '%s\t%s\t%s\t%s\t%s\n' "$(date '+%F %T')" "$kind" "$role" "$target" "$detail" \
    >> "$NIGHT_DIR/events.tsv"
}

# ---------------------------------------------------------------- GitHub
# gh with three tries; prints stdout; non-zero = unknown. The status of gh is read right after the
# command substitution: after `if cmd; then ...; fi` with the test false, $? is 0, which made a
# failed call look successful (2026-11-14: a refused merge was logged as merged, and its branch
# deleted).
ghr() {
  local i out rc=1
  for i in 1 2 3; do
    out=$(gh "$@") && { printf '%s\n' "$out"; return 0; }
    rc=$?
    [ "$rc" -ne 0 ] || rc=1
    [ "$i" -lt 3 ] && sleep $(( i * 5 ))
  done
  log "gh failed ($rc): gh $*"
  return "$rc"
}
owner_login() {  # the loop's GitHub account; trusted comments and statuses are its own
  if [ -z "${OWNER:-}" ]; then
    OWNER=$(ghr api user --jq .login) || return 1
    [ -n "$OWNER" ] || return 1
    export OWNER
  fi
  echo "$OWNER"
}
ensure_label() {  # name color description (GitHub refuses a description over 100 characters)
  is_dry && return 0
  gh label create "$1" --color "$2" --description "$3" >/dev/null 2>&1 || true
}
ensure_labels() {
  ensure_label incomplete FBCA04 "A session stopped before the end: its work is kept, an agent continues it"
  ensure_label rejected B60205 "Paper rejected by the referees (reports kept); the owner may reopen it"
  ensure_label research 0E8A16 "New paper in its research phase: draft-judge rates it, agents continue it, then the referees"
  ensure_label set-aside C5DEF5 "Paper draft still incomplete after its attempts: too hard for now; the owner may reopen it"
  ensure_label needs-human B60205 "The agents cannot go further: the owner decides"
  ensure_label veto B60205 "The owner vetoes this roadmap proposal (or comments: veto)"
}

# certify_py <args...>: scripts/certify.py of the loop's own clone (never the agent's copy), on the
# loop's clone by default (pass --repo first to read another tree).
certify_py() {
  case "${1:-}" in --repo) python3 "$INCOGNITA_SCRIPTS/certify.py" "$@" ;;
                   *) python3 "$INCOGNITA_SCRIPTS/certify.py" --repo "$INCOGNITA_REPO" "$@" ;; esac
}

# owner_words <comments-json>: "<veto|approve> <created_at>" of the latest comment written by the
# owner himself (OWNER, without the loop's marker) whose first word is veto or approve.
owner_words() {
  printf '%s' "$1" | jq -rs --arg o "$OWNER" '
    add // [] | map(select(.user.login == $o and ((.body // "") | startswith("<!-- incognita:") | not))
      | {w: ((.body // "") | ascii_downcase | capture("^\\s*(?<w>veto|approve)\\b").w? // empty), created_at})
    | map(select(.w != null)) | sort_by(.created_at) | last | if . == null then empty else "\(.w) \(.created_at)" end'
}

# What looks like a secret (grep -E): a Claude token, a GitHub token (classic or fine-grained), a Google
# credential (API key, OAuth client secret, access or refresh token: the nights with agy), a private
# key. The same formats are in sanitize. A diff that contains one is refused (check_paths); sanitize redacts them.
GOOGLE_RE='AIza[A-Za-z0-9_-]{35}|AQ\.A[A-Za-z0-9_-]{30,}|GOCSPX-[A-Za-z0-9_-]{20,}|ya29\.[A-Za-z0-9._-]{20,}|1//0[A-Za-z0-9_-]{30,}'
SECRET_RE='sk-ant-[A-Za-z0-9_-]{20,}|gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|'"$GOOGLE_RE"'|-----BEGIN [A-Z ]*PRIVATE KEY-----'

# owner_answers_md <raw comments of the issue "Questions for the owner">: the context file
# .agents/owner-answers.md. The owner's answers are his comments there without the loop's marker
# (trusted: author OWNER); each comes after the questions the loop posted since the previous answer
# (first 1 500 characters each). Empty when the owner has answered nothing.
owner_answers_md() {
  printf '%s' "$1" | jq -rs --arg o "$OWNER" '
    add // [] | map(select(.user.login == $o)) | sort_by(.created_at)
    | map(. + {answer: ((.body // "") | startswith("<!-- incognita:") | not)})
    | if any(.[]; .answer) then
        "# Answers of the owner to the questions of the agents\n\nFrom the pinned issue \"Questions for the owner\", oldest first: the questions forwarded by the loop, then the owner'"'"'s answer. Do not ask again what is answered here.\n",
        (.[] | if .answer then "### Answer of the owner (\(.created_at))\n\n\(.body)\n"
               else "#### Question (\(.created_at))\n\n\((.body | split("\n")[1:] | join("\n"))[0:1500])\n" end)
      else empty end'
}

# Agent text posted to GitHub: control and bidi characters removed, secrets redacted (Claude, GitHub
# and Google tokens, private keys), `<!--` escaped, `@` followed by a zero-width space, closing
# keywords neutralised, truncated.
# sanitize [max-chars] < in > out
sanitize() {
  python3 -I -c '
import re, sys
limit = int(sys.argv[1])
t = sys.stdin.buffer.read().decode("utf-8", "replace")
t = "".join(c for c in t if c in "\n\t" or (ord(c) >= 32 and ord(c) != 127
            and not (0x202A <= ord(c) <= 0x202E) and not (0x2066 <= ord(c) <= 0x2069)))
t = re.sub(r"-----BEGIN [A-Z ]*PRIVATE KEY-----(?:.*?-----END [A-Z ]*PRIVATE KEY-----|.*)", "[redacted]", t, flags=re.S)
t = re.sub(r"sk-ant-[A-Za-z0-9_\-]{8,}", "[redacted]", t)
t = re.sub(r"gh[pousr]_[A-Za-z0-9]{20,}", "[redacted]", t)
t = re.sub(r"github_pat_[A-Za-z0-9_]{20,}", "[redacted]", t)
t = re.sub(sys.argv[2], "[redacted]", t)
t = t.replace("<!--", "&lt;!--")
t = t.replace("@", "@​")
t = re.sub(r"(?i)\b(close[sd]?|fix(?:e[sd])?|resolve[sd]?)(\s*:?\s+)(?=(?:[\w.-]+/[\w.-]+)?#\d|https?://)",
           lambda m: m.group(1) + "​" + m.group(2), t)
if len(t) > limit:
    t = t[:limit] + "\n\n[truncated by the script at %d characters]\n" % limit
sys.stdout.write(t)
' "${1:-60000}" "$GOOGLE_RE"
}
one_line() { sanitize "${1:-200}" | tr '\n\r\t' '   ' | sed -e 's/  */ /g' -e 's/^ //' -e 's/ $//'; }

# post_comment <issue-or-pr> <kind> <sha> <body-file>: a trusted comment, marker on the first line.
# The body must already be sanitised where it comes from an agent.
# A POST that failed may still have created the comment (a timeout): before trying again, the
# comments of the issue are read, and an identical comment (same marker, same body) counts as posted.
post_comment() {
  local n=$1 kind=$2 sha=$3 body=$4 f i url rc=1
  f=$(mktemp) || return 1
  { printf '<!-- incognita:%s:%s -->\n' "$kind" "$sha"; cat "$body"; } > "$f"
  if is_dry; then log "dry run: would comment on #$n ($kind)"; rm -f "$f"; return 0; fi
  for i in 1 2 3; do
    if url=$(gh api -X POST "repos/$GH_REPO/issues/$n/comments" -F "body=@$f" --jq .html_url); then
      printf '%s\n' "$url"; rc=0; break
    fi
    sleep $(( i * 5 ))
    if url=$(gh api --paginate "repos/$GH_REPO/issues/$n/comments?per_page=100" 2>/dev/null \
        | jq -rs --arg o "${OWNER:-}" --rawfile b "$f" \
            'add // [] | map(select(.user.login == $o and (.body | rtrimstr("\n")) == ($b | rtrimstr("\n")))) | last | .html_url // empty') \
        && [ -n "$url" ]; then
      printf '%s\n' "$url"; rc=0; break
    fi
  done
  [ "$rc" = 0 ] || log "could not comment on #$n ($kind)"
  rm -f "$f"
  return $rc
}

# post_night_report <issue> <sha> <report-file>: the night report as a comment of the issue "Night
# reports", with the raw events of the night ($NIGHT_DIR/events.tsv, and usage.tsv: the readings of
# the weekly usage) in a collapsed, machine-readable block (`<!-- incognita:events v1 night=… -->`, a
# fenced TSV; format, writer and reader: scripts/stats.py). The state of a night lives only on the
# server, which the owner deletes between nights: these blocks are what the statistics of the site
# are computed from (owner request of 2026-11-19). The block is appended to the report when both fit
# in one comment (GitHub takes 65 536 characters; INCOGNITA_COMMENT_MAX bytes here), else posted
# after it in comments of their own (kind `night-events`), as many as needed. Lines that are not
# events, or that look like a secret, are left out by stats.py. Non-zero if a comment failed.
: "${INCOGNITA_COMMENT_MAX:=64000}"
post_night_report() {
  local issue=$1 sha=$2 report=$3 d n k rc=0
  d=$(mktemp -d) || return 1
  sanitize 60000 < "$report" > "$d/report.md"
  if ! n=$(python3 -I "$INCOGNITA_SCRIPTS/stats.py" events-block --night "$INCOGNITA_NIGHT" --out "$d/parts" \
        "$NIGHT_DIR/events.tsv" "$NIGHT_DIR/usage.tsv" 2>"$d/err") || ! [[ "$n" =~ ^[0-9]+$ ]]; then
    log "the raw events of the night could not be formatted ($(head -c 300 "$d/err" | tr '\n' ' ')): report posted without them"
    n=0
  fi
  if [ "$n" = 1 ] && [ $(( $(wc -c < "$d/report.md") + $(wc -c < "$d/parts/part-1.md") + 1 )) -le "$INCOGNITA_COMMENT_MAX" ]; then
    { printf '\n'; cat "$d/parts/part-1.md"; } >> "$d/report.md"
    n=0
  fi
  post_comment "$issue" night-report "$sha" "$d/report.md" >/dev/null || rc=1
  for k in $(seq 1 "$n"); do
    { printf 'Raw events of the night of %s, part %d of %d (its night report is above).\n\n' "$INCOGNITA_NIGHT" "$k" "$n"
      cat "$d/parts/part-$k.md"; } > "$d/c.md"
    post_comment "$issue" night-events "$sha" "$d/c.md" >/dev/null || rc=1
  done
  rm -rf "$d"
  return $rc
}

# ---------------------------------------------------------------- the state across nights
# The owner deletes the server between nights (the next one starts from a snapshot), so the state
# that must outlive a night (counters: failures per target, fix rounds, rounds without progress,
# repairs of a red build, reviews without a verdict; parked targets; marks; sessions without a
# commit; candidate directions still to add; the dates of the rotation and of the proposals) is
# saved at the end of every night in a trusted comment of the issue "Night reports" (kind
# `night-state`, written by the loop's account with its marker, like every trusted comment) and
# restored at the start of the next night when it is newer than what the server has (2026-11-25
# audit: every limit "over all nights" was a limit per night). One line per entry, in a fenced block:
#   counter <key> <n>    state/lifetime/<key> (non-zero only)
#   parked <key> -       state/parked/<key>
#   mark <key> <epoch>   state/marks/<key>, set at most INCOGNITA_MARKS_DAYS days ago
#   nocommit <key> <line>, candidate <key> <line>, file <name> <line>
# Every entry is checked when it is read back (names, numbers, formats); the oldest marks are left
# out first when the block would not fit in one comment.
: "${INCOGNITA_MARKS_DAYS:=30}"
STATE_FILES="first-night last-propose-night last-rotation"
state_dump() {
  local d=$INCOGNITA_STATE f k cut
  cut=$(( $(now) - INCOGNITA_MARKS_DAYS * 86400 ))
  for f in "$d/lifetime"/*; do
    [ -f "$f" ] || continue
    k=$(cat "$f" 2>/dev/null); [[ "$k" =~ ^[0-9]{1,9}$ ]] && [ "$k" != 0 ] && printf 'counter\t%s\t%s\n' "${f##*/}" "$k"
  done
  for f in "$d/parked"/*; do [ -f "$f" ] && printf 'parked\t%s\t-\n' "${f##*/}"; done
  for f in "$d/nocommit"/* "$d/candidates"/*; do
    [ -f "$f" ] || continue
    k=${f%/*}; printf '%s\t%s\t%s\n' "$( [ "${k##*/}" = nocommit ] && echo nocommit || echo candidate)" "${f##*/}" "$(head -n 1 "$f")"
  done
  for k in $STATE_FILES; do [ -f "$d/$k" ] && printf 'file\t%s\t%s\n' "$k" "$(head -n 1 "$d/$k")"; done
  for f in "$d/marks"/*; do
    [ -f "$f" ] || continue
    k=$(stat -c %Y "$f" 2>/dev/null) || continue
    [ "$k" -ge "$cut" ] && printf '%s\tmark\t%s\t%s\n' "$k" "${f##*/}" "$k"
  done | sort -rn | cut -f2-
}
# state_load < lines: writes the entries back (state_dump's format); refuses what does not check.
state_load() {
  local d=$INCOGNITA_STATE kind key val n=0 bad=0
  mkdir -p "$d/lifetime" "$d/parked" "$d/marks" "$d/nocommit" "$d/candidates" || return 1
  while IFS=$'\t' read -r kind key val; do
    [ -n "$kind" ] || continue
    if ! [[ "$key" =~ ^[A-Za-z0-9_][A-Za-z0-9._-]{0,199}$ ]]; then bad=$(( bad + 1 )); continue; fi
    case "$kind" in
      counter) [[ "$val" =~ ^[0-9]{1,9}$ ]] && printf '%s\n' "$val" > "$d/lifetime/$key" ;;
      parked) : > "$d/parked/$key" ;;
      mark) [[ "$val" =~ ^[0-9]{9,11}$ ]] && : > "$d/marks/$key" && touch -d "@$val" "$d/marks/$key" ;;
      nocommit) [[ "$val" =~ ^[A-Za-z0-9._:-]+\ [0-9]+\ [A-Za-z0-9-]+\ [a-z-]+\ [A-Za-z0-9_.-]+$ ]] && printf '%s\n' "$val" > "$d/nocommit/$key" ;;
      candidate) [[ "$val" =~ ^[0-9]+\ [0-9a-f]{40}\ P[0-9]{3}-[A-Za-z0-9-]+$ ]] && printf '%s\n' "$val" > "$d/candidates/$key" ;;
      file) case "$key" in
              first-night|last-propose-night) [[ "$val" =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}$ ]] && printf '%s\n' "$val" > "$d/$key" ;;
              last-rotation) [[ "$val" =~ ^(garden|bibliographer)$ ]] && printf '%s\n' "$val" > "$d/$key" ;;
              *) false ;;
            esac ;;
      *) false ;;
    esac && n=$(( n + 1 )) || bad=$(( bad + 1 ))
  done
  log "state: $n entries restored$([ "$bad" = 0 ] || echo ", $bad refused")"
  [ "$bad" = 0 ]
}
# state_save <issue> <sha>: the comment `night-state` (state_dump), at the end of a night.
state_save() {
  local f n
  is_dry && return 0
  f=$(mktemp) || return 1
  state_dump > "$f.lines"
  # One comment: the oldest marks (last lines) go first when it would not fit.
  while [ "$(wc -c < "$f.lines")" -gt $(( INCOGNITA_COMMENT_MAX - 2000 )) ]; do
    n=$(wc -l < "$f.lines"); head -n $(( n * 9 / 10 )) "$f.lines" > "$f.tmp" && mv "$f.tmp" "$f.lines"
  done
  { printf 'State of the loop after the night of %s (saved=%s; restored at the start of the next night by scripts/night.sh: state_restore in scripts/lib.sh).\n\n' "$INCOGNITA_NIGHT" "$(now)"
    printf '<details><summary>%s entries</summary>\n\n~~~state\n' "$(wc -l < "$f.lines" | tr -d ' ')"
    cat "$f.lines"; printf '~~~\n\n</details>\n'; } > "$f"
  post_comment "$1" night-state "$2" "$f" >/dev/null && printf '%s\n' "$(now)" > "$INCOGNITA_STATE/saved-at"
  local rc=$?
  rm -f "$f" "$f.lines"
  return $rc
}
# state_restore <issue>: the latest `night-state` comment of the issue, if it is newer than the state
# of this server (state/saved-at: the time of the last save or restore here). 0 if nothing to do.
state_restore() {
  local tc body saved have
  is_dry && return 0
  tc=$(trusted_comments "$1") || return 1
  body=$(jq -r '[.[] | select(.kind == "night-state")] | last | .body // empty' <<< "$tc") || return 1
  [ -n "$body" ] || { log "state: no saved state on issue #$1 (first night)"; return 0; }
  saved=$(printf '%s\n' "$body" | head -n 1 | sed -n -E 's/.*\(saved=([0-9]+);.*/\1/p')
  [[ "$saved" =~ ^[0-9]+$ ]] || { log "state: the saved state has no time: not restored"; return 1; }
  have=$(cat "$INCOGNITA_STATE/saved-at" 2>/dev/null || echo 0)
  [[ "$have" =~ ^[0-9]+$ ]] || have=0
  if [ "$saved" -le "$have" ]; then log "state: this server's state is the latest (saved $(date -d "@$have" '+%F %H:%M'))"; return 0; fi
  printf '%s\n' "$body" | awk '/^~~~state$/ { on = 1; next } /^~~~$/ { on = 0 } on' | state_load || true
  printf '%s\n' "$saved" > "$INCOGNITA_STATE/saved-at"
  record_event state-restored - - "from the night-state comment of $(date -d "@$saved" '+%F %H:%M')"
}

# trusted_comments <pr>: JSON array of the comments by OWNER whose first line is a marker, with
# fields kind, sha, body (marker removed), created_at. trusted_of <raw comments> does the same on
# comments already fetched (`gh api --paginate .../comments`).
TRUSTED_JQ='
    add // [] | map(select(.user.login == $o)
      | (.body | split("\n")) as $l
      | ($l[0] | capture("^<!-- incognita:(?<kind>[a-z-]+):(?<sha>[0-9a-f]{40}) -->$")) as $m
      | {kind: $m.kind, sha: $m.sha, created_at, url: .html_url, body: ($l[1:] | join("\n"))})
    | sort_by(.created_at)'
trusted_of() { printf '%s' "$1" | jq -s --arg o "$OWNER" "$TRUSTED_JQ"; }
# SINCE_REJECTED_JQ: jq definition; since_rejected keeps the trusted comments after the last
# `rejected` one (a pull request the owner reopened starts its rounds again).
SINCE_REJECTED_JQ='def since_rejected: ([.[] | select(.kind == "rejected") | .created_at] | max) as $r
  | if $r == null then . else [.[] | select(.created_at > $r)] end;'
trusted_comments() {
  local raw
  raw=$(ghr api --paginate "repos/$GH_REPO/issues/$1/comments?per_page=100") || return 1
  trusted_of "$raw"
}

# statuses_of <sha>: one line per context: context<TAB>state<TAB>trusted<TAB>description, for the
# latest status of each context; trusted = created by OWNER (a workflow's status is not trusted).
statuses_of() {
  local raw
  raw=$(ghr api --paginate "repos/$GH_REPO/commits/$1/statuses?per_page=100") || return 1
  printf '%s' "$raw" | jq -rs --arg o "$OWNER" '
    add // [] | group_by(.context) | map(max_by(.created_at))
    | .[] | [.context, .state, (if .creator.login == $o then "yes" else "no" end),
             (.description // "" | gsub("[\t\n]"; " "))] | @tsv'
}
# verdict_in <statuses-text> <context> <role-regex>: the verdict of a trusted status, or "none".
verdict_in() {
  printf '%s\n' "$1" | awk -F'\t' -v c="$2" -v r="$3" '
    $1 == c && $3 == "yes" {
      if (match($4, /role=[a-z-]+/)) role = substr($4, RSTART + 5, RLENGTH - 5); else role = ""
      if (match($4, /verdict=[a-z_]+/)) v = substr($4, RSTART + 8, RLENGTH - 8); else v = ""
      if (role ~ ("^(" r ")$") && v != "") { print v; found = 1 }
    }
    END { if (!found) print "none" }'
}
set_status() {  # sha context state description
  if is_dry; then log "dry run: would set status $2=$3 on ${1:0:12} ($4)"; return 0; fi
  ghr api -X POST "repos/$GH_REPO/statuses/$1" -f state="$3" -f context="$2" \
    -f description="${4:0:139}" >/dev/null
}
# set_status_kept <sha> <context> <state> <description>: set_status, and when GitHub refuses it even
# after its retries, kept in state/pending-statuses/ and set again at the next pass of the loop
# (replay_statuses): a verdict whose status was lost would otherwise cost a whole new review
# (2026-11-25 audit). Non-zero if it is only kept.
set_status_kept() {
  set_status "$@" && return 0
  [[ "$1" =~ ^[0-9a-f]{40}$ ]] || return 1
  mkdir -p "$INCOGNITA_STATE/pending-statuses"
  printf '%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" > "$INCOGNITA_STATE/pending-statuses/$(key_of "$1 $2")"
  log "status $2 on ${1:0:12} not set: kept, set again at the next pass"
  return 1
}
replay_statuses() {  # the statuses kept by set_status_kept, set again (0 if none is left)
  local f sha ctx st desc left=0
  for f in "$INCOGNITA_STATE/pending-statuses"/*; do
    [ -f "$f" ] || continue
    IFS=$'\t' read -r sha ctx st desc < "$f" || { rm -f "$f"; continue; }
    if set_status "$sha" "$ctx" "$st" "$desc"; then rm -f "$f"; log "status $ctx on ${sha:0:12} set (kept from an earlier pass)"
    else left=1; fi
  done
  return $left
}

# pinned_issue <title>: number of the open issue with this title opened by OWNER; created and
# pinned if missing.
pinned_issue() {
  local title=$1 n
  n=$(ghr issue list --state open --limit 200 --author "$OWNER" --json number,title \
      --jq "map(select(.title == \"$title\")) | first | .number // empty") || return 1
  if [ -z "$n" ]; then
    is_dry && { log "dry run: would create the issue \"$title\""; echo 0; return 0; }
    local url
    url=$(ghr issue create --title "$title" \
      --body "Written by the Incognita loop (scripts/night.sh, scripts/agent.sh). One comment per entry.") \
      || return 1
    n=${url##*/}
    gh issue pin "$n" >/dev/null 2>&1 || log "could not pin issue #$n"
  fi
  echo "$n"
}

# close_set_aside <pr> <sha> <reason> [title]: a paper draft closed with the label `set-aside` (owner,
# 2026-11-23): a question too hard for now must not hold the loop. Its items count as covered, like
# those of a rejected paper; the branch and the notebook stay for a later attempt; the owner reopens it.
pr_title_of() { gh pr view "$1" --json title -q .title 2>/dev/null | head -c 200; }
# close_pr <pr>: closed (gh with retries; a close that timed out but worked counts). The comment and
# the label of a closing come after it: a comment `rejected` on a head that is still open means
# that the owner reopened it (choose_task), so it must never be posted when the close failed
# (2026-11-25 audit).
close_pr() {
  ghr pr close "$1" >/dev/null 2>&1 && return 0
  [ "$(gh pr view "$1" --json state --jq .state 2>/dev/null)" = CLOSED ]
}
close_set_aside() {
  local n=$1 sha=$2 why=$3 title=${4:-} f
  if is_dry; then log "dry run: would set #$n aside ($why)"; return 0; fi
  ensure_labels
  close_pr "$n" || { log "could not close #$n (set aside): tried again at the next pass"; return 1; }
  f=$(mktemp)
  printf 'Set aside by the script: %s. The question looks too hard for now: its items count as covered, and the branch and its notebook stay for a later attempt. The owner may reopen the pull request (its count of rounds without progress then starts again).\n' "$why" > "$f"
  post_comment "$n" set-aside "$sha" "$f" >/dev/null
  rm -f "$f"
  gh pr edit "$n" --add-label set-aside >/dev/null 2>&1
  counter_set "fix-rounds $n" 0; counter_set "review-fail $n" 0; counter_set "stall $n" 0
  record_event set-aside - "$n" "$title — $why"
  log "set #$n aside: $why"
}

# The research phase of a new paper (AGENTS.md §3; owner, 2026-12-19): its pull request stays a draft
# labelled `research` (set only when write-paper opens it); draft-judge rates the interest of its
# work (comment kind `draft-judge`, first line `Verdict: <n>/10`), and a research round (revise,
# comment kind `revise-fix` when it pushes) answers it with a new result.
# draft_state <trusted comments> <rounds without progress since the last judgement>:
#   judge             never judged, or a round proved a new result since the last judgement (first line
#                     of its comment `revise-fix`: `New result:`, written by scripts/agent.sh after
#                     note_progress; a round without one, or a mechanical rebase, is not judged again);
#   continue <score>  judged below INCOGNITA_DRAFT_INTEREST, fewer than INCOGNITA_DRAFT_JUDGEMENTS times;
#   submit <reason>   to the referees: rated high enough, judged INCOGNITA_DRAFT_JUDGEMENTS times, or a
#                     research round after a judgement found no new result (the counter `stall <pr>`
#                     of scripts/agent.sh, note_progress, set to 0 by each judgement).
# The one place of this rule (the loop acts on it, submit_draft).
draft_state() {
  local n score
  n=$(jq "$SINCE_REJECTED_JQ"' since_rejected | [.[] | select(.kind == "draft-judge")] | length' <<<"$1") || return 1
  [[ "$n" =~ ^[0-9]+$ ]] || return 1
  score=$(jq -r "$SINCE_REJECTED_JQ"' since_rejected
      | ([.[] | select(.kind == "draft-judge")] | last) as $j
      | ([.[] | select(.kind == "revise-fix" and (.body | split("\n")[0] | test("New result: ")))] | last) as $r
      | if $j == null or ($r != null and $r.created_at > $j.created_at) then "" else $j.body end' <<<"$1" \
    | report_verdict) || return 1
  score=${score%/10}
  if ! [[ "$score" =~ ^[0-9]+$ ]]; then echo judge
  elif [ "${2:-0}" -gt 0 ]; then echo "submit a research round after a judgement found no new result"
  elif [ "$score" -ge "$INCOGNITA_DRAFT_INTEREST" ]; then echo "submit draft-judge rated its interest $score/10"
  elif [ "$n" -ge "$INCOGNITA_DRAFT_JUDGEMENTS" ]; then echo "submit $n judgements (last: $score/10)"
  else echo "continue $score $n"; fi
}
# submit_draft <pr> <sha> <reason>: the end of the research phase: the draft is marked ready for the
# referees (who judge it as any paper), its label `research` removed, and a comment says why.
submit_draft() {
  local n=$1 sha=$2 why=$3 f
  if is_dry; then log "dry run: would submit #$n to the referees ($why)"; return 0; fi
  # Both labels go (a draft submitted from the incomplete path keeps no `incomplete`: try_merge skips it).
  gh pr edit "$n" --remove-label incomplete >/dev/null 2>&1
  gh pr ready "$n" >/dev/null 2>&1 || { log "could not mark #$n ready for review: tried again at the next pass"; return 1; }
  # The label must go: a ready paper made a draft again by a cut round stays in the research phase
  # if it keeps it (scripts/agent.sh). Tried twice.
  gh pr edit "$n" --remove-label research >/dev/null 2>&1 || { sleep 5; gh pr edit "$n" --remove-label research >/dev/null 2>&1; } \
    || log "could not remove the label research of #$n: remove it by hand"
  f=$(mktemp)
  printf 'End of the research phase (AGENTS.md section 3): %s. The paper goes to the referees.\n' "$why" > "$f"
  post_comment "$n" draft-submitted "$sha" "$f" >/dev/null
  rm -f "$f"
  counter_set "stall $n" 0; counter_set "build-repairs $n" 0
  record_event draft-submitted - "$n" "$why"
  log "submitted #$n to the referees: $why"
}

# close_rejected <pr> <sha> <reason> [title]: a paper PR closed with the label `rejected` (D2).
close_rejected() {
  local n=$1 sha=$2 why=$3 title=${4:-} f
  if is_dry; then log "dry run: would close #$n as rejected ($why)"; return 0; fi
  ensure_labels
  close_pr "$n" || { log "could not close #$n (rejected): tried again at the next pass"; return 1; }
  f=$(mktemp)
  printf 'Closed by the script: %s. The reports stay above; the owner may reopen the pull request.\n' "$why" > "$f"
  post_comment "$n" rejected "$sha" "$f" >/dev/null
  rm -f "$f"
  gh pr edit "$n" --add-label rejected >/dev/null 2>&1
  # If the owner reopens it, its rounds start again (revision rounds are counted after the last
  # `rejected` comment: rounds_since_rejected).
  counter_set "fix-rounds $n" 0; counter_set "review-fail $n" 0
  record_event rejected - "$n" "$title — $why"
  log "closed #$n as rejected: $why"
}
escalate() {  # <pr> <reason>: label needs-human (non-paper PRs), once
  if is_dry; then log "dry run: would label #$1 needs-human ($2)"; return 0; fi
  ensure_labels
  gh pr edit "$1" --add-label needs-human >/dev/null 2>&1 || return 1
  record_event needs-human - "$1" "$2"
  log "#$1 needs a human: $2"
}

# The open pull requests (all of them; filters are applied by the callers).
PR_FIELDS=number,title,body,headRefName,headRefOid,isCrossRepository,isDraft,labels,mergeable,statusCheckRollup,author,createdAt,updatedAt,baseRefName
fetch_open_prs() { ghr pr list --state open --limit 200 --json "$PR_FIELDS"; }

# The build of a PR head, from its statusCheckRollup (a PR object). Two checks count: "Build and
# check" (job of the workflow CI, a required check of main) and "Compile papers" (job of the
# workflow Papers, path-filtered, so never a required check). Paper PRs (roles write-paper, revise)
# need both; any other PR needs "Build and check", and "Compile papers" too when it ran (it touched
# papers/). Result: SUCCESS, a failure (FAILURE, TIMED_OUT, STARTUP_FAILURE, ERROR), NONE (a needed
# check is missing) or the state of a check still running or cancelled.
CI_JQ='
  def ci_of($role):
    ([.statusCheckRollup[]? | select(.name == "Build and check" or .name == "Compile papers")]
     | group_by(.name) | map(last)) as $present
    | ([$present[].name]
       + (if ($role == "write-paper" or $role == "revise") then ["Build and check", "Compile papers"]
          else ["Build and check"] end) | unique) as $names
    | [$names[] as $nm | ([$present[] | select(.name == $nm)] | first) as $c
       | if $c == null then "NONE"
         elif ($c.conclusion // "") != "" then $c.conclusion else ($c.status // "NONE") end] as $v
    | def bad: . == "FAILURE" or . == "TIMED_OUT" or . == "STARTUP_FAILURE" or . == "ERROR";
      def good: . == "SUCCESS" or . == "NEUTRAL" or . == "SKIPPED";
      if any($v[]; bad) then ([$v[] | select(bad)] | first)
      elif all($v[]; good) then "SUCCESS"
      elif any($v[]; . == "NONE") then "NONE"
      else ([$v[] | select(good | not)] | first) end;'

# jq: one row per agent PR (same repository, branch agent/*, opened by OWNER, with a Role line),
# and per paper pull request of the owner (branch owner/*: role write-paper, a new paper, or role
# revise, a presentation revision of an accepted paper, target P<nnn>-<slug>, AGENTS.md 5.6;
# refereed, revised and merged like an agent's paper, CONTRIBUTING.md):
# number H branch draft mergeable role target labels ci
AGENT_ROWS_JQ=$CI_JQ'
  .[] | select(.isCrossRepository == false
               and ((.headRefName | startswith("agent/")) or (.headRefName | startswith("owner/")))
               and .author.login == $o and .baseRefName == "main")
  | ((.body // "") | split("\n")[0]
     | capture("^Role: `(?<role>[a-z-]+)`\\. Target: `(?<target>[^`]*)`\\.")) as $r
  | select((.headRefName | startswith("agent/")) or $r.role == "write-paper" or $r.role == "revise")
  | [.number, .headRefOid, .headRefName, (if .isDraft then "draft" else "ready" end),
     (.mergeable // "UNKNOWN"), $r.role, (if $r.target == "" then "-" else $r.target end),
     ([.labels[].name] | join(",") | if . == "" then "-" else . end),
     ci_of($r.role)]
  | @tsv'
agent_rows() { jq -r --arg o "$OWNER" "$AGENT_ROWS_JQ" "$1"; }

# Busy targets: "role target" of every open same-repository PR (agents' work in progress).
busy_pairs() {
  jq -r '.[] | select(.isCrossRepository == false)
    | ((.body // "") | split("\n")[0]
       | capture("^Role: `(?<role>[a-z-]+)`\\. Target: `(?<target>[^`]*)`\\.")) | "\(.role) \(.target)"' "$1"
}
open_prs_md() {  # the context file .agents/open-prs.md
  jq -r '.[] | select(.isCrossRepository == false)
    | "- #\(.number)\(if .isDraft then " (draft)" else "" end): \((.body // "") | split("\n")[0]) — \(.title)"' "$1"
}

# ---------------------------------------------------------------- CI
# ci_runs_of <sha> [event] [workflows]: the runs on this commit of the workflows named by the regex
# <workflows> (default: CI and Papers, the two workflows whose checks count), newest first.
ci_runs_of() {
  local q="head_sha=$1&per_page=50" w=${3:-CI|Papers}
  [ -n "${2:-}" ] && q="$q&event=$2"
  ghr api "repos/$GH_REPO/actions/runs?$q" \
    --jq "[.workflow_runs[] | select(.name | test(\"^($w)\$\"))] | sort_by(.created_at) | reverse"
}
# ci_effective <sha> <rollup-state>: success | pending | failed. A failure is rerun once (failed
# jobs of the failed run); a cancelled or missing run older than 2 h is rerun once. Unknown is
# "pending". <rollup-state> is the ci column of the rows (CI_JQ).
ci_effective() {
  local sha=$1 st=$2 runs id attempt age
  case "$st" in
    SUCCESS) echo success; return 0 ;;
    IN_PROGRESS|QUEUED|PENDING|WAITING|REQUESTED|EXPECTED) echo pending; return 0 ;;
  esac
  runs=$(ci_runs_of "$sha") || { echo pending; return 0; }
  # The run to look at: the newest failed one if any, else the newest.
  id=$(printf '%s' "$runs" | jq -r '([.[] | select(.conclusion == "failure" or .conclusion == "timed_out" or .conclusion == "startup_failure")] + .) | .[0].id // empty')
  attempt=$(printf '%s' "$runs" | jq -r --arg id "$id" '[.[] | select((.id | tostring) == $id)] | .[0].run_attempt // 0')
  case "$st" in
    FAILURE|TIMED_OUT|STARTUP_FAILURE|ERROR)
      if [ -n "$id" ] && [ "$attempt" -le 1 ] && ! mark_has "rerun $sha $id"; then
        if is_dry; then log "dry run: would rerun the failed jobs of run $id (${sha:0:12})"
        else
          mark_set "rerun $sha $id"
          gh run rerun "$id" --failed >/dev/null 2>&1 && log "CI of ${sha:0:12} failed: rerun $id" \
            && record_event ci-rerun - - "${sha:0:12} run $id"
        fi
        echo pending; return 0
      fi
      echo failed; return 0 ;;
  esac
  # cancelled, skipped, stale, missing...
  if [ -n "$id" ]; then
    age=$(( $(now) - $(date -d "$(printf '%s' "$runs" | jq -r '.[0].updated_at')" +%s 2>/dev/null || now) ))
    if [ "$age" -gt 7200 ] && ! mark_has "rerun-cancelled $sha"; then
      if ! is_dry; then
        mark_set "rerun-cancelled $sha"
        gh run rerun "$id" >/dev/null 2>&1 && log "CI of ${sha:0:12} cancelled 2 h ago: rerun $id"
      fi
    fi
  fi
  echo pending
}
# main_red <M>: 0 if the build of main's head M failed on a push run after one rerun.
main_red() {
  local m=$1 runs st attempt id
  runs=$(ci_runs_of "$m" push CI) || return 1
  st=$(printf '%s' "$runs" | jq -r '.[0].conclusion // "none"')
  attempt=$(printf '%s' "$runs" | jq -r '.[0].run_attempt // 0')
  id=$(printf '%s' "$runs" | jq -r '.[0].id // empty')
  case "$st" in
    failure|timed_out|startup_failure)
      if [ "$attempt" -le 1 ] && ! mark_has "rerun $m"; then
        is_dry || { mark_set "rerun $m"; gh run rerun "$id" --failed >/dev/null 2>&1 \
          && log "CI of main failed: rerun $id"; }
        return 1
      fi
      return 0 ;;
  esac
  return 1
}
ci_failed_log() {  # sha [workflows] → the end of the logs of the failed jobs of its failed runs
  local runs id name found=1
  runs=$(ci_runs_of "$1" "" "${2:-CI|Papers}") || return 1
  while IFS=$'\t' read -r id name; do
    [ -n "$id" ] || continue
    printf '===== workflow %s, run %s: failed jobs\n' "$name" "$id"
    gh run view "$id" --log-failed 2>/dev/null | tail -n 400
    found=0
  done < <(printf '%s' "$runs" | jq -r 'group_by(.name) | map(.[0]) | .[]
    | select(.conclusion == "failure" or .conclusion == "timed_out" or .conclusion == "startup_failure")
    | [.id, .name] | @tsv')
  return $found
}

# ---------------------------------------------------------------- the loop's own clone (trusted)
sync_main() {  # fetch and fast-forward the loop's clone; prints origin/main
  repo_git fetch -q --prune origin || return 1
  local cur
  cur=$(repo_git rev-parse --abbrev-ref HEAD) || return 1
  [ "$cur" = main ] || { log "the loop's clone is on $cur, not main"; return 1; }
  repo_git merge -q --ff-only origin/main >/dev/null || { log "cannot fast-forward main"; return 1; }
  repo_git rev-parse origin/main
}
fetch_pr_head() {  # pr sha: fetch refs/pull/N/head into refs/incognita/pr/N and check it is sha
  repo_git -c transfer.fsckObjects=true fetch -q --no-tags origin "+refs/pull/$1/head:refs/incognita/pr/$1" \
    || return 1
  [ "$(repo_git rev-parse "refs/incognita/pr/$1")" = "$2" ]
}
# gq <grep options> <pattern>: `grep -q` for the end of a pipe: it reads its whole input. `grep -q` and
# `head` stop at the first match; a long input (git show, git diff) then dies of SIGPIPE and, under
# pipefail, the answer is "no" although the line is there (2026-12-26: a KNOWN.md of 167 KB, never
# reviewed; a token at the start of a diff of 300 KB, never seen). Never `| grep -q` in these scripts. Standard input only.
gq() { local n; n=$(grep -c "$@"); [ "${n:-0}" -gt 0 ]; }
show_main() { repo_git show "origin/main:$1" 2>/dev/null; }
ls_main() { repo_git ls-tree --name-only "origin/main:$1" 2>/dev/null; }

# Roadmaps: approved, with KNOWN.md reviewed by the owner (first line "Reviewed by owner: <date>").
roadmap_approved() { show_main "roadmaps/$1/ROADMAP.md" | gq '^| Status | \*\*approved'; }
known_reviewed() { show_main "roadmaps/$1/KNOWN.md" | sed -n 1p | gq -E '^Reviewed by owner:[[:space:]]*[0-9]'; }
roadmaps_writable() {
  local r
  for r in $(ls_main roadmaps); do roadmap_approved "$r" && known_reviewed "$r" && echo "$r"; done
  return 0
}
# valid_roadmap <name>: a roadmap directory of main, with a safe name (it goes into paths).
valid_roadmap() { [[ "$1" =~ ^[A-Z][A-Za-z0-9]+$ ]] && [ -n "$(ls_main "roadmaps/$1")" ]; }
papers_on_main() { ls_main papers | grep -E '^P[0-9]+-' | sort -V; }
meta_get() {  # paper key: a simple TOML string value of papers/<paper>/META.toml on main
  show_main "papers/$1/META.toml" | sed -n -E "s/^$2[[:space:]]*=[[:space:]]*\"([^\"]*)\".*/\1/p" | head -n 1
}
# paper_num <P<nnn>…>: the number, as a decimal integer (P000 → 0, P010 → 10); empty if none.
paper_num() {
  local d
  d=$(printf '%s' "$1" | sed -n -E 's/^P([0-9]+).*/\1/p')
  [ -n "$d" ] && echo $(( 10#$d ))
  return 0
}
# AWK_NUM: an awk function num(s): the number of "P<nnn>…" as an integer, -1 if none (P000 is 0).
AWK_NUM='function num(s) { if (s !~ /^P[0-9]+/) return -1; sub(/^P/, "", s); sub(/[^0-9].*$/, "", s); return s + 0 }'
paper_of_num() {  # number → the paper directory on main with this number
  local p
  for p in $(papers_on_main); do [ "$(paper_num "$p")" = "$1" ] && { echo "$p"; return 0; }; done
  return 1
}
locks_of() {  # paper: lock files of its frozen statements (any Statements/ dir with its number)
  local d n
  n=$(paper_num "$1")
  for d in $(ls_main Statements); do
    [ "$(paper_num "$d")" = "$n" ] || continue
    ls_main "Statements/$d" | grep '\.lock$' | sed "s#^#Statements/$d/#"
  done
}

# Errata and statement corrections (AGENTS.md §6.6; papers/README.md). An entry starts with a line
# "## E<k> ..." (errata.md) or "## SC<n> ..." (statement-corrections.md); later roles add, under it,
# a line "Revised in ..." (revise: a new version of the paper exists) and a line "Resolved by ..."
# (formalize-statements: the corrected statements are frozen, or nothing needs freezing), possibly
# as list items ("- Resolved by ..."). An optional line "- Frozen statement: <Lean name>" names the
# frozen statement the entry is about.
# entry_flags < file: one line per entry: "<id> <revised 0|1> <resolved 0|1> <frozen statement|->
# <statements named on its Resolved by lines, comma-separated|->".
entry_flags() {
  awk '
    function flush() { if (id != "") print id, rev, res, (fs == "" ? "-" : fs), (rb == "" ? "-" : rb) }
    /^## (E|SC)[0-9]+([^0-9]|$)/ { flush(); id = $2; sub(/[^A-Z0-9].*$/, "", id); rev = 0; res = 0; fs = ""; rb = ""; next }
    /^## / { flush(); id = ""; next }
    id != "" && /^(- )?Revised in / { rev = 1 }
    id != "" && /^(- )?Resolved by / {
      res = 1; l = $0; gsub(/`/, "", l)
      while (match(l, /Incognita\.Statements\.P[0-9]+\.[^ \t(),;]+/)) {
        n = substr(l, RSTART, RLENGTH); sub(/\.+$/, "", n)
        rb = (rb == "" ? n : rb "," n); l = substr(l, RSTART + RLENGTH) } }
    id != "" && /^- Frozen statement:/ {
      fs = $0; sub(/^- Frozen statement:[ \t]*/, "", fs); gsub(/`/, "", fs); sub(/[ \t].*$/, "", fs) }
    END { flush() }'
}
# disputed_entries <paper>: errata entries of the paper on main neither revised nor resolved.
disputed_entries() { show_main "papers/$1/errata.md" | entry_flags | awk '$2 == 0 && $3 == 0 { print $1 }'; }
# freeze_entries <paper>: entries waiting for a statements PR: errata revised but not resolved, and
# statement corrections not resolved.
freeze_entries() {
  { show_main "papers/$1/errata.md" | entry_flags | awk '$2 == 1 && $3 == 0 { print $1 }'
    show_main "papers/$1/statement-corrections.md" | entry_flags | awk '$3 == 0 { print $1 }'; }
}
# superseded <paper>: short Lean names of frozen statements replaced by a resolved entry. An entry
# supersedes its `- Frozen statement:` only when its `Resolved by` line names another frozen
# statement (a lock on main) of the same paper; chains are followed, a cycle supersedes nothing
# (as scripts/certify.py superseded).
superseded() {
  local n locks
  n=$(paper_num "$1")
  locks=$(locks_of "$1" | sed -E 's#^.*/##; s#\.lock$##' | tr '\n' ' ')
  { show_main "papers/$1/errata.md"; echo; show_main "papers/$1/statement-corrections.md"; } \
    | entry_flags | awk -v n="$n" -v locks=" $locks " "$AWK_NUM"'
      function short(s) { sub(/^Incognita\.Statements\.[^.]*\./, "", s); return s }
      function final(x, d,   k, i, r, f) {
        if (!(x in cand)) return x
        if (d > nc) return ""
        k = split(cand[x], r, " ")
        for (i = 1; i <= k; i++) { f = final(r[i], d + 1); if (f != "") return f }
        return ""
      }
      $3 == 1 && $4 != "-" && $5 != "-" {
        o = short($4)
        if (index(locks, " " o " ") == 0) next
        k = split($5, r, ",")
        for (i = 1; i <= k; i++) {
          q = r[i]; sub(/^Incognita\.Statements\./, "", q); sub(/\..*$/, "", q)
          s = short(r[i])
          if (num(q) == n + 0 && s != o && index(locks, " " s " ") > 0) {
            if (!(o in cand)) nc++
            cand[o] = cand[o] " " s
          }
        }
      }
      END { for (o in cand) if (final(o, 0) != "") print o }' | sort -u
}

# Audit status of main (lines "<P> <name> open|proved|refuted"), from the loop's own clone of
# main only (trusted after merge), cached per commit. Interface: `lake exe audit --status`. A failed
# build or audit is cached too (`<sha>.failed`: its time and the end of its log), and tried again on
# the same commit only after INCOGNITA_AUDIT_RETRY seconds: each try may take 1 h 20, and prove,
# write-paper and the bibliographer's audits wait for it (2026-11-25 audit). The night report says so.
: "${INCOGNITA_AUDIT_RETRY:=14400}"
audit_status() {
  local m f tmp t0
  m=$(repo_git rev-parse origin/main) || return 1
  f=$INCOGNITA_STATE/audit/$m.txt
  if [ ! -f "$f" ] && read -r t0 _ 2>/dev/null < "$INCOGNITA_STATE/audit/$m.failed" && [[ "$t0" =~ ^[0-9]+$ ]] \
      && [ $(( $(now) - t0 )) -lt "$INCOGNITA_AUDIT_RETRY" ]; then
    return 1
  fi
  if [ ! -f "$f" ]; then
    if [ -z "$(repo_git ls-tree -r --name-only origin/main -- Statements | grep '\.lock$')" ]; then
      : > "$f"
    else
      [ "$(repo_git rev-parse HEAD)" = "$m" ] || { log "audit: the clone is not at origin/main"; return 1; }
      is_dry && { log "dry run: no audit build"; return 1; }
      # The build may take up to an hour: not when less than that is left before the deadline.
      [ "$(remaining)" -gt 3600 ] || { log "audit: less than 1 h before the deadline: no audit build"; return 1; }
      set_activity "audit build of main ${m:0:12}"
      tmp=$(mktemp)
      log "audit: building main ${m:0:12} in the loop's clone"
      if (cd "$INCOGNITA_REPO" && timeout -k 60 3600 bash scripts/build.sh Incognita Statements >"$tmp.log" 2>&1 \
          && timeout -k 60 1200 lake exe audit --status >"$tmp" 2>>"$tmp.log"); then
        grep -E '^[^ ]+ [^ ]+ (open|proved|refuted)$' "$tmp" > "$f"
      else
        log "audit: build or audit of main failed (see $tmp.log); not tried again on ${m:0:12} for $(( INCOGNITA_AUDIT_RETRY / 3600 )) h"
        if ! is_dry; then
          { printf '%s %s\n' "$(now)" "${m:0:12}"; tail -n 5 "$tmp.log" | one_line 400; echo; } > "$INCOGNITA_STATE/audit/$m.failed" 2>/dev/null
          record_event audit-failed - - "main ${m:0:12}: $(tail -n 2 "$tmp.log" | one_line 300)"
        fi
        rm -f "$tmp"; return 1
      fi
      rm -f "$tmp" "$tmp.log"
    fi
  fi
  cat "$f"
}

# ---------------------------------------------------------------- paths (D12)

# paper_file <path> <paper|""> <regex>: is <path> papers/<paper>/<f> with <f> matching <regex>
# (any paper directory when <paper> is empty)?
paper_file() {
  local p=${2:-[^/]+}
  [[ "$1" =~ ^papers/${p}/(${3})$ ]]
}
# role_allows <role> <paper> <path> <status>: may this role make this change? This is the table
# of AGENTS.md §2, line for line (keep them identical; scripts/test-lib.sh tests every line).
# <paper> is the paper directory of the task (empty for write-paper: check_paths checks that the
# PR adds exactly one new directory). <status>: A, M or D (git diff --raw --no-renames). fix-pr
# uses the line of the role that opened the PR; fix-main is fix-pr on main. Reviewers: nothing.
role_allows() {
  local role=$1 paper=$2 path=$3 st=$4
  # Lean drafts: every writing role but the bibliographer.
  case "$path" in
    Exploration/*|Exploration.lean)
      case "$role" in write-paper|revise|formalize-statements|prove|garden|fix-main) return 0 ;; esac
      return 1 ;;
  esac
  # Nothing is ever deleted under papers/.
  case "$path" in papers/*) [ "$st" = D ] && return 1 ;; esac
  case "$role" in
    write-paper)
      paper_file "$path" "" 'paper\.tex|DOSSIER\.md|refs\.bib|META\.toml|notebook/.+' && return 0
      case "$path" in literature/*) [ "$st" != D ] && return 0 ;; esac ;;
    revise)
      # Its paper only: a revision round, an erratum, a dependency check, or a presentation revision
      # of an accepted paper on an owner/ branch (AGENTS.md 5.6).
      [ -n "$paper" ] && paper_file "$path" "$paper" 'paper\.tex|DOSSIER\.md|refs\.bib|META\.toml|notebook/.+|errata\.md|dependency-checks\.md' && return 0
      case "$path" in literature/*) [ "$st" != D ] && return 0 ;; esac ;;
    propose-roadmap)
      # One new roadmap (ROADMAP.md and KNOWN.md of a new directory) or one new extension of an
      # approved roadmap; check_paths checks the whole proposal (scripts/certify.py proposal).
      case "$path" in
        roadmaps/*/ROADMAP.md|roadmaps/*/KNOWN.md)
          [ "$st" = A ] && [[ "$path" =~ ^roadmaps/[A-Z][A-Za-z0-9]+/(ROADMAP|KNOWN)\.md$ ]] && return 0 ;;
        roadmaps/*/extensions/*)
          [ "$st" = A ] && [[ "$path" =~ ^roadmaps/[A-Za-z0-9]+/extensions/X[0-9]+\.md$ ]] && return 0 ;;
        literature/*) [ "$st" != D ] && return 0 ;;
      esac ;;
    formalize-statements)
      case "$path" in
        Statements/*) [ "$st" = A ] && [[ "$path" =~ ^Statements/P[0-9]{3}/.+\.(lean|lock)$ ]] && return 0 ;;
        Statements.lean|Incognita.lean) return 0 ;;
        Incognita/*|catalogue/definitions/*) [ "$st" != D ] && return 0 ;;
      esac
      [ -n "$paper" ] && paper_file "$path" "$paper" 'blueprint\.md|errata\.md|statement-corrections\.md' && return 0 ;;
    prove)
      case "$path" in
        Incognita.lean) return 0 ;;
        Incognita/*) [ "$st" != D ] && return 0 ;;
        catalogue/results/*) [ "$st" = A ] && [[ "$path" =~ ^catalogue/results/P[0-9]{3}-[^/]+\.toml$ ]] && return 0 ;;
      esac
      [ -n "$paper" ] && paper_file "$path" "$paper" 'blueprint\.md|formalisation\.tex|errata\.md|statement-corrections\.md' && return 0 ;;
    bibliographer)
      case "$path" in literature/*|catalogue/attribution/*) [ "$st" != D ] && return 0 ;; esac
      paper_file "$path" "" 'refs\.bib' && return 0 ;;
    garden)
      case "$path" in
        Incognita.lean) return 0 ;;
        Incognita/*|catalogue/relations.toml|catalogue/garden.md) [ "$st" != D ] && return 0 ;;
        # Dropped lines under candidate directions (the file exists: entries come from the loop).
        roadmaps/*/directions.md) [ "$st" = M ] && [[ "$path" =~ ^roadmaps/[A-Za-z0-9]+/directions\.md$ ]] && return 0 ;;
      esac
      # A failed re-check: an erratum or a statement correction of the paper re-checked.
      paper_file "$path" "" 'errata\.md|statement-corrections\.md' && return 0 ;;
    fix-main)
      case "$path" in
        Incognita.lean|Statements.lean) return 0 ;;
        Incognita/*) [ "$st" != D ] && return 0 ;;
      esac ;;
  esac
  return 1
}

# human_authors_kept <old> <new> [<ref>]: every paper of the owner in <old> (META.toml with a line
# `human_authors = [...]`) keeps that line and the first `\author` line of its paper.tex in <new>
# (AGENTS.md 5.1: agents never change who wrote a paper), and no paper without that line in <old>
# (a new paper, or a paper of the agents) gains it in <new>: an agent never attributes a paper to
# the owner (audit of 2026-11-25). With <ref>, a line of <new> equal to the same line in <ref> is
# accepted ONLY when that file exists in <ref> (so a paper absent from main can never have its
# human_authors removed on an open owner PR, while an attribution correction on main — #141 merged
# into an older PR #144 — or an existing owner PR's head H is accepted). Reasons on stderr.
_ha_has() { [ -n "$1" ] && repo_git cat-file -e "$1:papers/$2/$3" 2>/dev/null; }
_ha_meta() { repo_git show "$1:papers/$2/META.toml" 2>/dev/null | grep -E '^[[:space:]]*human_authors[[:space:]]*=' || true; }
_ha_tex() { repo_git show "$1:papers/$2/paper.tex" 2>/dev/null | grep -m1 -E '^[[:space:]]*\\author' || true; }
human_authors_kept() {
  local old=$1 new=$2 ref=${3:-} d a b bad=0
  for d in $(repo_git ls-tree --name-only "$new" papers/ 2>/dev/null | sed 's#^papers/##'); do
    [ -n "$(_ha_meta "$old" "$d")" ] && continue
    b=$(_ha_meta "$new" "$d")
    [ -n "$b" ] || continue
    _ha_has "$ref" "$d" META.toml && [ "$b" = "$(_ha_meta "$ref" "$d")" ] && continue
    log "refused: papers/$d/META.toml: an agent may not add human_authors"; bad=1
  done
  for d in $(repo_git ls-tree --name-only "$old" papers/ 2>/dev/null | sed 's#^papers/##'); do
    a=$(_ha_meta "$old" "$d")
    [ -n "$a" ] || continue
    b=$(_ha_meta "$new" "$d")
    if [ "$a" != "$b" ] && ! { _ha_has "$ref" "$d" META.toml && [ "$b" = "$(_ha_meta "$ref" "$d")" ]; }; then
      log "refused: papers/$d/META.toml: human_authors changed"; bad=1
    fi
    a=$(_ha_tex "$old" "$d")
    b=$(_ha_tex "$new" "$d")
    if [ "$a" != "$b" ] && ! { _ha_has "$ref" "$d" paper.tex && [ "$b" = "$(_ha_tex "$ref" "$d")" ]; }; then
      log "refused: papers/$d/paper.tex: the \\author line of a paper of the owner changed"; bad=1
    fi
  done
  return $bad
}

# check_paths <role> <paper> <base> <new>: 0 if every change of base..new is allowed; reasons on
# stderr. <role> is the role whose rules apply (fix-pr: the role that opened the PR; fix-main).
check_paths() {
  local role=$1 paper=$2 base=$3 new=$4 bad=0 raw meta path omode nmode osha nsha st size f
  raw=$(mktemp) || return 1
  if ! repo_git diff --raw -z --no-renames --no-abbrev "$base" "$new" > "$raw"; then
    rm -f "$raw"; log "check_paths: git diff failed"; return 1
  fi
  local papers_touched=""
  while IFS= read -r -d '' meta && IFS= read -r -d '' path; do
    read -r omode nmode osha nsha st <<< "${meta#:}"
    : "$omode" "$osha"
    case "$nmode" in 120000|160000) log "refused: $path is a symlink or submodule"; bad=1; continue ;; esac
    case "/$path" in */.*) log "refused: $path (a path component starts with a dot)"; bad=1; continue ;; esac
    # CLAUDE*, AGENTS*, GEMINI*: the instruction files that Claude Code and agy read by themselves, their
    # variants too (CLAUDE.local.md): the next sessions would obey them. In any case (Windows ignores it).
    local name=${path##*/}
    case "${name^^}" in
      CLAUDE*.MD|AGENTS*.MD|GEMINI*.MD|CONTRIBUTING.MD|README.MD|LAKEFILE.LEAN|.GITMODULES) log "refused: $path (human-owned, anywhere)"; bad=1; continue ;;
    esac
    if [ "$st" != D ]; then
      size=$(repo_git cat-file -s "$nsha" 2>/dev/null || echo 0)
      [ "$size" -gt 1048576 ] && { log "refused: $path is larger than 1 MB"; bad=1; continue; }
      # With a NUL byte, git calls a file binary and shows none of its lines, to the referees and to the
      # tests on a diff (root files below, adds_only_theorems, scripts/ci/check-additive.sh).
      case "${name,,}" in *.lean|*.lock|*.md|*.tex|*.bib|*.toml)
        [ "$(repo_git cat-file blob "$nsha" | tr -d '\0' | wc -c)" -eq "$size" ] || { log "refused: $path holds a NUL byte"; bad=1; continue; } ;;
      esac
    fi
    case "$path" in
      LICENSE|lakefile.toml|lean-toolchain|lake-manifest.json|templates/*|agents/*|docs/*|scripts/*|tests/*|programmes/*|literature/notes/TEMPLATE.md|papers/*/withdrawn.md|papers/*/human-audits.md)
        log "refused: human-owned path $path"; bad=1; continue ;;
      # Generated, never committed (scripts/certify.py).
      catalogue/certification.md|papers/*/certification.tex|papers/library.bib)
        log "refused: $path is generated, never committed"; bad=1; continue ;;
      # roadmaps/ is the owner's, except a proposal (propose-roadmap) and dropped candidate
      # directions (garden): role_allows decides.
      roadmaps/*)
        role_allows "$role" "$paper" "$path" "$st" || { log "refused: human-owned path $path"; bad=1; continue; } ;;
    esac
    case "$path" in Statements/*) [ "$st" = A ] || { log "refused: $st on frozen $path"; bad=1; continue; } ;; esac
    case "$path" in papers/*/*) f=${path#papers/}; f=${f%%/*}; in_list "$f" "$papers_touched" || papers_touched="$papers_touched $f" ;; esac
    role_allows "$role" "$paper" "$path" "$st" || { log "refused: $role may not change $path ($st)"; bad=1; }
  done < "$raw"
  rm -f "$raw"
  # write-paper: one new paper directory, P<nnn>-<slug>, absent from main.
  if [ "$role" = write-paper ]; then
    set -- $papers_touched
    if [ $# -ne 1 ]; then log "refused: write-paper must add exactly one paper directory (got:${papers_touched:- none})"; bad=1
    elif ! [[ "$1" =~ ^P[0-9]{3}-[A-Za-z0-9-]+$ ]]; then log "refused: bad paper id $1"; bad=1
    elif repo_git cat-file -e "$base:papers/$1" 2>/dev/null; then log "refused: papers/$1 already exists on main"; bad=1
    elif [ -n "$(papers_on_main | awk -v n="$(paper_num "$1")" "$AWK_NUM"' num($0) == n + 0')" ]; then
      log "refused: the number of $1 is taken on main"; bad=1
    fi
  fi
  # garden: under candidate directions, only `Dropped (` lines, never a new entry (S6).
  if [ "$role" = garden ] && [ "$bad" = 0 ] \
      && [ -n "$(repo_git diff --name-only --no-renames "$base" "$new" -- 'roadmaps/*/directions.md')" ]; then
    certify_py dropped-only --base "$base" --head "$new" >&2 || { log "refused: garden may only add Dropped lines to directions.md"; bad=1; }
  fi
  # propose-roadmap: one complete proposal, with the status `proposed` (scripts/certify.py).
  if [ "$role" = propose-roadmap ] && [ "$bad" = 0 ]; then
    certify_py proposal --base "$base" --head "$new" >/dev/null || { log "refused: not a valid roadmap proposal"; bad=1; }
  fi
  # Root import files: import lines only; Statements.lean: additions only.
  for f in $ROOT_FILES; do
    local d
    d=$(repo_git diff --no-renames -U0 "$base" "$new" -- "$f" | grep -E '^[+-]' | grep -vE '^(\+\+\+|---) ')
    [ -n "$d" ] || continue
    if printf '%s\n' "$d" | gq -vE '^[+-]((public )?import [A-Za-z0-9_.«»]+)?[[:space:]]*$'; then
      log "refused: $f may only change import lines"; bad=1
    fi
    if [ "$f" = Statements.lean ] && printf '%s\n' "$d" | gq -E '^-[^[:space:]]'; then
      log "refused: Statements.lean lost an import"; bad=1
    fi
  done
  # Never a secret in the diff (only the cumulative diff is pushed: scripts/agent.sh squashes it).
  # --text: git prints nothing of a file that holds a NUL byte, else.
  if repo_git diff --text "$base" "$new" | gq -a -E "$SECRET_RE"; then
    log "refused: the diff contains what looks like a secret (a Claude, GitHub or Google token, a private key)"; bad=1
  fi
  return "$bad"
}

# squash_onto <parent> <new> <message-file>: one commit with the tree of <new> on top of <parent>,
# authored and committed by the bot identity (INCOGNITA_BOT_NAME, INCOGNITA_BOT_EMAIL) at the
# current time: nothing of the session's own identity or dates is kept (the caller puts the model
# in a trailer of the message); prints its sha. Only this commit is pushed: what an intermediate
# commit added and a later one removed never reaches GitHub (S3).
squash_onto() {
  local parent=$1 new=$2 msg=$3
  repo_git rev-parse -q --verify "$new^{tree}" >/dev/null || return 1
  GIT_AUTHOR_NAME=$INCOGNITA_BOT_NAME GIT_AUTHOR_EMAIL=$INCOGNITA_BOT_EMAIL \
  GIT_COMMITTER_NAME=$INCOGNITA_BOT_NAME GIT_COMMITTER_EMAIL=$INCOGNITA_BOT_EMAIL \
    repo_git commit-tree "$new^{tree}" -p "$parent" -F "$msg"
}
# squash_parent <main> <new> [<pr-head>]: the parent of the squashed commit. A new pull request:
# the merge base of main and <new>. A round on a pull request whose head H is an ancestor of <new>,
# on the same base: H (one commit per round). Otherwise (the round rebased the branch): the merge
# base of main and <new>, so that the whole pull request becomes one commit on top of its base.
squash_parent() {
  local m=$1 new=$2 h=${3:-} mb
  mb=$(repo_git merge-base "$m" "$new") || return 1
  if [ -n "$h" ] && repo_git merge-base --is-ancestor "$h" "$new" \
      && [ "$(repo_git merge-base "$m" "$h")" = "$mb" ]; then
    echo "$h"
  else
    echo "$mb"
  fi
}

# Mechanical rebase helpers (D13). resolve_imports <worktree> <file>: during a conflicted rebase, the
# file becomes the header of "ours" followed by the sorted union of the import lines of both sides.
resolve_imports() {
  local wt=$1 f=$2 ours theirs
  ours=$(git -C "$wt" show ":2:$f") || return 1
  theirs=$(git -C "$wt" show ":3:$f") || return 1
  { printf '%s\n' "$ours" | awk '/^(public )?import /{exit} {print}'
    { printf '%s\n' "$ours"; printf '%s\n' "$theirs"; } | grep -E '^(public )?import ' | LC_ALL=C sort -u
  } > "$wt/$f"
}
# diff_signature <base> <head>: what a pull request changes, for comparing it before and after a
# mechanical rebase (D13): a hash of the lines it adds and removes, file by file and in order (git
# diff -U0 without its `index` and `@@` lines, which carry the blobs and the line numbers). Main may
# change the rest of a file the pull request touches, as it may change any other file: the reviewers
# judge the pull request's diff, and the CI of the rebased head judges the whole. git places the
# lines; a signature that differs (git shrank or realigned the diff) only costs a review. --text: a
# binary file by its content, hashed whole (sed and hash-object keep NUL bytes). The root import
# files need no case of their own: they are sorted (`mk_all --check` in CI), so the sorted union
# written by resolve_imports adds the pull request's import lines unchanged.
diff_signature() {
  repo_git diff --no-ext-diff --no-textconv --no-renames --no-color --text -U0 "$1" "$2" \
    | LC_ALL=C sed -E '/^(index |@@ )/d' | repo_git hash-object --stdin
}
# same_change <head> <new head>: the pull request at <new head>, rebased by mech_rebase, changes the
# same thing as at <head> (D13: its statuses follow it): each compared with its merge-base with
# origin/main.
same_change() {
  local a b sa sb
  a=$(repo_git merge-base origin/main "$1") && b=$(repo_git merge-base origin/main "$2") || return 1
  sa=$(diff_signature "$a" "$1") && sb=$(diff_signature "$b" "$2") || return 1
  [ "$sa" = "$sb" ]
}

# Merge categories (D15) of a path: papers literature proofs exploration statements directions
# corrections roadmap other. `roadmap` is never in INCOGNITA_AUTOMERGE: a proposal merges only through
# the scripted approval of the loop (AGENTS.md section 4). `corrections` (statement-corrections.md
# anywhere, errata.md in a statements pull request, where the line `Resolved by` supersedes a frozen
# statement) is auto-merged once review-statements approved (owner, 2026-11-25: no owner in the
# loop); its own category lets the owner turn that off alone.
path_category() {  # kind path status
  local kind=$1 path=$2 st=$3
  case "$path" in
    Exploration/*|Exploration.lean) echo exploration ;;
    literature/*) echo literature ;;
    roadmaps/*/directions.md) echo directions ;;
    roadmaps/*) echo roadmap ;;
    catalogue/definitions/*|Statements/*|Statements.lean) echo statements ;;
    catalogue/results/*) if [ "$st" = A ]; then echo proofs; else echo literature; fi ;;
    catalogue/*) echo literature ;;
    Incognita/*|Incognita.lean) echo proofs ;;
    papers/*/statement-corrections.md) echo corrections ;;
    papers/*)
      if [ "$kind" = paper ]; then echo papers
      elif [ "$kind" = statements ]; then
        case "$path" in papers/*/errata.md) echo corrections ;; *) echo statements ;; esac
      else
        # A proof PR may add rows to blueprint.md and lemmas to formalisation.tex (not re-refereed:
        # Lean checks them); a bibliographer fixes metadata in refs.bib. Errata (prove/garden
        # flagging a defect so the loop revises the paper) share the `corrections` category with
        # statement-corrections.md (owner, 2026-12-01).
        case "$path" in
          papers/*/blueprint.md|papers/*/formalisation.tex) echo proofs ;;
          papers/*/refs.bib) echo literature ;;
          papers/*/errata.md) echo corrections ;;
          *) echo other ;;
        esac
      fi ;;
    *) echo other ;;
  esac
}
# pr_kind <role>: paper | statements | roadmap | scripted | generic. `scripted`: a pull request of
# the loop itself (role `loop`: the candidate directions of a merged paper), never reviewed nor
# repaired by an agent; checked by scripts/certify.py verify-scripted, recreated when it conflicts.
pr_kind() {
  case "$1" in
    write-paper|revise) echo paper ;;
    formalize-statements) echo statements ;;
    propose-roadmap) echo roadmap ;;
    loop) echo scripted ;;
    *) echo generic ;;
  esac
}
automerge_enabled() { case ",$INCOGNITA_AUTOMERGE," in *",$1,"*) return 0 ;; *) return 1 ;; esac; }

# ---------------------------------------------------------------- Tau Ceti's rubrics (owner, 2026-11-17)
# A Lean pull request is reviewed like a pull request of LMLExplore: besides its Incognita review
# (review-pr or review-statements), each rubric of INCOGNITA_RUBRICS judges its head in a session of
# its own (role rubric-<name>), in the order of RUBRICS_ALL; a `block` stops the round; it merges
# only when every rubric approves its current head (agents/rubrics/README.md).
#
# is_lean_pr <role> <base> <head>: a pull request of the role `prove` or `formalize-statements`, or
# any other one (garden, fix-pr...) whose diff base..head changes a .lean file under Incognita/ or
# Statements/. Papers, roadmap proposals and the loop's own pull requests never are.
is_lean_pr() {
  case "$(pr_kind "$1")" in paper|roadmap|scripted) return 1 ;; esac
  case "$1" in prove|formalize-statements) return 0 ;; esac
  repo_git diff --name-only --no-renames "$2" "$3" | gq -E '^(Incognita|Statements)/.+\.lean$'
}
# rubrics_enabled: the rubrics of INCOGNITA_RUBRICS, one per line, in the order of RUBRICS_ALL
# (unknown names are ignored).
rubrics_enabled() {
  local r l=",${INCOGNITA_RUBRICS// /},"
  for r in $RUBRICS_ALL; do case "$l" in *",$r,"*) echo "$r" ;; esac; done
}
rubric_context() { printf 'Incognita rubric/%s' "$1"; }
# rubric_verdicts <statuses>: "<rubric> <verdict|none>" for each enabled rubric, from the trusted
# statuses of one head (statuses_of): a verdict on another head never counts.
rubric_verdicts() {
  local r
  for r in $(rubrics_enabled); do
    printf '%s %s\n' "$r" "$(verdict_in "$1" "$(rubric_context "$r")" "rubric-$r")"
  done
}
# rubrics_state <statuses>: where the rubrics of this head stand.
#   block <rubric>   a rubric blocked it: the round stops (the rubrics after it do not run)
#   next <rubric>    the first rubric, in order, without a verdict: its session is the next review
#   changes          every rubric judged it, one at least asked for changes
#   approve          every rubric approved it (also when INCOGNITA_RUBRICS is empty)
rubrics_state() {
  rubric_verdicts "$1" | awk '
    $2 == "block" && b == "" { b = $1 }
    ($2 == "none" || ($2 != "approve" && $2 != "request_changes" && $2 != "block")) && n == "" { n = $1 }
    $2 == "request_changes" { c = 1 }
    END { if (b != "") print "block " b; else if (n != "") print "next " n; else if (c) print "changes"; else print "approve" }'
}
# rubric_blocked_heads: from trusted comments (JSON of trusted_comments) on stdin, the number of
# distinct heads on which a rubric report's verdict was `block`.
rubric_blocked_heads() {
  jq '[.[] | select((.kind | test("^rubric-[a-z-]+$")) and ((.kind | endswith("-partial")) | not)
         and (.body | split("\n") | map(select(startswith("Verdict: "))) | (first // "") | test("^Verdict: *`?block")))
       | .sha] | unique | length'
}
# ---------------------------------------------------------------- proportionate rubric reviews
# (owner, 2026-11-19: twelve reviews for a change of comments are out of proportion.)
# lean_strip_comments: a Lean source on stdin, without its comments (nested /- -/ blocks, docstrings
# /-- -/ and /-! -/, line comments --); string literals kept; blank lines and trailing blanks
# dropped, indentation kept (it is syntax).
lean_strip_comments() {
  awk '
    { line = $0; out = ""; i = 1; n = length(line); instr = 0
      while (i <= n) {
        c = substr(line, i, 1); d = substr(line, i, 2)
        if (depth > 0) {
          if (d == "/-") { depth++; i += 2; continue }
          if (d == "-/") { depth--; i += 2; continue }
          i++; continue
        }
        if (instr) {
          out = out c
          if (c == "\\") { out = out substr(line, i + 1, 1); i += 2; continue }
          if (c == "\"") instr = 0
          i++; continue
        }
        if (d == "/-") { depth = 1; i += 2; continue }
        if (d == "--") break
        if (c == "\"") instr = 1
        out = out c; i++
      }
      sub(/[ \t]+$/, "", out)
      if (out != "") print out
    }'
}
# change_class <h0> <h> <base0> <base>: what a pull request changed between two of its heads, h0
# (on base0) and h (on base), in its own .lean files (those its diff changes at h0 or at h; a file of
# main the rebase brought does not count):
#   none       no such file changed
#   comments   only their comments changed (lean_strip_comments: same code)
#   code       their code changed
change_class() {
  local f cls=none
  for f in $( { repo_git diff --name-only --no-renames "$3" "$1"; repo_git diff --name-only --no-renames "$4" "$2"; } \
                | grep -E '^(Incognita|Statements)/.+\.lean$' | LC_ALL=C sort -u); do
    [ "$(repo_git rev-parse -q --verify "$1:$f" 2>/dev/null)" = "$(repo_git rev-parse -q --verify "$2:$f" 2>/dev/null)" ] && continue
    cls=comments
    if [ "$(repo_git show "$1:$f" 2>/dev/null | lean_strip_comments)" != "$(repo_git show "$2:$f" 2>/dev/null | lean_strip_comments)" ]; then
      echo code; return 0
    fi
  done
  echo "$cls"
}
# rubric_recheck <class>: the rubrics that judge the new head again whatever their verdict on the
# previous one (the others keep an approval). quality-pass always: the fix round rewrites the
# description it judges. "code": all of them.
rubric_recheck() {
  case "$1" in
    none) echo "quality-pass" ;;
    comments) echo "attribution documentation quality-pass" ;;
    *) echo "$RUBRICS_ALL" ;;
  esac
}

# replace_section <body> <summary> <heading>: the text <body> with its section "## <heading>" (up to
# the next "## " heading or the line "Opened by `scripts/agent.sh`...") replaced by the one of
# <summary>; added before that line, or at the end, when <body> has none. Prints the new text; 1 if
# <summary> has no such section. (A fix round updates the quality pass of a Lean pull request's
# description: Tau Ceti's rubric judges the block as the pull request now stands.)
replace_section() {
  local sec
  sec=$(awk -v h="## $3" '$0 == h { on = 1; print; next } on && /^## / { exit } on { print }' "$2")
  [ -n "$sec" ] || return 1
  # The section through the environment: awk -v would expand its backslashes (Lean, LaTeX).
  SEC=$sec awk -v h="## $3" '
    function put() { if (!done) { print ENVIRON["SEC"]; print ""; done = 1 } }
    $0 == h { put(); skip = 1; next }
    skip && (/^## / || /^Opened by `scripts\/agent\.sh`/) { skip = 0 }
    skip { next }
    /^Opened by `scripts\/agent\.sh`/ { put() }
    { print }
    END { if (!done) { print ""; print ENVIRON["SEC"] } }' "$1"
}

# A proof PR adds only lemmas and theorems (SPEC 1.3): no new def/structure/class/instance/axiom...
# Each added line of a Lean file under Incognita/ is read with the comments of the whole new file
# removed (line comments, block comments and docstrings, also over several lines and nested), then
# stripped of what may come before a command on the same line (docstrings, attribute groups `@[…]`,
# `open … in`, modifiers private, protected, noncomputable, partial, public, nonrec, local,
# scoped, scoped[…]); its first word, or a word right after a closing `]` (an attribute group over
# several lines), must not be one of LEAN_DECL_KEYWORDS (a whole word: `classical` is not `class`).
LEAN_DECL_KEYWORDS='def|structure|class|instance|axiom|inductive|coinductive|abbrev|opaque|macro|macro_rules|syntax|elab|elab_rules|notation|notation3|infix|infixl|infixr|prefix|postfix|initialize|builtin_initialize|declare_syntax_cat|attribute|set_option|unsafe|extern|implemented_by|irreducible_def|register_option|register_simp_attr|register_label_attr|initialize_simps_projections|simproc|dsimproc|seal|unseal|run_cmd|run_elab|run_meta'
adds_only_theorems() {  # base new
  local f added
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    # The numbers of the added lines in the new file (hunk headers "@@ -a,b +c,d @@").
    added=$(repo_git diff --no-renames -U0 "$1" "$2" -- "$f" | awk '
      /^@@ / { split($3, a, ","); s = substr(a[1], 2) + 0; c = (a[2] == "" ? 1 : a[2] + 0)
               for (i = 0; i < c; i++) print s + i }' | tr '\n' ' ')
    [ -n "$added" ] || continue
    repo_git show "$2:$f" 2>/dev/null | awk -v added=" $added " -v kw="^($LEAN_DECL_KEYWORDS)$" -v f="$f" '
      {
        line = $0; out = ""; i = 1; L = length(line)
        while (i <= L) {   # comments out (depth: nested block comments, over several lines)
          d = substr(line, i, 2)
          if (depth > 0) {
            if (d == "/-") { depth++; i += 2; continue }
            if (d == "-/") { depth--; i += 2; out = out " "; continue }
            i++; continue
          }
          if (d == "/-") { depth = 1; i += 2; continue }
          if (d == "--") break
          out = out substr(line, i, 1); i++
        }
        if (index(added, " " NR " ") == 0) next
        s = out
        while (1) {        # what may come before a command on the same line
          sub(/^[ \t]+/, "", s)
          if (substr(s, 1, 2) == "@[") {
            k = 0; for (j = 1; j <= length(s); j++) { ch = substr(s, j, 1); if (ch == "[") k++; else if (ch == "]" && --k == 0) break }
            s = substr(s, j + 1); continue
          }
          if (s ~ /^open[ \t]/ && match(s, /[ \t]in([ \t]|$)/)) { s = substr(s, RSTART + RLENGTH); continue }
          if (match(s, /^scoped\[[^]]*\]/)) { s = substr(s, RLENGTH + 1); continue }
          if (match(s, /^(private|protected|noncomputable|partial|public|nonrec|local|scoped)([ \t]|$)/)) {
            s = substr(s, RLENGTH + 1); continue }
          break
        }
        w = ""; if (match(s, /^[A-Za-z_][A-Za-z0-9_]*/)) w = substr(s, 1, RLENGTH)
        hit = (w ~ kw)
        t = out
        while (!hit && match(t, /\][ \t]*[A-Za-z_][A-Za-z0-9_]*/)) {
          w2 = substr(t, RSTART, RLENGTH); sub(/^\][ \t]*/, "", w2)
          if (w2 ~ kw && substr(t, RSTART + RLENGTH, 1) !~ /[A-Za-z0-9_.!?]/) hit = 1
          t = substr(t, RSTART + RLENGTH)
        }
        if (hit) { bad = 1; print f ":" NR ": not a lemma or theorem: " $0 > "/dev/stderr" }
      }
      END { exit bad }' || return 1
  done < <(repo_git diff --no-renames --name-only --diff-filter=AM "$1" "$2" -- 'Incognita/*.lean' 'Incognita/**/*.lean')
  return 0
}

# ---------------------------------------------------------------- the agent sandbox (D11)
# The sessions' PATH: Claude Code from a root-owned directory (never the agent's home, where a session
# could replace it for the next one), elan's proxies (lake, lean; ~/.elan is read-only in a session).
AGENT_PATH="$INCOGNITA_AGENT_BIN:$INCOGNITA_AGENT_HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
AGENT_CLAUDE=$INCOGNITA_AGENT_BIN/claude
AGENT_AGY=$INCOGNITA_AGENT_BIN/agy
SANDBOX_UNIT=""
SANDBOX_ELAN_RW=0   # 1 only to install a toolchain (sync_agent_lake)
# run_sandboxed <unit> <max-seconds> <with-token: yes|no> <extra-rw-path|-> -- command...
# stdin/stdout/stderr are the caller's (systemd-run --pipe).
run_sandboxed() {
  local unit=$1 secs=$2 token=$3 rw=$4; shift 4
  [ "$1" = -- ] && shift
  local args=(--quiet --wait --pipe --collect "--unit=$unit"
    "--uid=$INCOGNITA_AGENT_USER" "--gid=$INCOGNITA_AGENT_USER"
    -p "WorkingDirectory=$INCOGNITA_AGENT_HOME/work"
    -E "HOME=$INCOGNITA_AGENT_HOME" -E "USER=$INCOGNITA_AGENT_USER" -E "LOGNAME=$INCOGNITA_AGENT_USER"
    -E "PATH=$AGENT_PATH" -E DISABLE_AUTOUPDATER=1 -E LANG=C.UTF-8 -E PYTHONNOUSERSITE=1
    # Claude Code: no background Bash tasks, and long foreground commands instead (2026-12-03: a
    # review session finished its report, then idled 37 min because a background task of its own,
    # `until ! pgrep -f check-build.sh; do sleep 10; done`, matched itself and never ended, and
    # `claude -p` waits for background tasks before exiting). A build runs in the foreground, with
    # the Bash tool's timeout up to 60 min (the default 10-min maximum was why it went to the
    # background), and 30 min when the agent sets none: with background tasks disabled, a command
    # past its timeout is cut, so a build started without one still finishes. Ignored by agy.
    -E CLAUDE_CODE_DISABLE_BACKGROUND_TASKS=1 -E BASH_DEFAULT_TIMEOUT_MS=1800000
    -E BASH_MAX_TIMEOUT_MS=3600000
    -p "RuntimeMaxSec=$secs" -p "MemoryMax=$INCOGNITA_AGENT_MEMORY"
    -p NoNewPrivileges=yes -p PrivateTmp=yes -p ProtectSystem=strict
    # Nothing shared with other processes or kept for the next session outside the home: other
    # users' processes are invisible in /proc; System V and POSIX IPC are private; no device but
    # the pseudo-devices; /dev/shm and /run/lock (/var/lock), the last places writable outside the
    # home besides /tmp and /var/tmp (PrivateTmp), are private and gone when the unit ends.
    -p ProtectProc=invisible -p PrivateIPC=yes -p PrivateDevices=yes
    -p TemporaryFileSystem=/dev/shm:mode=1777 -p TemporaryFileSystem=/run/lock:mode=1777
    -p "ReadWritePaths=$INCOGNITA_AGENT_HOME" -p "InaccessiblePaths=$HOME")
  # The toolchain cannot be changed by a session (a later one would run it).
  [ "$SANDBOX_ELAN_RW" = 1 ] || args+=(-p "ReadOnlyPaths=-$INCOGNITA_AGENT_HOME/.elan")
  [ "$token" = yes ] && args+=(-p "EnvironmentFile=$INCOGNITA_AGENT_ENV")
  [ "$rw" != - ] && args+=(-p "ReadWritePaths=$rw")
  if is_dry; then
    log "dry run: sudo systemd-run ${args[*]} $*"
    return 0
  fi
  SANDBOX_UNIT=$unit
  timeout -k 60 $(( secs + 300 )) sudo -n systemd-run "${args[@]}" "$@"
  local rc=$?
  SANDBOX_UNIT=""
  return $rc
}
stop_sandbox() {  # stop the running unit, if any (trap)
  [ -n "${SANDBOX_UNIT:-}" ] && sudo -n systemctl stop "$SANDBOX_UNIT.service" >/dev/null 2>&1
  return 0
}

# The outputs of a session (/srv/incognita/out/<task>/) are written by the agent user: the loop
# never opens them as itself (a symbolic link there could point into the loop's home, a FIFO could
# block). out_read <file> <max-bytes> prints the first bytes of a regular file (not a link, not a
# FIFO), read AS the agent user; non-zero if it is not one. AGENT_READ is the command prefix
# (tests run it as themselves).
AGENT_READ=(sudo -n -u "$INCOGNITA_AGENT_USER")
out_read() {
  local f=$1 n=$2
  "${AGENT_READ[@]}" test -f "$f" || return 1
  ! "${AGENT_READ[@]}" test -L "$f" || { log "refused: $f is a symbolic link"; return 1; }
  "${AGENT_READ[@]}" timeout 20 head -c "$n" -- "$f"
}
# out_irregular <dir>: the entries of an output directory that are not regular files (links,
# FIFOs, directories...), listed as the agent user; empty when all is well.
out_irregular() {
  "${AGENT_READ[@]}" find "$1" -mindepth 1 ! -type f -printf '%y %P\n' 2>/dev/null | head -n 10
}
# out_copy <file> <max-bytes> <dest>: a copy of an output file, refused if larger than max-bytes.
out_copy() {
  local f=$1 n=$2 d=$3 s
  out_read "$f" $(( n + 1 )) > "$d" || return 1
  s=$(wc -c < "$d")
  [ "$s" -le "$n" ] || { log "refused: $f is larger than $n bytes"; : > "$d"; return 1; }
}

# restore_agent_lake: the agent's ~/work/.lake becomes the loop's .lake again (rsync --delete; only
# what differs is copied, a few seconds), before every task: nothing a session changed or planted
# there survives (sources, git configurations and builds of the dependencies, CLAUDE.md files).
restore_agent_lake() {
  is_dry && return 0
  [ -d "$INCOGNITA_REPO/.lake/packages" ] || { log "the loop's clone has no .lake (bash scripts/build.sh Incognita)"; return 1; }
  # rsync runs as root into the agent's home: no process of the agent may run meanwhile, and it
  # refuses if the agent replaced a directory by a link.
  agent_idle || return 1
  if sudo -n test -L "$INCOGNITA_AGENT_HOME/work" || sudo -n test -L "$INCOGNITA_AGENT_HOME/work/.lake"; then
    log "refused: the agent's work or work/.lake is a symbolic link"; return 1
  fi
  sudo -n rsync -a --delete --chown="$INCOGNITA_AGENT_USER:$INCOGNITA_AGENT_USER" \
    "$INCOGNITA_REPO/.lake/" "$INCOGNITA_AGENT_HOME/work/.lake/"
}

# agent_idle: no process of the agent user runs. Leftover units incognita-* (sessions, preparations)
# are stopped first; then any process of the agent user left is refused (logged, non-zero): one
# could change ~/work while the loop restores it as root, or behind a preparation.
AGENT_PGREP=(pgrep -u "$INCOGNITA_AGENT_USER")
agent_idle() {
  is_dry && return 0
  local left
  sudo -n systemctl stop 'incognita-*' >/dev/null 2>&1 || true
  left=$("${AGENT_PGREP[@]}" -l 2>/dev/null | head -n 5 | tr '\n' ' ')
  [ -z "$left" ] && return 0
  log "refused: processes of $INCOGNITA_AGENT_USER still run after stopping the units incognita-*: $left"
  return 1
}

# repair_agent_work: after a failed preparation, the agent's home is emptied as root (no process
# of the agent runs): everything goes but ~/.elan and ~/work/.lake (when they are directories, not
# links); the restore of .lake and the preparation that follow make the rest again (a new
# repository from the bundle). Non-zero if it could not.
repair_agent_work() {
  is_dry && return 0
  local h=$INCOGNITA_AGENT_HOME
  agent_idle || return 1
  sudo -n test -d "$h" && ! sudo -n test -L "$h" || { log "repair: $h is not a directory"; return 1; }
  if sudo -n test -L "$h/.elan" || ! sudo -n test -d "$h/.elan"; then
    log "repair: $h/.elan is missing or a link (sudo bash scripts/server/setup-agent-user.sh)"; return 1
  fi
  sudo -n find "$h" -mindepth 1 -maxdepth 1 ! -name .elan ! -name work -exec rm -rf -- {} + || return 1
  if sudo -n test -L "$h/work" || { sudo -n test -e "$h/work" && ! sudo -n test -d "$h/work"; }; then
    sudo -n rm -f -- "$h/work" || return 1
  fi
  if sudo -n test -d "$h/work"; then
    sudo -n find "$h/work" -mindepth 1 -maxdepth 1 ! -name .lake -exec rm -rf -- {} + || return 1
    if sudo -n test -L "$h/work/.lake" || { sudo -n test -e "$h/work/.lake" && ! sudo -n test -d "$h/work/.lake"; }; then
      sudo -n rm -f -- "$h/work/.lake" || return 1
    fi
  fi
  sudo -n install -d -o "$INCOGNITA_AGENT_USER" -g "$INCOGNITA_AGENT_USER" -m 755 "$h/work"
}

# prepare_agent_work <in-dir> <base> <ref-main> <ref-head> <log>: the agent's ~/work for one task:
# no process of the agent left, .lake restored from the loop's, then `agent-side.sh prepare` in the
# sandbox (its output in <log>). If that fails, ~/work is repaired once (repair_agent_work) and
# everything is done again. Returns 0 ready, 5 refused (a process of the agent still runs: an
# infrastructure failure, the loop backs off), 7 still failing after the repair (the night stops).
prepare_agent_work() {
  local in=$1 base=$2 rmain=$3 rhead=$4 lg=$5 try rc
  for try in 1 2; do
    rc=0
    : > "$lg"
    if ! agent_idle; then return 5
    elif ! restore_agent_lake 2>>"$lg"; then rc=1
    elif ! agent_idle; then return 5
    elif ! run_sandboxed "incognita-$(basename "$in")-prep$try" 900 no - -- bash "$in/agent-side.sh" prepare "$in" \
        "$base" "$GH_REPO" "$rmain" "$rhead" </dev/null >>"$lg" 2>&1; then rc=1
    fi
    [ "$rc" = 0 ] && return 0
    [ "$try" = 2 ] && break
    log "the preparation failed: $(tail -n 3 "$lg" | one_line 400)"
    log "repairing the agent's home once (everything but ~/.elan and ~/work/.lake removed, then rebuilt)"
    record_event repair - - "preparation failed: $(tail -n 1 "$lg" | one_line 200)"
    repair_agent_work || { log "the repair failed"; break; }
  done
  log "the preparation failed after the repair: $(tail -n 3 "$lg" | one_line 400)"
  return 7
}
# Re-sync the agent's .lake from the loop's clone when the toolchain or manifest changed (D11).
lake_stamp() { repo_git show origin/main:lean-toolchain origin/main:lake-manifest.json 2>/dev/null | sha256sum | cut -c1-16; }
sync_agent_lake() {
  local want have
  want=$(lake_stamp) || return 1
  have=$(cat "$INCOGNITA_EXCHANGE/lake.stamp" 2>/dev/null || true)
  [ "$want" = "$have" ] && return 0
  is_dry && { log "dry run: would re-sync the agent's .lake ($have -> $want)"; return 0; }
  log "the toolchain or manifest changed: rebuilding the loop's clone and re-syncing the agent's .lake"
  set_activity "re-sync of the agent's .lake"
  (cd "$INCOGNITA_REPO" && timeout -k 60 3600 bash scripts/build.sh Incognita >/dev/null 2>&1) \
    || { log "build of main failed: .lake not re-synced"; return 1; }
  restore_agent_lake || return 1
  # The toolchain is installed by the agent's own elan, inside the sandbox (no token), the only
  # sandbox where ~/.elan is writable.
  SANDBOX_ELAN_RW=1 run_sandboxed "incognita-elan-$(date +%s)" 1800 no - -- \
    "$INCOGNITA_AGENT_HOME/.elan/bin/elan" toolchain install "$(show_main lean-toolchain)" </dev/null >/dev/null 2>&1 \
    || log "elan toolchain install failed (sessions cannot install it: ~/.elan is read-only there)"
  printf '%s\n' "$want" | sudo -n tee "$INCOGNITA_EXCHANGE/lake.stamp" >/dev/null
}
