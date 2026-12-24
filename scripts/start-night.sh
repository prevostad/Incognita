#!/usr/bin/env bash
# One command to start a night of Incognita (the owner's routine: CONTRIBUTING.md section 6,
# agents/README.md "Launching a night"). In the loop's clone of main (~/Incognita), as `lean`:
#
#   bash scripts/start-night.sh 8h claude                 Claude (Opus, high) for every role, 8 h
#   bash scripts/start-night.sh 8h gemini                 Gemini (4 Neon, high) for every role
#   bash scripts/start-night.sh 8h claude gemini          authors Claude, reviewers Gemini (crossed)
#   bash scripts/start-night.sh 8h gemini claude          authors Gemini, reviewers Claude (crossed)
#   bash scripts/start-night.sh 02:45 claude:opus:xhigh   until the next 02:45 in Paris; model and level
#   bash scripts/start-night.sh 8h gemini:gemini-4-neon-high   an agy slug that holds the level
#   bash scripts/start-night.sh 8h claude --cap 88%       Claude alone: the night stops at 88 % of the weekly usage
#   bash scripts/start-night.sh --stop                    stop the running night (report written, credentials removed)
#
# The first family runs the authors' roles (write-paper, revise, formalize-statements, prove, fix-pr,
# bibliographer, garden, propose-roadmap), the second every review (referee-scope, referee-proofs,
# review-statements, the freeze, review-pr, review-roadmap, the rubrics); without a second, the
# same family
# (owner, 2026-12-18: crossed nights, to compare the families). A family is claude or gemini, with an
# optional :model and :level (low, medium, high, xhigh, max; default high; none for an agy slug that
# holds its level). INCOGNITA_MODEL_* of the environment are used for a side whose model is not
# given, if they are models of its CLI.
#
# The night ends at the end time; with --cap (a night of Claude alone), also when the weekly usage
# (claude.ai, Settings, Usage) reaches the cap. A weekly or five-hour limit of a CLI always makes its
# tasks wait for the reset, the other side's go on.
# Steps: (1) print what was understood and ask for confirmation; (2) for Gemini, check that `agy` is
# signed in and stage its auth in /etc/incognita/agy-auth (root, mode 700); (3) for Claude, create the
# agents' token with `claude setup-token` (the owner follows the link and pastes the code; the token
# is captured from the output, never shown, and written to /etc/incognita/agent.env, root, mode 600);
# (4) read the weekly usage of each CLI; (5) start scripts/night.sh in the tmux session `incognita`
# with INCOGNITA_PACE=0:100, the deadline and the two sides, and follow its startup checks.
#
# Options: --cap N% (optional weekly cap, a night of Claude alone), --max-tasks N (stop after N tasks), --yes (no
# question: confirmation assumed, and no launch with a cap the usage endpoint cannot check),
# --keep-token (reuse the Claude token already in agent.env), --dry-run (the startup checks and one
# dry pass of the loop, in the foreground: no tmux, no new credentials).
# The other INCOGNITA_* variables of the environment (e.g. INCOGNITA_MIN_WRITE_PAPER) are passed on.
#
# Exit: 0 started (or stopped); 1 refused or failed (nothing runs, and the credentials prepared here
# are removed); 2 usage.
set -u -o pipefail
# The caller's own models, read before lib.sh gives the defaults of a Claude night.
USER_MODEL_AUTHOR=${INCOGNITA_MODEL_AUTHOR:-}
USER_MODEL_REVIEWER=${INCOGNITA_MODEL_REVIEWER:-}
USER_MODEL_FREEZE=${INCOGNITA_MODEL_FREEZE:-}
USER_MODEL_REVIEW_PROOFS=${INCOGNITA_MODEL_REVIEW_PROOFS:-}
USER_EFFORT=${INCOGNITA_EFFORT:-}
USER_AGENT_CLI=${INCOGNITA_AGENT_CLI:-}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# shellcheck source=scripts/lib.sh
. "$here/lib.sh"

SESSION=${INCOGNITA_TMUX_SESSION:-incognita}
CLAUDE_BIN=${INCOGNITA_CLAUDE_BIN:-$(command -v claude || echo "$HOME/.local/bin/claude")}
AGY_BIN=${INCOGNITA_AGY_BIN:-$(command -v agy || echo "$HOME/.local/bin/agy")}
LOCK=$INCOGNITA_HOME/night.lock

say() { printf '%s\n' "$*"; }
err() { printf '%s\n' "$*" >&2; }
usage() {
  err "Usage : bash scripts/start-night.sh <fin> <auteurs> [<rapporteurs>] [--cap N%] [--max-tasks N] [--yes] [--keep-token] [--dry-run]"
  err "        bash scripts/start-night.sh --stop"
  err "  <fin>          HH:MM (prochaine occurrence, heure de Paris) ou une durée : 8h, 6h45, 6h45m, 45m"
  err "  <auteurs>      claude ou gemini, éventuellement :modèle:niveau (claude:opus:high, gemini:gemini-4-neon:xhigh)"
  err "  <rapporteurs>  idem (défaut : la famille des auteurs) ; défauts : Opus high, Gemini 4 Neon high"
  err "  --cap N%       plafond hebdomadaire, nuit tout Claude seulement (optionnel ; défaut : aucun, seule l'heure de fin compte)"
  err "  --max-tasks N  arrête la nuit après N tâches (défaut : illimité)"
  exit 2
}
night_running() { [ -e "$LOCK" ] && ! flock -n "$LOCK" true; }
session_exists() { command -v tmux >/dev/null && tmux has-session -t "=$SESSION" 2>/dev/null; }
ask() {  # question: 0 if the owner answers yes (y, o, yes, oui)
  local a
  [ -t 0 ] || { err "(pas de terminal pour répondre : refusé ; --yes pour ne rien demander)"; return 1; }
  read -r -p "$1 (y/N) " a || return 1
  case "$a" in y|Y|yes|o|O|oui) return 0 ;; *) return 1 ;; esac
}

yes=0 keep=0 dry=0 stop=0 max_tasks=0 cap="" pos=()
while [ "$#" -gt 0 ]; do
  a=$1; shift
  case "$a" in
    --yes|-y) yes=1 ;;
    --keep-token) keep=1 ;;
    --dry-run) dry=1 ;;
    --stop) stop=1 ;;
    --cap) [ "$#" -ge 1 ] || { err "--cap attend un pourcentage (ex. 88%)"; usage; }; cap=$1; shift ;;
    --cap=*) cap=${a#--cap=} ;;
    --max-tasks) [ "$#" -ge 1 ] || { err "--max-tasks attend un entier positif"; usage; }; max_tasks=$1; shift ;;
    --max-tasks=*) max_tasks=${a#--max-tasks=} ;;
    -h|--help) usage ;;
    -*) err "option inconnue : $a"; usage ;;
    *) pos+=("$a") ;;
  esac
done
mkdir -p "$INCOGNITA_HOME" "$INCOGNITA_LOGS" || { err "impossible de créer $INCOGNITA_HOME"; exit 1; }

# ---------------------------------------------------------------- --stop
if [ "$stop" = 1 ]; then
  if ! night_running; then
    say "Aucune nuit ne tourne."
    session_exists && say "(La session tmux « $SESSION » existe pourtant : tmux attach -t $SESSION, ou tmux kill-session -t $SESSION.)"
    exit 0
  fi
  session_exists || { err "Une nuit tourne (verrou $LOCK) hors de la session tmux « $SESSION » : arrêtez-la par Ctrl-C là où elle tourne."; exit 1; }
  tmux send-keys -t "$SESSION" C-c
  say "Ctrl-C envoyé à la nuit ; attente de la fin (session arrêtée, rapport écrit, identifiants retirés)…"
  for _ in $(seq 1 120); do
    night_running || { say "Nuit arrêtée. Rapport : $INCOGNITA_LOGS/<date>-report.md (et l'issue « Night reports »)."; exit 0; }
    sleep 2
  done
  err "La nuit tourne encore après 4 min : tmux attach -t $SESSION pour voir où elle en est."
  exit 1
fi

# ---------------------------------------------------------------- what was asked
[ "${#pos[@]}" -ge 1 ] && [ "${#pos[@]}" -le 3 ] || usage
if [ "${#pos[@]}" -ge 2 ] && [[ "${pos[1]}" =~ ^[0-9]{1,3}%?$ ]]; then
  err "L'ancienne forme « <fin> <plafond> » n'existe plus (18/12/2026) : la famille vient après la fin, le plafond est une option."
  err "  Par exemple : bash scripts/start-night.sh ${pos[0]} claude --cap ${pos[1]%\%}%"
  exit 2
fi
[ "${#pos[@]}" -ge 2 ] || { err "Indiquez la famille des auteurs : claude ou gemini (ex. bash scripts/start-night.sh ${pos[0]} claude)."; usage; }
if [ -n "$USER_AGENT_CLI" ]; then
  err "INCOGNITA_AGENT_CLI n'est plus lu (18/12/2026) : l'outil se choisit par famille sur la ligne de commande. Retirez-le de l'environnement."
  exit 2
fi
NOW=$(now)
END=$(end_epoch "${pos[0]}" "$NOW") || { err "Fin non comprise : « ${pos[0]} » (HH:MM à Paris, ou une durée comme 8h, 6h45, 45m)."; exit 2; }
CAP=""
if [ -n "$cap" ]; then
  CAP=$(parse_cap "$cap") || { err "Plafond --cap non compris : « $cap » (un pourcentage de 1 à 100, comme 88%)."; exit 2; }
fi
[[ "$max_tasks" =~ ^[0-9]+$ ]] || { err "--max-tasks doit être un entier positif ou nul, pas « $max_tasks »."; exit 2; }

# side <spec> <model from the environment>: sets S_CLI, S_MODEL, S_EFFORT (family[:model[:level]]).
side() {
  local fam rest model effort
  fam=${1%%:*}; rest=""; [ "$fam" = "$1" ] || rest=${1#*:}
  model=${rest%%:*}; effort=""; [ "$model" = "$rest" ] || effort=${rest#*:}
  case "$fam" in
    claude) S_CLI=claude ;;
    gemini|agy) S_CLI=agy ;;
    *) err "Famille non comprise : « $fam » (claude ou gemini)."; return 2 ;;
  esac
  S_MODEL=${model:-${2:-$(cli_default_model "$S_CLI")}}
  if [ -n "$effort" ]; then S_EFFORT=$effort
  else
    case "$S_MODEL" in
      *orchestrator*|*-low|*-medium|*-high|*-xhigh|*-max) S_EFFORT="" ;;
      *) S_EFFORT=${USER_EFFORT:-high} ;;
    esac
  fi
  case "$S_EFFORT" in
    ""|low|medium|high|xhigh|max) ;;
    *) err "Niveau non compris : « $S_EFFORT » (low, medium, high, xhigh ou max)."; return 2 ;;
  esac
  if [ "$S_CLI" = claude ] && [ -z "$S_EFFORT" ]; then err "Un modèle Claude prend un niveau (ex. claude:opus:high)."; return 2; fi
  model_fits "$S_CLI" "$S_MODEL" || { err "« $S_MODEL » n'est pas un modèle de $(cli_name "$S_CLI") (vérifiez aussi INCOGNITA_MODEL_* dans l'environnement)."; return 2; }
}
side "${pos[1]}" "$USER_MODEL_AUTHOR" || exit 2
CLI_A=$S_CLI MODEL_A=$S_MODEL EFFORT_A=$S_EFFORT
spec_r=${pos[2]:-${pos[1]}}
# The reviewers of the authors' family: the authors' model and level unless given.
if [ "${#pos[@]}" -lt 3 ]; then side "$spec_r" "${USER_MODEL_REVIEWER:-$MODEL_A}" || exit 2
else side "$spec_r" "$USER_MODEL_REVIEWER" || exit 2; fi
CLI_R=$S_CLI MODEL_R=$S_MODEL EFFORT_R=$S_EFFORT
# The freeze and the review of a proof PR are the reviewers' (the second family), like every review.
MODEL_FREEZE=${USER_MODEL_FREEZE:-$MODEL_R} MODEL_PROOFS=${USER_MODEL_REVIEW_PROOFS:-$MODEL_R}
model_fits "$CLI_R" "$MODEL_FREEZE" || { err "« $MODEL_FREEZE » (INCOGNITA_MODEL_FREEZE) n'est pas un modèle de $(cli_name "$CLI_R"), l'outil des rapporteurs, qui gèle les énoncés."; exit 2; }
model_fits "$CLI_R" "$MODEL_PROOFS" || { err "« $MODEL_PROOFS » (INCOGNITA_MODEL_REVIEW_PROOFS) n'est pas un modèle de $(cli_name "$CLI_R"), l'outil des rapporteurs."; exit 2; }
# The weekly cap: a night of Claude alone (owner, 2026-12-18: none for a Gemini or a crossed night).
if [ -n "$CAP" ] && { [ "$CLI_A" != claude ] || [ "$CLI_R" != claude ]; }; then
  err "Le plafond --cap ne vaut que pour une nuit tout Claude : une nuit Gemini ou croisée n'a que l'heure de fin."
  exit 2
fi
INCOGNITA_CLI_AUTHOR=$CLI_A INCOGNITA_CLI_REVIEWER=$CLI_R
CLIS=$(night_clis)
uses() { in_list "$1" "$CLIS"; }

# Refusals before anything is asked or created.
if night_running; then
  err "Une nuit tourne déjà (verrou $LOCK) : tmux attach -t $SESSION pour la suivre, bash scripts/start-night.sh --stop pour l'arrêter."
  exit 1
fi
if tauceti_running; then
  err "Le worker Tau Ceti tourne : jamais les deux à la fois. Arrêtez-le d'abord."
  exit 1
fi
if [ "$dry" = 0 ]; then
  command -v tmux >/dev/null || { err "tmux n'est pas installé (sudo apt install tmux)."; exit 1; }
  if session_exists; then
    err "La session tmux « $SESSION » existe déjà (sans nuit en cours) : fermez-la (tmux kill-session -t $SESSION), puis relancez."
    exit 1
  fi
  sudo -n true 2>/dev/null || { err "sudo sans mot de passe est nécessaire (identifiants dans /etc/incognita)."; exit 1; }
  if uses claude && [ "$keep" = 0 ] && [ ! -x "$CLAUDE_BIN" ]; then
    err "Claude Code est introuvable ($CLAUDE_BIN) : nécessaire pour claude setup-token."; exit 1
  fi
  if uses agy && [ ! -x "$AGY_BIN" ]; then
    err "Antigravity CLI (agy) introuvable ($AGY_BIN) : installez-le avec \`curl -fsSL https://antigravity.google/cli/install.sh | bash\`."
    exit 1
  fi
fi

side_fr() { printf '%s, %s%s' "$(cli_name "$1")" "$2" "${3:+ $3}"; }
say "Fin prévue : $(describe_end "$END" "$NOW")"
say "  Auteurs : $(side_fr "$CLI_A" "$MODEL_A" "$EFFORT_A") ; rapporteurs : $(side_fr "$CLI_R" "$MODEL_R" "$EFFORT_R")"
[ "$MODEL_FREEZE" = "$MODEL_R" ] && [ "$MODEL_PROOFS" = "$MODEL_R" ] \
  || say "  (gel des énoncés : $MODEL_FREEZE ; relecture des preuves : $MODEL_PROOFS)"
say "  Plafond hebdomadaire : ${CAP:+$CAP %}${CAP:-aucun} ; plafond de tâches : $([ "$max_tasks" -gt 0 ] && echo "$max_tasks" || echo "aucun")"
if uses claude; then
  if [ "$dry" = 1 ]; then tokw="aucun nouveau (essai à blanc)"
  elif [ "$keep" = 1 ]; then tokw="celui déjà dans $INCOGNITA_AGENT_ENV"
  else tokw="un nouveau, créé par claude setup-token"; fi
  say "  Jeton Claude : $tokw"
fi
say "  (serveur : $(date -u -d "@$END" '+%F %H:%M UTC') ; INCOGNITA_PACE=0:100)"
if [ "$dry" = 1 ]; then
  say "Essai à blanc : vérifications de démarrage, puis une passe de la boucle qui ne fait qu'afficher."
elif [ "$yes" = 0 ]; then
  ask "Confirmer ?" || { say "Rien n'a été lancé."; exit 1; }
fi

# From here on, the credentials prepared by this script are removed again unless night.sh takes
# them over.
TOKEN_CREATED=0 AUTH_STAGED=0 LAUNCHED=0
on_exit() {
  [ "$LAUNCHED" = 0 ] || return 0
  if [ "$AUTH_STAGED" = 1 ]; then reset_agy_auth >/dev/null 2>&1 && say "Identifiants agy retirés de $INCOGNITA_AGY_AUTH."; fi
  if [ "$TOKEN_CREATED" = 1 ]; then reset_token >/dev/null 2>&1 && say "Jeton retiré de $INCOGNITA_AGENT_ENV."; fi
}
trap on_exit EXIT
trap 'exit 130' INT TERM HUP

# ---------------------------------------------------------------- Gemini: agy signed in, auth staged
# First: it asks nothing, and a missing sign-in stops here before the token is created.
if uses agy && [ "$dry" = 0 ]; then
  say "Vérification de la connexion Antigravity CLI (agy models)…"
  if ! run_no_tty 30 "$AGY_BIN" models >/dev/null 2>&1; then
    err "Antigravity CLI (agy) n'est pas connecté : lancez \`agy\`, ouvrez le lien Google, validez le code, quittez (Ctrl-C), puis relancez."
    exit 1
  fi
  if ! stage_agy_auth "$HOME/.gemini"; then
    err "Impossible de préparer les identifiants agy dans $INCOGNITA_AGY_AUTH : rien n'a été lancé."
    exit 1
  fi
  AUTH_STAGED=1
  say "Identifiants agy copiés dans $INCOGNITA_AGY_AUTH (root, mode 700 ; effacés en fin de nuit)."
fi

# ---------------------------------------------------------------- Claude: the token
if uses claude && [ "$dry" = 0 ] && [ "$keep" = 0 ]; then
  say ""
  say "Création du jeton des agents (claude setup-token) : ouvrez le lien qui s'affiche, connectez-vous"
  say "avec le compte de l'abonnement, puis collez le code ici. Le jeton est masqué à l'écran et n'est"
  say "écrit que dans $INCOGNITA_AGENT_ENV (root, mode 600)."
  say ""
  exec 4>&1
  rc=0
  tok=$(python3 -I "$here/capture-token.py" --token-fd 3 -- "$CLAUDE_BIN" setup-token 3>&1 1>&4 4>&-) || rc=$?
  exec 4>&-
  say ""
  case "$rc" in
    0) ;;
    1) err "claude setup-token s'est terminé sans afficher de jeton (connexion annulée ?) : rien n'a été lancé."; exit 1 ;;
    2) err "Plusieurs jetons différents dans la sortie de claude setup-token : aucun n'est gardé, rien n'a été lancé."; exit 1 ;;
    *) err "claude setup-token a échoué (code $rc) : rien n'a été lancé."; exit 1 ;;
  esac
  if ! [[ "$tok" =~ ^${TOKEN_RE}$ ]]; then
    tok=""; err "Le jeton capturé n'a pas la forme sk-ant-oat01-… : rien n'a été lancé."; exit 1
  fi
  TOKEN_CREATED=1
  if ! printf '%s\n' "$tok" | write_agent_token; then
    tok=""; err "Impossible d'écrire le jeton dans $INCOGNITA_AGENT_ENV (sudo) : rien n'a été lancé."; exit 1
  fi
  tok=""; unset tok
  token_set || { err "Le jeton n'est pas lisible dans $INCOGNITA_AGENT_ENV : rien n'a été lancé."; exit 1; }
  say "Jeton capturé (masqué) et écrit dans $INCOGNITA_AGENT_ENV."
elif uses claude && [ "$dry" = 0 ]; then
  token_set || { err "Aucun jeton dans $INCOGNITA_AGENT_ENV (--keep-token) : relancez sans --keep-token."; exit 1; }
fi

# ---------------------------------------------------------------- the weekly usage of each CLI
if uses agy; then
  if u=$(INCOGNITA_AGY_BIN="$AGY_BIN" with_cli agy usage_now 0 2>/dev/null); then
    read -r w wr s sr _src <<< "$u"
    line="Quota hebdomadaire Gemini actuel : $w %"
    [[ "$wr" =~ ^[0-9]+$ ]] && line="$line (remise à zéro $(paris_time "$wr"), heure de Paris)"
    [[ "$s" =~ ^[0-9.]+$ ]] && line="$line ; fenêtre de 5 h : $s %"
    say "$line."
    if [ "$(cap_decision "$w" "$CAP")" = stop ]; then err "Le plafond Gemini est déjà atteint ($w % ≥ $CAP %) : rien n'a été lancé."; exit 1; fi
  else
    say "Quota Gemini illisible pour l'instant : la boucle le relira avant chaque tâche."
  fi
fi
if uses claude && token_set; then
  if u=$(with_cli claude usage_now 0); then
    read -r w wr s sr src <<< "$u"
    line="Utilisation hebdomadaire Claude actuelle : $w %"
    [[ "$wr" =~ ^[0-9]+$ ]] && line="$line (remise à zéro $(paris_time "$wr"), heure de Paris)"
    [[ "$s" =~ ^[0-9.]+$ ]] && line="$line ; fenêtre de 5 h : $s %"
    say "$line."
    if [ "$src" = lean ]; then
      say "  (Lue par tauceti status avec la connexion Claude de lean : le point d'accès refuse le jeton des agents,"
      say "  dont la portée est user:inference. Si cette connexion expire pendant la nuit et qu'un plafond est fixé,"
      say "  les tâches Claude attendent 10 min par essai ; la renouveler avant : claude auth login.)"
    fi
    case "$(cap_decision "$w" "$CAP")" in
      stop) err "Le plafond Claude est déjà atteint ($w % ≥ $CAP %) : la nuit ne démarre pas."; exit 1 ;;
      short) say "À moins de $INCOGNITA_CAP_MARGIN points du plafond : seules des relectures Claude démarreront." ;;
    esac
  elif [[ "$u" == "HTTP 401"* ]]; then
    err "Le jeton est refusé (HTTP 401) : rien n'a été lancé."; exit 1
  elif [ -n "$CAP" ] && usage_persistent "$u"; then
    say "Le point d'accès de l'utilisation refuse ce jeton ($u) : le plafond hebdomadaire ne peut pas être vérifié pendant la nuit."
    say "(Solution de repli : la connexion Claude de lean, lue par tauceti status ; la renouveler avec claude auth login, puis relancer.)"
    if [ "$dry" = 1 ]; then :
    elif [ "$yes" = 0 ] && ask "Lancer quand même SANS plafond (seule l'heure de fin compte) ?"; then
      CAP=""
    else
      say "Rien n'a été lancé."; exit 1
    fi
  else
    say "Utilisation Claude illisible pour l'instant ($u) : la boucle la relira avant chaque tâche."
  fi
fi

# ---------------------------------------------------------------- night.sh
NIGHT=$(date +%F)
envs=(INCOGNITA_PACE=0:100 "INCOGNITA_DEADLINE=$(date -d "@$END" +%H:%M)" "INCOGNITA_DEADLINE_EPOCH=$END"
      "INCOGNITA_WEEKLY_CAP=$CAP" "INCOGNITA_MAX_TASKS=$max_tasks" "INCOGNITA_NIGHT=$NIGHT"
      "INCOGNITA_CLI_AUTHOR=$CLI_A" "INCOGNITA_CLI_REVIEWER=$CLI_R"
      "INCOGNITA_MODEL_AUTHOR=$MODEL_A" "INCOGNITA_MODEL_REVIEWER=$MODEL_R"
      "INCOGNITA_MODEL_FREEZE=$MODEL_FREEZE" "INCOGNITA_MODEL_REVIEW_PROOFS=$MODEL_PROOFS"
      "INCOGNITA_EFFORT_AUTHOR=$EFFORT_A" "INCOGNITA_EFFORT_REVIEWER=$EFFORT_R")
while IFS= read -r v; do
  case "$v" in
    INCOGNITA_PACE|INCOGNITA_DEADLINE|INCOGNITA_DEADLINE_EPOCH|INCOGNITA_WEEKLY_CAP|INCOGNITA_MAX_TASKS|INCOGNITA_NIGHT|INCOGNITA_DRY_RUN) ;;
    INCOGNITA_CLI_AUTHOR|INCOGNITA_CLI_REVIEWER|INCOGNITA_AGENT_CLI|INCOGNITA_EFFORT|INCOGNITA_EFFORT_AUTHOR|INCOGNITA_EFFORT_REVIEWER) ;;
    INCOGNITA_MODEL_AUTHOR|INCOGNITA_MODEL_REVIEWER|INCOGNITA_MODEL_FREEZE|INCOGNITA_MODEL_REVIEW_PROOFS) ;;
    *) envs+=("$v=${!v}") ;;
  esac
done < <(compgen -e | grep '^INCOGNITA_')
if [ "$dry" = 1 ]; then
  cd "$INCOGNITA_REPO" || exit 1
  env "${envs[@]}" INCOGNITA_DRY_RUN=1 bash "$here/night.sh"
  exit $?
fi

logf=$INCOGNITA_LOGS/$NIGHT.log
off=0; [ -f "$logf" ] && off=$(wc -c < "$logf")
# Several arguments: tmux runs them as they are, without a shell (no quoting to get wrong).
if ! tmux new-session -d -s "$SESSION" -c "$INCOGNITA_REPO" env "${envs[@]}" bash "$here/night.sh"; then
  err "tmux n'a pas pu créer la session « $SESSION » : rien n'a été lancé."; exit 1
fi
LAUNCHED=1   # night.sh owns the credentials now: it removes them at the end, whatever the way out
say ""
say "Nuit lancée dans tmux (session « $SESSION »). Vérifications de démarrage (jusqu'à 3 min)…"
started=""
for _ in $(seq 1 60); do
  sleep 3
  new=$(tail -c +"$(( off + 1 ))" "$logf" 2>/dev/null)
  if [[ "$new" == *"== loop start"* ]]; then started=yes; break; fi
  if ! session_exists; then started=no; break; fi
done
case "$started" in
  yes) say "Démarrage réussi : la boucle tourne." ;;
  no) err "La nuit s'est arrêtée au démarrage :"
      printf '%s\n' "$new" | grep -E 'FAILED|fatal|another scripts/night.sh|cannot' | sed 's/^/  /' >&2
      err "Journal : $logf ; rapport : $INCOGNITA_LOGS/$NIGHT-report.md (les identifiants ont été retirés)."
      exit 1 ;;
  *) say "Les vérifications continuent (connexions dans le bac à sable, synchronisation) : suivez-les ci-dessous." ;;
esac
say ""
say "  Suivre :     tmux attach -t $SESSION      (se détacher : Ctrl-b puis d)"
say "  Journal :    tail -f $logf"
say "  Arrêter :    bash scripts/start-night.sh --stop   (ou Ctrl-C dans la session tmux) :"
say "               la tâche en cours est arrêtée, le rapport écrit, les identifiants retirés."
exit 0
