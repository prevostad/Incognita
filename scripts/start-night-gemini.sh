#!/usr/bin/env bash
# One command to start a night of Incognita with Google Antigravity CLI (`agy`, e.g. Gemini 4 Neon).
# In the loop's clone of main (~/Incognita), as `lean`:
#
#   bash scripts/start-night-gemini.sh 8h                            Gemini 4 Neon (High) for 8 h
#   bash scripts/start-night-gemini.sh 6h45                          for 6 h 45 min (also 45m, ou HH:MM Paris)
#   bash scripts/start-night-gemini.sh 8h gemini-4-neon xhigh        choose model + reasoning effort
#   bash scripts/start-night-gemini.sh 8h gemini-4-neon-high         or a full model slug directly
#   bash scripts/start-night-gemini.sh 8h gemini-5-pro high          works with any future model
#   bash scripts/start-night-gemini.sh 8h --max-tasks 3              optional cap on the number of tasks
#   bash scripts/start-night-gemini.sh 8h --cap 88%                  optional weekly Gemini quota cap
#   bash scripts/start-night-gemini.sh --stop                        stop the running night (report written, auth wiped)
#
# Prerequisite (once per server): install `agy` and sign in interactively (`agy`), then run
# `sudo bash scripts/server/setup-agent-user.sh` so `/opt/incognita/bin/agy` is installed root-owned.
#
# Weekly and 5-hour Gemini quota are read via `agy -p /usage --output-format json` (recorded in
# usage.tsv and the night report for scripts/stats.py, and enforced if --cap is given).
#
# Exit: 0 started (or stopped); 1 refused or failed (nothing runs, staged auth removed); 2 usage.
set -u -o pipefail
# Capture any explicit caller overrides BEFORE sourcing lib.sh (which defaults them to Claude models).
USER_MODEL_AUTHOR=${INCOGNITA_MODEL_AUTHOR:-}
USER_MODEL_REVIEWER=${INCOGNITA_MODEL_REVIEWER:-}
USER_MODEL_FREEZE=${INCOGNITA_MODEL_FREEZE:-}
USER_MODEL_REVIEW_PROOFS=${INCOGNITA_MODEL_REVIEW_PROOFS:-}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# shellcheck source=scripts/lib.sh
. "$here/lib.sh"

SESSION=${INCOGNITA_TMUX_SESSION:-incognita}
AGY_BIN=${INCOGNITA_AGY_BIN:-$(command -v agy || echo "$HOME/.local/bin/agy")}
LOCK=$INCOGNITA_HOME/night.lock
DEFAULT_MODEL=${INCOGNITA_GEMINI_DEFAULT_MODEL:-gemini-4-neon}
DEFAULT_EFFORT=${INCOGNITA_GEMINI_DEFAULT_EFFORT:-high}

say() { printf '%s\n' "$*"; }
err() { printf '%s\n' "$*" >&2; }
usage() {
  err "Usage : bash scripts/start-night-gemini.sh <durée> [modèle] [niveau] [--cap N%] [--max-tasks N] [--yes] [--dry-run]"
  err "        bash scripts/start-night-gemini.sh --stop"
  err "  <durée>        durée de travail : 8h, 6h45, 6h45m, 45m (ou heure de fin HH:MM, heure de Paris)"
  err "  [modèle]       slug du modèle agy (défaut : $DEFAULT_MODEL ; voir \`agy models\`)"
  err "  [niveau]       effort de raisonnement : low | medium | high | xhigh | max (défaut : $DEFAULT_EFFORT)"
  err "                 (inutile si le slug contient déjà le niveau, ex. gemini-4-neon-high, ou pour Orchestrator)"
  err "  --cap N%       plafond hebdomadaire Gemini (optionnel, ex. 88% ; défaut : illimité)"
  err "  --max-tasks N  arrête la nuit après N tâches réalisées (défaut : illimité)"
  exit 2
}
night_running() { [ -e "$LOCK" ] && ! flock -n "$LOCK" true; }
session_exists() { command -v tmux >/dev/null && tmux has-session -t "=$SESSION" 2>/dev/null; }
ask() {
  local a
  [ -t 0 ] || { err "(pas de terminal pour répondre : refusé ; --yes pour ne rien demander)"; return 1; }
  read -r -p "$1 (y/N) " a || return 1
  case "$a" in y|Y|yes|o|O|oui) return 0 ;; *) return 1 ;; esac
}

yes=0 dry=0 stop=0 max_tasks=0 cap="" pos=()
while [ "$#" -gt 0 ]; do
  a=$1; shift
  case "$a" in
    --yes|-y) yes=1 ;;
    --dry-run) dry=1 ;;
    --stop) stop=1 ;;
    --cap)
      [ "$#" -ge 1 ] || { err "--cap attend un pourcentage (ex. 88%)"; usage; }
      cap=$1; shift ;;
    --cap=*) cap=${a#--cap=} ;;
    --max-tasks)
      [ "$#" -ge 1 ] || { err "--max-tasks attend un entier positif"; usage; }
      max_tasks=$1; shift ;;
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
  say "Ctrl-C envoyé à la nuit ; attente de la fin (session arrêtée, rapport écrit, identifiants agy retirés)…"
  for _ in $(seq 1 120); do
    night_running || { say "Nuit arrêtée. Rapport : $INCOGNITA_LOGS/<date>-report.md (et l'issue « Night reports »)."; exit 0; }
    sleep 2
  done
  err "La nuit tourne encore après 4 min : tmux attach -t $SESSION pour voir où elle en est."
  exit 1
fi

# ---------------------------------------------------------------- arguments
[ "${#pos[@]}" -ge 1 ] && [ "${#pos[@]}" -le 3 ] || usage
[[ "$max_tasks" =~ ^[0-9]+$ ]] || { err "--max-tasks doit être un entier positif ou nul, pas « $max_tasks »."; exit 2; }
CAP=""
if [ -n "$cap" ]; then
  CAP=$(parse_cap "$cap") || { err "Plafond --cap non compris : « $cap » (un pourcentage de 1 à 100, comme 88%)."; exit 2; }
fi

NOW=$(now)
END=$(end_epoch "${pos[0]}" "$NOW") || { err "Durée non comprise : « ${pos[0]} » (une durée comme 8h, 6h45, 45m, ou une heure HH:MM à Paris)."; exit 2; }
dur_min=$(( (END - NOW + 30) / 60 ))
if [ "$dur_min" -lt 60 ]; then dur_str="$dur_min min"
elif [ $(( dur_min % 60 )) = 0 ]; then dur_str="$(( dur_min / 60 )) h"
else dur_str=$(printf '%d h %02d' $(( dur_min / 60 )) $(( dur_min % 60 ))); fi

MODEL=${pos[1]:-$DEFAULT_MODEL}
if [ "${#pos[@]}" -ge 3 ]; then
  EFFORT=${pos[2]}
  case "$EFFORT" in
    low|medium|high|xhigh|max) ;;
    *) err "Niveau d'effort non compris : « $EFFORT » (attendu : low, medium, high, xhigh ou max)."; exit 2 ;;
  esac
else
  case "$MODEL" in
    *orchestrator*|*-low|*-medium|*-high|*-xhigh|*-max) EFFORT="" ;;
    *) EFFORT=$DEFAULT_EFFORT ;;
  esac
fi

# Refusals before anything is asked or staged.
if night_running; then
  err "Une nuit tourne déjà (verrou $LOCK) : tmux attach -t $SESSION pour la suivre, bash scripts/start-night-gemini.sh --stop pour l'arrêter."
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
  sudo -n true 2>/dev/null || { err "sudo sans mot de passe est nécessaire (préparation des identifiants agy dans $INCOGNITA_AGY_AUTH)."; exit 1; }
  if [ ! -x "$AGY_BIN" ]; then
    err "Antigravity CLI (agy) introuvable ($AGY_BIN) : installez-le avec \`curl -fsSL https://antigravity.google/cli/install.sh | bash\`."
    exit 1
  fi
fi

say "Durée de travail : $dur_str (arrêt prévu : $(paris_time "$END"), heure de Paris)"
say "  CLI : agy ; modèle : $MODEL${EFFORT:+ (niveau : $EFFORT)} ; plafond hebdo : ${CAP:+${CAP} %}${CAP:-illimité} ; plafond de tâches : $([ "$max_tasks" -gt 0 ] && echo "$max_tasks" || echo "illimité")"
say "  (serveur : $(date -u -d "@$END" '+%F %H:%M UTC') ; INCOGNITA_PACE=0:100)"
if u=$(INCOGNITA_AGENT_CLI=agy INCOGNITA_AGY_BIN="$AGY_BIN" usage_now 0 2>/dev/null); then
  read -r w wr s sr _src <<< "$u"
  line="  Quota hebdomadaire Gemini actuel : $w %"
  [[ "$wr" =~ ^[0-9]+$ ]] && line="$line (remise à zéro $(paris_time "$wr"), heure de Paris)"
  [[ "$s" =~ ^[0-9.]+$ ]] && line="$line ; fenêtre 5 h : $s %"
  say "$line."
  if [ -n "$CAP" ] && [ "$(cap_decision "$w" "$CAP")" = stop ]; then
    err "Le plafond Gemini est déjà atteint ($w % ≥ $CAP %) : rien n'a été lancé."
    exit 1
  fi
fi
if [ "$dry" = 1 ]; then
  say "Essai à blanc : vérifications de démarrage, puis une passe de la boucle qui ne fait qu'afficher."
elif [ "$yes" = 0 ]; then
  ask "Confirmer ?" || { say "Rien n'a été lancé."; exit 1; }
fi

# Clean up staged auth if we abort before night.sh takes over.
AUTH_STAGED=0 LAUNCHED=0
on_exit() { if [ "$AUTH_STAGED" = 1 ] && [ "$LAUNCHED" = 0 ]; then reset_agy_auth >/dev/null 2>&1 && say "Identifiants agy retirés de $INCOGNITA_AGY_AUTH."; fi; }
trap on_exit EXIT
trap 'exit 130' INT TERM HUP

# ---------------------------------------------------------------- agy auth staging
if [ "$dry" = 0 ]; then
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

# ---------------------------------------------------------------- night.sh
NIGHT=$(date +%F)
envs=(
  INCOGNITA_AGENT_CLI=agy
  INCOGNITA_PACE=0:100
  "INCOGNITA_DEADLINE=$(date -d "@$END" +%H:%M)"
  "INCOGNITA_DEADLINE_EPOCH=$END"
  "INCOGNITA_WEEKLY_CAP=$CAP"
  "INCOGNITA_MAX_TASKS=$max_tasks"
  "INCOGNITA_NIGHT=$NIGHT"
  "INCOGNITA_MODEL_AUTHOR=${USER_MODEL_AUTHOR:-$MODEL}"
  "INCOGNITA_MODEL_REVIEWER=${USER_MODEL_REVIEWER:-$MODEL}"
  "INCOGNITA_MODEL_FREEZE=${USER_MODEL_FREEZE:-$MODEL}"
  "INCOGNITA_MODEL_REVIEW_PROOFS=${USER_MODEL_REVIEW_PROOFS:-$MODEL}"
  "INCOGNITA_EFFORT=$EFFORT"
)
while IFS= read -r v; do
  case "$v" in
    INCOGNITA_AGENT_CLI|INCOGNITA_PACE|INCOGNITA_DEADLINE|INCOGNITA_DEADLINE_EPOCH|INCOGNITA_WEEKLY_CAP|INCOGNITA_MAX_TASKS|INCOGNITA_NIGHT|INCOGNITA_DRY_RUN|INCOGNITA_MODEL_AUTHOR|INCOGNITA_MODEL_REVIEWER|INCOGNITA_MODEL_FREEZE|INCOGNITA_MODEL_REVIEW_PROOFS|INCOGNITA_EFFORT) ;;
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
if ! tmux new-session -d -s "$SESSION" -c "$INCOGNITA_REPO" env "${envs[@]}" bash "$here/night.sh"; then
  err "tmux n'a pas pu créer la session « $SESSION » : rien n'a été lancé."; exit 1
fi
LAUNCHED=1   # night.sh owns the staged auth now: it removes it at the end, whatever the way out
say ""
say "Nuit Gemini lancée dans tmux (session « $SESSION »). Vérifications de démarrage (jusqu'à 3 min)…"
started=""
for _ in $(seq 1 60); do
  sleep 3
  new=$(tail -c +"$(( off + 1 ))" "$logf" 2>/dev/null)
  if [[ "$new" == *"== loop start"* ]]; then started=yes; break; fi
  if ! session_exists; then started=no; break; fi
done
case "$started" in
  yes) say "Démarrage réussi : la boucle tourne avec agy ($MODEL${EFFORT:+ / $EFFORT})." ;;
  no) err "La nuit s'est arrêtée au démarrage :"
      printf '%s\n' "$new" | grep -E 'FAILED|fatal|another scripts/night.sh|cannot' | sed 's/^/  /' >&2
      err "Journal : $logf ; rapport : $INCOGNITA_LOGS/$NIGHT-report.md (identifiants agy retirés)."
      exit 1 ;;
  *) say "Les vérifications continuent (connexion agy dans le bac à sable, synchronisation) : suivez-les ci-dessous." ;;
esac
say ""
say "  Suivre :     tmux attach -t $SESSION      (se détacher : Ctrl-b puis d)"
say "  Journal :    tail -f $logf"
say "  Arrêter :    bash scripts/start-night-gemini.sh --stop   (ou Ctrl-C dans la session tmux) :"
say "               la tâche en cours est arrêtée, le rapport écrit, les identifiants retirés."
exit 0
