#!/bin/bash
# Launches the campaign of sec:examples: 4 workers at nice 10, one numpy thread each; waits for all of them.
# Usage (inside a tmux session):  bash run_campaign.sh
cd "$(dirname "$0")"
mkdir -p ../out
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
date +"start %F %T" > ../out/campaign_time.txt
for w in 0 1 2 3; do
  nice -n 10 python3 campaign.py --worker $w --nworkers 4 > ../out/log_w$w.txt 2>&1 &
done
wait
date +"end %F %T" >> ../out/campaign_time.txt
