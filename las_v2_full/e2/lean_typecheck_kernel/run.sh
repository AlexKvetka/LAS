#!/bin/bash
# usage: ./run.sh  (uses candidates.json in this dir; ONE blocking wait, no busy-poll; one run at a time on apostalfales)
set -e; H="$(cd "$(dirname "$0")" && pwd)"
export KAGGLE_API_TOKEN="$(cat ~/.kaggle_postfales/access_token)"
python3 ~/.claude/skills/kaggle-remote-worker/scripts/kaggle_run.py --dir "$H" --pull-to "$H/out" --poll-interval 120 --timeout 5400 --note "LAS E2 lean typecheck"
unset KAGGLE_API_TOKEN
