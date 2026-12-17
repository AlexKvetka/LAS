#!/usr/bin/env bash
# Следит за пятью шардами P45: выходит при первой ошибке, по готовности всех или через ~9 ч.
cd "$(dirname "$0")"; unset KAGGLE_CONFIG_DIR; K=~/.venvs/kaggle-cli/bin/kaggle
tk(){ sed -nE "s/^(export )?api_token_${1}_kaggle=[\"']?([^\"' ]+).*/\2/p" ~/.env | head -1; }
kg(){ local a=$1; shift; if [ "$a" = [kaggle-user-2] ]; then env -u KAGGLE_API_TOKEN "$K" "$@"; else KAGGLE_API_TOKEN="$(tk $a)" "$K" "$@"; fi; }
LIST="[email-user]:[kaggle-user-4]/p45-header korol2000bc:korol2000bc/p45-gold-header [kaggle-user-2]:[kaggle-user-2]/p45-gold-body [kaggle-user-1]:[kaggle-user-3]/p45-gold-usage [kaggle-user-1]:[kaggle-user-3]/p45-gold-all"
for i in $(seq 1 540); do
  left=0
  for it in $LIST; do a=${it%%:*}; k=${it#*:}; d=shards_out/${k##*/}
    [ -e "$d/.done" ] && continue
    s=$(export -f tk kg 2>/dev/null; kg $a kernels status $k 2>&1 | grep -oE 'KernelWorkerStatus\.[A-Z_]+' | tail -1)
    case "$s" in
      *COMPLETE|*ERROR|*CANCEL*) mkdir -p $d; kg $a kernels output $k -p $d >/dev/null 2>&1; touch $d/.done
         echo "$k $s $(date +%H:%M) ответов: $(wc -l < $d/answers.jsonl 2>/dev/null || echo 0)"
         case "$s" in *COMPLETE) ;; *) exit 0;; esac;;
      *) left=$((left+1));;
    esac
  done
  [ $left -eq 0 ] && { echo "все шарды обработаны $(date +%H:%M)"; exit 0; }
  sleep 60
done
echo "время ожидания вышло $(date +%H:%M)"
