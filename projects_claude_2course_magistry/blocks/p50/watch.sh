#!/usr/bin/env bash
# Следит за 8 шардами P50 (plain/vars x 1..4of4): выходит при первой ошибке, по готовности всех или через ~9 ч.
# Отправлено kimi-продолжением 09.12: vars-1of4 v2 (ретрай после HF-флака), остальные 2..4of4.
cd "$(dirname "$0")"; unset KAGGLE_CONFIG_DIR; K=~/.venvs/kaggle-cli/bin/kaggle
tk(){ sed -nE "s/^(export )?api_token_${1}_kaggle=[\"']?([^\"' ]+).*/\2/p" ~/.env | head -1; }
kg(){ local a=$1; shift; if [ "$a" = [kaggle-user-2] ]; then env -u KAGGLE_API_TOKEN "$K" "$@"; else KAGGLE_API_TOKEN="$(tk $a)" "$K" "$@"; fi; }
LIST="[email-user]:[kaggle-user-4]/p50-vars-1of4 [email-user]:[kaggle-user-4]/p50-plain-1of4 korol2000bc:korol2000bc/p50-plain-2of4 korol2000bc:korol2000bc/p50-vars-2of4 [kaggle-user-2]:[kaggle-user-2]/p50-plain-3of4 [kaggle-user-2]:[kaggle-user-2]/p50-vars-3of4 [kaggle-user-1]:[kaggle-user-3]/p50-plain-4of4 [kaggle-user-1]:[kaggle-user-3]/p50-vars-4of4"
for i in $(seq 1 540); do
  left=0
  for it in $LIST; do a=${it%%:*}; k=${it#*:}; d=shards_out/${k##*/}
    [ -e "$d/.done" ] && continue
    s=$(kg $a kernels status $k 2>&1 | grep -oE 'KernelWorkerStatus\.[A-Z_]+' | tail -1)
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
