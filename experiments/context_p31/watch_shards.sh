#!/usr/bin/env bash
# Следит за шестью шардами P31. Выходит: при первой ошибке, когда готовы все, или через ~9 ч.
cd "$(dirname "$0")"; unset KAGGLE_CONFIG_DIR; K=~/.venvs/kaggle-cli/bin/kaggle
tk(){ sed -nE "s/^(export )?api_token_${1}_kaggle=[\"']?([^\"' ]+).*/\2/p" ~/.env | head -1; }
LIST="korol2000bc:korol2000bc/p31-empty korol2000bc:korol2000bc/p31-gold roskcover:coverrosk/p31-pipe-bm25 roskcover:coverrosk/p31-pipe-emb [kaggle-user-1]:[kaggle-user-3]/p31-bm25 [kaggle-user-1]:[kaggle-user-3]/p31-gold10"
for i in $(seq 1 540); do
  left=0
  for it in $LIST; do a=${it%%:*}; k=${it#*:}; d=shards_out/${k##*/}
    [ -e "$d/.done" ] && continue
    s=$(KAGGLE_API_TOKEN="$(tk $a)" timeout 60 $K kernels status $k 2>&1 | grep -oE 'KernelWorkerStatus\.[A-Z_]+' | tail -1)
    case "$s" in
      *COMPLETE|*ERROR|*CANCEL*) mkdir -p $d; KAGGLE_API_TOKEN="$(tk $a)" timeout 900 $K kernels output $k -p $d >/dev/null 2>&1; touch $d/.done
         echo "$k $s $(date +%H:%M) ответов: $(wc -l < $d/answers.jsonl 2>/dev/null || echo 0)"
         case "$s" in *COMPLETE) ;; *) exit 0;; esac;;
      *) left=$((left+1));;
    esac
  done
  [ $left -eq 0 ] && { echo "все шарды обработаны $(date +%H:%M)"; exit 0; }
  sleep 60
done
echo "время ожидания вышло $(date +%H:%M)"
