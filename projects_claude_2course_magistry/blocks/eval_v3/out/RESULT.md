# ZT-20261209182546-63977a — результат (retry 2/3)

## Что сделано
- blocks/eval_v3/: design.py, contexts.py (empty/gold/vars), build.py (шарды p47, batch=1),
  collect.py (аналог p47/collect со счётчиками), stats.py (бутстрэп по модулям,
  журнал полезности, paired vs empty), triviality.py, repeat_p31.py, test_eval_v3.py, README.md.
- Шарды: shards/shards/e3-{empty,vars}-1of1 + manifest.json (168+78 ответов, E2=504 с gold).

## Приёмка
1. pytest на фикстуре: 9 passed (tmp_path, поддельный P50-пакет, свои ответы/lean/strict).
2. repeat_p31.py: P31-empty воспроизвёл 8/80 через ядро статистики eval_v3 (seeds заморожены P31).
3. E0-контракт документирован (README §E0): эталон->84/84, чужой->0/84, проверка на Kaggle CPU
   (контроли p49/e0_controls_local.json ставятся впереди strict-батча); локально не пере-проверяется.
4. Счётчики received/accepted/discarded/omitted на каждом шаге; collect/summarize падают при потерях.
5. vars читает P50 (tasks.json + шарды plain/vars через plan.json): 39/84, omissions перечислены
   (45 задач вне P50 + 1 без переменных после анти-утечек: p49:diagPhase_zero).

## Решения/риски
- gold — pluggable (gold_contexts.json), без файла запрос gold падает явно (не тихий fallback).
- Флаг тривиальности без дерева Physlib = null + счётчик unknown_no_source.
- vars покрывает 39/84 — следствие замороженного P50; увеличение покрытия = отдельная задача P50+.
- paired_vs_empty бутстрэп: ресемплинг пар разностей, seed 43.

## Follow-ups
- E1/T3: положить gold_contexts.json -> python3 build.py --variants gold.
- После прогона Kaggle: collect.py <results> -> prepare strict-батч с контролями E0 -> stats.py.
