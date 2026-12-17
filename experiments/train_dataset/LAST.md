# LAST (11.12, kimi, вместо Codex — квота исчерпана до 12.12 17:47)

- Собран `train.jsonl` (mode 600): 1 274 строк = 637 PhysLib (train-модули, из 1 453 получено) + 637 Mathlib 1:1; режимы контекста 637 bm25 / 637 empty (рецепт в README до сборки).
- Правила P49, дедуп по описанию и type_key; `python3 test_leakage.py` → OK: 0 утечек против P49 main+rejected, dev_names, 201 held-out модуля; промпт не содержит эталон.
- Контекст bm25: p27.mask + p38 BM25 топ-20 + граф, ≤12k знаков; цель и алиасы вырезаны по имени и типу (4 найденные утечки закрыты).
- Счётчики: `report_counters.json`; пересборка: `python3 build_train.py` (~3,5 мин), проверка: `python3 test_leakage.py`.
- Принято после квотного падения Codex; сессия подхвачена из кэша kimi (cache-handoff).
