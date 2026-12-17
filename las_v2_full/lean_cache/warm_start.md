# Тёплый старт E2 (LAS-013, этап В), 2026-11-19
Ядро `apostalfales/lean-cache-warm` с `kernel_sources: ["apostalfales/lean-cache-build"]` (вывод монтируется в `/kaggle/input/notebooks/apostalfales/lean-cache-build/`; способ работает).
Самотест `e2/selftest_candidates.json`: 8/10 elaborate, как и ожидалось (идентично холодному).

| этап | холодный (selftest, лог) | тёплый |
|---|---|---|
| elan + clone | ~6 с | (в архиве) |
| cache get | 176 с | - |
| lake build Potential | 362 с | 6 с (no-op) |
| распаковка кэша | - | 123 с |
| 10 кандидатов | ~26 с | 39 с |
| итого скрипта | ~571 с | **169 с** |
Полный старт E2 (с очередью/холодным стартом контейнера, замер координатора) 14-29 мин; сам вклад сборки -400 с, тёплый вариант ~3 мин на скрипт.

Кэш: `lean_cache.tar.gz` 3,61 ГБ (gzip -1; zstd на Kaggle нет), sha256 c45176a503079cba723e46664da698e3fa7644908ffb72b09e31ed770042ddee. Включает ~/.elan (7,1 ГБ) + /tmp/work/physlib/.lake (4,4 ГБ), весь `lake build Physlib` (4846 задач, 2074 с при построении кэша).
Ограничение: распаковка 123 с доминирует; можно ускорить, ужав архив только до нужных модулей. Кэш привязан к пути /tmp/work/physlib и к коммиту 6231fbba670fa335efaf285c327cf518cda59e40.
