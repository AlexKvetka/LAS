# LAS-013: кэш Lean на Kaggle и дамп деклараций (2026-11-19)
Аккаунт `[kaggle-user-3]` (токен `api_token_[kaggle-user-1]_kaggle` из ~/.env; каталог `~/.kaggle_[kaggle-user-1]` авторизует [kaggle-user-2] - не использовать). PhysLib `6231fbba670fa335efaf285c327cf518cda59e40`, Lean v4.35.0.

## Кэш
Ядро `[kaggle-user-3]/lean-cache-build` (`build_kernel/body.py` + `common.py`, запуск `./push.py build_kernel build_out '(\.log|\.txt|\.json)$'`): elan, shallow fetch коммита, `lake exe cache get`, `lake build Physlib` (4846 задач), tar+gzip `root/.elan` и `tmp/work/physlib` (пути абсолютные: распаковка `tar -x -C /`).
Выход: `lean_cache.tar.gz`, 3 610 661 252 Б (3,61 ГБ), sha256 `c45176a503079cba723e46664da698e3fa7644908ffb72b09e31ed770042ddee`. Распаковано: ~/.elan 7,1 ГБ, .lake 4,4 ГБ. Время: cache get 175 с, build Potential 374 с, build Physlib 2074 с, архив 277 с (всего 2916 с). zstd на Kaggle нет.
Подключение: `"kernel_sources": ["[kaggle-user-3]/lean-cache-build"]` -> `/kaggle/input/notebooks/[kaggle-user-3]/lean-cache-build/lean_cache.tar.gz` (`common.restore()`). Проверка: sha256sum до распаковки; `lake build <модуль>` после - no-op.
Тёплый старт: см. `warm_start.md` (169 с против ~571 с).

## Дамп деклараций
Ядро `[kaggle-user-3]/lean-cache-dump` (`Dump.lean`: обход `env.constants` модулей Mathlib.*/Physlib.*, без внутренних/авто-деклараций; `lake env lean Dump.lean`, 1328 с + восстановление 163 с).
Поля: name, kind, module, file, line, type (pretty, ширина 200), docstring, type_deps, value_deps, is_theorem.
Итого **346 048** деклараций (0 ошибок), `decls.jsonl.gz` 100 983 442 Б, sha256 `fbccef6ffb1e3eea61e24c9767522b4b129f90a99a6c7ec38447cadbf5aa6e59`; line есть у 337 929, docstring у 96 480.
По видам (Mathlib / Physlib): theorem 263000 / 8985; def 45997 / 3160; instance 14586 / 510; constructor 5014 / 245; structure 3683 / 177; inductive 329 / 17; opaque 329 / 13; recursor 3 / 0. Подробно: `dump_stats.json`.
Полный дамп вне git: /tmp/claude-1000/-home-arapus-claude-2course-magistry/9a69f509-94f6-4739-97ec-2830125c1a16/scratchpad/dump/out/decls.jsonl.gz (повторно: `kaggle kernels output [kaggle-user-3]/lean-cache-dump`). Выборка: `sample_decls.jsonl` (по ~450 Physlib и Mathlib, ≤2 МБ).
Оговорки: корни `QuantumInfo`/`PhyslibAlpha` не входят в префиксы; `lemma` неотличим от `theorem` в ядре; kind=instance определяется по `isInstance`.
