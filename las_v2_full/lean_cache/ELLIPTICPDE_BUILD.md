# LAS-018: сборка EllipticPdes на Kaggle (2026-11-19)
Ядро `[kaggle-user-3]/ellipticpde-build` (`ellipticpde_kernel/body.py` + `common.py`; запуск `./push.py ellipticpde_kernel ellipticpde_out '(\.log|\.txt|\.json)$'`; имя ядра добавлено в список push.py). Репозиторий: https://github.com/alejandro-soto-franco/EllipticPDE, коммит d25bc25df4289edc13cb4fa6b79a7d88cbe5b12b, пакет в подкаталоге `lean/` (lakefile.toml, библиотека `EllipticPdes`, Lean v4.35.0).

## Совпадение Mathlib
Да. `lake-manifest.json` EllipticPDE/lean и PhysLib (6231fbb): для всех 9 пакетов (mathlib, batteries, aesop, plausible, Qq, proofwidgets, importGraph, LeanSearchClient, Cli) совпадают rev, url, inputRev; тулчейн одинаков (v4.35.0). Проверено локально и повторно в ядре (`manifest_diff: {}`).
Использование: после `restore()` кэша клонируется EllipticPDE (shallow), `lean/.lake/packages` — симлинк на `/tmp/work/physlib/.lake/packages`; `lake exe cache get` (25 с, no-op), затем `lake build EllipticPdes`. Mathlib не пересобирался.

## Результаты
- Время: восстановление кэша 165 с, cache get 25 с, `lake build EllipticPdes` 1312 с (21,9 мин), всего скрипт 1562 с; цикл push 1709 с. Повторный build — no-op (rc 0).
- Вывод: `ellipticpde_pkg.tar.gz` 93 307 204 Б (93 МБ), sha256 `6b093579288497a180897291edd32756233b857cc4590716fb312ee358ce4a10`; внутри `tmp/work/ellipticpde` (репозиторий + `lean/.lake/build` 554 МБ), без packages. Лимит вывода не проблема.
- Самотест: `import EllipticPdes` + `example : (1:ℕ)+1=2 := rfl` через `lake env lean` — rc 0.

## Для будущих kernel_sources
`"kernel_sources": ["[kaggle-user-3]/lean-cache-build", "[kaggle-user-3]/ellipticpde-build"]`. Распаковка (оба архива, абсолютные пути): `restore()` из common.py, затем
`tar -xzf /kaggle/input/notebooks/[kaggle-user-3]/ellipticpde-build/ellipticpde_pkg.tar.gz -C /`
`ln -s /tmp/work/physlib/.lake/packages /tmp/work/ellipticpde/lean/.lake/packages`
Проверка: `cd /tmp/work/ellipticpde/lean && lake build EllipticPdes` (no-op), кандидаты: `lake env lean cand.lean` с `import EllipticPdes`.
Заметка: Mathlib-пакеты общие с PhysLib, поэтому нужны оба ядра; Challenge/Solution/AxiomAudit не собирались (только defaultTarget EllipticPdes).

## Не сделано / оговорки
- Архивный путь проверен только как логика (повторная распаковка в чистом контейнере не тестировалась).
- Разметку (gold_*, ref_statements) не открывали; formalization.yaml репозитория не читал.
