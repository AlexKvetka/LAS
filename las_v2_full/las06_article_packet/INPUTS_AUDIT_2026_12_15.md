---
tags: [thesis, las, stepfun, audit, LAS-053, LAS-054]
date: 2026-12-15
status: local audit complete; external baseline blocked on decision/Lean check
---

# Аудит входов StepFun (LAS-06 / O4 / O5)

Связано: [[README]], [[b2_eval_agreement]], [[../../../collab/tickets/LAS-053|LAS-053]], [[../../../collab/tickets/LAS-054|LAS-054]].

## 1. Обучающие входы `stepfun_inputs_v1.jsonl` (LAS-054 / O4)

- Строк: **23**, уникальных ID: **23**, битых JSON нет. Все `sft_ready=false` (ожидают независимой смысловой сверки).
- Проверка ссылок на объявления PhysLib против замороженного дампа `decls_physlib_89365c8.jsonl.gz` (12 693 объявления):
  - Упоминаются два семейства определений: `QFT.QED.AnomalyCancellation.{Odd,Even}.Parameterization` и `Particles.BeyondTheStandardModel.TwoHDM.Potential`.
  - **Ни одно из этих объявлений не входит в замороженный дамп `89365c8`** (проверено полнотекстовым поиском по всему JSONL: есть только `FTheory.SU5.Quanta.*AnomalyCancellation*`, не QED). Следовательно, поисковый корпус B3 и обучающий пакет LAS-06 имеют непересекающееся покрытие модулей — это надо явно учитывать при постановке retrieval-экспериментов на train.
- Автоматическая проверка подтверждает формат и целостность ID, но не заменяет смысловую сверку 23 входов со статьями (O4).

## 2. Отложенные цели B2 `b2_stepfun_inputs_v0.jsonl` (LAS-053 / O5)

- Строк: **4** (2 на `1710.05145v2`, 2 на `1512.08033v1`), SHA-256 файла пересчитывается `build_b2_inputs.py`.
- У 3 из 4 целей (`b2_evan_k2`, `b2_evan_boost_z`, `b2_zpe_planewave`) `format_check = false`, у `b2_zpe_maxwell_hom` `format_check = true` только как у statement-only постановки (аналог D01, вне headline-метрики). Все 4 имеют `sft_ready = false`.
- Причина `format_check = false`: целевые формулы ещё не прогонялись через Lean-компилятор. Дополнительный риск: `PROMPT_PREFIX` даёт только `import Mathlib`, тогда как цель `b2_zpe_planewave` использует нотацию `×₃`, а `b2_zpe_maxwell_hom` — сумму по `EuclideanSpace.single`; без проверки компиляции неизвестно, достаточно ли одного импорта Mathlib.
- Внешний baseline-запрос к StepFun до проверки форматов целей и без разрешения на расход API-квоты не запускался.
