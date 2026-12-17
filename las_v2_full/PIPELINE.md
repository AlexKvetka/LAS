---
tags: [thesis, las, pipeline, b7]
date: 2026-11-20
status: каркас v1 (LAS-045 = LAS-041 + каркас); модель не вызывалась
---

# PIPELINE: оркестратор B7 с контрактами этапов

Код: `tools/las_pipeline.py` (контракты, детерминированные этапы, прогон dev), `tools/las_verdict.py` (политика), `verdict_config.json` (пороги и списки). Тесты: `tools/test_las_pipeline.py`, `tools/test_las_verdict.py` (31 проходит).

## Схема потока
```
текст ─B1(внешний)→ шаги ─las_symbols (D)→ таблица символов + контекст шага + las_conventions (D)
   ─B2(внешний)→ {status, Lean-утверждение, marks}
   ─слой 1 до Lean (D): G1,G2,G3,G5,G6,G7, G4/G9/G10, las_exec (consistency, check_stmt)
   ─las_run build / g8-tasks (D) → задачи Lean ─харнесс (Kaggle, вне оркестратора)→ результаты
   ─B4(внешний): доказательство/отрицание ─ядро Lean→ proved|refuted|unproven
   ─слой 3 после Lean (D): G8-eval, las_direction.classify, проверка утверждений критика (внешний этап + точная проверка)
   ─las_verdict.decide (D)→ accept | reject | abstain + причины (коды ERROR_TAXONOMY) + warns
   ─las_metrics / las_report (D)
```
Слои 4 (два независимых перевода, `las_direction`) подключаются как ещё один вход `direction` в слои шага; сам запуск N-версий ещё не автоматизирован (LAS-040).

## Контракты (версия 1.0; `python3 tools/las_pipeline.py schema [--stage B2]`)
Конверт: `{stage, contract_version, payload}`. Схема проверяется мини-валидатором (type/required/properties/items/enum); несовпадение версии или схемы = этап не выполнен (`ContractError`), вердикт не ставится.

| Этап | Вход (payload) | Выход (payload) |
|---|---|---|
| B1 | `text`, `source_id?` | `steps:[{id, text, kind?, depends_on?}]` |
| B2 | `step{id,text}`, `pack`, `context` (las_symbols.context_for_step), `conventions` (las_conventions), `prior_steps?`, `repair_codes?` | `step_id`, `status` ∈ translated/not_formalized/imported_premise/assumed_obvious, `statement|null`, `assumptions?`, `marks?[{kind,text}]` (convention/added_hypothesis/ambiguity/missing_object/other), `note?` |
| B4 | `step_id`, `statement`, `header`, `previous_errors?` | `step_id`, `mode` ∈ prove/neg/give_up, `proof|null` |
| critic | `step{id,text}`, `statement` | `step_id`, `claims:[{kind: numeric_counterexample (assignment) | alternative_reading (alt_statement), why?}]` |

Критик не выдаёт мнений: числовой контрпример проверяется точной арифметикой (`verify_critic_claims`, посылки выполнены и заключение ложно); альтернативное прочтение превращается в пару для `las_direction` (решает Lean).

## Как заменить модель
1. Оркестратор пишет `D/B2.request.json` (`las_pipeline.py request --stage B2 --payload in.json --dir D`).
2. Любой исполнитель (Claude-сессия, малая модель по ADR-009, человек) читает запрос и пишет `D/B2.response.json` в конверте выше. Промпт и формат под конкретную модель лежат вне логики оркестратора.
3. `las_pipeline.py ingest --stage B2 --dir D` проверяет ответ; дальше работает только детерминированный код. Логика вердикта от модели не зависит (тест `test_model_swap_same_verdict`).
4. Цикл исправления: коды слоёв (`repair_codes`) в следующий запрос, лимит попыток задаёт вызывающий.

## Политика вердикта (`las_verdict.py`, пороги в `verdict_config.json`)
- accept: Lean proved со стандартными аксиомами И нет error-флагов слоёв 1-3 (G1,G2,G3,G5,G6; G8.degenerate; las_exec degenerate/contradictory/counterexample; direction cand_stronger; проверенный контрпример критика).
- reject: Lean доказал отрицание (стандартные аксиомы) и в переводе нет error G1-G3 (перевод ненадёжен - тогда abstain).
- abstain: всё остальное; код причины - ERROR_TAXONOMY (E не формализован, H не доказано, A/B синтаксис/тип, G пакет, C конвенция, M вырожденность, F смысл/контрпример, K нет результата Lean).
- G4/G7/G9/G10: warn, логируются в `warns`, не блокируют (ложные тревоги 29 %, `G9_G10_report.md`).
- «Не доказано» никогда не превращается в reject; reject по контрпримеру las_exec без Lean выключен (`exec_counterexample_rejects=false`).

## Прогон dev без модели (`las_pipeline.py replay textsynth2|rehearsal`, выход в `pipeline_replay/`)
Готовые переводы (RUN_report.md textsynth2, translations.json репетиции) считаются «выходом модели»; результат Lean = прежнее решение baseline (accept→proved, reject→refuted, прочие abstain→unproven/not_formalized); заново считаются только слои D.

textsynth2 (48 шагов, 24 неверных; las_metrics):

| | baseline | pipeline |
|---|---|---|
| найдено неверных (TPR) | 10/24 | 10/24 |
| ложно принято | 1/24 (T027) | 0/24 |
| ложные отказы | 0/24 | 0/24 |
| покрытие (accept+reject) | 22/48 | 21/48 |
| точность accept | 11/12 | 11/11 |

Единственное изменение: T027 accept → abstain (M, `exec.degenerate`). Причины abstain: E 12, H 14, M 1 (первая причина). Все 10 reject - опровержения Lean; новые слои ни одного дополнительного неверного шага не нашли (las_exec видит контрпримеры только на уже опровергнутых T001, T018, T035, T041). Рост обнаружения требует доказательств/опровержений B4, а не слоёв.

Репетиция (39 шагов, правды нет): accept 24 / abstain 15 до и после (reject 0); ни один accept не заблокирован. Пакет для guards взят из case2 textsynth2 (допущение: пакет репетиции не сохранён).

## Что подбиралось на этих данных (честно: подгонка под dev)
- exec degenerate блокирует accept: правило создано после T027 (EXEC_report), т.е. единственное «улучшение» на textsynth2 получено правилом, написанным под этот шаг. Это не независимое подтверждение.
- G3.usage_suspicious(error) блокирует accept и reject: добавлено из-за 7 ремонтов-переименований textsynth2; на этих данных не меняет решений (затронутые шаги и так abstain).
- G4/G9/G10 как warn: решение по доле ложных тревог 29 % из G9_G10_report (dev-tuned).
- Остальные пороги (reject-ненадёжность G1-G3, exec_counterexample_rejects=false, max_warns=null) выбраны заранее, на данных не срабатывали, т.е. не проверены.
Честная оценка: независимой проверки политики ещё нет; нужен тестовый набор и синтетика LAS-039 (kill rate по мутациям).

## Что не сделано
- Запуск Lean/Kaggle и B4 из оркестратора (только контракты и сборка задач `lean_tasks`); g8 и direction на dev не прогонялись (нужны результаты ядра).
- Автоматический цикл B2 с `repair_codes`, лимитами и кэшем (`las_cache`) - ключ кэша не подключён.
- N-версии (слой 4) и калибровка порогов на синтетике (LAS-039/040); пороги пока ручные.
- Контракт B1 не связан с `las_seglint`; валидатор схемы минимальный (нет pattern/min/max).
