# Блоки: контракты для параллельной разработки (v2, 08.12)

Цепочка: статья → 1 разбиение → 2 обозначения → 3 поиск → 4 перевод → 5 проверка → 6 доказательство → 7 сборка.
Формат обмена: JSONL, одна запись на строку. Сквозные ID: `doc_id` → `step_id` → `attempt_id`. Пустая ссылка = ошибка сборки.
Каждый блок обязан: счётчики получено/принято/отброшено с причиной; не молчать о потерях; уметь отдать `abstain`.
Фикстуры: `blocks/contracts/fixtures/<блок>.in.jsonl` — вход блока, чтобы развивать его без соседей. Синтетические помечены.

| № | Блок | Вход | Выход | Мера качества | Сейчас |
|---|---|---|---|---|---|
| 1 | разбиение | {doc_id, text} | {step_id, doc_id, span:[start,end], text, kind: claim, derivation, definition, assumption} | границы и тип против ручной разметки | не начат |
| 2 | обозначения | шаги + текст статьи | {step_id, symbols:[{symbol, meaning, lean_type or null, defined_in_step}]} | доля нужных переменных с верным типом | не начат |
| 3 | поиск | {step_id, text, symbols} | {step_id, context:[{name,type,docstring,source,rank}]} | recall нужных определений | эмбеддер + граф 63,8% (библиотека) |
| 4 | перевод | {step_id, text, symbols, context} | {attempt_id, step_id, lean_type or null, tokens} | доля принятых блоком 5 | StepFun, 8–12 из 80 |
| 5 | проверка | {attempt_id, lean_type, reference_name or null} | {attempt_id, typechecks, errors, strict_equivalent: true/false/unknown, judge: same/different/unsure/none} | ложные приёмы на контролях | строгая: 0 порч; судья не откалиброван |
| 6 | доказательство | принятое утверждение + context | {step_id, status: proved, closed_by_library, unproven, proof or null} | доля proved без аксиом | не начат |
| 7 | сборка | все записи | отчёт: статус каждого шага + где потерян | нет шагов без статуса | схема blocks/p20 |

v2: без эталона (reference_name = null) в блок 6 идёт первая прошедшая проверку типов попытка, шаг помечается
meaning_checked=false; доказательства с проверенным и непроверенным смыслом считаются раздельно.

Статусы шага (из PLAN_PROVER.md): proved, closed_by_library, unproven, not_formalized, abstain, assumed_obvious.

## Окна (зоны): по зоне на каждый блок, каталоги в zones/README.md

## Правило изменения контракта
Меняет только главная сессия по записи в ZONE_LOG.md зоны; версия контракта растёт, фикстуры обновляются.
