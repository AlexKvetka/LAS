# T6 — train.jsonl для QLoRA-пилота (зона 4_translate)

Рецепт зафиксирован ДО сборки (обязательное требование TASK.md). Сборку выполняет
`build_train.py`; утечки проверяет `test_leakage.py`.

## Версия и источники

- PhysLib для разметки: `6231fbba670fa335efaf285c327cf518cda59e40` (как P50).
- Пары: `datasets/las-pairs-docstring/pairs_docstring.jsonl` (поле описания — `nl`).
- Сплиты модулей: `../p30/splits.json`; обучение СТРОГО по `train` (414 модулей Physlib).
- Формат промпта: `stepfun.kernel_template.build_prompt` (system+user), как в P49
  (`p49/prepare_e1.py`, коллектор `Messages`); цель строки — эталонный `lean_type`.
- Mathlib-источник: тот же pairs_docstring.jsonl (`library == "Mathlib"`), подмешка ~1:1
  к принятым PhysLib-теоремам; источник найден, сборка Mathlib выполняется.

## Рецепт отбора (одинаково для PhysLib и Mathlib)

1. Только `kind == "theorem"`. PhysLib: `module ∈ splits.train`. Mathlib: все модули.
2. Правила качества P49 по аналогии (`../p49/rules.py`): uninformative,
   declaration_reference, compound_lean_name, short_description (<8 слов прозы),
   no_assertion, long_type (>600 символов). Счётчики отказов с первой причиной.
3. Блок-лист утечек: имена, нормализованные описания (casefold) и `type_key` типов из
   `../p49/tasks_v2_main.jsonl` (validation 84) и `../p49/rejected.jsonl`, плюс
   `dev_names` из splits, плюс все модули dev/test/validation (исключены ещё на шаге 1
   для PhysLib). Попадание = отказ `dev_task`.
4. Дедупликация: внутри train по нормализованному описанию (`" ".join(text.split())`)
   и по `type_key(lean_type)` (`near_duplicate`); тип-ключ нормализует имена биндеров
   и номера вселенных, как в `../p49/build.py`.

## Режимы контекста D (фиксированный рецепт)

- Ровно 50% строк — `empty` (контекст пустой), 50% — `bm25`. Назначение детерминировано:
  сортировка по `(library, module, name)`, случайная половина `random.Random(0)`.
- Контекст `bm25`: запрос = `p27.mask(nl)` (маскирование обратных кавычек/inline-кода
  как в P27), поиск `p38` pipeline, режим `bm25`, топ-20, однопереходный добор
  зависимостей из графа Lean, лимит 12 000 знаков.
- Целевая теорема исключается по полному имени пайплайном (`target_theorem`) и
  дополнительно по короткому имени-алиасу на нашей стороне; её тип и описание в
  контекст не входят.

## Выход

- `train.jsonl` (mode 600): строки `{id, library, module, name, context_mode, context_size, messages, target}`.
- `report_counters.json`: получено/принято/отклонено по причинам и библиотекам, доли режимов.
- `test_leakage.py`: 0 совпадений имён/описаний/типов с dev/validation/test и внутри train.
- `LAST.md`: краткая сводка.

## Прогон утечек

```
python3 test_leakage.py
```

## Итог прогона (11.12)

PhysLib: получено 1 453 → принято 637 (отказано: declaration_reference 362, short_description 212,
no_assertion 143, compound_lean_name 95, duplicate_description 3, dev_task 1).
Mathlib: получено 31 424 → принято 12 109, обрезано до 637 (1:1); near_duplicate 10, прочие причины в report_counters.json.
Итого 1 274 строки; режимы 637 bm25 / 637 empty.
`test_leakage.py`: OK — 0 совпадений имён/описаний/типов с dev/validation/test, промпт не содержит эталон.
Сборку выполнял kimi 11.12 взамен Codex (квота Codex до 12.12 17:47).
