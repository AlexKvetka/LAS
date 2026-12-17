# eval_v3 — харнесс оценки v3 (E2/E3)

Харнесс оценки ответов StepFun/Codex по вариантам контекста для 84 задач
P49-main. Тикет: ZT-20261209182546-63977a (PLAN_TRAINING_OPUS §5, T2).
Писать — только сюда (`blocks/eval_v3/`); соседние блоки читаются read-only.

## Варианты контекста

| Вариант | Источник | Покрытие 84 задач |
|---|---|---|
| `empty` | docstring задачи (семантика рукава empty P31) | 84/84 |
| `vars` | замороженный пакет P50: `p50/out/tasks.json` + шарды plain/vars (acceptance 5) | 39/84 (счётчик `omitted`, не тихо) |
| `gold` | `gold_contexts.json` в этом каталоге; материализуется линией E1/T3, до тех пор запрос gold — явная ошибка | — |

Почему vars покрывает 39: P50 отобрал 40 задач, у одной (`p49:diagPhase_zero`)
после фильтрации утечек не осталось переменных — строка учтена в
`discarded_rows` с причиной. Все omissions видны в `out/context_counters.json`.

## Команды

```bash
cd blocks/eval_v3

# 1. Сборка шардов генерации (p47-формат, batch=1). Gold добавляется,
#    когда главная зона положит gold_contexts.json:
python3 build.py                       # все варианты, parts=1
python3 build.py --variants empty vars --parts 4   # дробнее для Kaggle

# 2. После прогона шардов на Kaggle (каталог с <slug>/answers.jsonl):
python3 collect.py <results_dir>       # -> out/answers/e3-<variant>/answers.jsonl

# 3. Подготовка Lean/P28 пакетов — как в p31/p45 (prepare) через p11.build_batch
#    + p11.write_checker_package / p28 runtime; результаты кладутся на Kaggle CPU.

# 4. Статистика: счётчики, бутстрэп по модулям, журнал полезности:
python3 stats.py --lean <results.json> --strict <summary.json> [--physlib <repo>]
#    -> out/table.json, out/table.md, out/journal.jsonl

# Проверки:
python3 -m pytest test_eval_v3.py -q   # фикстурные тесты
python3 repeat_p31.py                  # повтор P31-empty через ядро статистики
```

## E0-контракт вызова (acceptance 3)

Контроли E0 для 84 задач уже собраны: `blocks/p49/e0_controls_local.json`
(168 строк = 84 `:same` + 84 `:other`, вердикты локального прогона Lean).

Контракт:

- **Эталон как ответ (`:same`) → 84/84.** Каждый контроль подставляет
  эталонную теорему вместо ответа модели; strict-проверка обязана вернуть
  `эквивалентно` для всех 84. Это проверяется на Kaggle CPU (Lean окружение с
  кешем ревизии `physlib_commit` из пакета), не локально.
- **Чужой эталон (`:other`) → 0/84.** Соседняя по пулу теорема как ответ не
  должна быть принята ни разу; любой `эквивалентно` среди `:other` — ложный
  приём и стоп всей оценке (аналог `false_accepts` в p31/evaluate.py).

Использование в eval_v3: strict-батч готовится как в p31/p45 — строки контролей
E0 ставятся впереди строк ответов е3 (как p28/controls.jsonl в P31), verdict
контролей проверяется до подсчёта метрик. Проверка запускается на Kaggle CPU
после `collect.py`, до `stats.py --strict`; локально контракт не пере-проверяется
(Lean-окружение не привязано к этой машине).

## Журнал полезности (`out/journal.jsonl`)

Поля на попытку: `attempt_id`, `task_id`, `module`, `variant`, `round`,
`attempt`, `context_ids` (имена записей контекста + Variable-декларации),
`accepted`, `strict`, `first_error` (первая ошибка Lean дословно),
`first_error_category` (категория `p11.parse_error`), `trivial_reference`
(см. ниже), `input_tokens`, `output_tokens`.

## Флаг тривиальности

`triviality.py`: сканирует корень Physlib (`--physlib`), флаг = истина, если
доказательство эталона закрывается одним `by simp`/`by trivial` (возможны
аргументы в `[...]` и `using`) и у декларации нет явных гипотез-биндеров.
Эвристика консервативна (`(n : ℕ)` считается гипотезой). Без дерева исходников
флаг `null` и считается в `triviality.unknown_no_source` — пропуск всегда виден.

## Счётчики и отсутствие тихих потерь (acceptance 4)

- `build.py` печатает и кладёт в `out/context_counters.json`:
  `received / accepted / discarded / omitted` по вариантам (omitted — списком id).
- `collect.py` падает при любом несовпадении: missing shard, дубликат id,
  неверный `prompt_id`, missing answers; печатает `planned/merged/received/discarded`.
- `stats.py` падает, если answers не покрывают план; `discarded_by_reason`
  и `discarded_first_error` разложены по причинам.

## Бутстрэп

Единица ресемплинга — **модуль** (`module` из tasks_v2_main.jsonl): метрики
усредняются по задачам внутри модуля, модули ресемплируются с возвратом,
10000 повторов, seed фиксирован (42, paired — 43). Воспроизводимость: те же
данные → те же интервалы.

## Acceptance — статус

1. `pytest test_eval_v3.py` — 9 passed (фикстура в tmp_path, свои P50-пакет,
   план, ответы, lean/strict результаты).
2. `python3 repeat_p31.py` — повтор P31-empty через ядро статистики:
   `accepted/lean_checked = 8/80`, seeds заморожены в шардах P31.
3. E0-контракт — этот раздел; проверка 84/84 и 0/84 выполняется на Kaggle CPU
   после сборки strict-батча (строки контролей E0 впереди ответов).
4. Счётчики — на каждом шаге, см. выше; падение при несовпадении вместо потери.
5. `vars` читает P50: `contexts.vars_contexts()` читает `p50/out/tasks.json`
   (через plan.json/manifest и шард-пayloads), подтверждено тестом
   `test_vars_contexts_from_p50`.
