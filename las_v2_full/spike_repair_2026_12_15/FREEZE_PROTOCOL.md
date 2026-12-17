# FREEZE_PROTOCOL — эксперимент Дня 3–4 (best_of_n vs feedback_loop)

По LAS-064 условие 1: до генерации заморозить задачи, разбиение, модель,
настройки, лимит токенов и Lean-время. Поля, помеченные [ОЖИДАЕТ РЕШЕНИЯ],
заполняются только после явного разрешения пользователя на платные вызовы.

## Заморожено (2026-12-15)

| Пункт | Значение |
|---|---|
| Eval-набор spike | `spike_repair_2026_12_15` eval-семейства C/D, 32 BAD-цели; oracle = run3/out/results.json |
| Eval-набор реальных ошибок | `b2_error_corpus_2026_12_15/repair_eval_targets.json` (44 цели; verify = Kaggle-прогон) |
| sha256 наборов | corpus: 1646b450… (corpus.sha256); targets: repair_eval_targets.sha256 |
| Режимы | best_of_n (n=max_calls) и feedback_loop, max_calls одинаковый (default 2) |
| Промпт | `las_repair_loop.default_prompt_builder` (без изменений после заморозки) |
| Траектория | prompt, draft, ok, error, cost на попытку — JSONL append-only |
| Метрики | ok-Rate по режимам, used calls, стоимость (tokens×прайс модели), семантическая верность statement отдельно |
| Скрипт | `run_real_experiment.py` (scripted-smoke пройден: 3 цели, 18.12.2026 ночь) |

## Заморожено (2026-12-15, дополнение — решение пользователя)

- Модель prover: **k3 self-prover** (Kimi Code, сессия a4caa7a1; агент сам пишет draft-ы)
- Endpoint/API: нет (in-session)
- Бюджет: max_calls = 2 на цель, ОДИНАКОВЫЙ у best_of_n (n=2) и feedback_loop
- Набор: repair_eval_targets.json, подвыборка 12 целей (seed 20261215, фикс. ниже)
- Контаминация: k3 не автор этих proof → чистый прогон; spike-набор сознательно НЕ используется (авторство k3)
- Verify: Kaggle-пакет после сбора draft-ов (las_run, CPU, бесплатно)
- Дата заморозки: 2026-12-15 (ночь)

## Порядок запуска (после заполнения)

1. `python3 run_real_experiment.py --kind openai --max-calls N --trajectory trajectory_real.jsonl`
2. Для реальных целей собрать уникальные прошедшие/упавшие draft-ы в пакет
   las_run и прогнать на Kaggle (verify «unknown draft»).
3. Свести: ok-rate, стоимость, уникальные первопричины — в таблицу LAS-064.
