---
type: experiment-report
experiment: LAS-040, слой 4 - N независимых переводов + доказанная эквивалентность между ними
date: 2026-11-20
code: tools/las_nversion.py, tools/test_las_nversion.py (8 тестов, pass); данные: las_v2/nversion/case1/ (pairs.json, run/, nversion.json)
checker: tools/las_run.py -> Kaggle [kaggle-user-3]/las-runner, один пакетный запуск, 84 задачи, 66/84 ok
status: dev, кейс 1 (hep-ph/0605184), 8 шагов, 4 переводчика; ⚠️ малая выборка
---

# N-версионная формализация

## Метод
Для шага с переводами от N>=2 источников строятся все попарные задачи (c2r, r2c) через `las_direction.direction_tasks`; шаг получает класс: all_equivalent (все пары доказаны в обе стороны) / ordered (есть пара сильнее-слабее) / diverge (есть пара с опровержением обеих сторон; опровержения не запускались, поэтому 0 по построению) / unknown (иначе). Правило вердикта: accept допустим только при all_equivalent; ordered/diverge -> abstain `nversion.disagree`; unknown -> abstain `nversion.unknown` (отдельный код: «не доказано» != «расходятся»). Режим с одной ссылкой-эталоном реализован (`reference=`), здесь не использовался. «Верность» = метка equivalent относительно эталона из `direction/case1/direction.json`; unknown (не тайпчекается) считается неверным.

## Результат (42 пары, 8 шагов; atf без D01 (пусто) и D03 (sorry))
Метки пар: equivalent 28/42, cand_weaker 8/42, cand_stronger 2/42, unknown 4/42 (все 4 - пары со stepfun D01/D03, не тайпчекается), incomparable 0/42.

| класс шага | шагов | шаги |
|---|---|---|
| all_equivalent (accept_ok) | 3/8 | S02, S06a, S13 |
| ordered (abstain) | 3/8 | S06_nec_C, S06b, S08 |
| unknown (abstain) | 2/8 | D01, D03 |

- Доля шагов с согласием: 3/8 = 0.38 (CP 95%: 0.09-0.76).
- Согласие => все переводы верны: 3/3 (CP 0.29-1.00).
- При воздержании хотя бы один перевод неверен: 5/5 (CP 0.48-1.00); recall расхождения как индикатора ошибки: 5/5 (шагов с ошибкой 5 из 8). Воздержаний «зря» (все верны): 0.
- На уровне пар: equivalent => оба верны 27/28 (0.96, CP 0.82-1.00); не-equivalent пара содержит ошибку 14/14; recall пары как детектора ошибки 14/15 (0.93).

## Оговорки (тезис -> доказательство)
1. Тезис «расхождение сигнализирует ошибку» подтверждён на шаге: 5/5, но n=8, интервалы широкие.
2. Тезис «согласие пары гарантирует верность» опровергнут: S06b - sonnet и haiku эквивалентны друг другу (оба потеряли ‖k‖²<=1, оба cand_stronger к эталону), т.е. коррелированная ошибка даёт согласие. Шаг сигнализирован только благодаря atf/stepfun; для пары sonnet+haiku это был бы пропуск. Один из 28 equivalent-пар (27/28).
3. 4 переводчика из одного семейства/похожих промптов (sonnet и haiku - одно семейство): независимость ошибок не обеспечена, оценка precision оптимистична. Верность оценивается по эталону, который сам не абсолютная истина (S08_suf в статье ложен).
4. Часть расхождений - артефакт stepfun (`↔` вместо `→`), а не «смысловое» расхождение; unknown на D01/D03 - из-за нетайпчека.
5. 18/84 задач не доказаны (все с участием stepfun или cand_weaker-направлений); «не доказано» != «неверно».
6. Не коммитилось; SEALED_*, ~/.las_private не читались.

## Воспроизведение
`python3 tools/las_nversion.py tasks --candidates e2/candidates_{sonnet,haiku,atf,stepfun}.json --out nversion/case1/translations.json --pairs-out nversion/case1/pairs.json`; `las_run.py build ... --expect 84`, push --detach, fetch --wait; `las_nversion.py classify --results run/out/results.json --pairs pairs.json --truth direction/case1/direction.json`.
