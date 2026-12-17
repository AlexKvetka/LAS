---
type: experiment-report
experiment: направление перевода относительно эталона (B2): cand→ref и ref→cand
date: 2026-11-20
code: tools/las_direction.py, tools/test_las_direction.py (13 тестов, без Lean, pass); генератор и данные: las_v2/direction/
checker: tools/las_run.py -> Kaggle [kaggle-user-3]/las-runner, 2 запуска (case1, case2); smoke раннера завершён до запусков
status: dev, n=30 пар (кейс 1) + 6 пар (кейс 2); один кейс статьи на каждый ⚠️
---

# Направление перевода относительно эталона

## Метод
Для пары (cand, ref) две задачи prove: `(cand) → (ref)` (c2r) и `(ref) → (cand)` (r2c), портфель `intro h; first | exact h | simpa using h | aesop | (obtain ⟨c,hc⟩ := h; aesop) | …`. Метки: **equivalent** (обе доказаны), **cand_stronger** (доказано c2r, не r2c: перевод сильнее/вырожденнее эталона), **cand_weaker** (доказано r2c, не c2r), **unknown** (не доказано ничего), **incomparable** (не доказано ничего И обе импликации опровергнуты явным доказательством `¬`). У каждого направления свой флаг proved и (если запускалась задача опровержения) refuted. «Не доказано» не равно «неверно»: метка cand_stronger/weaker без refuted означает лишь «не доказано обратное» (`strict` = true только при доказанном опровержении).

## Кейс 1 (hep-ph/0605184, TwoHDM): 30 пар, те же кандидаты, что в equiv-прогоне
(sonnet 8, haiku 8, atf 7 (D01 пусто, D03 содержит `sorry` — исключены), stepfun 8; в equiv-отчёте было 28 пар — без двух stepfun-пар, не прошедших тайпчек; здесь они включены и дают unknown.) Результат: `direction/case1/direction.json`, 52/60 задач успешны.

| метка | доля | CI Клоппера–Пирсона 95% |
|---|---|---|
| equivalent | 24/30 | 0.61–0.92 |
| cand_stronger | 4/30 | 0.04–0.31 |
| cand_weaker | 0/30 | 0.00–0.12 |
| incomparable | 0/30 | 0.00–0.12 |
| unknown | 2/30 | 0.01–0.22 |

c2r доказано 28/30, r2c — 24/30. Все 24 equivalent совпали с прежним 24/28 (то же множество пар); ровно 4 «неэквивалентные» из прежних 28 оказались **cand_stronger**:

| id | направление | cand→ref | ref→cand | интерпретация |
|---|---|---|---|---|
| sonnet_S06b_nec_J2 | cand_stronger | proved | not_proved | потеряно условие ‖k‖²≤1: утверждение для всех k сильнее эталона |
| haiku_S06b_nec_J2 | cand_stronger | proved | not_proved | то же (дефект входа) |
| stepfun_S06_nec_C | cand_stronger | proved | not_proved | записано `↔` вместо `→` |
| stepfun_S08_suf | cand_stronger | proved | not_proved | то же (`↔` вместо `→`) |
| stepfun_D01_stable, stepfun_D03_J | unknown | not_proved | not_proved | кандидат не проходит тайпчек (ошибки Lean в errors/), это не «неверно по смыслу», а нет осмысленной формулировки |

cand_weaker: 0. Остальные 24 пары — equivalent в обе стороны.

## Кейс 2 (Lohitsiri–Tong, D01–D03), pointwise по S (общие binders, cand/ref — тела условий)
Результат: `direction/case2/direction.json`.

| id | направление | cand→ref | ref→cand | refuted c2r / r2c |
|---|---|---|---|---|
| D01_sgn, D02_sgn, D03_sgn (знаковая конвенция u=−U…) | equivalent | proved | proved | не запускалось |
| D01_lit, D02_lit, D03_lit (наивно u=U) | unknown | not_proved | not_proved | refutation-задачи упали (см. ниже) |

Наивные переводы НЕ доказаны ни в одну сторону — согласуется с «неэквивалентно» (и с прежним N01/N02), но в этом прогоне **не подтверждено опровержением**: мои 6 neg-задач упали из-за ошибки во вспомогательной лемме существования заряда (`hex`, упрощение `toSpeciesEquiv.symm`; в рабочей версии E2E-1 run2/3 она записана иначе). Исправление внесено в генератор (`make_pairs_dev.py`, `case2/pairs_v2.json`, собрано `case2/run_v2`, 18 задач, НЕ запущено: лимит 2 запуска исчерпан). После запуска D0x_lit ожидаются как incomparable (контрпримеры подобраны вручную: обе импликации ложны). До этого статус D0x_lit — только unknown.

## Сравнение с прежней эквивалентностью
- Направление разделяет «неэквивалентно» на подклассы: 4 из 4 проверяемых неэквивалентных пар кейса 1 — cand_stronger (риск вырожденности/лишней общности), weaker не встретилось (потеря содержания в этих данных не наблюдалась).
- Идентичность множества equivalent с equiv-критерием (24) подтверждает согласованность; новый критерий добавляет различение сильнее/слабее.

## Оговорки
1. unknown и cand_stronger/weaker без refuted опираются на «не доказано»: портфель тактик может не справиться с доказуемым направлением (ложные cand_stronger/weaker/unknown возможны).
2. cand_stronger для S06b — не «перевод неверен», а перевод, не совпадающий с эталоном; здесь эталон содержит условие, которого не было в статье-цитате входа, поэтому «сильнее» отражает дефект входа.
3. Ref_lean — не абсолютная истина (S08_suf сам по себе ложное утверждение статьи): направление относительно эталона, а не относительно истины.
4. Эквивалентность двух истинных утверждений формально тривиальна (как отмечено в E2_equiv_prove_report.md); метка equivalent = «совпадение с точностью до простых преобразований».
5. Кейс 2 — один пример на конвенцию, n=6; доли не интерпретируются.
6. Не коммитилось; SEALED_* и ~/.las_private не читались; токены не печатались.

## Воспроизведение
`python3 thesis/agent_formalized_tasks/las_v2/direction/make_pairs_dev.py`; `las_run.py build/push/fetch` на `direction/case{1,2}/run`; `las_direction.py classify --results run/out/results.json --pairs pairs.json`.
