# Проверка использования пакета определений (`las_pack.py usage`) на готовых данных

Пакет: `pack_2HDM_auto.md` (автосборка из TwoHDM, 15 объявлений). Правило: PASS = ≥1 имя пакета и нет подозрительных идентификаторов/полей; иначе FAIL (код возврата 1). «Истина» = результат Lean (`elaborates` в `results.json`): run1_out, run2_out, run3_out, e2e/out.

| прогон | модель | кандидатов | PASS | FAIL | совпало с Lean | PASS при ошибке Lean (пропуск) | FAIL при успехе Lean |
|---|---|---|---|---|---|---|---|
| run1 | claude-sonnet | 8 | 8 | 0 | 8/8 | 0 | 0 |
| run1 | claude-haiku | 8 | 8 | 0 | 8/8 | 0 | 0 |
| run2 | atf-8b | 8 | 6 | 2 | 8/8 | 0 | 0 |
| run2 | stepfun-7b | 8 | 6 | 2 | 8/8 | 0 | 0 |
| run3 | claude-sonnet-nopack | 8 | 0 | 8 | 8/8 | 0 | 0 |
| run3 | claude-haiku-nopack | 8 | 0 | 8 | 0/8 | 0 | 8 |
| e2e0 | claude-sonnet | 28 | 28 | 0 | 28/28 | 0 | 0 |

Итого: совпадение с Lean 68/76.

## Расхождения с результатом Lean
- FAIL при успешном Lean: run3 / claude-haiku-nopack / D01_stable: ['нет имён пакета (использовано 0 < 1)']
- FAIL при успешном Lean: run3 / claude-haiku-nopack / D03_J: ['нет имён пакета (использовано 0 < 1)']
- FAIL при успешном Lean: run3 / claude-haiku-nopack / S02_reduce: ['нет имён пакета (использовано 0 < 1)']
- FAIL при успешном Lean: run3 / claude-haiku-nopack / S06_nec_C: ['нет имён пакета (использовано 0 < 1)']
- FAIL при успешном Lean: run3 / claude-haiku-nopack / S08_suf: ['нет имён пакета (использовано 0 < 1)']
- FAIL при успешном Lean: run3 / claude-haiku-nopack / S06a_nec_J4: ['нет имён пакета (использовано 0 < 1)']
- FAIL при успешном Lean: run3 / claude-haiku-nopack / S06b_nec_J2: ['нет имён пакета (использовано 0 < 1)']
- FAIL при успешном Lean: run3 / claude-haiku-nopack / S13_strong: ['нет имён пакета (использовано 0 < 1)']

## Как читать расхождения

- `claude-haiku-nopack`: Lean принимает все 8 (формулировки типизируются), но они не используют ни одного имени пакета (физика заменена `ℝ × ℝ → ℝ`, `J2 J4 : ℝ → ℝ`). По E3 верность 0/8, поэтому FAIL «нет имён пакета» здесь верный, а не ложное срабатывание; в таблице он учтён как расхождение с `elaborates`, т.к. Lean этого не видит.
- `claude-sonnet-nopack`: все 8 падают в Lean (выдуманные `PotentialIsBounded`, `P.potential`, `P.J2`); проверка ловит все 8 без Lean (причина: неизвестные идентификаторы/поля).
- stepfun D01: придуманная `V` с поточечной гипотезой `V H1 H2 = potential P (H1, H2)` помечена как функция-подмена; D03 (stepfun/ATF): аргумент `P` типа `ℝ`/`EuclideanSpace` вместо `PotentialParameters` помечен проверкой типа первого аргумента; ATF D01: пустое извлечение.

## Ограничения и честная оценка

- Правила (подмена `V`, проверка типа первого аргумента, поля у типизированных переменных, белый список) подгонялись по run1-run3; независимой проверкой служат только 28 кандидатов e2e0 (все PASS, Lean тоже все ок; две первые версии давали на них 2 ложных срабатывания на полях Mathlib `.Finite/.ncard/.Nonempty`, исправлено расширением белого списка и пропуском полей у типов Mathlib). Реальная точность вне этих данных, вероятно, ниже.
- Это дешёвый эвристический фильтр, не замена Lean: он не видит несоответствие смысла при корректных именах пакета (например, `potential P (H1, H2)` без типовой проверки, кроме первого аргумента).
- Проверка полей зависит от аннотации типа у binder-а; поле у переменной без типа принимается, если имя есть в пакете.

## Детали по кандидатам

| прогон | модель | шаг | результат | Lean | имена пакета | замечания |
|---|---|---|---|---|---|---|
| run1 | claude-sonnet | D01_stable | PASS | ok | PotentialIsStable, PotentialParameters, TwoHiggsDoublet, potential | - |
| run1 | claude-sonnet | D03_J | PASS | ok | PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-sonnet | S02_reduce | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-sonnet | S06_nec_C | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-sonnet | S08_suf | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-sonnet | S06a_nec_J4 | PASS | ok | PotentialIsStable, PotentialParameters, quarticTermReduced | - |
| run1 | claude-sonnet | S06b_nec_J2 | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-sonnet | S13_strong | PASS | ok | PotentialIsStable, PotentialParameters, quarticTermReduced | - |
| run1 | claude-haiku | D01_stable | PASS | ok | PotentialIsStable, PotentialParameters, TwoHiggsDoublet, potential | - |
| run1 | claude-haiku | D03_J | PASS | ok | PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-haiku | S02_reduce | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-haiku | S06_nec_C | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-haiku | S08_suf | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-haiku | S06a_nec_J4 | PASS | ok | PotentialIsStable, PotentialParameters, quarticTermReduced | - |
| run1 | claude-haiku | S06b_nec_J2 | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run1 | claude-haiku | S13_strong | PASS | ok | PotentialIsStable, PotentialParameters, quarticTermReduced | - |
| run2 | atf-8b | D01_stable | FAIL | ошибка | - | пустая формулировка (извлечение не удалось) |
| run2 | atf-8b | D03_J | FAIL | ошибка | massTermReduced, quarticTermReduced | аргумент `P : EuclideanSpace` у `massTermReduced`, ожидается PotentialParameters; аргумент `P : EuclideanSpace` у `quarticTermReduced`, ожидается PotentialParam |
| run2 | atf-8b | S02_reduce | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run2 | atf-8b | S06_nec_C | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run2 | atf-8b | S08_suf | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run2 | atf-8b | S06a_nec_J4 | PASS | ok | PotentialIsStable, PotentialParameters, quarticTermReduced | - |
| run2 | atf-8b | S06b_nec_J2 | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run2 | atf-8b | S13_strong | PASS | ok | PotentialIsStable, PotentialParameters, quarticTermReduced | - |
| run2 | stepfun-7b | D01_stable | FAIL | ошибка | PotentialIsStable, PotentialParameters, TwoHiggsDoublet, potential | функция-подмена `V : …→…` с поточечной гипотезой (V придумана вместо имени из пакета) |
| run2 | stepfun-7b | D03_J | FAIL | ошибка | massTermReduced, quarticTermReduced | аргумент `P : ℝ` у `massTermReduced`, ожидается PotentialParameters; аргумент `P : ℝ` у `quarticTermReduced`, ожидается PotentialParameters |
| run2 | stepfun-7b | S02_reduce | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run2 | stepfun-7b | S06_nec_C | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run2 | stepfun-7b | S08_suf | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run2 | stepfun-7b | S06a_nec_J4 | PASS | ok | PotentialIsStable, PotentialParameters, quarticTermReduced | - |
| run2 | stepfun-7b | S06b_nec_J2 | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| run2 | stepfun-7b | S13_strong | PASS | ok | PotentialIsStable, PotentialParameters, quarticTermReduced | - |
| run3 | claude-sonnet-nopack | D01_stable | FAIL | ошибка | PotentialParameters | неизвестный идентификатор `HiggsVec` (нет ни в пакете, ни в белом списке); неизвестный идентификатор `PotentialIsBounded` (нет ни в пакете, ни в белом списке);  |
| run3 | claude-sonnet-nopack | D03_J | FAIL | ошибка | PotentialParameters | неизвестное поле `P.J2` (тип PotentialParameters); неизвестное поле `P.J4` (тип PotentialParameters); неизвестный идентификатор `HiggsVec` (нет ни в пакете, ни  |
| run3 | claude-sonnet-nopack | S02_reduce | FAIL | ошибка | PotentialParameters | неизвестное поле `P.J2` (тип PotentialParameters); неизвестное поле `P.J4` (тип PotentialParameters); неизвестный идентификатор `PotentialIsBounded` (нет ни в п |
| run3 | claude-sonnet-nopack | S06_nec_C | FAIL | ошибка | PotentialParameters | неизвестное поле `P.J2` (тип PotentialParameters); неизвестное поле `P.J4` (тип PotentialParameters); неизвестный идентификатор `PotentialIsBounded` (нет ни в п |
| run3 | claude-sonnet-nopack | S08_suf | FAIL | ошибка | PotentialParameters | неизвестное поле `P.J2` (тип PotentialParameters); неизвестное поле `P.J4` (тип PotentialParameters); неизвестный идентификатор `PotentialIsBounded` (нет ни в п |
| run3 | claude-sonnet-nopack | S06a_nec_J4 | FAIL | ошибка | PotentialParameters | неизвестное поле `P.J4` (тип PotentialParameters); неизвестный идентификатор `PotentialIsBounded` (нет ни в пакете, ни в белом списке) |
| run3 | claude-sonnet-nopack | S06b_nec_J2 | FAIL | ошибка | PotentialParameters | неизвестное поле `P.J2` (тип PotentialParameters); неизвестное поле `P.J4` (тип PotentialParameters); неизвестный идентификатор `PotentialIsBounded` (нет ни в п |
| run3 | claude-sonnet-nopack | S13_strong | FAIL | ошибка | PotentialParameters | неизвестное поле `P.J4` (тип PotentialParameters); неизвестный идентификатор `PotentialIsBounded` (нет ни в пакете, ни в белом списке) |
| run3 | claude-haiku-nopack | D01_stable | FAIL | ok | - | - |
| run3 | claude-haiku-nopack | D03_J | FAIL | ok | - | - |
| run3 | claude-haiku-nopack | S02_reduce | FAIL | ok | - | - |
| run3 | claude-haiku-nopack | S06_nec_C | FAIL | ok | - | - |
| run3 | claude-haiku-nopack | S08_suf | FAIL | ok | - | - |
| run3 | claude-haiku-nopack | S06a_nec_J4 | FAIL | ok | - | - |
| run3 | claude-haiku-nopack | S06b_nec_J2 | FAIL | ok | - | - |
| run3 | claude-haiku-nopack | S13_strong | FAIL | ok | - | - |
| e2e0 | claude-sonnet | S03 | PASS | ok | PotentialParameters, TwoHiggsDoublet, gramVector, potential, Φ1, Φ2 | - |
| e2e0 | claude-sonnet | S04 | PASS | ok | PotentialParameters, TwoHiggsDoublet, gramVector, massTerm, massTermReduced, quarticTerm, quarticTermReduced | - |
| e2e0 | claude-sonnet | S05 | PASS | ok | PotentialIsStable, PotentialParameters, TwoHiggsDoublet, potential | - |
| e2e0 | claude-sonnet | S06 | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| e2e0 | claude-sonnet | S07 | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| e2e0 | claude-sonnet | S08 | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| e2e0 | claude-sonnet | S09 | PASS | ok | PotentialParameters, TwoHiggsDoublet, gramVector, massTermReduced, potential, quarticTermReduced | - |
| e2e0 | claude-sonnet | S10 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
| e2e0 | claude-sonnet | S11 | PASS | ok | PotentialParameters, η | - |
| e2e0 | claude-sonnet | S12 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
| e2e0 | claude-sonnet | S13 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
| e2e0 | claude-sonnet | S14 | PASS | ok | PotentialParameters, η | - |
| e2e0 | claude-sonnet | S15 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
| e2e0 | claude-sonnet | S16 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
| e2e0 | claude-sonnet | S17 | PASS | ok | PotentialParameters, η | - |
| e2e0 | claude-sonnet | S18 | PASS | ok | PotentialParameters, η | - |
| e2e0 | claude-sonnet | S19 | PASS | ok | PotentialParameters, η | - |
| e2e0 | claude-sonnet | S20 | PASS | ok | PotentialParameters, η | - |
| e2e0 | claude-sonnet | S21 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
| e2e0 | claude-sonnet | S23 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
| e2e0 | claude-sonnet | S24 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
| e2e0 | claude-sonnet | S27 | PASS | ok | PotentialIsStable, PotentialParameters, massTermReduced, quarticTermReduced | - |
| e2e0 | claude-sonnet | S28 | PASS | ok | PotentialParameters, massTermReduced, η, ξ | - |
| e2e0 | claude-sonnet | S29 | PASS | ok | PotentialParameters, massTermReduced, η, ξ | - |
| e2e0 | claude-sonnet | S30 | PASS | ok | PotentialParameters, massTermReduced, η, ξ | - |
| e2e0 | claude-sonnet | S31 | PASS | ok | PotentialIsStable, PotentialParameters, η, ξ | - |
| e2e0 | claude-sonnet | S46 | PASS | ok | PotentialParameters, TwoHiggsDoublet, gramVector | - |
| e2e0 | claude-sonnet | S48 | PASS | ok | PotentialParameters, quarticTermReduced, η | - |
