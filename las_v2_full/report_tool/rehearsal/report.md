# Отчёт LAS

Кейс: lohitsiri-tong; сплит: val; шагов: 39.

## Статусы

| Значение | Число | Доля | 95% Wilson |
| --- | ---: | ---: | ---: |
| closed_by_library | 3/39 | 7.7% | 2.7%–20.3% |
| imported_premise | 1/39 | 2.6% | 0.5%–13.2% |
| not_formalized | 13/39 | 33.3% | 20.6%–49.0% |
| proved_generated | 5/39 | 12.8% | 5.6%–26.7% |
| translated_ok | 1/39 | 2.6% | 0.5%–13.2% |
| unproven | 16/39 | 41.0% | 27.1%–56.6% |

## Технические решения

| Значение | Число | Доля | 95% Wilson |
| --- | ---: | ---: | ---: |
| abstain | 31/39 | 79.5% | 64.5%–89.2% |
| accept | 8/39 | 20.5% | 10.8%–35.5% |

## Смысловые решения

| Значение | Число | Доля | 95% Wilson |
| --- | ---: | ---: | ---: |
| abstain | 34/39 | 87.2% | 73.3%–94.4% |
| accept | 5/39 | 12.8% | 5.6%–26.7% |

## Смысловая оценка

| Значение | Число | Доля | 95% Wilson |
| --- | ---: | ---: | ---: |
| faithful | 5/39 | 12.8% | 5.6%–26.7% |
| out_of_scope | 1/39 | 2.6% | 0.5%–13.2% |
| partial | 2/39 | 5.1% | 1.4%–16.9% |
| unreviewed | 31/39 | 79.5% | 64.5%–89.2% |

## Причины воздержания

| Значение | Число | Доля | 95% Wilson |
| --- | ---: | ---: | ---: |
| imported_premise | 1/31 | 3.2% | 0.6%–16.2% |
| not_formalized | 13/31 | 41.9% | 26.4%–59.2% |
| translated_ok | 1/31 | 3.2% | 0.6%–16.2% |
| unproven | 16/31 | 51.6% | 34.8%–68.0% |

## Шаги

| Шаг | Статус | Техническое решение | Смысловая оценка | Смысловое решение | Причина | Улика |
| --- | --- | --- | --- | --- | --- | --- |
| P01 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: gauge groups absent from pack |
| P02 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: reps absent; pack charges are over Q not R |
| P03 | closed_by_library | accept | faithful | accept | — | Lean: (S : (SMCharges 1).Charges) : accSU3 S = 0 ↔ 2 * Q S (0 : Fin 1) - (-(U S (0 : Fin 1))) - (-(D S (0 : Fin 1))…; ok=True; аксиомы=propext,Classical.choice,Quot.sound; смысл: Уравнение (1a); знак U,D соответствует конвенции PhysLib и уже проверен через a… |
| P04 | translated_ok | abstain | unreviewed | abstain | translated_ok | Lean: (S : (SMCharges 1).Charges) : accSU2 S = 0 ↔ 3 * Q S (0 : Fin 1) + L S (0 : Fin 1) = 0; ok=?; аксиомы=? |
| P05 | unproven | abstain | unreviewed | abstain | unproven | Lean: (S : (SMCharges 1).Charges) : accCube S = 0 ↔ 6 * (Q S (0 : Fin 1))^3 + 2 * (L S (0 : Fin 1))^3 - 3 * (-(U S …; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P06 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: real-valued, cardinality; pack is over Q |
| P07 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: irrationality over R |
| P08 | unproven | abstain | unreviewed | abstain | unproven | Lean: (S : (SMCharges 1).Charges) : accGrav S = 0 ↔ 6 * Q S (0 : Fin 1) + 2 * L S (0 : Fin 1) - 3 * ((-(U S (0 : Fi…; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P09 | imported_premise | abstain | unreviewed | abstain | imported_premise | Lean: —; ok=?; аксиомы=?; примечание: literature citation, no proof in paper |
| P10 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: 'ratios rational' not in pack; follows from P09 |
| P11a | unproven | abstain | unreviewed | abstain | unproven | Lean: (q l u d x : ℤ) (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hc : 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0) : (q…; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P11b | unproven | abstain | unreviewed | abstain | unproven | Lean: (q l u d x : ℤ) (h : (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d) ∨ (x = 2*l ∧ 2*l = -3*(u+d) ∧ -3*(u+d) = -6*q ∧ (u - d …; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P12 | unproven | abstain | unreviewed | abstain | unproven | Lean: (q l u d x : ℤ) (h : (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d) ∨ (x = 2*l ∧ 2*l = -3*(u+d) ∧ -3*(u+d) = -6*q ∧ (u - d …; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P13 | unproven | abstain | unreviewed | abstain | unproven | Lean: (q l u d x : ℤ) (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hc : 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0) : 6*…; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P14 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: historical remark; no formal content |
| P15 | closed_by_library | accept | out_of_scope | abstain | — | Lean: (1:ℤ)^3 + 12^3 = 9^3 + 10^3 ∧ (1:ℤ)^3 + 12^3 = 1729; ok=True; аксиомы=propext; примечание: arithmetic aside; смысл: Арифметическая сноска 1 на стр. 2, не шаг доказательства основного результата. |
| P16 | proved_generated | accept | faithful | accept | — | Lean: (q u d : ℤ) (h1 : 2*q - u - d = 0) : ∃ k : ℤ, u + d = 2*k; ok=True; аксиомы=propext,Classical.choice,Quot.sound; смысл: Из первого уравнения (1) при целых зарядах следует чётность u+d. |
| P17 | proved_generated | accept | faithful | accept | — | Lean: (q u d : ℤ) (h1 : 2*q - u - d = 0) : ∃ y : ℤ, u - d = 2*y; ok=True; аксиомы=propext,Classical.choice,Quot.sound; смысл: Из той же чётности следует u-d=2y. |
| P18 | closed_by_library | accept | faithful | accept | — | Lean: (q l : ℤ) (h2 : 3*q + l = 0) : l = -3*q; ok=True; аксиомы=propext,Classical.choice,Quot.sound; смысл: Второе уравнение (1) даёт l=-3q. |
| P19 | unproven | abstain | unreviewed | abstain | unproven | Lean: (q l u d x : ℤ) (y : ℤ) (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hy : u - d = 2*y) (hc : 6*q^3 + 2*l^3 - 3*…; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P20 | unproven | abstain | unreviewed | abstain | unproven | Lean: (q l u d x : ℤ) (y : ℤ) (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hy : u - d = 2*y) (h6 : x^3 + 18*q*y^2 + 5…; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P21 | proved_generated | accept | partial | abstain | — | Lean: (q l u d x : ℤ) (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hx : x = 0) (hq : q = 0) : (q = 0 ∧ l = 0 ∧ x = 0 …; ok=True; аксиомы=propext,Classical.choice,Quot.sound; смысл: Показано следствие x=q=0 и линейных условий; существование решения и кубическое… |
| P22 | proved_generated | accept | faithful | accept | — | Lean: (x q y : ℤ) (h6 : x^3 + 18*q*y^2 + 54*q^3 = 0) (hn : ¬ (x = 0 ∧ q = 0)) : q ≠ 0; ok=True; аксиомы=propext,Classical.choice,Quot.sound; смысл: Из (6) и исключения тривиального случая следует q≠0. |
| P23 | proved_generated | accept | partial | abstain | — | Lean: (x q y : ℚ) (hq : q ≠ 0) (h6 : x^3 + 18*q*y^2 + 54*q^3 = 0) : (x/q)^3 + 18*(y/q)^2 + 54 = 0; ok=True; аксиомы=propext,Classical.choice,Quot.sound; смысл: Доказано только деление (6) на q³; обратный переход, необходимый для без ограни… |
| P24 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: elliptic curves / vague 'special' absent from pack |
| P25a | unproven | abstain | unreviewed | abstain | unproven | Lean: (v w x y : ℚ) (hvw : v + w ≠ 0) (hx : x = -6/(v+w)) (hy : y = 3*(v-w)/(v+w)) (h : v^3 + w^3 = 1) : x^3 + 18*y…; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P25b | unproven | abstain | unreviewed | abstain | unproven | Lean: (v w x y : ℚ) (hvw : v + w ≠ 0) (hx : x = -6/(v+w)) (hy : y = 3*(v-w)/(v+w)) (h : x^3 + 18*y^2 + 54 = 0) : v^…; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P26 | unproven | abstain | unreviewed | abstain | unproven | Lean: (x y : ℚ) (h : x^3 + 18*y^2 + 54 = 0) : ∃ v w : ℚ, v + w ≠ 0 ∧ x = -6/(v+w) ∧ y = 3*(v-w)/(v+w); ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P27 | unproven | abstain | unreviewed | abstain | unproven | Lean: (v w : ℚ) (hv : v ≠ 0) (hw : w ≠ 0) (h : v^3 + w^3 = 1) : ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a^3 + b^3 = c^3; ok=?; аксиомы=?; примечание: clearing denominators; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P28 | unproven | abstain | unreviewed | abstain | unproven | Lean: (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : a^3 + b^3 ≠ c^3; ok=?; аксиомы=?; примечание: Mathlib fermatLastTheoremThree; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P29 | unproven | abstain | unreviewed | abstain | unproven | Lean: (v w : ℚ) (h : v^3 + w^3 = 1) (hvw : v = 0 ∨ w = 0) : (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 1); ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P30 | unproven | abstain | unreviewed | abstain | unproven | Lean: (v w x y : ℚ) (hvw : v + w ≠ 0) (hx : x = -6/(v+w)) (hy : y = 3*(v-w)/(v+w)) (h : (v = 1 ∧ w = 0) ∨ (v = 0 ∧ …; ok=?; аксиомы=?; ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P31 | unproven | abstain | unreviewed | abstain | unproven | Lean: (q l u d x : ℤ) : (2*q - u - d = 0 ∧ 3*q + l = 0 ∧ 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0) ↔ ((q = 0 ∧ l = 0…; ok=?; аксиомы=?; примечание: uses P11a,P11b as context lemmas (R7); ⚠ Входной вердикт не подтверждён Lean-уликой; учтён как воздержание |
| P32 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: RHN, Majorana mass absent from pack |
| P33 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: RHN absent |
| P34 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: RHN absent from pack |
| P35 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: depends on P34 objects |
| P36 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: depends on P34 |
| P37 | not_formalized | abstain | unreviewed | abstain | not_formalized | Lean: —; ok=?; аксиомы=?; примечание: B-L not in pack |

## Оговорки

- Интервалы Вильсона 95% описывают доли шагов; шаги одной статьи могут быть зависимы.
- Принятие или отклонение требует связанного прогона Lean, ok=true, стандартных аксиом и соответствующей задачи prove/neg.
- Смысловой вердикт привязан к хэшу задачи и является ручной оценкой по статье, а не доказательством ядра Lean.
- Хэши проверяют соответствие задач манифесту и фиксируют отпечаток результатов; они не обнаруживают подмену результатов с теми же ID и счётчиками и не удостоверяют удалённое исполнение.
