# RUN_report (слепой прогон textsynth2, 48 шагов)

Запусков Kaggle: 3 из 6 (run1: baseline 36x3 + full 7x3 задач; run2: исправление моих Lean-доказательств + T016 full; run3: две формулировки для T007/T033). Ядро: harness_template/body.py + common.py, push.py. Системных ошибок (REASON/error.txt) нет.

## Изоляция
Читал только /home/[user]/las_blind_run/ и три разрешённых tools (las_guards.py, las_cache.py, las_pack.py; las_guards вызывался с `--dump` без значений, чтобы не читать дамп из thesis/). Нарушения (до продолжения): grep по трём tools; `kaggle datasets/kernels list --mine` (только имена). Ядра e2*/physlib-twohdm не читались. push.py сам внутри вызывает `kernels list --mine --page-size 3` (проверка токена) и `kernels status` служебных ядер - это код координатора. las_cache: хранилище по умолчанию лежит в thesis/, поэтому я использовал собственный work/results_cache.jsonl, а ключ считал той же функцией make_key (скопирована, ключ включает конфигурацию).

## Общие доли (48 шагов)

- BASELINE: accept 12 (25%), reject 10 (21%), abstain 26 (54%); из abstain not_formalized: 12
- FULL: accept 12 (25%), reject 10 (21%), abstain 26 (54%); из abstain not_formalized: 12

Конфигурации FULL и BASELINE дали идентичные решения: ремонты были косметическими (переименование переменных) либо обходом артефакта харнесса; смысловых ремонтов не делалось (G6 sign_convention не использован для «исправления автора»).

## Принципы и неоднозначности
- Перевод буквальный; знаки/коэффициенты автора не правились. Заряды: ℤ там, где в тексте «целые», иначе ℚ (как в пакете). Индексы 1-базные (Finset.Icc/Ico). F(z_1..z_{n-1}) = Fc. (1.1)=Σz=0, (1.2)=Σz³=0 (угадано по соседним шагам; ссылки на уравнения в шагах не раскрыты). |k| = sqrt(k·k), E симметрична (из пакета), F4 = J4 + u(k²−1) буквально (знак +u). Условия определённости (det(E−u)≠0) добавлены к формулам с обратной матрицей; больше гипотез не добавлялось.
- Предположения о K0,K для T006/T037: gramVector (inl 0)/(inr a).
- not_formalized (12): объект/ссылка не определены в самом шаге.

## Шаги
| шаг | case | baseline | full | G1-G7 (baseline) | G1-G7 после ремонта (full) | ремонт | заметка |
|---|---|---|---|---|---|---|---|
| T001 | case2 | reject | reject | G6.sign_convention(warn) | G6.sign_convention(warn) | - | «получено из» прочитано как импликация условий; заряды в ℚ (как в пакете) |
| T002 | case2 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | ссылки (1) и (2) в шаге не определены |
| T003 | case1 | abstain | abstain | G3.usage_suspicious(error) | - | rename η->eta, ξ->xi (G3: имя связанной переменной совпадает с полем пакета; смысл не меняется) | F4=J4+u(k²-1) буквально (знак +u); стационарность по паре (k,u); k²=k⬝k; E симметрична (из пакета) |
| T004 | case3 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | Γ1, Γ2 из (2.7) в шаге не определены |
| T005 | case1 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | f(µ_a) «конечно» (предел/регуляризация) и точки u_i не определены |
| T006 | case1 | abstain | abstain | - | - | - | K0=gramVector(inl 0), K=gramVector(inr ·) (предположение: (3.12) не дано), V2=massTerm, V4=quarticTerm, J2/J4 = massTermReduced/quarticTermReduced из пакета |
| T007 | case3 | reject | reject | G2.mixed_numeric(warn) | G2.mixed_numeric(warn) | - | n=4: F на трёх координатах; Γ1=[k1:k2:-k1], Γ2=[0:l1:-l1], z=α1Γ1+α2Γ2 |
| T008 | case2 | accept | accept | - | - | - | заряды в ℚ |
| T009 | case2 | accept | accept | - | - | - | тип ℚ |
| T010 | case3 | accept | accept | G4.lost_hypothesis(warn) | G4.lost_hypothesis(warn) | - | (1.1) = Σz=0, (1.2) = Σz³=0 (из соседних формулировок); перестановки (a,-a,0) через положение нуля |
| T011 | case1 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | множитель u/соглашение о знаке и «регулярность» стационарной точки не определены в шаге |
| T012 | case1 | abstain | abstain | G3.usage_suspicious(error), G3.usage_suspicious(warn), G7.not_found(warn) | G3.usage_suspicious(warn), G7.not_found(warn) | rename η->eta, ξ->xi (G3: имя связанной переменной совпадает с полем пакета; смысл не меняется) | область «|k|<1» названа компактной — взята буквально как открытый шар; минимум на ней |
| T013 | case1 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | k(u) в шаге не определено |
| T014 | case2 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | связь (v,w) -> (x,y) в шаге не определена |
| T015 | case3 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | A, B заданы ссылкой «как в предыдущем шаге», в шаге не определены |
| T016 | case3 | reject | reject | G4.extra_hypothesis(warn) | G4.extra_hypothesis(warn) | statement переписан как эквивалентный ∀z.(A ∧ B) (первая строка '(' ломала разбор binder в харнессе; baseline typecheck сделан обёрткой ¬¬(S)) | (1.1)=Σz=0, (1.2)=Σz³=0; «форма (2.2) тождественно нулю» = F=0 для всех z, n=3 |
| T017 | case3 | accept | accept | G4.lost_hypothesis(warn) | G4.lost_hypothesis(warn) | - | (1.1)=Σz=0, (1.2)=Σz³=0 |
| T018 | case3 | reject | reject | - | - | - | условие Σz=0 в шаге не упомянуто и не добавлено; F использует z_1..z_{n-1} |
| T019 | case3 | reject | reject | - | - | - | F на z_1..z_5 (z_6 исключён) |
| T020 | case3 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | Γ1, Γ2 из (2.7) в шаге не определены |
| T021 | case2 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | уравнение, которое делится на q^3, в шаге явно не записано |
| T022 | case2 | accept | accept | - | - | - | типы ℚ |
| T023 | case1 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | точки u_i и «соответствующая стационарная точка» не определены |
| T024 | case1 | abstain | abstain | G3.usage_suspicious(error) | - | rename η->eta, ξ->xi (G3: имя связанной переменной совпадает с полем пакета; смысл не меняется) | добавлено условие определённости det(E-u)≠0 |
| T025 | case2 | reject | reject | G4.lost_hypothesis(warn) | G4.lost_hypothesis(warn) | - | «ненулевые» буквально: все три a,b,c ≠ 0; без условия v,w ≠ 0 |
| T026 | case2 | reject | reject | - | - | - | u,d целые |
| T027 | case3 | accept | accept | - | - | - | обе гипотезы (Σx=0 и x_n=x_1+…+x_{n-1}) взяты буквально; y произвольно, Y=Σ_{i<n}y_i |
| T028 | case3 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | R_i в шаге не определено |
| T029 | case2 | accept | accept | - | - | - | целые |
| T030 | case1 | abstain | abstain | G4.lost_hypothesis(warn) | G4.lost_hypothesis(warn) | - | к определённости добавлено det(E-u)≠0 (исключает u=0 и u=µ3) |
| T031 | case2 | accept | accept | - | - | - | ℚ |
| T032 | case3 | accept | accept | G4.extra_hypothesis(warn) | G4.extra_hypothesis(warn) | - | n=4, точки [1:1:-1] и [0:1:-1]; прямая = все α1,α2 |
| T033 | case3 | abstain | abstain | - | - | - | d_i=(-1)^(i+1) для i=1..n-1; R_i = r_i²-(Σ_{j<n} r_j)²; нечётное число координат n-1 |
| T034 | case3 | accept | accept | G2.mixed_numeric(warn) | G2.mixed_numeric(warn) | - | корректность на проективном пространстве как c≠0 → (F(cz)=0 ↔ F(z)=0) |
| T035 | case2 | reject | reject | G6.sign_convention(warn) | G6.sign_convention(warn) | - | «получено из» как импликация; ℚ |
| T036 | case2 | reject | reject | - | - | - | ℚ |
| T037 | case1 | abstain | abstain | G4.lost_hypothesis(warn) | G4.lost_hypothesis(warn) | - | K0,K = gramVector; «поскольку K0²−K²≥0» включено как утверждение |
| T038 | case1 | abstain | abstain | G3.usage_suspicious(error), G4.extra_hypothesis(warn) | G4.extra_hypothesis(warn) | rename η->eta, ξ->xi (G3: имя связанной переменной совпадает с полем пакета; смысл не меняется) | E симметрична (из пакета) |
| T039 | case3 | abstain (not_formalized) | abstain (not_formalized) | - | - | - | R_i в шаге не определено |
| T040 | case2 | abstain | abstain | G4.lost_hypothesis(warn) | G4.lost_hypothesis(warn) | - | ℚ; «x = -6/(v+w), y = 3(v-w)/(v+w)^2» |
| T041 | case2 | reject | reject | - | - | - | ℚ; ± как дизъюнкция |
| T042 | case1 | abstain | abstain | - | - | - | «стационарные точки имеют вид k(u)» принято как определение k(u); знак множителя не задействован |
| T043 | case1 | abstain | abstain | G3.usage_suspicious(error) | - | rename η->eta, ξ->xi (G3: имя связанной переменной совпадает с полем пакета; смысл не меняется) | E симметрична; E⁻² = E⁻¹*E⁻¹ |
| T044 | case1 | abstain | abstain | G3.usage_suspicious(error) | - | rename η->eta, ξ->xi (G3: имя связанной переменной совпадает с полем пакета; смысл не меняется) | «не более 4 нулей» и существование примера с 4 нулями; нули только в регулярных u |
| T045 | case3 | accept | accept | G2.mixed_numeric(warn) | G2.mixed_numeric(warn) | - | суммы по i=1..n-1 |
| T046 | case1 | abstain | abstain | G3.usage_suspicious(error), G3.usage_suspicious(error) | - | rename η->eta, ξ->xi (G3: имя связанной переменной совпадает с полем пакета; смысл не меняется) | g из (4.36) как в T023: ξ0 − ηᵀ(E−u)⁻¹η (буквально η, не ξ) |
| T047 | case1 | abstain | abstain | G4.lost_hypothesis(warn), G7.not_found(warn) | G4.lost_hypothesis(warn), G7.not_found(warn) | - | «хотя бы маргинальная устойчивость» = PotentialIsStable (ограниченность снизу); V≥0 при K0→∞ как eventually |
| T048 | case2 | accept | accept | - | - | - | ℚ |

## Переводы (Lean, буквально)
Заголовки: case1 = импорт PhysLib TwoHDM.Potential + вспомогательные def (nrm, J4a, F4a, fA, gA, kvec, Cmarg, Zs; см. work/trans.py), case2 = import Mathlib, case3 = import Mathlib + Fc.

**T001** (b:reject, f:reject): `∀ q l u d x Q L U D E : ℚ, q = Q → l = L → u = -U → d = -D → x = E → 6*Q + 3*U + 3*D + 2*L + E = 0 → 6*q + 2*l - 3*(u + d) - x = 0`

**T003** (b:abstain, f:abstain): `∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → ∀ (k : Fin 3 → ℝ) (u : ℝ), (fderiv ℝ (F4a η00 η E) (k, u) = 0 ↔ ((E - u • I3).mulVec k = -η ∧ nrm k = 1))`

**T006** (b:abstain, f:abstain): `∀ (P : PotentialParameters) (H : TwoHiggsDoublet), 0 < gramVector H (Sum.inl 0) → massTerm P H = gramVector H (Sum.inl 0) * massTermReduced P (kvec H) ∧ quarticTerm P H = gramVector H (Sum.inl 0) ^ 2 * quarticTermReduced P (kvec H)`

**T007** (b:reject, f:reject): `∀ (k1 k2 l1 α1 α2 : ℚ) (z : ℕ → ℚ), z 1 = α1*k1 → z 2 = α1*k2 + α2*l1 → z 3 = -(α1*k1) - α2*l1 → Fc 4 z = -3*(k1 - k2)*l1*α1*α2*((k1 - k2)*α1 + l1*α2)`

**T008** (b:accept, f:accept): `∀ q l u d x : ℚ, x = 2*l → x = -3*(u + d) → x = -6*q → (u - d = 6*q ∨ u - d = -6*q) → 6*q + 2*l - 3*(u + d) - x = 0`

**T009** (b:accept, f:accept): `∀ q x y : ℚ, q = 0 → x^3 + 18*q*y^2 + 54*q^3 = 0 → x = 0`

**T010** (b:accept, f:accept): `∀ z1 z2 z3 : ℚ, ((z1 + z2 + z3 = 0 ∧ z1^3 + z2^3 + z3^3 = 0) ↔ (z1 + z2 + z3 = 0 ∧ (z1 = 0 ∨ z2 = 0 ∨ z3 = 0))) ∧ ((z1 + z2 + z3 = 0 ∧ (z1 = 0 ∨ z2 = 0 ∨ z3 = 0)) ↔ ∃ a : ℚ, (z1 = a ∧ z2 = -a ∧ z3 = 0) ∨ (z1 = a ∧ z2 = 0 ∧ z3 = -a) ∨ (z1 = 0 ∧ z2 = a ∧ z3 = -a))`

**T012** (b:abstain, f:abstain): `∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → ∃ k0 : Fin 3 → ℝ, nrm k0 < 1 ∧ IsMinOn (J4a η00 η E) {k | nrm k < 1} k0 ∧ (fderiv ℝ (J4a η00 η E) k0 = 0 ∨ (nrm k0 = 1 ∧ ∃ u : ℝ, fderiv ℝ (F4a η00 η E) (k0, u) = 0))`

**T016** (b:reject, f:reject): `(∀ z : ℕ → ℚ, ((∑ i ∈ Finset.Icc 1 3, z i = 0 ∧ ∑ i ∈ Finset.Icc 1 3, z i ^ 3 = 0) ↔ ∑ i ∈ Finset.Icc 1 3, z i = 0)) ∧ ∀ z : ℕ → ℚ, Fc 3 z = 0`

**T017** (b:accept, f:accept): `∀ z : ℕ → ℚ, (∑ i ∈ Finset.Icc 1 1, z i = 0 → z 1 = 0) ∧ ((∑ i ∈ Finset.Icc 1 1, z i = 0 ∧ ∑ i ∈ Finset.Icc 1 1, z i ^ 3 = 0) ↔ z 1 = 0)`

**T018** (b:reject, f:reject): `∀ (n : ℕ) (z : ℕ → ℚ), (∑ i ∈ Finset.Icc 1 n, z i ^ 3 = 0 ↔ ∑ i ∈ Finset.Ico 1 n, z i ^ 3 - (∑ i ∈ Finset.Ico 1 n, z i) ^ 3 = 0)`

**T019** (b:reject, f:reject): `(∀ z : ℕ → ℚ, z 1 = 3 → z 2 = -2 → z 3 = 0 → z 4 = -3 → z 5 = -2 → Fc 6 z = 0) ∧ (∀ z : ℕ → ℚ, z 1 = 0 → z 2 = 1 → z 3 = -1 → z 4 = -1 → z 5 = 1 → Fc 6 z = 0)`

**T022** (b:accept, f:accept): `∀ x y : ℚ, x^3 + 18*y^2 + 54 = 0 → ∃ v w : ℚ, v + w ≠ 0 ∧ v^3 + w^3 = 1 ∧ x = -6/(v + w) ∧ y = 3*(v - w)/(v + w)`

**T024** (b:abstain, f:abstain): `∀ (η00 : ℝ) (η μ : Fin 3 → ℝ) (u : ℝ), (Matrix.diagonal μ - u • I3).det ≠ 0 → fA η00 η (Matrix.diagonal μ) u = u + η00 - ∑ a : Fin 3, η a ^ 2 / (μ a - u) ∧ deriv (fA η00 η (Matrix.diagonal μ)) u = 1 - ∑ a : Fin 3, η a ^ 2 / (μ a - u) ^ 2`

**T025** (b:reject, f:reject): `∀ v w : ℚ, v^3 + w^3 = 1 → ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a^3 + b^3 = c^3`

**T026** (b:reject, f:reject): `∀ u d : ℤ, Even (u + d) → ∃ y : ℤ, u - d = 2*y + 1`

**T027** (b:accept, f:accept): `∀ (n : ℕ) (x y : ℕ → ℚ), ∑ i ∈ Finset.Icc 1 n, x i = 0 → x n = ∑ i ∈ Finset.Ico 1 n, x i → ∑ i ∈ Finset.Icc 1 n, x i * y i ^ 2 = ∑ i ∈ Finset.Ico 1 n, x i * (y i ^ 2 - (∑ j ∈ Finset.Ico 1 n, y j) ^ 2)`

**T029** (b:accept, f:accept): `∀ q u d : ℤ, 2*q - u - d = 0 → u + d = 2*q ∧ Even (u + d)`

**T030** (b:abstain, f:abstain): `∀ (η00 η3 μ3 : ℝ), μ3 ≠ 0 → (∀ k : Fin 3 → ℝ, (nrm k < 1 ∧ fderiv ℝ (J4a η00 ![0, 0, η3] (Matrix.diagonal ![0, 0, μ3])) k = 0) ↔ (k 2 = -η3/μ3 ∧ k 0 ^ 2 + k 1 ^ 2 + (η3/μ3) ^ 2 < 1)) ∧ ∀ u : ℝ, (Matrix.diagonal ![(0:ℝ), 0, μ3] - u • I3).det ≠ 0 → fA η00 ![0, 0, η3] (Matrix.diagonal ![0, 0, μ3]) u = u + η00 - η3 ^ 2 / (μ3 - u) ∧ deriv (fA η00 ![0, 0, η3] (Matrix.diagonal ![0, 0, μ3])) u = 1 - η3 ^ 2 / (μ3 - u) ^ 2`

**T031** (b:accept, f:accept): `∀ q l : ℚ, 3*q + l = 0 → l = -3*q`

**T032** (b:accept, f:accept): `∀ (α1 α2 : ℚ) (z : ℕ → ℚ), z 1 = α1 → z 2 = α1 + α2 → z 3 = -α1 - α2 → Fc 4 z = 0`

**T033** (b:abstain, f:abstain): `∀ (n : ℕ) (r : ℕ → ℚ) (γ1 γ2 : ℚ), Odd (n - 1) → Fc n (fun i => γ1 * (-1) ^ (i + 1) + γ2 * r i) = γ2 ^ 2 * (2 * γ1 * ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * (r i ^ 2 - (∑ j ∈ Finset.Ico 1 n, r j) ^ 2) + γ2 * ∑ i ∈ Finset.Ico 1 n, r i * (r i ^ 2 - (∑ j ∈ Finset.Ico 1 n, r j) ^ 2))`

**T034** (b:accept, f:accept): `∀ (n : ℕ) (z : ℕ → ℚ) (c : ℚ), Fc n (fun i => c * z i) = c ^ 3 * Fc n z ∧ (c ≠ 0 → (Fc n (fun i => c * z i) = 0 ↔ Fc n z = 0))`

**T035** (b:reject, f:reject): `∀ q u d Q U D : ℚ, q = Q → u = U → d = D → 2*Q + U + D = 0 → 2*q - u - d = 0`

**T036** (b:reject, f:reject): `∀ q y l u d x : ℚ, l = -3*q → u = q + y → d = q - y → 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0 → x^3 + 18*q*y^2 + 27*q^3 = 0`

**T037** (b:abstain, f:abstain): `∀ (P : PotentialParameters) (H : TwoHiggsDoublet), 0 ≤ gramVector H (Sum.inl 0) ^ 2 - ∑ a : Fin 3, gramVector H (Sum.inr a) ^ 2 ∧ (0 < gramVector H (Sum.inl 0) → ‖kvec H‖ ≤ 1) ∧ (gramVector H (Sum.inl 0) = 0 → H.Φ1 = 0 ∧ H.Φ2 = 0 ∧ potential P H = 0)`

**T038** (b:abstain, f:abstain): `∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → ∀ k : Fin 3 → ℝ, nrm k < 1 → fderiv ℝ (J4a η00 η E) k = 0 → E.mulVec k = η`

**T040** (b:abstain, f:abstain): `∀ v w : ℚ, v^3 + w^3 = 1 → v + w ≠ 0 ∧ (-6/(v + w))^3 + 18*(3*(v - w)/(v + w)^2)^2 + 54 = 0`

**T041** (b:reject, f:reject): `∀ q y l u d x : ℚ, x = -6*q → (y = 3*q ∨ y = -3*q) → l = -3*q → u = q + y → d = q - y → x = 2*l ∧ x = -3*(u + d) ∧ x = -6*q ∧ (u - d = 3*q ∨ u - d = -3*q)`

**T042** (b:abstain, f:abstain): `∀ (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ), (E - u • I3).det ≠ 0 → ∀ k : Fin 3 → ℝ, k = -(((E - u • I3)⁻¹).mulVec η) → (k ⬝ᵥ k = 1 ↔ 1 - η ⬝ᵥ (((E - u • I3)⁻¹).mulVec η) = 0)`

**T043** (b:abstain, f:abstain): `∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → E.det ≠ 0 → (∀ k : Fin 3 → ℝ, nrm k < 1 → (fderiv ℝ (J4a η00 η E) k = 0 ↔ k = -((E⁻¹).mulVec η))) ∧ J4a η00 η E (-((E⁻¹).mulVec η)) = η00 - η ⬝ᵥ ((E⁻¹).mulVec η) ∧ (nrm (-((E⁻¹).mulVec η)) < 1 → 0 < 1 - η ⬝ᵥ ((E⁻¹ * E⁻¹).mulVec η))`

**T044** (b:abstain, f:abstain): `(∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → (Zs η00 η E).Finite ∧ (Zs η00 η E).ncard ≤ 4) ∧ ∃ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm ∧ (Zs η00 η E).Finite ∧ (Zs η00 η E).ncard = 4`

**T045** (b:accept, f:accept): `∀ (n : ℕ) (p q : ℕ → ℚ) (a b : ℚ), Fc n (fun i => a * p i + b * q i) = a^3 * Fc n p + b^3 * Fc n q + 3*a*b*(a * ∑ i ∈ Finset.Ico 1 n, q i * (p i ^ 2 - (∑ j ∈ Finset.Ico 1 n, p j) ^ 2) + b * ∑ i ∈ Finset.Ico 1 n, p i * (q i ^ 2 - (∑ j ∈ Finset.Ico 1 n, q j) ^ 2))`

**T046** (b:abstain, f:abstain): `∀ (ξ0 η00 u : ℝ) (ξ η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), (E - u • I3).det ≠ 0 → ∀ k : Fin 3 → ℝ, k = -(((E - u • I3)⁻¹).mulVec η) → J4a η00 η E k = fA η00 η E u → fA η00 η E u = 0 → J2a ξ0 ξ k = gA ξ0 η E u`

**T047** (b:abstain, f:abstain): `∀ P : PotentialParameters, (PotentialIsStable P ↔ Cmarg P) ∧ (Cmarg P ↔ ∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 → ∀ᶠ K0 : ℝ in Filter.atTop, 0 ≤ K0 ^ 2 * quarticTermReduced P k + K0 * massTermReduced P k)`

**T048** (b:accept, f:accept): `∀ v w : ℚ, v^3 + w^3 = 1 → (v = 0 ∨ w = 0) → ((v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 1))`


## Прочее
Логи ремонтов: см. таблицу (единственные ремонты: 7 переименований + T016). Доказательства: work/trans.py, work/patch2.py; сырые результаты out1..out3/out/results.json; решения decisions_baseline.json, decisions_full.json (not_formalized записаны как abstain, причина в work/decisions_info.json). Для не-ремонтированных шагов результаты FULL унаследованы от BASELINE (идентичный Lean-вход). Попытки доказательства для сложных аналитических шагов (fderiv, пакетные определения) ограничились портфелем GP/GN - это даёт abstain из-за нехватки усилий, а не доказанной невозможности. Предупреждение: часть reject/accept может зависеть от моих литеральных допущений выше.
