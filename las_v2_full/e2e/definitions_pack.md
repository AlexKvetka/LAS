# Пакет определений (физика как словарь) для E2E-0

Источник: PhysLib commit 6231fbb, `Physlib/Particles/BeyondTheStandardModel/TwoHDM/{Basic,GramMatrix,Potential}.lean`.
Взяты ТОЛЬКО объявления `def|structure|abbrev|instance` с сигнатурами и docstring'ами; `theorem|lemma` не читались и не использовались.
Контекст: `import Physlib...TwoHDM.Potential; open TwoHiggsDoublet` (namespace `TwoHiggsDoublet`, `StandardModel`).
Замечание о слепоте: docstring `stabilityCounterExample` содержит поясняющий текст (контрпример к критерию hep-ph/0605184); он является частью определения и в пакет включён как есть.

## Basic.lean
```lean
/-- The configuration space of the two Higgs doublet model. -/
structure TwoHiggsDoublet where
  Φ1 : HiggsVec   -- first Higgs doublet
  Φ2 : HiggsVec   -- second Higgs doublet
-- instances: SMul / MulAction (StandardModel.GaugeGroupI) TwoHiggsDoublet
```

## GramMatrix.lean
```lean
/-- The Gram matrix of the two Higgs doublet. -/
noncomputable def gramMatrix (H : TwoHiggsDoublet) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟪H.Φ1, H.Φ1⟫_ℂ, ⟪H.Φ2, H.Φ1⟫_ℂ; ⟪H.Φ1, H.Φ2⟫_ℂ, ⟪H.Φ2, H.Φ2⟫_ℂ]

/-- A real vector containing the components of the Gram matrix in the Pauli basis. -/
noncomputable def gramVector (H : TwoHiggsDoublet) : Fin 1 ⊕ Fin 3 → ℝ := fun μ =>
  2 * PauliMatrix.pauliBasis.repr ⟨gramMatrix H, gramMatrix_selfAdjoint H⟩ μ
```
(`gramVector (inl 0)` = K0, `gramVector (inr a)` = K_a.)

## Potential.lean
```lean
/-- The parameters of the 2HDM potential, convention of arXiv:1605.03237. -/
structure PotentialParameters where
  m₁₁2 : ℝ; m₂₂2 : ℝ; m₁₂2 : ℂ
  𝓵₁ : ℝ; 𝓵₂ : ℝ; 𝓵₃ : ℝ; 𝓵₄ : ℝ; 𝓵₅ : ℂ; 𝓵₆ : ℂ; 𝓵₇ : ℂ
instance : Zero PotentialParameters

/-- Reparameterization of the quadratic terms for use with the gramVector. -/
noncomputable def PotentialParameters.ξ (P) (μ : Fin 1 ⊕ Fin 3) : ℝ   -- ξ0=(m11+m22)/2, ξ_1=-Re m12, ξ_2=Im m12, ξ_3=(m11-m22)/2

/-- Reparameterization of the quartic terms for use with the gramVector. -/
noncomputable def PotentialParameters.η (P) : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ   -- симметричная 4x4 матрица из 𝓵₁..𝓵₇ (явные формулы в файле)

/-- Example of potential parameters, counterexample to the stability condition of hep-ph/0605184:
    potential = 2 * (⟪Φ1,Φ2⟫_ℂ).im + ‖Φ1 - Φ2‖ ^ 4 -/
def PotentialParameters.stabilityCounterExample : PotentialParameters

/-- The mass term of the 2HDM potential. -/
noncomputable def massTerm (P) (H : TwoHiggsDoublet) : ℝ :=
  P.m₁₁2 * ‖H.Φ1‖ ^ 2 + P.m₂₂2 * ‖H.Φ2‖ ^ 2 - (P.m₁₂2 * ⟪H.Φ1, H.Φ2⟫_ℂ + conj P.m₁₂2 * ⟪H.Φ2, H.Φ1⟫_ℂ).re

/-- The quartic term of the 2HDM potential (λ1..λ7 terms in ‖Φi‖, ⟪Φ1,Φ2⟫_ℂ). -/
noncomputable def quarticTerm (P) (H : TwoHiggsDoublet) : ℝ

/-- The potential of the two Higgs doublet model. -/
noncomputable def potential (P) (H) : ℝ := massTerm P H + quarticTerm P H

/-- The condition that the potential is stable. -/
def PotentialIsStable (P : PotentialParameters) : Prop := ∃ c : ℝ, ∀ H : TwoHiggsDoublet, c ≤ potential P H

/-- Related to the mass term; equivalent to J2 in hep-ph/0605184. -/
noncomputable def massTermReduced (P) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  P.ξ (Sum.inl 0) + ∑ μ, P.ξ (Sum.inr μ) * k μ

/-- Related to the quartic term; equivalent to J4 in hep-ph/0605184. -/
noncomputable def quarticTermReduced (P) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  P.η (Sum.inl 0) (Sum.inl 0) + 2 * ∑ b, k b * P.η (Sum.inl 0) (Sum.inr b) +
  ∑ a, ∑ b, k a * k b * P.η (Sum.inr a) (Sum.inr b)
```
Чего в пакете НЕТ (важно для отчёта): определений K0/K-вектора как физических величин вне `gramVector`, матрицы E и вектора η как отдельных объектов, f(u), g(u), множества I, Strong/Weak/Marginal stability, параметризации Gunion (λ1..λ7, v1, v2, ξ) и действия SO(3) на параметры.
