# Пакет определений: 2HDM (автосборка las_pack.py)

Источник: PhysLib, файлов: 3. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 85).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 1.
Объявлений в пакете: 15.

## Particles/BeyondTheStandardModel/TwoHDM/Basic.lean
```lean
open StandardModel

/-- The configuration space of the two Higgs doublet model. In otherwords, the underlying vector space associated with the model. -/
structure TwoHiggsDoublet
 where
  /-- The first Higgs doublet. -/
  Φ1 : HiggsVec
  /-- The second Higgs doublet. -/
  Φ2 : HiggsVec

namespace TwoHiggsDoublet

open InnerProductSpace

noncomputable instance : SMul StandardModel.GaugeGroupI TwoHiggsDoublet

noncomputable instance : MulAction StandardModel.GaugeGroupI TwoHiggsDoublet

end TwoHiggsDoublet
```

## Particles/BeyondTheStandardModel/TwoHDM/GramMatrix.lean
```lean
namespace TwoHiggsDoublet

open InnerProductSpace

open StandardModel

/-- The Gram matrix of the two Higgs doublet. This matrix is used in https://arxiv.org/abs/hep-ph/0605184. [ref: arxiv_hep_ph_0605184] -/
noncomputable def gramMatrix (H : TwoHiggsDoublet) : Matrix (Fin 2) (Fin 2) ℂ
  := !![⟪H.Φ1, H.Φ1⟫_ℂ, ⟪H.Φ2, H.Φ1⟫_ℂ; ⟪H.Φ1, H.Φ2⟫_ℂ, ⟪H.Φ2, H.Φ2⟫_ℂ]

open ComplexConjugate

/-- A real vector containing the components of the Gram matrix in the Pauli basis. -/
noncomputable def gramVector (H : TwoHiggsDoublet) : Fin 1 ⊕ Fin 3 → ℝ
  := fun μ =>
    2 * PauliMatrix.pauliBasis.repr ⟨gramMatrix H, gramMatrix_selfAdjoint H⟩ μ

open ComplexConjugate

end TwoHiggsDoublet
```

## Particles/BeyondTheStandardModel/TwoHDM/Potential.lean
```lean
namespace TwoHiggsDoublet

open InnerProductSpace

open StandardModel

/-- The parameters of the Two Higgs doublet model potential. Following the convention of https://arxiv.org/pdf/1605.03237 [ref: arxiv_1605_03237]. -/
structure PotentialParameters
 where
  /-- The parameter corresponding to `m₁₁²` in the 2HDM potential. -/
  m₁₁2 : ℝ
  /-- The parameter corresponding to `m₂₂²` in the 2HDM potential. -/
  m₂₂2 : ℝ
  /-- The parameter corresponding to `m₁₂²` in the 2HDM potential. -/
  m₁₂2 : ℂ
  /-- The parameter corresponding to `λ₁` in the 2HDM potential. -/
  𝓵₁ : ℝ
  /-- The parameter corresponding to `λ₂` in the 2HDM potential. -/
  𝓵₂ : ℝ
  /-- The parameter corresponding to `λ₃` in the 2HDM potential. -/
  𝓵₃ : ℝ
  /-- The parameter corresponding to `λ₄` in the 2HDM potential. -/
  𝓵₄ : ℝ
  /-- The parameter corresponding to `λ₅` in the 2HDM potential. -/
  𝓵₅ : ℂ
  /-- The parameter corresponding to `λ₆` in the 2HDM potential. -/
  𝓵₆ : ℂ
  /-- The parameter corresponding to `λ₇` in the 2HDM potential. -/
  𝓵₇ : ℂ

namespace PotentialParameters

instance : Zero PotentialParameters

/-- A reparameterization of the parameters of the quadratic terms of the potential for use with the gramVector. -/
noncomputable def ξ (P : PotentialParameters) (μ : Fin 1 ⊕ Fin 3) : ℝ
  := match μ with
    | .inl 0 => (P.m₁₁2 + P.m₂₂2) / 2
    | .inr 0 => -Complex.re P.m₁₂2
    | .inr 1 => Complex.im P.m₁₂2
    | .inr 2 => (P.m₁₁2 - P.m₂₂2) / 2

/-- A reparameterization of the parameters of the quartic terms of the potential for use with the gramVector. -/
noncomputable def η (P : PotentialParameters) : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ
  | .inl 0, .inl 0 => (P.𝓵₁ + P.𝓵₂ + 2 * P.𝓵₃) / 8
  | .inl 0, .inr 0 => (P.𝓵₆.re + P.𝓵₇.re) / 4
  | .inl 0, .inr 1 => - (P.𝓵₆.im + P.𝓵₇.im) / 4
  | .inl 0, .inr 2 => (P.𝓵₁ - P.𝓵₂) / 8
  | .inr 0, .inl 0 => (P.𝓵₆.re + P.𝓵₇.re) / 4
  | .inr 1, .inl 0 => -(P.𝓵₆.im + P.𝓵₇.im) / 4
  | .inr 2, .inl 0 => (P.𝓵₁ - P.𝓵₂) / 8
  | .inr 0, .inr 0 => (P.𝓵₅.re + P.𝓵₄) / 4
  | .inr 1, .inr 1 => (P.𝓵₄ - P.𝓵₅.re) / 4
  | .inr 2, .inr 2 => (P.𝓵₁ + P.𝓵₂ - 2 * P.𝓵₃) / 8
  | .inr 0, .inr 1 => - P.𝓵₅.im / 4
  | .inr 2, .inr 0 => (P.𝓵₆.re - P.𝓵₇.re) / 4
  | .inr 2, .inr 1 => (P.𝓵₇.im - P.𝓵₆.im) / 4
  | .inr 1, .inr 0 => - P.𝓵₅.im / 4
  | .inr 0, .inr 2 => (P.𝓵₆.re - P.𝓵₇.re) / 4
  | .inr 1, .inr 2 => (P.𝓵₇.im - P.𝓵₆.im) / 4

end PotentialParameters

open ComplexConjugate

/-- The mass term of the two Higgs doublet model potential. -/
noncomputable def massTerm (P : PotentialParameters) (H : TwoHiggsDoublet) : ℝ
  := P.m₁₁2 * ‖H.Φ1‖ ^ 2 + P.m₂₂2 * ‖H.Φ2‖ ^ 2 -
    (P.m₁₂2 * ⟪H.Φ1, H.Φ2⟫_ℂ + conj P.m₁₂2 * ⟪H.Φ2, H.Φ1⟫_ℂ).re

/-- The quartic term of the two Higgs doublet model potential. -/
noncomputable def quarticTerm (P : PotentialParameters) (H : TwoHiggsDoublet) : ℝ
  := 1/2 * P.𝓵₁ * ‖H.Φ1‖ ^ 2 * ‖H.Φ1‖ ^ 2 + 1/2 * P.𝓵₂ * ‖H.Φ2‖ ^ 2 * ‖H.Φ2‖ ^ 2
    + P.𝓵₃ * ‖H.Φ1‖ ^ 2 * ‖H.Φ2‖ ^ 2
    + P.𝓵₄ * ‖⟪H.Φ1, H.Φ2⟫_ℂ‖ ^ 2
    + (1/2 * P.𝓵₅ * ⟪H.Φ1, H.Φ2⟫_ℂ ^ 2 + 1/2 * conj P.𝓵₅ * ⟪H.Φ2, H.Φ1⟫_ℂ ^ 2).re
    + (P.𝓵₆ * ‖H.Φ1‖ ^ 2 * ⟪H.Φ1, H.Φ2⟫_ℂ + conj P.𝓵₆ * ‖H.Φ1‖ ^ 2 * ⟪H.Φ2, H.Φ1⟫_ℂ).re
    + (P.𝓵₇ * ‖H.Φ2‖ ^ 2 * ⟪H.Φ1, H.Φ2⟫_ℂ + conj P.𝓵₇ * ‖H.Φ2‖ ^ 2 * ⟪H.Φ2, H.Φ1⟫_ℂ).re

/-- The potential of the two Higgs doublet model. -/
noncomputable def potential (P : PotentialParameters) (H : TwoHiggsDoublet) : ℝ
  := massTerm P H + quarticTerm P H

/-- The condition that the potential is stable. -/
def PotentialIsStable (P : PotentialParameters) : Prop
  := ∃ c : ℝ, ∀ H : TwoHiggsDoublet, c ≤ potential P H

open Real

/-- A function related to the mass term of the potential, used in the stableness condition and equivalent to the term `J2` in https://arxiv.org/abs/hep-ph/0605184 [ref: arxiv_hep_ph_0605184]. -/
noncomputable def massTermReduced (P : PotentialParameters) (k : EuclideanSpace ℝ (Fin 3)) : ℝ
  := P.ξ (Sum.inl 0) + ∑ μ, P.ξ (Sum.inr μ) * k μ

/-- A function related to the quartic term of the potential, used in the stableness condition and equivalent to the term `J4` in https://arxiv.org/abs/hep-ph/0605184 [ref: arxiv_hep_ph_0605184]. -/
noncomputable def quarticTermReduced (P : PotentialParameters) (k : EuclideanSpace ℝ (Fin 3)) : ℝ
  := P.η (Sum.inl 0) (Sum.inl 0) + 2 * ∑ b, k b * P.η (Sum.inl 0) (Sum.inr b) +
    ∑ a, ∑ b, k a * k b * P.η (Sum.inr a) (Sum.inr b)

end TwoHiggsDoublet
```

<!--LASPACK-NAMES-->
N	TwoHiggsDoublet	TwoHiggsDoublet	structure
N	TwoHiggsDoublet.gramMatrix	gramMatrix	def
N	TwoHiggsDoublet.gramVector	gramVector	def
N	TwoHiggsDoublet.PotentialParameters	PotentialParameters	structure
N	TwoHiggsDoublet.PotentialParameters.ξ	ξ	def
N	TwoHiggsDoublet.PotentialParameters.η	η	def
N	TwoHiggsDoublet.massTerm	massTerm	def
N	TwoHiggsDoublet.quarticTerm	quarticTerm	def
N	TwoHiggsDoublet.potential	potential	def
N	TwoHiggsDoublet.PotentialIsStable	PotentialIsStable	def
N	TwoHiggsDoublet.massTermReduced	massTermReduced	def
N	TwoHiggsDoublet.quarticTermReduced	quarticTermReduced	def
F	TwoHiggsDoublet	Φ1
F	TwoHiggsDoublet	Φ2
F	TwoHiggsDoublet.PotentialParameters	m₁₁2
F	TwoHiggsDoublet.PotentialParameters	m₂₂2
F	TwoHiggsDoublet.PotentialParameters	m₁₂2
F	TwoHiggsDoublet.PotentialParameters	𝓵₁
F	TwoHiggsDoublet.PotentialParameters	𝓵₂
F	TwoHiggsDoublet.PotentialParameters	𝓵₃
F	TwoHiggsDoublet.PotentialParameters	𝓵₄
F	TwoHiggsDoublet.PotentialParameters	𝓵₅
F	TwoHiggsDoublet.PotentialParameters	𝓵₆
F	TwoHiggsDoublet.PotentialParameters	𝓵₇
S	TwoHiggsDoublet.gramMatrix	TwoHiggsDoublet
S	TwoHiggsDoublet.gramVector	TwoHiggsDoublet
S	TwoHiggsDoublet.PotentialParameters.ξ	PotentialParameters
S	TwoHiggsDoublet.PotentialParameters.η	PotentialParameters
S	TwoHiggsDoublet.massTerm	PotentialParameters
S	TwoHiggsDoublet.quarticTerm	PotentialParameters
S	TwoHiggsDoublet.potential	PotentialParameters
S	TwoHiggsDoublet.PotentialIsStable	PotentialParameters
S	TwoHiggsDoublet.massTermReduced	PotentialParameters
S	TwoHiggsDoublet.quarticTermReduced	PotentialParameters
<!--/LASPACK-NAMES-->
