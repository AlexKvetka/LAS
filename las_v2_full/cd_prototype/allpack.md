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
# Пакет определений: 2HDM (автосборка las_pack.py)

Источник: PhysLib, файлов: 5. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 43).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 0.
Объявлений в пакете: 61.

## Particles/StandardModel/AnomalyCancellation/Basic.lean
```lean
open Nat

open BigOperators

/-- Associate to each (including RHN) SM fermion a set of charges -/
@[simps!] def SMCharges (n : ℕ) : ACCSystemCharges
  := ⟨5 * n⟩

/-- The vector space associated with a single species of fermions. -/
@[simps!] def SMSpecies (n : ℕ) : ACCSystemCharges
  := ⟨n⟩

namespace SMCharges

variable {n : ℕ}

/-- An equivalence between the set `(SMCharges n).charges` and the set `(Fin 5 → Fin n → ℚ)`. -/
@[simps!] def toSpeciesEquiv : (SMCharges n).Charges ≃ (Fin 5 → Fin (SMSpecies n).numberCharges → ℚ)
  := ((Equiv.curry _ _ _).symm.trans ((@finProdFinEquiv 5
      (SMSpecies n).numberCharges).arrowCongr (Equiv.refl ℚ))).symm

/-- For a given `i ∈ Fin 5`, the projection of a charge onto that species. -/
@[simps!] def toSpecies (i : Fin 5) : (SMCharges n).Charges →ₗ[ℚ] (SMSpecies n).Charges
  where
    toFun S := toSpeciesEquiv S i
    map_add' _ _ := by rfl
    map_smul' _ _ := by rfl

/-- The `Q` charges as a map `Fin n → ℚ`. -/
abbrev Q
  := @toSpecies n 0

/-- The `U` charges as a map `Fin n → ℚ`. -/
abbrev U
  := @toSpecies n 1

/-- The `D` charges as a map `Fin n → ℚ`. -/
abbrev D
  := @toSpecies n 2

/-- The `L` charges as a map `Fin n → ℚ`. -/
abbrev L
  := @toSpecies n 3

/-- The `E` charges as a map `Fin n → ℚ`. -/
abbrev E
  := @toSpecies n 4

end SMCharges

namespace SMACCs

open SMCharges

variable {n : ℕ}

/-- The gravitational anomaly equation. -/
def accGrav : (SMCharges n).Charges →ₗ[ℚ] ℚ
  where
    toFun S := ∑ i, (6 * Q S i + 3 * U S i + 3 * D S i + 2 * L S i + E S i)
    map_add' S T := by
      repeat rw [map_add]
      simp only [ACCSystemCharges.chargesAddCommMonoid_add, toSpecies_apply,
        Fin.isValue, mul_add]
      repeat rw [Finset.sum_add_distrib]
      ring
    map_smul' a S := by
      repeat rw [map_smul]
      simp only [HSMul.hSMul, SMul.smul, toSpecies_apply, Fin.isValue,
        eq_ratCast, Rat.cast_eq_id, id_eq]
    -- …

/-- The `SU(2)` anomaly equation. -/
def accSU2 : (SMCharges n).Charges →ₗ[ℚ] ℚ
  where
    toFun S := ∑ i, (3 * Q S i + L S i)
    map_add' S T := by
      repeat rw [map_add]
      simp only [ACCSystemCharges.chargesAddCommMonoid_add, toSpecies_apply,
        Fin.isValue, mul_add]
      repeat rw [Finset.sum_add_distrib]
      ring
    map_smul' a S := by
      repeat rw [map_smul]
      simp only [ HSMul.hSMul, SMul.smul, toSpecies_apply, Fin.isValue,
        eq_ratCast, Rat.cast_eq_id, id_eq]
    -- …

/-- The `SU(3)` anomaly equations. -/
def accSU3 : (SMCharges n).Charges →ₗ[ℚ] ℚ
  where
    toFun S := ∑ i, (2 * Q S i + U S i + D S i)
    map_add' S T := by
      repeat rw [map_add]
      simp only [ACCSystemCharges.chargesAddCommMonoid_add, toSpecies_apply,
        Fin.isValue, mul_add]
      repeat rw [Finset.sum_add_distrib]
      ring
    map_smul' a S := by
      repeat rw [map_smul]
      simp only [HSMul.hSMul, SMul.smul, toSpecies_apply, Fin.isValue,
        eq_ratCast, Rat.cast_eq_id, id_eq]
    -- …

/-- The `Y²` anomaly equation. -/
def accYY : (SMCharges n).Charges →ₗ[ℚ] ℚ
  where
    toFun S := ∑ i, (Q S i + 8 * U S i + 2 * D S i + 3 * L S i
      + 6 * E S i)
    map_add' S T := by
      repeat rw [map_add]
      simp only [ACCSystemCharges.chargesAddCommMonoid_add, toSpecies_apply,
        Fin.isValue, mul_add]
      repeat rw [Finset.sum_add_distrib]
      ring
    map_smul' a S := by
      repeat rw [map_smul]
      simp only [HSMul.hSMul, SMul.smul, toSpecies_apply, Fin.isValue,
    -- …

/-- The quadratic bilinear map. -/
@[simps!] def quadBiLin : BiLinearSymm (SMCharges n).Charges
  := BiLinearSymm.mk₂
    (fun S => ∑ i, (Q S.1 i * Q S.2 i +
      - 2 * (U S.1 i * U S.2 i) +
      D S.1 i * D S.2 i +
      (- 1) * (L S.1 i * L S.2 i) +
      E S.1 i * E S.2 i))
    (by
      intro a S T
      simp only
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro i
    -- …

/-- The quadratic anomaly cancellation condition. -/
@[simp] def accQuad : HomogeneousQuadratic (SMCharges n).Charges
  := (@quadBiLin n).toHomogeneousQuad

/-- The trilinear function defining the cubic. -/
@[simps!] def cubeTriLin : TriLinearSymm (SMCharges n).Charges
  := TriLinearSymm.mk₃
    (fun S => ∑ i, (6 * ((Q S.1 i) * (Q S.2.1 i) * (Q S.2.2 i))
      + 3 * ((U S.1 i) * (U S.2.1 i) * (U S.2.2 i))
      + 3 * ((D S.1 i) * (D S.2.1 i) * (D S.2.2 i))
      + 2 * ((L S.1 i) * (L S.2.1 i) * (L S.2.2 i))
      + ((E S.1 i) * (E S.2.1 i) * (E S.2.2 i))))
    (by
      intro a S T R
      simp only
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro i
    -- …

/-- The cubic acc. -/
@[simp] def accCube : HomogeneousCubic (SMCharges n).Charges
  := cubeTriLin.toCubic

end SMACCs
```

## Particles/StandardModel/AnomalyCancellation/NoGrav/Basic.lean
```lean
namespace SM

open SMCharges

open SMACCs

open BigOperators

/-- The ACC system for the standard model without RHN and without the gravitational ACC. -/
@[simps!] def SMNoGrav (n : ℕ) : ACCSystem
  where
    toACCSystemCharges := SMCharges n
    numberLinear := 2
    linearACCs := fun i =>
      match i with
      | 0 => @accSU2 n
      | 1 => accSU3
    numberQuadratic := 0
    quadraticACCs := by
      intro i
      exact Fin.elim0 i
    cubicACC := accCube

namespace SMNoGrav

variable {n : ℕ}

/-- An element of `charges` which satisfies the linear ACCs gives us a element of `AnomalyFreeLinear`. -/
def chargeToLinear (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0) :
    (SMNoGrav n).LinSols
  := ⟨S, by
      intro i
      match i with
      | ⟨0, _⟩ => exact hSU2
      | ⟨1, _⟩ => exact hSU3⟩

/-- An element of `AnomalyFreeLinear` which satisfies the quadratic ACCs gives us a element of `AnomalyFreeQuad`. -/
def linearToQuad (S : (SMNoGrav n).LinSols) : (SMNoGrav n).QuadSols
  := ⟨S, by
      intro i
      exact Fin.elim0 i⟩

/-- An element of `AnomalyFreeQuad` which satisfies the quadratic ACCs gives us a element of `AnomalyFree`. -/
def quadToAF (S : (SMNoGrav n).QuadSols) (hc : accCube S.val = 0) :
    (SMNoGrav n).Sols
  := ⟨S, hc⟩

/-- An element of `charges` which satisfies the linear and quadratic ACCs gives us a element of `AnomalyFreeQuad`. -/
def chargeToQuad (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0) :
    (SMNoGrav n).QuadSols
  := linearToQuad $ chargeToLinear S hSU2 hSU3

/-- An element of `charges` which satisfies the linear, quadratic and cubic ACCs gives us a element of `AnomalyFree`. -/
def chargeToAF (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0)
    (hc : accCube S = 0) : (SMNoGrav n).Sols
  := quadToAF (chargeToQuad S hSU2 hSU3) hc

/-- An element of `AnomalyFreeLinear` which satisfies the quadratic and cubic ACCs gives us a element of `AnomalyFree`. -/
def linearToAF (S : (SMNoGrav n).LinSols)
    (hc : accCube S.val = 0) : (SMNoGrav n).Sols
  := quadToAF (linearToQuad S) hc

end SMNoGrav

end SM
```

## Particles/StandardModel/AnomalyCancellation/NoGrav/One/LinearParameterization.lean
```lean
namespace SM

namespace SMNoGrav

namespace One

open SMCharges

open SMACCs

open BigOperators

/-- The parameters for a linear parameterization to the solution of the linear ACCs. -/
structure linearParameters
 where
  /-- The parameter `Q'`. -/
  Q' : ℚ
  /-- The parameter `Y`. -/
  Y : ℚ
  /-- The parameter `E'`. -/
  E' : ℚ

namespace linearParameters

/-- The map from the linear parameters to elements of `(SMNoGrav 1).charges`. -/
def asCharges (S : linearParameters) : (SMNoGrav 1).Charges
  := fun i =>
    match i with
    | (0 : Fin 5) => S.Q'
    | (1 : Fin 5) => S.Y - S.Q'
    | (2 : Fin 5) => - (S.Y + S.Q')
    | (3: Fin 5) => - 3 * S.Q'
    | (4 : Fin 5) => S.E'

/-- The map from the linear parameters to elements of `(SMNoGrav 1).LinSols`. -/
def asLinear (S : linearParameters) : (SMNoGrav 1).LinSols
  := chargeToLinear S.asCharges (by
      simp only [accSU2, toSpecies_apply_asCharges, Fin.isValue, sum_SMSpecies_numberCharges_one,
        LinearMap.coe_mk, AddHom.coe_mk]
      simp [asCharges])
      (by
      simp only [accSU3, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one,
        LinearMap.coe_mk, AddHom.coe_mk, speciesVal, asCharges, neg_add_rev]
      ring)

/-- The bijection between the type of linear parameters and `(SMNoGrav 1).LinSols`. -/
def bijection : linearParameters ≃ (SMNoGrav 1).LinSols
  where
    toFun S := S.asLinear
    invFun S := ⟨SMCharges.Q S.val (0 : Fin 1), (SMCharges.U S.val (0 : Fin 1) -
        SMCharges.D S.val (0 : Fin 1))/2,
        SMCharges.E S.val (0 : Fin 1)⟩
    left_inv S := by
      apply linearParameters.ext
      · rfl
      · simp only [Fin.isValue]
        rw [asLinear_val]
        simp only [toSpecies_apply_eq, Fin.isValue]
        rw [speciesVal]
    -- …

/-- The bijection between the linear parameters and `(SMNoGrav 1).LinSols` in the special case when Q and E are both not zero. -/
def bijectionQEZero : {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0} ≃
    {S : (SMNoGrav 1).LinSols // Q S.val (0 : Fin 1) ≠ 0 ∧ E S.val (0 : Fin 1) ≠ 0}
  where
    toFun S := ⟨bijection S, S.2⟩
    invFun S := ⟨bijection.symm S, S.2⟩
    left_inv S := Subtype.ext (bijection.left_inv S.1)
    right_inv S := Subtype.ext (bijection.right_inv S.1)

end linearParameters

/-- The parameters for solutions to the linear ACCs with the condition that Q and E are non-zero. -/
structure linearParametersQENeqZero
 where
  /-- The parameter `x`. -/
  x : ℚ
  /-- The parameter `v`. -/
  v : ℚ
  /-- The parameter `w`. -/
  w : ℚ
  hx : x ≠ 0
  hvw : v + w ≠ 0

namespace linearParametersQENeqZero

/-- A map from `linearParametersQENeqZero` to `linearParameters`. -/
@[simps!] def toLinearParameters (S : linearParametersQENeqZero) :
    {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}
  := ⟨⟨S.x, 3 * S.x * (S.v - S.w) / (S.v + S.w), - 6 * S.x / (S.v + S.w)⟩,
      by
        apply And.intro S.hx
        simp only [neg_mul, ne_eq, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
          false_or]
        rw [not_or]
        exact And.intro S.hx S.hvw⟩

/-- A map from `linearParameters` to `linearParametersQENeqZero` in the special case when `Q'` and `E'` of the linear parameters are non-zero. -/
@[simps!] def tolinearParametersQNeqZero (S : {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}) :
    linearParametersQENeqZero
  := ⟨S.1.Q', - (3 * S.1.Q' + S.1.Y) / S.1.E', - (3 * S.1.Q' - S.1.Y)/ S.1.E', S.2.1,
      by
        simp only [ne_eq, neg_add_rev, neg_sub]
        field_simp
        ring_nf
        simp only [neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, or_false]
        simpa using S.2⟩

/-- A bijection between the type `linearParametersQENeqZero` and linear parameters with `Q'` and `E'` non-zero. -/
@[simps!] def bijectionLinearParameters :
    linearParametersQENeqZero ≃ {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}
  where
    toFun := toLinearParameters
    invFun := tolinearParametersQNeqZero
    left_inv S := by
      have hvw := S.hvw
      have hQ := S.hx
      apply linearParametersQENeqZero.ext
      · rfl
      · simp only [tolinearParametersQNeqZero_v, toLinearParameters_coe_Y, toLinearParameters_coe_Q',
        toLinearParameters_coe_E']
        field_simp
        ring
    -- …

/-- The bijection between `linearParametersQENeqZero` and `LinSols` with `Q` and `E` non-zero. -/
def bijection : linearParametersQENeqZero ≃
    {S : (SMNoGrav 1).LinSols // Q S.val (0 : Fin 1) ≠ 0 ∧ E S.val (0 : Fin 1) ≠ 0}
  := bijectionLinearParameters.trans (linearParameters.bijectionQEZero)

end linearParametersQENeqZero

end One

end SMNoGrav

end SM
```

## QFT/AnomalyCancellation/Basic.lean
```lean
/-- A system of charges, specified by the number of charges. -/
structure ACCSystemCharges
 where
  /-- The number of charges. -/
  numberCharges : ℕ

namespace ACCSystemCharges

/-- The charges as functions from `Fin χ.numberCharges → ℚ`. -/
def Charges (χ : ACCSystemCharges) : Type
  := Fin χ.numberCharges → ℚ

/-- An instance to provide the necessary operations and properties for `charges` to form an additive commutative monoid. -/
@[simps!] instance chargesAddCommMonoid (χ : ACCSystemCharges) : AddCommMonoid χ.Charges

/-- An instance to provide the necessary operations and properties for `charges` to form a module over the field `ℚ`. -/
@[simps!] instance chargesModule (χ : ACCSystemCharges) : Module ℚ χ.Charges

instance ChargesAddCommGroup (χ : ACCSystemCharges) : AddCommGroup χ.Charges

/-- The module `χ.Charges` over `ℚ` is finite. -/
instance (χ : ACCSystemCharges) : Module.Finite ℚ χ.Charges

end ACCSystemCharges

/-- The type of charges plus the linear ACCs. -/
structure ACCSystemLinear extends ACCSystemCharges
 where
  /-- The number of linear ACCs. -/
  numberLinear : ℕ
  /-- The linear ACCs. -/
  linearACCs : Fin numberLinear → (toACCSystemCharges.Charges →ₗ[ℚ] ℚ)

namespace ACCSystemLinear

/-- The type of solutions to the linear ACCs. -/
structure LinSols (χ : ACCSystemLinear)
 where
  /-- The underlying charge. -/
  val : χ.1.Charges
  /-- The condition that the charge satisfies the linear ACCs. -/
  linearSol : ∀ i : Fin χ.numberLinear, χ.linearACCs i val = 0

/-- An instance providing the operations and properties for `LinSols` to form an additive commutative monoid. -/
@[simps!] instance linSolsAddCommMonoid (χ : ACCSystemLinear) :
    AddCommMonoid χ.LinSols

/-- An instance providing the operations and properties for `LinSols` to form a module over `ℚ`. -/
@[simps!] instance linSolsModule (χ : ACCSystemLinear) : Module ℚ χ.LinSols

instance linSolsAddCommGroup (χ : ACCSystemLinear) : AddCommGroup χ.LinSols

/-- The inclusion of `LinSols` into `charges`. -/
def linSolsIncl (χ : ACCSystemLinear) : χ.LinSols →ₗ[ℚ] χ.Charges
  where
    toFun S := S.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl

end ACCSystemLinear

/-- The type of charges plus the linear ACCs plus the quadratic ACCs. -/
structure ACCSystemQuad extends ACCSystemLinear
 where
  /-- The number of quadratic ACCs. -/
  numberQuadratic : ℕ
  /-- The quadratic ACCs. -/
  quadraticACCs : Fin numberQuadratic → HomogeneousQuadratic toACCSystemCharges.Charges

namespace ACCSystemQuad

/-- The type of solutions to the linear and quadratic ACCs. -/
structure QuadSols (χ : ACCSystemQuad) extends χ.LinSols
 where
  /-- The condition that the charge satisfies the quadratic ACCs. -/
  quadSol : ∀ i : Fin χ.numberQuadratic, (χ.quadraticACCs i) val = 0

/-- An instance giving the properties and structures to define an action of `ℚ` on `QuadSols`. -/
instance quadSolsMulAction (χ : ACCSystemQuad) : MulAction ℚ χ.QuadSols

/-- The inclusion of quadratic solutions into linear solutions. -/
def quadSolsInclLinSols (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.LinSols
  where
    toFun := QuadSols.toLinSols
    map_smul' _ _ := rfl

/-- The inclusion of the linear solutions into the quadratic solutions, where there is no quadratic equations (i.e. no U(1)'s in the underlying gauge group). -/
def linSolsInclQuadSolsZero (χ : ACCSystemQuad) (h : χ.numberQuadratic = 0) :
    χ.LinSols →[ℚ] χ.QuadSols
  where
    toFun S := ⟨S, by intro i; rw [h] at i; exact Fin.elim0 i⟩
    map_smul' _ _ := rfl

/-- The inclusion of quadratic solutions into all charges. -/
def quadSolsIncl (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.Charges
  := MulActionHom.comp χ.linSolsIncl.toMulActionHom χ.quadSolsInclLinSols

end ACCSystemQuad

/-- The type of charges plus the anomaly cancellation conditions. In many physical settings these conditions are derived formally from the gauge group and the fermionic representations. They arise from triangle Feynman diagrams, and can also be obtained using index-theoretic or characteristic-class constructions. In this file, we take the resulting conditions as input data: linear, quadratic and cubic homogeneous forms on the space of rational charges. -/
structure ACCSystem extends ACCSystemQuad
 where
  /-- The cubic ACC. -/
  cubicACC : HomogeneousCubic toACCSystemCharges.Charges

namespace ACCSystem

/-- The type of solutions to the anomaly cancellation conditions. -/
structure Sols (χ : ACCSystem) extends χ.QuadSols
 where
  /-- The condition that the charge satisfies the cubic ACC. -/
  cubicSol : χ.cubicACC val = 0

/-- A charge `S` is a solution if it extends to a solution. -/
def IsSolution (χ : ACCSystem) (S : χ.Charges) : Prop
  := ∃ (sol : χ.Sols), sol.val = S

/-- An instance giving the properties and structures to define an action of `ℚ` on `Sols`. -/
instance solsMulAction (χ : ACCSystem) : MulAction ℚ χ.Sols

/-- The inclusion of `Sols` into `QuadSols`. -/
def solsInclQuadSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.QuadSols
  where
    toFun := Sols.toQuadSols
    map_smul' _ _ := rfl

/-- The inclusion of `Sols` into `LinSols`. -/
def solsInclLinSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.LinSols
  := MulActionHom.comp χ.quadSolsInclLinSols χ.solsInclQuadSols

/-- The inclusion of `Sols` into `LinSols`. -/
def solsIncl (χ : ACCSystem) : χ.Sols →[ℚ] χ.Charges
  := MulActionHom.comp χ.quadSolsIncl χ.solsInclQuadSols

/-- The structure of a map between two ACCSystems. -/
structure Hom (χ η : ACCSystem)
 where
  /-- The linear map between vector spaces of charges. -/
  charges : χ.Charges →ₗ[ℚ] η.Charges
  /-- The map between solutions. -/
  anomalyFree : χ.Sols → η.Sols
  /-- The condition that the map commutes with the relevant inclusions. -/
  commute : charges ∘ χ.solsIncl = η.solsIncl ∘ anomalyFree

/-- The definition of composition between two ACCSystems. -/
def Hom.comp {χ η ε : ACCSystem} (g : Hom η ε) (f : Hom χ η) : Hom χ ε
  where
    charges := LinearMap.comp g.charges f.charges
    anomalyFree := g.anomalyFree ∘ f.anomalyFree
    commute := by rw [LinearMap.coe_comp, Function.comp_assoc, f.commute,
      ← Function.comp_assoc, g.commute, Function.comp_assoc]

end ACCSystem
```

<!--LASPACK-NAMES-->
N	SMCharges	SMCharges	def
N	SMSpecies	SMSpecies	def
N	SMCharges.toSpeciesEquiv	toSpeciesEquiv	def
N	SMCharges.toSpecies	toSpecies	def
N	SMCharges.Q	Q	abbrev
N	SMCharges.U	U	abbrev
N	SMCharges.D	D	abbrev
N	SMCharges.L	L	abbrev
N	SMCharges.E	E	abbrev
N	SMACCs.accGrav	accGrav	def
N	SMACCs.accSU2	accSU2	def
N	SMACCs.accSU3	accSU3	def
N	SMACCs.accYY	accYY	def
N	SMACCs.quadBiLin	quadBiLin	def
N	SMACCs.accQuad	accQuad	def
N	SMACCs.cubeTriLin	cubeTriLin	def
N	SMACCs.accCube	accCube	def
N	SM.SMNoGrav	SMNoGrav	def
N	SM.SMNoGrav.chargeToLinear	chargeToLinear	def
N	SM.SMNoGrav.linearToQuad	linearToQuad	def
N	SM.SMNoGrav.quadToAF	quadToAF	def
N	SM.SMNoGrav.chargeToQuad	chargeToQuad	def
N	SM.SMNoGrav.chargeToAF	chargeToAF	def
N	SM.SMNoGrav.linearToAF	linearToAF	def
N	SM.SMNoGrav.One.linearParameters	linearParameters	structure
N	SM.SMNoGrav.One.linearParameters.asCharges	asCharges	def
N	SM.SMNoGrav.One.linearParameters.asLinear	asLinear	def
N	SM.SMNoGrav.One.linearParameters.bijection	bijection	def
N	SM.SMNoGrav.One.linearParameters.bijectionQEZero	bijectionQEZero	def
N	SM.SMNoGrav.One.linearParametersQENeqZero	linearParametersQENeqZero	structure
N	SM.SMNoGrav.One.linearParametersQENeqZero.toLinearParameters	toLinearParameters	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.tolinearParametersQNeqZero	tolinearParametersQNeqZero	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.bijectionLinearParameters	bijectionLinearParameters	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.bijection	bijection	def
N	ACCSystemCharges	ACCSystemCharges	structure
N	ACCSystemCharges.Charges	Charges	def
N	ACCSystemLinear	ACCSystemLinear	structure
N	ACCSystemLinear.LinSols	LinSols	structure
N	ACCSystemLinear.linSolsIncl	linSolsIncl	def
N	ACCSystemQuad	ACCSystemQuad	structure
N	ACCSystemQuad.QuadSols	QuadSols	structure
N	ACCSystemQuad.quadSolsInclLinSols	quadSolsInclLinSols	def
N	ACCSystemQuad.linSolsInclQuadSolsZero	linSolsInclQuadSolsZero	def
N	ACCSystemQuad.quadSolsIncl	quadSolsIncl	def
N	ACCSystem	ACCSystem	structure
N	ACCSystem.Sols	Sols	structure
N	ACCSystem.IsSolution	IsSolution	def
N	ACCSystem.solsInclQuadSols	solsInclQuadSols	def
N	ACCSystem.solsInclLinSols	solsInclLinSols	def
N	ACCSystem.solsIncl	solsIncl	def
N	ACCSystem.Hom	Hom	structure
N	ACCSystem.Hom.comp	Hom.comp	def
F	SM.SMNoGrav.One.linearParameters	Q'
F	SM.SMNoGrav.One.linearParameters	Y
F	SM.SMNoGrav.One.linearParameters	E'
F	SM.SMNoGrav.One.linearParametersQENeqZero	x
F	SM.SMNoGrav.One.linearParametersQENeqZero	v
F	SM.SMNoGrav.One.linearParametersQENeqZero	w
F	SM.SMNoGrav.One.linearParametersQENeqZero	hx
F	SM.SMNoGrav.One.linearParametersQENeqZero	hvw
F	ACCSystemCharges	numberCharges
F	ACCSystemLinear	numberLinear
F	ACCSystemLinear	linearACCs
F	ACCSystemLinear.LinSols	val
F	ACCSystemLinear.LinSols	linearSol
F	ACCSystemQuad	numberQuadratic
F	ACCSystemQuad	quadraticACCs
F	ACCSystemQuad.QuadSols	quadSol
F	ACCSystem	cubicACC
F	ACCSystem.Sols	cubicSol
F	ACCSystem.Hom	charges
F	ACCSystem.Hom	anomalyFree
F	ACCSystem.Hom	commute
S	SMCharges	ℕ
S	SMSpecies	ℕ
S	SMCharges.toSpecies	Fin
S	SM.SMNoGrav	ℕ
S	SM.SMNoGrav.One.linearParameters.asCharges	linearParameters
S	SM.SMNoGrav.One.linearParameters.asLinear	linearParameters
S	SM.SMNoGrav.One.linearParametersQENeqZero.toLinearParameters	linearParametersQENeqZero
S	SM.SMNoGrav.One.linearParametersQENeqZero.tolinearParametersQNeqZero	{S
S	ACCSystemCharges.Charges	ACCSystemCharges
S	ACCSystemLinear.linSolsIncl	ACCSystemLinear
S	ACCSystemQuad.quadSolsInclLinSols	ACCSystemQuad
S	ACCSystemQuad.linSolsInclQuadSolsZero	ACCSystemQuad
S	ACCSystemQuad.quadSolsIncl	ACCSystemQuad
S	ACCSystem.IsSolution	ACCSystem
S	ACCSystem.solsInclQuadSols	ACCSystem
S	ACCSystem.solsInclLinSols	ACCSystem
S	ACCSystem.solsIncl	ACCSystem
<!--/LASPACK-NAMES-->
# Пакет определений: QED-AC (автосборка las_pack.py)

Источник: PhysLib, файлов: 17. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 259).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 0.
Объявлений в пакете: 113.

## QFT/AnomalyCancellation/Basic.lean
```lean
/-- A system of charges, specified by the number of charges. -/
structure ACCSystemCharges
 where
  /-- The number of charges. -/
  numberCharges : ℕ

namespace ACCSystemCharges

/-- The charges as functions from `Fin χ.numberCharges → ℚ`. -/
def Charges (χ : ACCSystemCharges) : Type
  := Fin χ.numberCharges → ℚ

/-- An instance to provide the necessary operations and properties for `charges` to form an additive commutative monoid. -/
@[simps!] instance chargesAddCommMonoid (χ : ACCSystemCharges) : AddCommMonoid χ.Charges

/-- An instance to provide the necessary operations and properties for `charges` to form a module over the field `ℚ`. -/
@[simps!] instance chargesModule (χ : ACCSystemCharges) : Module ℚ χ.Charges

instance ChargesAddCommGroup (χ : ACCSystemCharges) : AddCommGroup χ.Charges

/-- The module `χ.Charges` over `ℚ` is finite. -/
instance (χ : ACCSystemCharges) : Module.Finite ℚ χ.Charges

end ACCSystemCharges

/-- The type of charges plus the linear ACCs. -/
structure ACCSystemLinear extends ACCSystemCharges
 where
  /-- The number of linear ACCs. -/
  numberLinear : ℕ
  /-- The linear ACCs. -/
  linearACCs : Fin numberLinear → (toACCSystemCharges.Charges →ₗ[ℚ] ℚ)

namespace ACCSystemLinear

/-- The type of solutions to the linear ACCs. -/
structure LinSols (χ : ACCSystemLinear)
 where
  /-- The underlying charge. -/
  val : χ.1.Charges
  /-- The condition that the charge satisfies the linear ACCs. -/
  linearSol : ∀ i : Fin χ.numberLinear, χ.linearACCs i val = 0

/-- An instance providing the operations and properties for `LinSols` to form an additive commutative monoid. -/
@[simps!] instance linSolsAddCommMonoid (χ : ACCSystemLinear) :
    AddCommMonoid χ.LinSols

/-- An instance providing the operations and properties for `LinSols` to form a module over `ℚ`. -/
@[simps!] instance linSolsModule (χ : ACCSystemLinear) : Module ℚ χ.LinSols

instance linSolsAddCommGroup (χ : ACCSystemLinear) : AddCommGroup χ.LinSols

/-- The inclusion of `LinSols` into `charges`. -/
def linSolsIncl (χ : ACCSystemLinear) : χ.LinSols →ₗ[ℚ] χ.Charges
  where
    toFun S := S.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl

end ACCSystemLinear

/-- The type of charges plus the linear ACCs plus the quadratic ACCs. -/
structure ACCSystemQuad extends ACCSystemLinear
 where
  /-- The number of quadratic ACCs. -/
  numberQuadratic : ℕ
  /-- The quadratic ACCs. -/
  quadraticACCs : Fin numberQuadratic → HomogeneousQuadratic toACCSystemCharges.Charges

namespace ACCSystemQuad

/-- The type of solutions to the linear and quadratic ACCs. -/
structure QuadSols (χ : ACCSystemQuad) extends χ.LinSols
 where
  /-- The condition that the charge satisfies the quadratic ACCs. -/
  quadSol : ∀ i : Fin χ.numberQuadratic, (χ.quadraticACCs i) val = 0

/-- An instance giving the properties and structures to define an action of `ℚ` on `QuadSols`. -/
instance quadSolsMulAction (χ : ACCSystemQuad) : MulAction ℚ χ.QuadSols

/-- The inclusion of quadratic solutions into linear solutions. -/
def quadSolsInclLinSols (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.LinSols
  where
    toFun := QuadSols.toLinSols
    map_smul' _ _ := rfl

/-- The inclusion of the linear solutions into the quadratic solutions, where there is no quadratic equations (i.e. no U(1)'s in the underlying gauge group). -/
def linSolsInclQuadSolsZero (χ : ACCSystemQuad) (h : χ.numberQuadratic = 0) :
    χ.LinSols →[ℚ] χ.QuadSols
  where
    toFun S := ⟨S, by intro i; rw [h] at i; exact Fin.elim0 i⟩
    map_smul' _ _ := rfl

/-- The inclusion of quadratic solutions into all charges. -/
def quadSolsIncl (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.Charges
  := MulActionHom.comp χ.linSolsIncl.toMulActionHom χ.quadSolsInclLinSols

end ACCSystemQuad

/-- The type of charges plus the anomaly cancellation conditions. In many physical settings these conditions are derived formally from the gauge group and the fermionic representations. They arise from triangle Feynman diagrams, and can also be obtained using index-theoretic or characteristic-class constructions. In this file, we take the resulting conditions as input data: linear, quadratic and cubic homogeneous forms on the space of rational charges. -/
structure ACCSystem extends ACCSystemQuad
 where
  /-- The cubic ACC. -/
  cubicACC : HomogeneousCubic toACCSystemCharges.Charges

namespace ACCSystem

/-- The type of solutions to the anomaly cancellation conditions. -/
structure Sols (χ : ACCSystem) extends χ.QuadSols
 where
  /-- The condition that the charge satisfies the cubic ACC. -/
  cubicSol : χ.cubicACC val = 0

/-- A charge `S` is a solution if it extends to a solution. -/
def IsSolution (χ : ACCSystem) (S : χ.Charges) : Prop
  := ∃ (sol : χ.Sols), sol.val = S

/-- An instance giving the properties and structures to define an action of `ℚ` on `Sols`. -/
instance solsMulAction (χ : ACCSystem) : MulAction ℚ χ.Sols

/-- The inclusion of `Sols` into `QuadSols`. -/
def solsInclQuadSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.QuadSols
  where
    toFun := Sols.toQuadSols
    map_smul' _ _ := rfl

/-- The inclusion of `Sols` into `LinSols`. -/
def solsInclLinSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.LinSols
  := MulActionHom.comp χ.quadSolsInclLinSols χ.solsInclQuadSols

/-- The inclusion of `Sols` into `LinSols`. -/
def solsIncl (χ : ACCSystem) : χ.Sols →[ℚ] χ.Charges
  := MulActionHom.comp χ.quadSolsIncl χ.solsInclQuadSols

/-- The structure of a map between two ACCSystems. -/
structure Hom (χ η : ACCSystem)
 where
  /-- The linear map between vector spaces of charges. -/
  charges : χ.Charges →ₗ[ℚ] η.Charges
  /-- The map between solutions. -/
  anomalyFree : χ.Sols → η.Sols
  /-- The condition that the map commutes with the relevant inclusions. -/
  commute : charges ∘ χ.solsIncl = η.solsIncl ∘ anomalyFree

/-- The definition of composition between two ACCSystems. -/
def Hom.comp {χ η ε : ACCSystem} (g : Hom η ε) (f : Hom χ η) : Hom χ ε
  where
    charges := LinearMap.comp g.charges f.charges
    anomalyFree := g.anomalyFree ∘ f.anomalyFree
    commute := by rw [LinearMap.coe_comp, Function.comp_assoc, f.commute,
      ← Function.comp_assoc, g.commute, Function.comp_assoc]

end ACCSystem
```

## QFT/QED/AnomalyCancellation/Basic.lean
```lean
open Nat

open Finset

namespace PureU1

open BigOperators

/-- The vector space of charges. -/
@[simps!] def PureU1Charges (n : ℕ) : ACCSystemCharges
  := ⟨n⟩

open BigOperators in

/-- The gravitational anomaly. -/
def accGrav (n : ℕ) : ((PureU1Charges n).Charges →ₗ[ℚ] ℚ)
  where
    toFun S := ∑ i : Fin n, S i
    map_add' S T := Finset.sum_add_distrib
    map_smul' a S := by
      simp only [HSMul.hSMul, SMul.smul, eq_ratCast, Rat.cast_eq_id, id_eq]
      rw [← Finset.mul_sum]

/-- The symmetric trilinear form used to define the cubic anomaly. -/
@[simps!] def accCubeTriLinSymm {n : ℕ} : TriLinearSymm (PureU1Charges n).Charges
  := TriLinearSymm.mk₃
    (fun S => ∑ i, S.1 i * S.2.1 i * S.2.2 i)
    (by
      intro a S L T
      simp only [HSMul.hSMul, ACCSystemCharges.chargesModule_smul]
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro i
      ring)
    (by
      intro S L T R
      simp only [ACCSystemCharges.chargesAddCommMonoid_add]
    -- …

/-- The cubic anomaly equation. -/
@[simp] def accCube (n : ℕ) : HomogeneousCubic ((PureU1Charges n).Charges)
  := (accCubeTriLinSymm).toCubic

end PureU1

/-- The ACC system for a pure $U(1)$ gauge theory with $n$ fermions. -/
@[simps!] def PureU1 (n : ℕ) : ACCSystem
  where
    numberCharges := n
    numberLinear := 1
    linearACCs := fun i =>
      match i with
      | 0 => PureU1.accGrav n
    numberQuadratic := 0
    quadraticACCs := Fin.elim0
    cubicACC := PureU1.accCube n

/-- An equivalence of vector spaces of charges when the number of fermions is equal. -/
def pureU1EqCharges {n m : ℕ} (h : n = m) :
    (PureU1 n).Charges ≃ₗ[ℚ] (PureU1 m).Charges
  where
    toFun f := f ∘ Fin.cast h.symm
    invFun f := f ∘ Fin.cast h
    map_add' _ _ := rfl
    map_smul' _ _:= rfl
    left_inv _ := rfl
    right_inv _ := rfl

open BigOperators

namespace PureU1

end PureU1
```

## QFT/QED/AnomalyCancellation/BasisLinear.lean
```lean
namespace PureU1

open BigOperators Module

variable {n : ℕ}

namespace BasisLinear

/-- The basis elements as charges, defined to have a `1` in the `j`th position and a `-1` in the last position. -/
def asCharges (j : Fin n) : (PureU1 n.succ).Charges
  := (fun i =>
      if i = j.castSucc then 1
      else if i = Fin.last n then
          - 1
        else 0)

/-- The basis elements as `LinSols`. -/
@[simps!] def asLinSols (j : Fin n) : (PureU1 n.succ).LinSols
  := ⟨asCharges j, by
      intro i
      match i with
      | ⟨0, _⟩=>
      simp only [PureU1_linearACCs, accGrav,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.sum_univ_castSucc]
      rw [Finset.sum_eq_single j]
      · simp only [asCharges, ↓reduceIte]
        have hn : ¬ (Fin.last n = Fin.castSucc j) := Fin.ne_of_gt j.prop
        split
        · rename_i ht
    -- …

def coordinateMap : (PureU1 n.succ).LinSols ≃ₗ[ℚ] Fin n →₀ ℚ
  where
    toFun S := (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin n)).symm (S.1 ∘ Fin.castSucc)
    map_add' S T := by
      rw [← map_add]
      rfl
    map_smul' a S := by
      rw [← map_smul]
      rfl
    invFun f := ∑ i : Fin n, f i • asLinSols i
    left_inv S := by
      simp only [Nat.succ_eq_add_one,
        Finsupp.linearEquivFunOnFinite_symm_apply, Function.comp_apply]
    -- …

def asBasis : Basis (Fin n) ℚ ((PureU1 n.succ).LinSols)
  where
    repr := coordinateMap

/-- The module over `ℚ` defined by linear solutions to the pure `U(1)` ACCs is finite. -/
instance : Module.Finite ℚ ((PureU1 n.succ).LinSols)

end BasisLinear

end PureU1
```

## QFT/QED/AnomalyCancellation/ConstAbs.lean
```lean
open Nat

open Finset

open BigOperators

namespace PureU1

variable {n : ℕ}

/-- The condition for two rationals to have the same square (equivalent to same abs). -/
def ConstAbsProp : ℚ × ℚ → Prop
  := fun s => s.1^2 = s.2^2

/-- The condition on a charge assignment `S` to have constant absolute value among charges. -/
@[simp] def ConstAbs (S : (PureU1 n).Charges) : Prop
  := ∀ i j, (S i) ^ 2 = (S j) ^ 2

/-- The condition for a set of charges to be `sorted`, and have `constAbs` -/
def ConstAbsSorted (S : (PureU1 n).Charges) : Prop
  := ConstAbs S ∧ Sorted S

namespace ConstAbsSorted

section charges

variable {S : (PureU1 n.succ).Charges} {A : (PureU1 n.succ).LinSols}

variable (hS : ConstAbsSorted S) (hA : ConstAbsSorted A.val)

/-- A boundary of `S : (PureU1 n.succ).charges` (assumed sorted, constAbs and non-zero) is defined as a element of `k ∈ Fin n` such that `S k.castSucc` and `S k.succ` are different signs. -/
@[simp] def Boundary (S : (PureU1 n.succ).Charges) (k : Fin n) : Prop
  := S k.castSucc < 0 ∧ 0 < S k.succ

/-- A `S ∈ charges` has a boundary if there exists a `k ∈ Fin n` which is a boundary. -/
@[simp] def HasBoundary (S : (PureU1 n.succ).Charges) : Prop
  := ∃ (k : Fin n), Boundary S k

end charges

end ConstAbsSorted

namespace ConstAbs

end ConstAbs

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/BasisLinear.lean
```lean
open Nat Module Finset BigOperators

namespace PureU1

variable {n : ℕ}

namespace VectorLikeEvenPlane

/-- The inclusion of `Fin n.succ` into `Fin (n.succ + n.succ)` via the first `n.succ`, casted into `Fin (2 * n.succ)`. -/
def evenFst (j : Fin n.succ) : Fin (2 * n.succ)
  := Fin.cast (split_equal n.succ) (Fin.castAdd n.succ j)

/-- The inclusion of `Fin n.succ` into `Fin (n.succ + n.succ)` via the second `n.succ`, casted into `Fin (2 * n.succ)`. -/
def evenSnd (j : Fin n.succ) : Fin (2 * n.succ)
  := Fin.cast (split_equal n.succ) (Fin.natAdd n.succ j)

/-- The inclusion of `Fin n` into `Fin (1 + (n + n + 1))` via the first `n`, casted into `Fin (2 * n.succ)`. -/
def evenShiftFst (j : Fin n) : Fin (2 * n.succ)
  := Fin.cast (n_cond₂ n)
    (Fin.natAdd 1 (Fin.castAdd 1 (Fin.castAdd n j)))

/-- The inclusion of `Fin n` into `Fin (1 + (n + n + 1))` via the second `n`, casted into `Fin (2 * n.succ)`. -/
def evenShiftSnd (j : Fin n) : Fin (2 * n.succ)
  := Fin.cast (n_cond₂ n)
    (Fin.natAdd 1 (Fin.castAdd 1 (Fin.natAdd n j)))

/-- The element of `Fin (1 + (n + n + 1))` corresponding to the first `1`, casted into `Fin (2 * n.succ)`. -/
def evenShiftZero : Fin (2 * n.succ)
  := (Fin.cast (n_cond₂ n) (Fin.castAdd ((n + n) + 1) 0))

/-- The element of `Fin (1 + (n + n + 1))` corresponding to the second `1`, casted into `Fin (2 * n.succ)`. -/
def evenShiftLast : Fin (2 * n.succ)
  := (Fin.cast (n_cond₂ n) (Fin.natAdd 1 (Fin.natAdd (n + n) 0)))

namespace Unshifted

/-- The unshifted part of the basis as charges. -/
def basisAsCharges (j : Fin n.succ) : (PureU1 (2 * n.succ)).Charges
  := fun i =>
    if i = evenFst j then
      1
    else
      if i = evenSnd j then
        - 1
      else
        0

/-- The unshifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n.succ) : (PureU1 (2 * n.succ)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the unshifted part of the basis as a charge. -/
def planeCharges (f : Fin n.succ → ℚ) : (PureU1 (2 * n.succ)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the unshifted part of the basis. -/
def planeLinSols (f : Fin n.succ → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basis i

end Unshifted

namespace Shifted

/-- The shifted part of the basis as charges. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n.succ)).Charges
  := fun i =>
    if i = evenShiftFst j then
      1
    else
      if i = evenShiftSnd j then
        - 1
      else
        0

/-- The shifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n.succ)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the shifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n.succ)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the shifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basis i

end Shifted

/-- The whole basis as `LinSols`. -/
def basisa : (Fin n.succ) ⊕ (Fin n) → (PureU1 (2 * n.succ)).LinSols
  := fun i =>
    match i with
    | .inl i => Unshifted.basis i
    | .inr i => Shifted.basis i

/-- A point in the span of the basis as a charge. -/
def Pa (f : Fin n.succ → ℚ) (g : Fin n → ℚ) : (PureU1 (2 * n.succ)).Charges
  := Unshifted.planeCharges f + Shifted.planeCharges g

/-- A point in the span of the whole basis. -/
def Pa' (f : (Fin n.succ) ⊕ (Fin n) → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basisa i

/-- The basis formed out of our `basisa` vectors. -/
noncomputable def basisaAsBasis :
    Basis (Fin (succ n) ⊕ Fin n) ℚ (PureU1 (2 * succ n)).LinSols
  := basisOfLinearIndependentOfCardEqFinrank (@basisa_linear_independent n) basisa_card

end VectorLikeEvenPlane

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/LineInCubic.lean
```lean
namespace PureU1

namespace Even

open BigOperators

variable {n : ℕ}

open VectorLikeEvenPlane

/-- A property on `LinSols`, satisfied if every point on the line between the two planes in the basis through that point is in the cubic. -/
def LineInCubic (S : (PureU1 (2 * n.succ)).LinSols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (_ : S.val = Pa g f) (a b : ℚ),
    accCube (2 * n.succ) (a • Unshifted.planeCharges g + b • Shifted.planeCharges f) = 0

/-- A `LinSol` satisfies `LineInCubicPerm` if all its permutations satisfy `lineInCubic`. -/
def LineInCubicPerm (S : (PureU1 (2 * n.succ)).LinSols) : Prop
  := ∀ (M : (FamilyPermutations (2 * n.succ)).group),
    LineInCubic ((FamilyPermutations (2 * n.succ)).linSolRep M S)

end Even

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/Parameterization.lean
```lean
namespace PureU1

namespace Even

open BigOperators

variable {n : ℕ}

open VectorLikeEvenPlane

/-- Given coefficients `g` of a point in the unshifted plane and `f` of a point in the shifted plane, and a rational, we get a rational `a ∈ ℚ`, we get a point in `(PureU1 (2 * n.succ)).AnomalyFreeLinear`, which we will later show extends to an anomaly free point. -/
def parameterizationAsLinear (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n.succ)).LinSols
  := a •
      ((accCubeTriLinSymm (Shifted.planeCharges f) (Shifted.planeCharges f)
          (Unshifted.planeCharges g)) • Unshifted.planeLinSols g +
        (- accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
          (Shifted.planeCharges f)) • Shifted.planeLinSols f)

/-- The construction of a `Sol` from a `Fin n.succ → ℚ`, a `Fin n → ℚ` and a `ℚ`. -/
def parameterization (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n.succ)).Sols
  := ⟨⟨parameterizationAsLinear g f a, fun i => Fin.elim0 i⟩,
    parameterizationCharge_cube g f a⟩

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case our parameterization above will be able to recover this point. -/
def GenericCase (S : (PureU1 (2 * n.succ)).Sols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) ≠ 0

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) = 0`. -/
def SpecialCase (S : (PureU1 (2 * n.succ)).Sols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) = 0

end Even

end PureU1
```

## QFT/QED/AnomalyCancellation/LineInPlaneCond.lean
```lean
namespace PureU1

open BigOperators

variable {n : ℕ}

/-- The proposition on three rationals to satisfy the `linInPlane` condition. -/
def LineInPlaneProp : ℚ × ℚ × ℚ → Prop
  := fun s =>
    s.1 = s.2.1 ∨ s.1 = - s.2.1 ∨ 2 * s.2.2 + s.1 + s.2.1 = 0

/-- The proposition on a `LinSol` to satisfy the `linInPlane` condition. -/
def LineInPlaneCond (S : (PureU1 n).LinSols) : Prop
  := ∀ (i1 i2 i3 : Fin n) (_ : i1 ≠ i2) (_ : i2 ≠ i3) (_ : i1 ≠ i3),
    LineInPlaneProp (S.val i1, (S.val i2, S.val i3))

end PureU1
```

## QFT/QED/AnomalyCancellation/LowDim/Three.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

namespace Three

/-- Given a `LinSol` with a charge equal to zero a `Sol`. -/
def solOfLinear (S : (PureU1 3).LinSols)
    (hS : S.val (0 : Fin 3) = 0 ∨ S.val (1 : Fin 3) = 0 ∨ S.val (2 : Fin 3) = 0) :
    (PureU1 3).Sols
  := ⟨⟨S, fun i => Fin.elim0 i⟩,
      (cube_for_linSol S).mp hS⟩

end Three

end PureU1
```

## QFT/QED/AnomalyCancellation/LowDim/Two.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

namespace Two

/-- An equivalence between `LinSols` and `Sols`. -/
def equiv : (PureU1 2).LinSols ≃ (PureU1 2).Sols
  where
    toFun S := ⟨⟨S, fun i => Fin.elim0 i⟩, by
      have hLin := pureU1_linear S
      simp only [Fin.sum_univ_two, Fin.isValue] at hLin
      refine (accCube_explicit 2 _).trans ?_
      simp only [Fin.sum_univ_two, Fin.isValue]
      rw [show S.val (0 : Fin 2) = - S.val (1 : Fin 2) from eq_neg_of_add_eq_zero_left hLin]
      ring⟩
    invFun S := S.1.1
    left_inv S := rfl
    right_inv S := rfl

end Two

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean
```lean
open Module Nat Finset BigOperators

namespace PureU1

variable {n : ℕ}

namespace VectorLikeOddPlane

section theDeltas

/-- The inclusion of `Fin n` into `Fin ((n + 1) + n)` via the first `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddFst (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.castAdd n (Fin.castAdd 1 j))

/-- The inclusion of `Fin n` into `Fin ((n + 1) + n)` via the second `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddSnd (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.natAdd (n+1) j)

/-- The element representing `1` in `Fin ((n + 1) + n)`. This is then casted to `Fin (2 * n + 1)`. -/
def oddMid : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.castAdd n (Fin.natAdd n 1))

/-- The inclusion of `Fin n` into `Fin (1 + n + n)` via the first `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftFst (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.castAdd n (Fin.natAdd 1 j))

/-- The inclusion of `Fin n` into `Fin (1 + n + n)` via the second `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftSnd (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.natAdd (1 + n) j)

/-- The element representing the `1` in `Fin (1 + n + n)`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftZero : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.castAdd n (Fin.castAdd n 1))

/-- The element representing the first `1` in `Fin (1 + n + 1 + n.succ)` casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftZero : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.castAdd 1 (Fin.castAdd n 1)))

/-- The inclusion of `Fin n` into `Fin (1 + n + 1 + n.succ)` via the first `n` and casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftFst (j : Fin n) : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.castAdd 1 (Fin.natAdd 1 j)))

/-- The element representing the second `1` in `Fin (1 + n + 1 + n.succ)` casted to `2 * n.succ + 1`. -/
def oddShiftShiftMid : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.natAdd (1+n) 1))

/-- The inclusion of `Fin n.succ` into `Fin (1 + n + 1 + n.succ)` via the `n.succ` and casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftSnd (j : Fin n.succ) : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.natAdd ((1+n)+1) j)

end theDeltas

namespace Unshifted

/-- The unshifted part of the basis as charge assignments. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n + 1)).Charges
  := fun i =>
    if i = oddFst j then
      1
    else
      if i = oddSnd j then
        - 1
      else
        0

/-- The unshifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n + 1)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the unshifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the unshifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basis i

end Unshifted

namespace Shifted

/-- The shifted part of the basis as charge assignments. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n + 1)).Charges
  := fun i =>
    if i = oddShiftFst j then
      1
    else
      if i = oddShiftSnd j then
        - 1
      else
        0

/-- The shifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n + 1)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the shifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the shifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basis i

end Shifted

/-- The whole Unshifted.basis as `LinSols`. -/
def basisa : Fin n ⊕ Fin n → (PureU1 (2 * n + 1)).LinSols
  := fun i =>
    match i with
    | .inl i => Unshifted.basis i
    | .inr i => Shifted.basis i

/-- A point in the span of the Unshifted.basis as a charge. -/
def Pa (f : Fin n → ℚ) (g : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := Unshifted.planeCharges f + Shifted.planeCharges g

/-- A point in the span of the whole Unshifted.basis. -/
def Pa' (f : (Fin n) ⊕ (Fin n) → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basisa i

/-- The Unshifted.basis formed out of our basisa vectors. -/
noncomputable def basisaAsBasis :
    Basis (Fin n.succ ⊕ Fin n.succ) ℚ (PureU1 (2 * n.succ + 1)).LinSols
  := basisOfLinearIndependentOfCardEqFinrank (@basisa_linear_independent n) basisa_card

end VectorLikeOddPlane

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/LineInCubic.lean
```lean
namespace PureU1

namespace Odd

open BigOperators

variable {n : ℕ}

open VectorLikeOddPlane

/-- A property on `LinSols`, satisfied if every point on the line between the two planes in the basis through that point is in the cubic. -/
def LineInCubic (S : (PureU1 (2 * n + 1)).LinSols) : Prop
  := ∀ (g f : Fin n → ℚ) (_ : S.val = Pa g f) (a b : ℚ),
    accCube (2 * n + 1) (a • Unshifted.planeCharges g + b • Shifted.planeCharges f) = 0

/-- A `LinSol` satisfies `lineInCubicPerm` if all its permutations satisfy `lineInCubic`. -/
def LineInCubicPerm (S : (PureU1 (2 * n + 1)).LinSols) : Prop
  := ∀ (M : (FamilyPermutations (2 * n + 1)).group),
      LineInCubic ((FamilyPermutations (2 * n + 1)).linSolRep M S)

end Odd

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/Parameterization.lean
```lean
namespace PureU1

namespace Odd

open BigOperators

variable {n : ℕ}

open VectorLikeOddPlane

/-- Given a `g f : Fin n → ℚ` and a `a : ℚ` we form a linear solution. We will later show that this can be extended to a complete solution. -/
def parameterizationAsLinear (g f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n + 1)).LinSols
  := a •
      ((accCubeTriLinSymm (Shifted.planeCharges f) (Shifted.planeCharges f)
          (Unshifted.planeCharges g)) • Unshifted.planeLinSols g +
        (- accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
          (Shifted.planeCharges f)) • Shifted.planeLinSols f)

/-- Given a `g f : Fin n → ℚ` and a `a : ℚ` we form a solution. -/
def parameterization (g f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n + 1)).Sols
  := ⟨⟨parameterizationAsLinear g f a, fun i => Fin.elim0 i⟩,
    parameterizationCharge_cube g f a⟩

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case our parameterization above will be able to recover this point. -/
def GenericCase (S : (PureU1 (2 * n.succ + 1)).Sols) : Prop
  := ∀ (g f : Fin n.succ → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) ≠ 0

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case we will show that S is zero if it is true for all permutations. -/
def SpecialCase (S : (PureU1 (2 * n.succ + 1)).Sols) : Prop
  := ∀ (g f : Fin n.succ → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) = 0

end Odd

end PureU1
```

## QFT/QED/AnomalyCancellation/Permutations.lean
```lean
open Nat

open Finset

namespace PureU1

/-- The permutation group of the n-fermions. -/
@[simp] def PermGroup (n : ℕ)
  := Equiv.Perm (Fin n)

/-- The type `PermGroup n` inherits the instance of a group from `Equiv.Perm`. -/
instance {n : ℕ} : Group (PermGroup n)

section Charges

/-- The image of an element of `permGroup` under the representation on charges. -/
@[simps!] def chargeMap {n : ℕ} (f : PermGroup n) :
    (PureU1 n).Charges →ₗ[ℚ] (PureU1 n).Charges
  where
    toFun S := S ∘ f.toFun
    map_add' _ _ := rfl
    map_smul' _ _:= rfl

/-- The representation of `permGroup` acting on the vector space of charges. -/
@[simp] def permCharges {n : ℕ} : Representation ℚ (PermGroup n) (PureU1 n).Charges
  where
    toFun f := chargeMap f⁻¹
    map_mul' f g := by rfl
    map_one' := by rfl

open BigOperators

end Charges

/-- The permutations acting on the ACC system. -/
@[simp] def FamilyPermutations (n : ℕ) : ACCSystemGroupAction (PureU1 n)
  where
    group := PermGroup n
    groupInst := inferInstance
    rep := permCharges
    linearInvariant := by
      intro i
      match i with
      | ⟨0, _⟩ => exact accGrav_invariant
    quadInvariant := by
      intro i
      simp only [PureU1_numberQuadratic] at i
      exact Fin.elim0 i
    -- …

/-- A permutation of fermions which takes one ordered subset into another. -/
noncomputable def permOfInjection (f g : Fin m ↪ Fin n) : (FamilyPermutations n).group
  := Equiv.extendSubtype (g.toEquivRange.symm.trans f.toEquivRange)

section permTwo

variable {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j')

/-- Given two distinct elements, an embedding of `Fin 2` into `Fin n`. -/
def permTwoInj : Fin 2 ↪ Fin n
  where
    toFun s := match s with
      | 0 => i
      | 1 => j
    inj' s1 s2 := by
      aesop

/-- A permutation which swaps `i` with `i'` and `j` with `j'`. -/
noncomputable def permTwo : (FamilyPermutations n).group
  := permOfInjection (permTwoInj hij) (permTwoInj hij')

end permTwo

section permThree

variable {i j k i' j' k' : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hij' : i' ≠ j')

/-- Given three distinct elements an embedding of `Fin 3` into `Fin n`. -/
def permThreeInj : Fin 3 ↪ Fin n
  where
    toFun s := match s with
      | 0 => i
      | 1 => j
      | 2 => k
    inj' s1 s2 := by
      aesop

/-- A permutation which swaps three distinct elements with another three. -/
noncomputable def permThree : (FamilyPermutations n).group
  := permOfInjection (permThreeInj hij hjk hik) (permThreeInj hij' hjk' hik')

end permThree

end PureU1
```

## QFT/QED/AnomalyCancellation/Sorts.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

/-- A charge is sorted if for all `i ≤ j`, then `S i ≤ S j`. -/
@[simp] def Sorted {n : ℕ} (S : (PureU1 n).Charges) : Prop
  := ∀ i j (_ : i ≤ j), S i ≤ S j

/-- Given a charge assignment `S`, the corresponding sorted charge assignment. -/
@[simp] def sort {n : ℕ} (S : (PureU1 n).Charges) : (PureU1 n).Charges
  := ((FamilyPermutations n).rep (Tuple.sort S).symm S)

/-- The sort function acting on `LinSols`. -/
def sortAFL {n : ℕ} (S : (PureU1 n).LinSols) : (PureU1 n).LinSols
  := ((FamilyPermutations n).linSolRep (Tuple.sort S.val).symm S)

end PureU1
```

## QFT/QED/AnomalyCancellation/VectorLike.lean
```lean
open Nat

open Finset

open BigOperators

namespace PureU1

variable {n : ℕ}

/-- A charge configuration for n even is vector like if when sorted the `i`th element is equal to the negative of the `n + i`th element. -/
def VectorLikeEven (S : (PureU1 (2 * n)).Charges) : Prop
  := ∀ (i : Fin n), (sort S) (Fin.cast (split_equal n) (Fin.castAdd n i))
    = - (sort S) (Fin.cast (split_equal n) (Fin.natAdd n i))

end PureU1
```

<!--LASPACK-NAMES-->
N	ACCSystemCharges	ACCSystemCharges	structure
N	ACCSystemCharges.Charges	Charges	def
N	ACCSystemLinear	ACCSystemLinear	structure
N	ACCSystemLinear.LinSols	LinSols	structure
N	ACCSystemLinear.linSolsIncl	linSolsIncl	def
N	ACCSystemQuad	ACCSystemQuad	structure
N	ACCSystemQuad.QuadSols	QuadSols	structure
N	ACCSystemQuad.quadSolsInclLinSols	quadSolsInclLinSols	def
N	ACCSystemQuad.linSolsInclQuadSolsZero	linSolsInclQuadSolsZero	def
N	ACCSystemQuad.quadSolsIncl	quadSolsIncl	def
N	ACCSystem	ACCSystem	structure
N	ACCSystem.Sols	Sols	structure
N	ACCSystem.IsSolution	IsSolution	def
N	ACCSystem.solsInclQuadSols	solsInclQuadSols	def
N	ACCSystem.solsInclLinSols	solsInclLinSols	def
N	ACCSystem.solsIncl	solsIncl	def
N	ACCSystem.Hom	Hom	structure
N	ACCSystem.Hom.comp	Hom.comp	def
N	PureU1.PureU1Charges	PureU1Charges	def
N	PureU1.accGrav	accGrav	def
N	PureU1.accCubeTriLinSymm	accCubeTriLinSymm	def
N	PureU1.accCube	accCube	def
N	PureU1	PureU1	def
N	pureU1EqCharges	pureU1EqCharges	def
N	PureU1.BasisLinear.asCharges	asCharges	def
N	PureU1.BasisLinear.asLinSols	asLinSols	def
N	PureU1.BasisLinear.coordinateMap	coordinateMap	def
N	PureU1.BasisLinear.asBasis	asBasis	def
N	PureU1.ConstAbsProp	ConstAbsProp	def
N	PureU1.ConstAbs	ConstAbs	def
N	PureU1.ConstAbsSorted	ConstAbsSorted	def
N	PureU1.ConstAbsSorted.Boundary	Boundary	def
N	PureU1.ConstAbsSorted.HasBoundary	HasBoundary	def
N	PureU1.VectorLikeEvenPlane.evenFst	evenFst	def
N	PureU1.VectorLikeEvenPlane.evenSnd	evenSnd	def
N	PureU1.VectorLikeEvenPlane.evenShiftFst	evenShiftFst	def
N	PureU1.VectorLikeEvenPlane.evenShiftSnd	evenShiftSnd	def
N	PureU1.VectorLikeEvenPlane.evenShiftZero	evenShiftZero	def
N	PureU1.VectorLikeEvenPlane.evenShiftLast	evenShiftLast	def
N	PureU1.VectorLikeEvenPlane.Unshifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeEvenPlane.Unshifted.basis	basis	def
N	PureU1.VectorLikeEvenPlane.Unshifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeEvenPlane.Unshifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeEvenPlane.Shifted.basis	basis	def
N	PureU1.VectorLikeEvenPlane.Shifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeEvenPlane.Shifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeEvenPlane.basisa	basisa	def
N	PureU1.VectorLikeEvenPlane.Pa	Pa	def
N	PureU1.VectorLikeEvenPlane.Pa'	Pa'	def
N	PureU1.VectorLikeEvenPlane.basisaAsBasis	basisaAsBasis	def
N	PureU1.Even.LineInCubic	LineInCubic	def
N	PureU1.Even.LineInCubicPerm	LineInCubicPerm	def
N	PureU1.Even.parameterizationAsLinear	parameterizationAsLinear	def
N	PureU1.Even.parameterization	parameterization	def
N	PureU1.Even.GenericCase	GenericCase	def
N	PureU1.Even.SpecialCase	SpecialCase	def
N	PureU1.LineInPlaneProp	LineInPlaneProp	def
N	PureU1.LineInPlaneCond	LineInPlaneCond	def
N	PureU1.Three.solOfLinear	solOfLinear	def
N	PureU1.Two.equiv	equiv	def
N	PureU1.VectorLikeOddPlane.oddFst	oddFst	def
N	PureU1.VectorLikeOddPlane.oddSnd	oddSnd	def
N	PureU1.VectorLikeOddPlane.oddMid	oddMid	def
N	PureU1.VectorLikeOddPlane.oddShiftFst	oddShiftFst	def
N	PureU1.VectorLikeOddPlane.oddShiftSnd	oddShiftSnd	def
N	PureU1.VectorLikeOddPlane.oddShiftZero	oddShiftZero	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftZero	oddShiftShiftZero	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftFst	oddShiftShiftFst	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftMid	oddShiftShiftMid	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftSnd	oddShiftShiftSnd	def
N	PureU1.VectorLikeOddPlane.Unshifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeOddPlane.Unshifted.basis	basis	def
N	PureU1.VectorLikeOddPlane.Unshifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeOddPlane.Unshifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeOddPlane.Shifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeOddPlane.Shifted.basis	basis	def
N	PureU1.VectorLikeOddPlane.Shifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeOddPlane.Shifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeOddPlane.basisa	basisa	def
N	PureU1.VectorLikeOddPlane.Pa	Pa	def
N	PureU1.VectorLikeOddPlane.Pa'	Pa'	def
N	PureU1.VectorLikeOddPlane.basisaAsBasis	basisaAsBasis	def
N	PureU1.Odd.LineInCubic	LineInCubic	def
N	PureU1.Odd.LineInCubicPerm	LineInCubicPerm	def
N	PureU1.Odd.parameterizationAsLinear	parameterizationAsLinear	def
N	PureU1.Odd.parameterization	parameterization	def
N	PureU1.Odd.GenericCase	GenericCase	def
N	PureU1.Odd.SpecialCase	SpecialCase	def
N	PureU1.PermGroup	PermGroup	def
N	PureU1.chargeMap	chargeMap	def
N	PureU1.permCharges	permCharges	def
N	PureU1.FamilyPermutations	FamilyPermutations	def
N	PureU1.permOfInjection	permOfInjection	def
N	PureU1.permTwoInj	permTwoInj	def
N	PureU1.permTwo	permTwo	def
N	PureU1.permThreeInj	permThreeInj	def
N	PureU1.permThree	permThree	def
N	PureU1.Sorted	Sorted	def
N	PureU1.sort	sort	def
N	PureU1.sortAFL	sortAFL	def
N	PureU1.VectorLikeEven	VectorLikeEven	def
F	ACCSystemCharges	numberCharges
F	ACCSystemLinear	numberLinear
F	ACCSystemLinear	linearACCs
F	ACCSystemLinear.LinSols	val
F	ACCSystemLinear.LinSols	linearSol
F	ACCSystemQuad	numberQuadratic
F	ACCSystemQuad	quadraticACCs
F	ACCSystemQuad.QuadSols	quadSol
F	ACCSystem	cubicACC
F	ACCSystem.Sols	cubicSol
F	ACCSystem.Hom	charges
F	ACCSystem.Hom	anomalyFree
F	ACCSystem.Hom	commute
S	ACCSystemCharges.Charges	ACCSystemCharges
S	ACCSystemLinear.linSolsIncl	ACCSystemLinear
S	ACCSystemQuad.quadSolsInclLinSols	ACCSystemQuad
S	ACCSystemQuad.linSolsInclQuadSolsZero	ACCSystemQuad
S	ACCSystemQuad.quadSolsIncl	ACCSystemQuad
S	ACCSystem.IsSolution	ACCSystem
S	ACCSystem.solsInclQuadSols	ACCSystem
S	ACCSystem.solsInclLinSols	ACCSystem
S	ACCSystem.solsIncl	ACCSystem
S	PureU1.PureU1Charges	ℕ
S	PureU1.accGrav	ℕ
S	PureU1.accCube	ℕ
S	PureU1	ℕ
S	PureU1.BasisLinear.asCharges	Fin
S	PureU1.BasisLinear.asLinSols	Fin
S	PureU1.VectorLikeEvenPlane.evenFst	Fin
S	PureU1.VectorLikeEvenPlane.evenSnd	Fin
S	PureU1.VectorLikeEvenPlane.evenShiftFst	Fin
S	PureU1.VectorLikeEvenPlane.evenShiftSnd	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.basisAsCharges	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.basis	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.planeCharges	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.planeLinSols	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.basis	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.planeCharges	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.planeLinSols	Fin
S	PureU1.VectorLikeEvenPlane.Pa	Fin
S	PureU1.Even.parameterizationAsLinear	Fin
S	PureU1.Even.parameterization	Fin
S	PureU1.VectorLikeOddPlane.oddFst	Fin
S	PureU1.VectorLikeOddPlane.oddSnd	Fin
S	PureU1.VectorLikeOddPlane.oddShiftFst	Fin
S	PureU1.VectorLikeOddPlane.oddShiftSnd	Fin
S	PureU1.VectorLikeOddPlane.oddShiftShiftFst	Fin
S	PureU1.VectorLikeOddPlane.oddShiftShiftSnd	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.basisAsCharges	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.basis	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.planeCharges	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.planeLinSols	Fin
S	PureU1.VectorLikeOddPlane.Shifted.basisAsCharges	Fin
S	PureU1.VectorLikeOddPlane.Shifted.basis	Fin
S	PureU1.VectorLikeOddPlane.Shifted.planeCharges	Fin
S	PureU1.VectorLikeOddPlane.Shifted.planeLinSols	Fin
S	PureU1.VectorLikeOddPlane.Pa	Fin
S	PureU1.Odd.parameterizationAsLinear	Fin
S	PureU1.Odd.parameterization	Fin
S	PureU1.PermGroup	ℕ
S	PureU1.FamilyPermutations	ℕ
S	PureU1.permOfInjection	Fin
<!--/LASPACK-NAMES-->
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
# Пакет определений: Классическая механика и вариационное исчисление (автосборка las_pack.py)

Источник: PhysLib, файлов: 35. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 289).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 0.
Объявлений в пакете: 100.

## ClassicalMechanics/ConfigurationSpace/Basic.lean
```lean
namespace ClassicalMechanics

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth manifold without boundary. -/
structure ConfigurationSpace (I : ModelWithCorners ℝ E H)
 where
  /-- The configurations. -/
  carrier : Type*
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]
  [boundarylessManifold : BoundarylessManifold I carrier]

variable {I : ModelWithCorners ℝ E H}

instance : CoeSort (ConfigurationSpace I) (Type _)

end ClassicalMechanics
```

## ClassicalMechanics/ConfigurationSpace/Variation.lean
```lean
namespace ClassicalMechanics

open Set

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

variable {M} in

/-- A smooth variation of `γ` on `[t₀, t₁]` fixing `γ t₀` and `γ t₁`. -/
@[ext] structure Variation (γ : Time → M) (t₀ t₁ : Time)
 where
  /-- The smooth family of curves. -/
  toFun : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), ℝ × Time; I, M⟯
  /-- Starts at `γ`. -/
  apply_zero : ∀ s ∈ Set.Icc 0 (t₁ -ᵥ t₀), toFun (0, s +ᵥ t₀) = γ (s +ᵥ t₀)
  /-- Fixes `γ t₀`. -/
  apply_left : ∀ s, toFun (s, t₀) = γ t₀
  /-- Fixes `γ t₁`. -/
  apply_right : ∀ s, toFun (s, t₁) = γ t₁

namespace Variation

variable {I M} in

end Variation

end ClassicalMechanics
```

## ClassicalMechanics/EulerLagrange.lean
```lean
open MeasureTheory ContDiff InnerProductSpace Time

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

namespace ClassicalMechanics

/-- The Euler Lagrange operator, for a trajectory `q : Time → X`, and a lagrangian `Time → X → X → ℝ`, the Euler-Lagrange operator is `∂L/∂q - dₜ(∂L/∂(dₜ q))`. -/
noncomputable def eulerLagrangeOp (L : Time → X → X → ℝ) (q : Time → X) : Time → X
  := fun t =>
    gradient (L t · (∂ₜ q t)) (q t) - ∂ₜ (fun t' => gradient (L t' (q t') ·) (∂ₜ q t')) t

section Covector

open Filter Topology

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (S : LagrangianSystem 𝓘(ℝ, E) ⟨E⟩) (t₀ : Time)

/-- The canonical momentum `∂L/∂q̇` of a curve `q`. -/
noncomputable def canonicalMomentum (q : ℝ → E) (τ : ℝ) : E →L[ℝ] ℝ
  := fderiv ℝ (fun v ↦ S.coord t₀ (τ, q τ, v)) (deriv q τ)

/-- The Euler-Lagrange covector `∂L/∂q - dₜ(∂L/∂q̇)` of a curve `q`; the covector counterpart of `eulerLagrangeOp`. -/
noncomputable def eulerLagrange (q : ℝ → E) (τ : ℝ) : E →L[ℝ] ℝ
  := fderiv ℝ (fun x ↦ S.coord t₀ (τ, x, deriv q τ)) (q τ) - deriv (canonicalMomentum S t₀ q) τ

variable {S t₀}

end Covector

end ClassicalMechanics
```

## ClassicalMechanics/Force.lean
```lean
open scoped BigOperators Classical

namespace ClassicalMechanics.ReferenceFrame

variable {d : ℕ} {frame : ReferenceFrame d} {Object : Type}

/-- A time-dependent force acting on an object. -/
structure Force (frame : ReferenceFrame d) (Object : Type)
 where
  /-- The force vector. -/
  value : ℝ → frame.Vector
  /-- The target object. -/
  target : Object

instance : CoeFun (frame.Force Object) (fun _ => ℝ → frame.Vector)

/-- A force between two objects. -/
structure InternalForce (frame : ReferenceFrame d) (Object : Type) extends frame.Force Object
 where
  /-- The source object. -/
  source : Object
  source_ne_target : source ≠ target

instance : CoeFun (frame.InternalForce Object) (fun _ => ℝ → frame.Vector)

instance : Coe (frame.InternalForce Object) (frame.Force Object)

/-- The equal-and-opposite force with source and target exchanged. -/
def InternalForce.reverse (force : frame.InternalForce Object) : frame.InternalForce Object

/-- The net force on `object`. -/
def netForce (object : Object) (internalForces : Multiset (frame.InternalForce Object))
    (externalForces : Multiset (frame.Force Object)) (t : ℝ) : frame.Vector
  := let forces := internalForces.map InternalForce.toForce + externalForces
    ∑ force : forces with force.1.target = object, force.1 t
```

## ClassicalMechanics/FreeParticle/Basic.lean
```lean
namespace ClassicalMechanics

open Time

/-- A classical free particle with positive mass. A free particle is a mechanical system evolving in the absence of external forces. The dynamics are therefore entirely determined by Newton's second law with zero force. The only parameter of the system is the particle mass. The assumption that the mass is strictly positive is physically natural and is used throughout the development when simplifying the equation of motion. -/
structure FreeParticle
 where
  /--
  The mass of the free particle.

  This parameter determines the inertial response of the particle in
  Newton's second law.
  -/
  mass : ℝ
  mass_pos : 0 < mass

namespace FreeParticle

/-- A trajectory is a time-dependent position function describing the motion of the particle in one spatial dimension. Defining the trajectory. -/
abbrev Trajectory
  := Time → ℝ

def velocity (s : FreeParticle) (q : Trajectory) (t : Time) : ℝ
  := deriv q t

def linearMomentum (s : FreeParticle) (q : Trajectory) (t : Time) : ℝ
  := s.mass * s.velocity q t

def kineticEnergy (s : FreeParticle) (q : Trajectory) (t : Time) : ℝ
  := (1 / 2) * s.mass * (s.velocity q t)^2

/-- Newton's second law for the free particle. Since no external forces act on the particle, Newton's second law reduces to the equation `m q'' = 0`, expressing that the acceleration vanishes identically. -/
def NewtonsSecondLaw (s : FreeParticle) (q : Trajectory) (t : Time) : Prop
  := s.mass * deriv (s.velocity q) t = 0

end FreeParticle

end ClassicalMechanics
```

## ClassicalMechanics/HamiltonianMechanics/Basic.lean
```lean
namespace ClassicalMechanics

open scoped Manifold ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- A time-dependent Hamiltonian smooth on an open domain of the cotangent phase space. The Hamiltonian is represented by a total function, with smoothness required on the domain. -/
structure HamiltonianSystem
 where
  /-- The phase-space domain on which the system is defined. -/
  domain : Set (PhaseSpace I Q)
  /-- The phase-space domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The Hamiltonian as a function of time and phase-space state. -/
  hamiltonian : Time × PhaseSpace I Q → ℝ
  /-- The Hamiltonian is smooth in time and state on its domain. -/
  contMDiffOn_hamiltonian : ContMDiffOn
    (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ, ℝ) ∞ hamiltonian (Set.univ ×ˢ domain)

end

namespace HamiltonianSystem

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- Pull a Hamiltonian and its domain back along global phase-space coordinates. -/
def ofCoordinates {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e : PhaseSpace I Q ≃ₘ^∞ ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), 𝓘(ℝ, P)⟯ P)
    (U : Set P) (hU : IsOpen U) (H : Time × P → ℝ)
    (hH : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, ℝ) ∞ H (Set.univ ×ˢ U)) :
    HamiltonianSystem I Q

variable (U : Set ((E →L[ℝ] ℝ) × E)) (hU : IsOpen U)

/-- The Hamiltonian system on a normed space given by `H(t, p, q)` on an open domain `U`, with momentum `p` in the continuous dual. -/
def ofNormedSpace : HamiltonianSystem 𝓘(ℝ, E) ⟨E⟩
  := ofCoordinates (PhaseSpace.normedSpaceDiffeomorph E) U hU H hH

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (U : Set (E × E)) (hU : IsOpen U) (H : Time × E × E → ℝ)

/-- The Hamiltonian system on a real Hilbert space given by `H(t, p, q)` on an open domain `U`, with momentum represented by a vector using the Riesz map. -/
def ofInnerProductSpace : HamiltonianSystem 𝓘(ℝ, E) ⟨E⟩
  := ofCoordinates (PhaseSpace.innerProductSpaceDiffeomorph E) U hU H hH

end InnerProductSpace

end HamiltonianSystem

end ClassicalMechanics
```

## ClassicalMechanics/HamiltonianMechanics/HamiltonsEquations.lean
```lean
open MeasureTheory ContDiff InnerProductSpace Time

namespace ClassicalMechanics

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Given a hamiltonian `H : Time → X → X → ℝ` the operator which when set to zero implies the Hamilton equations. -/
noncomputable def hamiltonEqOp (H : Time → X → X → ℝ) (p : Time → X) (q : Time → X) :
    Time → X × X
  := fun t => (∂ₜ q t + -gradient (fun x => H t x (q t)) (p t),
      - ∂ₜ p t + -gradient (fun x => H t (p t) x) (q t))

end ClassicalMechanics
```

## ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean
```lean
open InnerProductSpace KroneckerDelta Time

namespace ClassicalMechanics

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The Poisson bracket of two phase-space functions `f g : X → X → ℝ`, each read as `f p q` for a momentum `p` and a position `q`, at a point `(p, q)` of phase space. -/
noncomputable def poissonBracket (f g : X → X → ℝ) (p q : X) : ℝ
  := ⟪gradient (fun q' => f p q') q, gradient (fun p' => g p' q) p⟫_ℝ -
    ⟪gradient (fun p' => f p' q) p, gradient (fun q' => g p q') q⟫_ℝ

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Basic.lean
```lean
namespace ClassicalMechanics

open Real

open Space

open InnerProductSpace

/-- The classical harmonic oscillator is specified by a mass `m`, and a spring constant `k`. Both the mass and the string constant are assumed to be positive. -/
structure HarmonicOscillator
 where
  /-- The mass of the harmonic Oscillator. -/
  m : ℝ
  /-- The spring constant of the harmonic oscillator. -/
  k : ℝ
  m_pos : 0 < m
  k_pos : 0 < k

namespace HarmonicOscillator

variable (S : HarmonicOscillator)

/-- The angular frequency of the classical harmonic oscillator, `ω`, is defined as `√(k/m)`. -/
noncomputable def ω : ℝ
  := √(S.k / S.m)

open MeasureTheory ContDiff InnerProductSpace Time

/-- The kinetic energy of the harmonic oscillator is $\frac{1}{2} m ‖\dot x‖^2$. -/
noncomputable def kineticEnergy (xₜ : Time → EuclideanSpace ℝ (Fin 1)) : Time → ℝ
  := fun t =>
    (1 / (2 : ℝ)) * S.m * ⟪∂ₜ xₜ t, ∂ₜ xₜ t⟫_ℝ

/-- The potential energy of the harmonic oscillator is `1/2 k x ^ 2` -/
noncomputable def potentialEnergy (x : EuclideanSpace ℝ (Fin 1)) : ℝ
  := (1 / (2 : ℝ)) • S.k • ⟪x, x⟫_ℝ

/-- The energy of the harmonic oscillator is the kinetic energy plus the potential energy. -/
noncomputable def energy (xₜ : Time → EuclideanSpace ℝ (Fin 1)) : Time → ℝ
  := fun t =>
    kineticEnergy S xₜ t + potentialEnergy S (xₜ t)

/-- The lagrangian of the harmonic oscillator is the kinetic energy minus the potential energy. -/
@[nolint unusedArguments] noncomputable def lagrangian (t : Time) (x : EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1)) : ℝ
  := 1 / (2 : ℝ) * S.m * ⟪v, v⟫_ℝ - S.potentialEnergy x

/-- The Euler-Lagrange operator for the classical harmonic oscillator. -/
noncomputable def gradLagrangian (xₜ : Time → EuclideanSpace ℝ (Fin 1)) :
    Time → EuclideanSpace ℝ (Fin 1)
  := (δ (q':=xₜ), ∫ t, lagrangian S t (q' t) (fderiv ℝ q' t 1))

/-- The equation of motion for the Harmonic oscillator. -/
def EquationOfMotion (xₜ : Time → EuclideanSpace ℝ (Fin 1)) : Prop
  := S.gradLagrangian xₜ = 0

/-- The force of the classical harmonic oscillator defined as `- dU(x)/dx` where `U(x)` is the potential energy. -/
noncomputable def force (S : HarmonicOscillator) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1)
  := - gradient (potentialEnergy S) x

/-- The equivalence between velocity and canonical momentum. -/
noncomputable def toCanonicalMomentum (t : Time) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)

/-- The hamiltonian as a function of time, momentum and position. -/
noncomputable def hamiltonian (t : Time) (p : EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ
  := ⟪p, (toCanonicalMomentum S t x).symm p⟫_ℝ - S.lagrangian t x ((toCanonicalMomentum S t x).symm p)

/-- The operator on the momentum-position phase-space whose vanishing is equivalent to the hamilton's equations between the momentum and position. -/
noncomputable def hamiltonEqOp (p : Time → EuclideanSpace ℝ (Fin 1))
    (q : Time → EuclideanSpace ℝ (Fin 1))
  := ClassicalMechanics.hamiltonEqOp (hamiltonian S) p q

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Geometric/Basic.lean
```lean
namespace ClassicalMechanics

namespace HarmonicOscillator

open scoped Manifold

/-- The one-dimensional configuration space `Q` of the harmonic oscillator: the space of possible positions of the oscillator, equipped with a single chosen global coordinate modeled by `EuclideanSpace ℝ (Fin 1)`. -/
structure ConfigurationSpace
 where
  /-- The chosen global coordinate of the configuration, valued in
  `EuclideanSpace ℝ (Fin 1)`. -/
  val : EuclideanSpace ℝ (Fin 1)

namespace ConfigurationSpace

/-- A configuration may be applied like a function `Fin 1 → ℝ`, evaluating its underlying coordinate. This mirrors the function-like use of `EuclideanSpace ℝ (Fin 1)`. -/
instance : CoeFun ConfigurationSpace (fun _ => Fin 1 → ℝ)

/-- The topology on configuration space, induced by the chosen coordinate `ConfigurationSpace.val` into `EuclideanSpace ℝ (Fin 1)`. -/
instance : TopologicalSpace ConfigurationSpace

/-- The coordinate equivalence between configuration space and its `EuclideanSpace ℝ (Fin 1)` model, given by `ConfigurationSpace.val` with its wrapper inverse. -/
def valEquiv : ConfigurationSpace ≃ EuclideanSpace ℝ (Fin 1)

/-- The global coordinate homeomorphism between configuration space and its `EuclideanSpace ℝ (Fin 1)` model. Continuity in both directions is exactly the universal property of the induced topology, so no norm or isometry structure is involved. This homeomorphism underlies the single global chart used for the smooth-manifold structure. -/
def valHomeomorphism : ConfigurationSpace ≃ₜ EuclideanSpace ℝ (Fin 1)

/-- Configuration space is Hausdorff, transported from `EuclideanSpace ℝ (Fin 1)` across the coordinate homeomorphism. -/
instance : T2Space ConfigurationSpace

/-- Configuration space is second countable, transported from `EuclideanSpace ℝ (Fin 1)` across the coordinate homeomorphism. -/
instance : SecondCountableTopology ConfigurationSpace

/-- The structure of a charted space on `ConfigurationSpace`, modeled on its `EuclideanSpace ℝ (Fin 1)` coordinate via the single global chart `valHomeomorphism`. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ConfigurationSpace

open Manifold ContDiff

/-- The structure of a smooth (indeed analytic) manifold on `ConfigurationSpace`. With a single global chart, the only coordinate change is the chart's self-transition, which is analytic. -/
instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ω ConfigurationSpace

/-- The global coordinate chart as an analytic diffeomorphism between `ConfigurationSpace` and its `EuclideanSpace ℝ (Fin 1)` model, upgrading `valHomeomorphism` to a smooth identification. -/
def valDiffeomorph :
    ConfigurationSpace ≃ₘ^ω⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯
      EuclideanSpace ℝ (Fin 1)

end ConfigurationSpace

noncomputable section

/-- The model-space normed additive group structure on tangent spaces. -/
instance instNormedAddCommGroupTangent (q : ConfigurationSpace) :
    NormedAddCommGroup (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q)

/-- The model-space real normed vector space structure on tangent spaces. -/
instance instNormedSpaceTangent (q : ConfigurationSpace) :
    NormedSpace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q)

/-- The chart-induced continuous linear equivalence from the tangent space at `q` to the Euclidean coordinate model `EuclideanSpace ℝ (Fin 1)`. -/
def tangentCoord (q : ConfigurationSpace) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q ≃L[ℝ] EuclideanSpace ℝ (Fin 1)

/-- Each tangent space is finite-dimensional because it is linearly equivalent to `EuclideanSpace ℝ (Fin 1)` through `tangentCoord`. -/
instance instFiniteDimensionalTangent (q : ConfigurationSpace) :
    FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q)

end

namespace ConfigurationSpace

/-- The position in one-dimensional space associated to the configuration. -/
def toSpace (q : ConfigurationSpace) : Space 1
  := ⟨fun i => q.val i⟩

end ConfigurationSpace

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Geometric/KineticEnergy.lean
```lean
namespace ClassicalMechanics

namespace HarmonicOscillator

open scoped Manifold

open Bundle Bornology

open Manifold ContDiff

open InnerProductSpace

noncomputable section

/-- The value of the oscillator mass metric at `q`. It is the mass-scaled pullback of the Euclidean inner product along `tangentCoord q`, so `massMetricVal S q v w = S.m * ⟪tangentCoord q v, tangentCoord q w⟫_ℝ`. -/
noncomputable def massMetricVal (S : HarmonicOscillator) (q : ConfigurationSpace) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q →L[ℝ] ℝ
  := S.m • (innerSL ℝ :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)

/-- The mass-scaled Euclidean inner product as a Riemannian metric on the oscillator configuration space. -/
noncomputable def massRiemannianMetric (S : HarmonicOscillator) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ω
      (EuclideanSpace ℝ (Fin 1))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) : ConfigurationSpace → Type _)

/-- The defining formula for the oscillator geometric kinetic energy. -/
noncomputable def geometricKineticEnergy
    (S : HarmonicOscillator) (q : ConfigurationSpace)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q) : ℝ
  := (1 / 2 : ℝ) * S.massRiemannianMetric.inner q v v

end

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Geometric/Trajectory.lean
```lean
namespace ClassicalMechanics

namespace HarmonicOscillator

open scoped Manifold

open Time

/-- A trajectory of the oscillator: a curve in the configuration manifold `Q`. -/
abbrev Trajectory
  := Time → ConfigurationSpace

namespace Trajectory

/-- The coordinate curve of a trajectory: its reading in the global Euclidean coordinate. -/
def coord (γ : Trajectory) : Time → EuclideanSpace ℝ (Fin 1)
  := fun t => chartAt (EuclideanSpace ℝ (Fin 1)) (γ t) (γ t)

/-- The physical position of the oscillator along a trajectory, over time. -/
def toSpace (γ : Trajectory) : Time → Space 1
  := fun t => (γ t).toSpace

/-- The geometric velocity of a trajectory at time `t`: a tangent vector at `γ t`. -/
noncomputable def velocity (γ : Trajectory) (t : Time) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (γ t)
  := mfderiv 𝓘(ℝ, Time) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) γ t
      ((1 : Time) : TangentSpace 𝓘(ℝ, Time) t)

end Trajectory

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Solution/AmplitudePhase.lean
```lean
namespace ClassicalMechanics.HarmonicOscillator

open Real Time ContDiff

variable (S : HarmonicOscillator)

/-- Initial conditions for the harmonic oscillator specified by an amplitude `A` and a phase offset `φ`, describing the solution `x(t) = A cos (ω t - φ)`. The conditions can be converted to the standard `InitialConditions` format using the `toInitialConditions` function. -/
@[ext] structure AmplitudePhase
 where
  /-- The amplitude of the oscillation. -/
  A : ℝ
  /-- The phase offset of the oscillation. -/
  φ : ℝ

namespace AmplitudePhase

/-- Convert amplitude–phase initial conditions to standard initial conditions at `t = 0`, via `x₀ = A cos φ` and `v₀ = A ω sin φ`. See `toInitialConditions_trajectory_eq_cos` and `toInitialConditions_velocity_eq_sin` in section E.3 for the correctness proofs. -/
noncomputable def toInitialConditions (S : HarmonicOscillator) (IC : AmplitudePhase) :
    InitialConditions

/-- Recover amplitude–phase data from standard initial conditions, as the polar coordinates of the phase vector `(x₀, v₀ / ω)` embedded as `z = x₀ + (v₀ / ω) i`: the amplitude is `‖z‖` and the phase is `Complex.arg z`. See `toInitialConditions_fromInitialConditions` for the right-inverse identity. -/
noncomputable def fromInitialConditions (S : HarmonicOscillator) (IC : InitialConditions) :
    AmplitudePhase

end AmplitudePhase

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean
```lean
noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

open Real Time ContDiff

variable (S : HarmonicOscillator)

namespace InitialConditions

/-- Given initial conditions, the solution to the classical harmonic oscillator. -/
noncomputable def trajectory (IC : InitialConditions) : Time → EuclideanSpace ℝ (Fin 1)
  := fun t =>
    cos (S.ω * t) • IC.x₀ + (sin (S.ω * t)/S.ω) • IC.v₀

end InitialConditions

end ClassicalMechanics.HarmonicOscillator
```

## ClassicalMechanics/HarmonicOscillator/Solution/InitialData.lean
```lean
noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

open Real

/-- The initial conditions for the harmonic oscillator specified by an initial position, and an initial velocity. The `@[ext]` attribute provides an extensionality lemma for `InitialConditions`. That is, a lemma which states that two initial conditions are equal if their initial positions and initial velocities are equal. -/
@[ext] structure InitialConditions
 where
  /-- The initial position of the harmonic oscillator. -/
  x₀ : EuclideanSpace ℝ (Fin 1)
  /-- The initial velocity of the harmonic oscillator. -/
  v₀ : EuclideanSpace ℝ (Fin 1)

/-- Initial conditions for the harmonic oscillator specified at an arbitrary time `t₀`. This structure allows specifying the position and velocity at any time `t₀`, not necessarily at `t=0`. This is useful for problems where the natural reference time is not zero. The conditions can be converted to the standard `InitialConditions` format (at `t=0`) using the `toInitialConditions` function. -/
@[ext] structure InitialConditionsAtTime
 where
  /-- The time at which the initial conditions are specified. -/
  t₀ : Time
  /-- The position at time t₀. -/
  xT₀ : EuclideanSpace ℝ (Fin 1)
  /-- The velocity at time t₀. -/
  vT₀ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsAtTime

/-- Convert initial conditions at time `t₀` to standard initial conditions at `t=0`. This conversion uses the harmonic oscillator solution formula with time-reversal. The resulting `InitialConditions` will produce a trajectory that passes through `xT₀` with velocity `vT₀` at time `t₀`. See `toInitialConditions_trajectory_at_t₀` and `toInitialConditions_velocity_at_t₀` for the correctness proofs. -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsAtTime) : InitialConditions

end InitialConditionsAtTime

/-- Initial conditions for the harmonic oscillator specified by two positions `xT₁` and `xT₂` measured at two times `t₁` and `t₂` respectively. The conditions can be converted to the standard `InitialConditions` format using the `toInitialConditions` function. -/
@[ext] structure InitialConditionsFromTwoPositions
 where
  /-- The first measurement time. -/
  t₁ : Time
  /-- The position at time `t₁`. -/
  xT₁ : EuclideanSpace ℝ (Fin 1)
  /-- The second measurement time. -/
  t₂ : Time
  /-- The position at time `t₂`. -/
  xT₂ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsFromTwoPositions

/-- Convert two-position initial conditions to standard initial conditions at `t = 0`. Obtained by solving the 2×2 linear system from the trajectory formula at `t₁` and `t₂`. See `toInitialConditions_trajectory_at_t₁` and `toInitialConditions_trajectory_at_t₂` in section D.2 for the correctness proofs (valid under `sin (S.ω * (t₂ - t₁)) ≠ 0`). -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsFromTwoPositions) : InitialConditions

end InitialConditionsFromTwoPositions

/-- Initial conditions for the harmonic oscillator specified by two velocities `vT₁` and `vT₂` measured at two times `t₁` and `t₂` respectively. The conditions can be converted to the standard `InitialConditions` format using the `toInitialConditions` function. -/
@[ext] structure InitialConditionsFromTwoVelocities
 where
  /-- The first measurement time. -/
  t₁ : Time
  /-- The velocity at time `t₁`. -/
  vT₁ : EuclideanSpace ℝ (Fin 1)
  /-- The second measurement time. -/
  t₂ : Time
  /-- The velocity at time `t₂`. -/
  vT₂ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsFromTwoVelocities

/-- Convert two-velocity initial conditions to standard initial conditions at `t = 0`. Obtained by solving the 2×2 linear system from the velocity formula at `t₁` and `t₂`. See `toInitialConditions_velocity_at_t₁` and `toInitialConditions_velocity_at_t₂` in section D.3 for the correctness proofs (valid under `sin (S.ω * (t₂ - t₁)) ≠ 0`). -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsFromTwoVelocities) : InitialConditions

end InitialConditionsFromTwoVelocities

namespace InitialConditions

/-- The zero initial condition. -/
instance : Zero InitialConditions

end InitialConditions

end ClassicalMechanics.HarmonicOscillator
```

## ClassicalMechanics/HarmonicOscillator/Solution/Periodicity.lean
```lean
noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

open Real Time ContDiff

variable (S : HarmonicOscillator)

/-- The period of a harmonic oscillator is `2 * π / ω`. -/
noncomputable def period (S : HarmonicOscillator) : ℝ
  := 2 * π / S.ω

scoped notation "T" => HarmonicOscillator.period

end ClassicalMechanics.HarmonicOscillator
```

## ClassicalMechanics/HarmonicOscillator/WithDim.lean
```lean
namespace ClassicalMechanics

open Dimension InnerProductSpace

/-- A harmonic oscillator whose physical parameters carry their dimensions. The spring constant has dimension `M T⁻²`, so multiplying it by a squared length produces the energy dimension `M L² T⁻²`. -/
structure HarmonicOscillatorWithDim
 where
  /-- The oscillator mass. -/
  m : WithDim M𝓭 ℝ
  /-- The spring constant, with dimension `M T⁻²`. -/
  k : WithDim (M𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ
  /-- The mass is positive. -/
  m_pos : 0 < m
  /-- The spring constant is positive. -/
  k_pos : 0 < k

namespace HarmonicOscillatorWithDim

/-- Forget the dimension tags on the parameters to recover the existing numerical model. -/
def toHarmonicOscillator (S : HarmonicOscillatorWithDim) : HarmonicOscillator

/-- The squared norm of a length-tagged position, carrying dimension `L²`. -/
noncomputable def positionNormSq
    (x : WithDim L𝓭 (EuclideanSpace ℝ (Fin 1))) : WithDim (L𝓭 * L𝓭) ℝ
  := ⟨⟪x.val, x.val⟫_ℝ⟩

/-- The potential energy `1/2 k x²`, with its energy dimension checked by the tagged expression. -/
noncomputable def potentialEnergy (S : HarmonicOscillatorWithDim) :
    WithDim L𝓭 (EuclideanSpace ℝ (Fin 1)) →
      WithDim (M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ
  := fun x =>
    (1 / (2 : ℝ)) • WithDim.cast (S.k * positionNormSq x)

end HarmonicOscillatorWithDim

end ClassicalMechanics
```

## ClassicalMechanics/Lagrangian/Basic.lean
```lean
namespace ClassicalMechanics

open MeasureTheory

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth time-dependent Lagrangian on `TM`, depending on first-order derivatives only. -/
@[ext] structure LagrangianSystem
 where
  /-- `L(t, q, q̇)`. -/
  toFun : Time × TangentBundle I M → ℝ
  /-- `L` is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) ∞ toFun

namespace LagrangianSystem

instance : FunLike (LagrangianSystem I M) (Time × TangentBundle I M) ℝ

/-- The Lagrangian system on a normed space `E` given by a smooth `L(t, q, q̇)`. -/
def ofNormedSpace (L : Time × E × E → ℝ)
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, ℝ) ∞ L) :
    LagrangianSystem 𝓘(ℝ, E) ⟨E⟩
  := ⟨fun p ↦ L (p.1, p.2.1, p.2.2), hL.comp (contMDiff_fst.prodMk
      (contMDiff_tangentBundleModelSpaceHomeomorph.comp contMDiff_snd))⟩

/-- `L` in the time coordinate `τ ↦ τ +ᵥ t₀`. -/
noncomputable def coord (S : LagrangianSystem 𝓘(ℝ, E) ⟨E⟩) (t₀ : Time) (p : ℝ × E × E) : ℝ
  := S (p.1 +ᵥ t₀, (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm p.2)

variable {I M} (S : LagrangianSystem I M) {γ : Time → M} {t₀ t₁ : Time}

/-- The action `∫ L(t, γ, γ̇) dt` over `[t₀, t₁]`. -/
noncomputable def action (γ : Time → M) (t₀ t₁ : Time) : ℝ
  := ∫ s in Set.Icc 0 (t₁ -ᵥ t₀), S (s +ᵥ t₀, tangentMap 𝓘(ℝ, ℝ) I γ ⟨s +ᵥ t₀, (1 : ℝ)⟩)

end LagrangianSystem

end ClassicalMechanics
```

## ClassicalMechanics/Lagrangian/Chart.lean
```lean
open Topology

open scoped Manifold ContDiff

namespace ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

namespace LagrangianSystem

/-- The Lagrangian in the chart `φ = extChartAt I x`, with time coordinate based at `t₀`: `L (t, q, q̇) = S (t +ᵥ t₀, d(φ.symm) (q, q̇))`, with generalised coordinates `q` and velocities `q̇`. It is meaningful only for `q` in the target of `φ`. -/
noncomputable def chartLagrangian (S : LagrangianSystem I M) (x : M) (t₀ : Time) :
    ℝ × E × E → ℝ
  := fun p ↦ S (p.1 +ᵥ t₀, tangentMap 𝓘(ℝ, E) I (extChartAt I x).symm
      (⟨p.2.1, p.2.2⟩ : TangentBundle 𝓘(ℝ, E) E))

end LagrangianSystem

end ClassicalMechanics
```

## ClassicalMechanics/Lagrangian/CriticalPoint.lean
```lean
namespace ClassicalMechanics

open Set intervalIntegral

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

namespace LagrangianSystem

section Definition

variable (S : LagrangianSystem I M) {γ : Time → M} {t₀ t₁ : Time}

/-- `γ` is smooth and every variation of `γ` fixing the endpoints has zero first variation of the action, i.e. `d/ds S[γ_s]` vanishes at `s = 0` (Hamilton's principle). -/
def IsCriticalPoint (γ : Time → M) (t₀ t₁ : Time) : Prop
  := ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ h : Variation I γ t₀ t₁,
      HasDerivAt (fun s ↦ S.action (fun t ↦ h.toFun (s, t)) t₀ t₁) 0 0

end Definition

variable (S : LagrangianSystem 𝓘(ℝ, E) ⟨E⟩) {γ : Time → E} {t₀ t₁ : Time}

end LagrangianSystem

end ClassicalMechanics
```

## ClassicalMechanics/Lagrangian/TotalDerivativeEquivalence.lean
```lean
variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

namespace ClassicalMechanics

open InnerProductSpace ContDiff Time ContinuousMultilinearMap

namespace Lagrangian

/-- A function δL(t, q, dₜ q) is a total time derivative if it can be written as d/dt F(r, t) for some function F that depends on position and time but not velocity, δL(t, q, dₜ q) = (d/dt) F(t, q) This is the most general form of Lagrangian equivalence under total derivatives. The key point is that F must be independent of velocity. -/
def IsTotalTimeDerivative
    (δL : Time → X → X → ℝ) : Prop
  := ∃ (F : Time → X → ℝ) (_ : ContDiff ℝ ∞ ↿F),
      ∀ t (q : Time → X), (ContDiff ℝ ∞ q) → δL t (q t) (∂ₜ q t) = ∂ₜ (fun t' => F t' (q t')) t

end Lagrangian

end ClassicalMechanics
```

## ClassicalMechanics/PhaseSpace/Basic.lean
```lean
namespace ClassicalMechanics

noncomputable section

open Bundle

open scoped Manifold ContDiff Bundle

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The canonical phase space `T*Q`, whose states pair a configuration with a momentum covector. -/
abbrev PhaseSpace
  := Bundle.TotalSpace (E →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace I q →L[ℝ] Bundle.Trivial Q ℝ q)

end NormedSpace

namespace PhaseSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The configuration of a phase-space state. -/
abbrev position (s : PhaseSpace I Q) : Q
  := s.proj

/-- The momentum covector of a state, acting on tangent vectors at its configuration. -/
abbrev momentum (s : PhaseSpace I Q) : TangentSpace I s.position →L[ℝ] ℝ
  := s.2

/-- Construct a state from a configuration and its momentum covector. -/
def mk (q : Q) (p : TangentSpace I q →L[ℝ] ℝ) : PhaseSpace I Q
  := ⟨q, p⟩

/-- The state with zero momentum at a given configuration. -/
def zeroMomentum (q : Q) : PhaseSpace I Q
  := mk q 0

variable (E)

/-- Global covector-position coordinates on the phase space of a real normed space. -/
noncomputable def normedSpaceDiffeomorph :
    PhaseSpace 𝓘(ℝ, E) ⟨E⟩ ≃ₘ^∞ ⟮(𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ),
      𝓘(ℝ, (E →L[ℝ] ℝ) × E)⟯ (E →L[ℝ] ℝ) × E

variable {E}

/-- The phase-space state on a normed space with momentum covector `p` and position `q`. The argument order agrees with the momentum-position coordinates of Hamilton's equations. -/
def ofNormedSpace (p : E →L[ℝ] ℝ) (q : E) : PhaseSpace 𝓘(ℝ, E) ⟨E⟩
  := (normedSpaceDiffeomorph E).symm (p, q)

end NormedSpace

section InnerProductSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global momentum-vector-position coordinates, using the real Hilbert-space Riesz map. -/
noncomputable def innerProductSpaceDiffeomorph :
    PhaseSpace 𝓘(ℝ, E) ⟨E⟩ ≃ₘ^∞ ⟮(𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ),
      𝓘(ℝ, E × E)⟯ E × E
  := (normedSpaceDiffeomorph E).trans
      (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.refl ℝ E)).toDiffeomorph)

variable {E}

/-- The phase-space state on a real Hilbert space with momentum vector `p` and position `q`. The Riesz map turns `p` into a momentum covector, with the same argument order as Hamilton's equations. -/
def ofInnerProductSpace (p q : E) : PhaseSpace 𝓘(ℝ, E) ⟨E⟩
  := (innerProductSpaceDiffeomorph E).symm (p, q)

end InnerProductSpace

end PhaseSpace

end

end ClassicalMechanics
```

## Mathematics/VariationalCalculus/HasVarAdjDeriv.lean
```lean
open MeasureTheory ContDiff InnerProductSpace

variable

/-- This is analogue of saying `F' = (fderiv ℝ F u).adjoint`. This definition is useful as we can prove composition theorem for it and `HasVarGradient F grad u` can be computed by `grad := F' (fun _ => 1)`. -/
structure HasVarAdjDerivAt (F : (X → U) → (Y → V)) (F' : (Y → V) → (X → U)) (u : X → U) : Prop
 where
  smooth_at : ContDiff ℝ ∞ u
  diff : ∀ (φ : ℝ → X → U), ContDiff ℝ ∞ ↿φ →
    ContDiff ℝ ∞ (fun sx : ℝ×Y => F (φ sx.1) sx.2)
  linearize :
    ∀ (φ : ℝ → X → U), ContDiff ℝ ∞ ↿φ →
      ∀ x,
        deriv (fun s' : ℝ => F (φ s') x) 0
        =
        deriv (fun s' : ℝ => F (fun x => φ 0 x + s' • deriv (φ · x) 0) x) 0
  adjoint : HasVarAdjoint (fun δu x => deriv (fun s : ℝ => F (fun x' => u x' + s • δu x') x) 0) F'

namespace HasVarAdjDerivAt

variable {μ : Measure X}

section OnFiniteMeasures

variable [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (@volume X _)]
```

## Mathematics/VariationalCalculus/HasVarAdjoint.lean
```lean
open Module InnerProductSpace MeasureTheory ContDiff

variable

/-- Map `F` from `(X → U)` to `(X → V)` has a variational adjoint `F'` if it preserves test functions and satisfies the adjoint relation `⟪F φ, ψ⟫ = ⟪φ, F' ψ⟫`for all test functions `φ` and `ψ` for `⟪φ, ψ⟫ = ∫ x, ⟪φ x, ψ x⟫_ℝ ∂μ`. The canonical example is the function `F = deriv` that has adjoint `F' = - deriv`. This notion of adjoint allows us to do formally variational calculus as often encountered in physics textbooks. In mathematical literature, the adjoint is often defined for unbounded operators, but such formal treatment is unnecessarily complicated for physics applications. -/
structure HasVarAdjoint
    (F : (X → U) → (Y → V)) (F' : (Y → V) → (X → U))
 where
  test_fun_preserving : ∀ φ, IsTestFunction φ → IsTestFunction (F φ)
  test_fun_preserving' : ∀ φ, IsTestFunction φ → IsTestFunction (F' φ)
  adjoint : ∀ φ ψ, IsTestFunction φ → IsTestFunction ψ →
    ∫ y, ⟪F φ y, ψ y⟫_ℝ = ∫ x, ⟪φ x, F' ψ x⟫_ℝ
  ext' : IsLocalizedFunctionTransform F'

namespace HasVarAdjoint

section OnFiniteMeasures

variable

end OnFiniteMeasures

open InnerProductSpace' in
```

## Mathematics/VariationalCalculus/HasVarGradient.lean
```lean
open MeasureTheory ContDiff InnerProductSpace

variable

open Classical in

/-- The variational gradient of a function `F : (X → U) → (X → ℝ)` evaluated at a function `u : X → U`. This not defined defined for a functional `S : (X → U) → ℝ` but rather for the function `F : (X → U) → (X → ℝ)` which is the integrand of the functional `S u = ∫ x, F (u x) x ∂μ`. For example for action integral, `S u = ∫ t, L (u t) (deriv u t)` we have `S' u t = L (u t) (deriv u t)`. On functions `F : (X → U) → (X → ℝ)` which do not have a variational gradient, this function is defined to give `0`. -/
noncomputable def varGradient (F : (X → U) → (X → ℝ)) (u : X → U) : X → U
  := if h : ∃ grad, HasVarGradientAt F grad u then
      choose h
    else
      0

namespace HasVarGradientAt

variable

open Classical in
```

## Mathematics/VariationalCalculus/IsLocalizedfunctionTransform.lean
```lean
open InnerProductSpace MeasureTheory ContDiff

section

variable

/-- Function transformation `F` is localizable if the values of the transformed function `F φ` on some compact set `K` can depend only on the values of `φ` on some another compact set `L`. -/
def IsLocalizedFunctionTransform (F : (X → U) → (Y → V)) : Prop
  := ∀ (K : Set Y) (_ : IsCompact K), ∃ L : Set X,
      IsCompact L ∧ ∀ (φ φ' : X → U), (∀ x ∈ L, φ x = φ' x) → ∀ x ∈ K, F φ x = F φ' x

end

namespace IsLocalizedFunctionTransform

section

variable

end

section

variable

end

end IsLocalizedFunctionTransform
```

## Mathematics/VariationalCalculus/IsTestFunction.lean
```lean
open Module

section IsTestFunction

variable

open ContDiff InnerProductSpace MeasureTheory

/-- A test function is a smooth function with compact support. -/
@[fun_prop] structure IsTestFunction (f : X → U)
 where
  smooth : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

/-- A compactly supported continuous map from a test function. -/
def IsTestFunction.toCompactlySupportedContinuousMap {f : X → U}
    (hf : IsTestFunction f) : CompactlySupportedContinuousMap X U

open InnerProductSpace' in

end IsTestFunction
```

<!--LASPACK-NAMES-->
N	ClassicalMechanics.ConfigurationSpace	ConfigurationSpace	structure
N	ClassicalMechanics.Variation	Variation	structure
N	ClassicalMechanics.eulerLagrangeOp	eulerLagrangeOp	def
N	ClassicalMechanics.canonicalMomentum	canonicalMomentum	def
N	ClassicalMechanics.eulerLagrange	eulerLagrange	def
N	ClassicalMechanics.ReferenceFrame.Force	Force	structure
N	ClassicalMechanics.ReferenceFrame.InternalForce	InternalForce	structure
N	ClassicalMechanics.ReferenceFrame.InternalForce.reverse	InternalForce.reverse	def
N	ClassicalMechanics.ReferenceFrame.netForce	netForce	def
N	ClassicalMechanics.FreeParticle	FreeParticle	structure
N	ClassicalMechanics.FreeParticle.Trajectory	Trajectory	abbrev
N	ClassicalMechanics.FreeParticle.velocity	velocity	def
N	ClassicalMechanics.FreeParticle.linearMomentum	linearMomentum	def
N	ClassicalMechanics.FreeParticle.kineticEnergy	kineticEnergy	def
N	ClassicalMechanics.FreeParticle.NewtonsSecondLaw	NewtonsSecondLaw	def
N	ClassicalMechanics.HamiltonianSystem	HamiltonianSystem	structure
N	HamiltonianSystem.ofCoordinates	ofCoordinates	def
N	HamiltonianSystem.ofNormedSpace	ofNormedSpace	def
N	HamiltonianSystem.ofInnerProductSpace	ofInnerProductSpace	def
N	ClassicalMechanics.hamiltonEqOp	hamiltonEqOp	def
N	ClassicalMechanics.poissonBracket	poissonBracket	def
N	ClassicalMechanics.HarmonicOscillator	HarmonicOscillator	structure
N	ClassicalMechanics.HarmonicOscillator.ω	ω	def
N	ClassicalMechanics.HarmonicOscillator.kineticEnergy	kineticEnergy	def
N	ClassicalMechanics.HarmonicOscillator.potentialEnergy	potentialEnergy	def
N	ClassicalMechanics.HarmonicOscillator.energy	energy	def
N	ClassicalMechanics.HarmonicOscillator.lagrangian	lagrangian	def
N	ClassicalMechanics.HarmonicOscillator.gradLagrangian	gradLagrangian	def
N	ClassicalMechanics.HarmonicOscillator.EquationOfMotion	EquationOfMotion	def
N	ClassicalMechanics.HarmonicOscillator.force	force	def
N	ClassicalMechanics.HarmonicOscillator.toCanonicalMomentum	toCanonicalMomentum	def
N	ClassicalMechanics.HarmonicOscillator.hamiltonian	hamiltonian	def
N	ClassicalMechanics.HarmonicOscillator.hamiltonEqOp	hamiltonEqOp	def
N	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace	ConfigurationSpace	structure
N	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace.valEquiv	valEquiv	def
N	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace.valHomeomorphism	valHomeomorphism	def
N	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace.valDiffeomorph	valDiffeomorph	def
N	ClassicalMechanics.HarmonicOscillator.tangentCoord	tangentCoord	def
N	ClassicalMechanics.ConfigurationSpace.toSpace	toSpace	def
N	ClassicalMechanics.HarmonicOscillator.massMetricVal	massMetricVal	def
N	ClassicalMechanics.HarmonicOscillator.massRiemannianMetric	massRiemannianMetric	def
N	ClassicalMechanics.HarmonicOscillator.geometricKineticEnergy	geometricKineticEnergy	def
N	ClassicalMechanics.HarmonicOscillator.Trajectory	Trajectory	abbrev
N	ClassicalMechanics.HarmonicOscillator.Trajectory.coord	coord	def
N	ClassicalMechanics.HarmonicOscillator.Trajectory.toSpace	toSpace	def
N	ClassicalMechanics.HarmonicOscillator.Trajectory.velocity	velocity	def
N	ClassicalMechanics.HarmonicOscillator.AmplitudePhase	AmplitudePhase	structure
N	ClassicalMechanics.HarmonicOscillator.AmplitudePhase.toInitialConditions	toInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.AmplitudePhase.fromInitialConditions	fromInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.InitialConditions.trajectory	trajectory	def
N	ClassicalMechanics.HarmonicOscillator.InitialConditions	InitialConditions	structure
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime	InitialConditionsAtTime	structure
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime.toInitialConditions	toInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	InitialConditionsFromTwoPositions	structure
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions.toInitialConditions	toInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	InitialConditionsFromTwoVelocities	structure
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities.toInitialConditions	toInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.period	period	def
N	ClassicalMechanics.HarmonicOscillator.T	T	notation
N	ClassicalMechanics.HarmonicOscillatorWithDim	HarmonicOscillatorWithDim	structure
N	ClassicalMechanics.HarmonicOscillatorWithDim.toHarmonicOscillator	toHarmonicOscillator	def
N	ClassicalMechanics.HarmonicOscillatorWithDim.positionNormSq	positionNormSq	def
N	ClassicalMechanics.HarmonicOscillatorWithDim.potentialEnergy	potentialEnergy	def
N	ClassicalMechanics.LagrangianSystem	LagrangianSystem	structure
N	ClassicalMechanics.LagrangianSystem.ofNormedSpace	ofNormedSpace	def
N	ClassicalMechanics.LagrangianSystem.coord	coord	def
N	ClassicalMechanics.LagrangianSystem.action	action	def
N	ClassicalMechanics.LagrangianSystem.chartLagrangian	chartLagrangian	def
N	ClassicalMechanics.LagrangianSystem.IsCriticalPoint	IsCriticalPoint	def
N	ClassicalMechanics.Lagrangian.IsTotalTimeDerivative	IsTotalTimeDerivative	def
N	ClassicalMechanics.PhaseSpace	PhaseSpace	abbrev
N	ClassicalMechanics.PhaseSpace.position	position	abbrev
N	ClassicalMechanics.PhaseSpace.momentum	momentum	abbrev
N	ClassicalMechanics.PhaseSpace.mk	mk	def
N	ClassicalMechanics.PhaseSpace.zeroMomentum	zeroMomentum	def
N	ClassicalMechanics.PhaseSpace.normedSpaceDiffeomorph	normedSpaceDiffeomorph	def
N	ClassicalMechanics.PhaseSpace.ofNormedSpace	ofNormedSpace	def
N	ClassicalMechanics.PhaseSpace.innerProductSpaceDiffeomorph	innerProductSpaceDiffeomorph	def
N	ClassicalMechanics.PhaseSpace.ofInnerProductSpace	ofInnerProductSpace	def
N	HasVarAdjDerivAt	HasVarAdjDerivAt	structure
N	HasVarAdjoint	HasVarAdjoint	structure
N	varGradient	varGradient	def
N	IsLocalizedFunctionTransform	IsLocalizedFunctionTransform	def
N	IsTestFunction	IsTestFunction	structure
N	IsTestFunction.toCompactlySupportedContinuousMap	IsTestFunction.toCompactlySupportedContinuousMap	def
F	ClassicalMechanics.ConfigurationSpace	carrier
F	ClassicalMechanics.Variation	toFun
F	ClassicalMechanics.Variation	apply_zero
F	ClassicalMechanics.Variation	apply_left
F	ClassicalMechanics.Variation	apply_right
F	ClassicalMechanics.ReferenceFrame.Force	value
F	ClassicalMechanics.ReferenceFrame.Force	target
F	ClassicalMechanics.ReferenceFrame.InternalForce	source
F	ClassicalMechanics.ReferenceFrame.InternalForce	source_ne_target
F	ClassicalMechanics.FreeParticle	mass
F	ClassicalMechanics.FreeParticle	mass_pos
F	ClassicalMechanics.HamiltonianSystem	domain
F	ClassicalMechanics.HamiltonianSystem	isOpen_domain
F	ClassicalMechanics.HamiltonianSystem	hamiltonian
F	ClassicalMechanics.HamiltonianSystem	contMDiffOn_hamiltonian
F	ClassicalMechanics.HarmonicOscillator	m
F	ClassicalMechanics.HarmonicOscillator	k
F	ClassicalMechanics.HarmonicOscillator	m_pos
F	ClassicalMechanics.HarmonicOscillator	k_pos
F	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace	val
F	ClassicalMechanics.HarmonicOscillator.AmplitudePhase	A
F	ClassicalMechanics.HarmonicOscillator.AmplitudePhase	φ
F	ClassicalMechanics.HarmonicOscillator.InitialConditions	x₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditions	v₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime	t₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime	xT₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime	vT₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	t₁
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	xT₁
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	t₂
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	xT₂
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	t₁
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	vT₁
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	t₂
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	vT₂
F	ClassicalMechanics.HarmonicOscillatorWithDim	m
F	ClassicalMechanics.HarmonicOscillatorWithDim	k
F	ClassicalMechanics.HarmonicOscillatorWithDim	m_pos
F	ClassicalMechanics.HarmonicOscillatorWithDim	k_pos
F	ClassicalMechanics.LagrangianSystem	toFun
F	ClassicalMechanics.LagrangianSystem	contMDiff
F	HasVarAdjDerivAt	smooth_at
F	HasVarAdjDerivAt	diff
F	HasVarAdjDerivAt	adjoint
F	HasVarAdjoint	test_fun_preserving
F	HasVarAdjoint	test_fun_preserving'
F	HasVarAdjoint	adjoint
F	HasVarAdjoint	ext'
F	IsTestFunction	smooth
F	IsTestFunction	supp
<!--/LASPACK-NAMES-->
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
# Пакет определений: anomaly (автосборка las_pack.py)

Источник: PhysLib, файлов: 5. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 43).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 0.
Объявлений в пакете: 61.

## Particles/StandardModel/AnomalyCancellation/Basic.lean
```lean
open Nat

open BigOperators

/-- Associate to each (including RHN) SM fermion a set of charges -/
@[simps!] def SMCharges (n : ℕ) : ACCSystemCharges
  := ⟨5 * n⟩

/-- The vector space associated with a single species of fermions. -/
@[simps!] def SMSpecies (n : ℕ) : ACCSystemCharges
  := ⟨n⟩

namespace SMCharges

variable {n : ℕ}

/-- An equivalence between the set `(SMCharges n).charges` and the set `(Fin 5 → Fin n → ℚ)`. -/
@[simps!] def toSpeciesEquiv : (SMCharges n).Charges ≃ (Fin 5 → Fin (SMSpecies n).numberCharges → ℚ)
  := ((Equiv.curry _ _ _).symm.trans ((@finProdFinEquiv 5
      (SMSpecies n).numberCharges).arrowCongr (Equiv.refl ℚ))).symm

/-- For a given `i ∈ Fin 5`, the projection of a charge onto that species. -/
@[simps!] def toSpecies (i : Fin 5) : (SMCharges n).Charges →ₗ[ℚ] (SMSpecies n).Charges

/-- The `Q` charges as a map `Fin n → ℚ`. -/
abbrev Q
  := @toSpecies n 0

/-- The `U` charges as a map `Fin n → ℚ`. -/
abbrev U
  := @toSpecies n 1

/-- The `D` charges as a map `Fin n → ℚ`. -/
abbrev D
  := @toSpecies n 2

/-- The `L` charges as a map `Fin n → ℚ`. -/
abbrev L
  := @toSpecies n 3

/-- The `E` charges as a map `Fin n → ℚ`. -/
abbrev E
  := @toSpecies n 4

end SMCharges

namespace SMACCs

open SMCharges

variable {n : ℕ}

/-- The gravitational anomaly equation. -/
def accGrav : (SMCharges n).Charges →ₗ[ℚ] ℚ

/-- The `SU(2)` anomaly equation. -/
def accSU2 : (SMCharges n).Charges →ₗ[ℚ] ℚ

/-- The `SU(3)` anomaly equations. -/
def accSU3 : (SMCharges n).Charges →ₗ[ℚ] ℚ

/-- The `Y²` anomaly equation. -/
def accYY : (SMCharges n).Charges →ₗ[ℚ] ℚ

/-- The quadratic bilinear map. -/
@[simps!] def quadBiLin : BiLinearSymm (SMCharges n).Charges
  := BiLinearSymm.mk₂
    (fun S => ∑ i, (Q S.1 i * Q S.2 i +
      - 2 * (U S.1 i * U S.2 i) +
      D S.1 i * D S.2 i +
      (- 1) * (L S.1 i * L S.2 i) +
      E S.1 i * E S.2 i))
    -- …

/-- The quadratic anomaly cancellation condition. -/
@[simp] def accQuad : HomogeneousQuadratic (SMCharges n).Charges
  := (@quadBiLin n).toHomogeneousQuad

/-- The trilinear function defining the cubic. -/
@[simps!] def cubeTriLin : TriLinearSymm (SMCharges n).Charges
  := TriLinearSymm.mk₃
    (fun S => ∑ i, (6 * ((Q S.1 i) * (Q S.2.1 i) * (Q S.2.2 i))
      + 3 * ((U S.1 i) * (U S.2.1 i) * (U S.2.2 i))
      + 3 * ((D S.1 i) * (D S.2.1 i) * (D S.2.2 i))
      + 2 * ((L S.1 i) * (L S.2.1 i) * (L S.2.2 i))
      + ((E S.1 i) * (E S.2.1 i) * (E S.2.2 i))))
    -- …

/-- The cubic acc. -/
@[simp] def accCube : HomogeneousCubic (SMCharges n).Charges
  := cubeTriLin.toCubic

end SMACCs
```

## Particles/StandardModel/AnomalyCancellation/NoGrav/Basic.lean
```lean
namespace SM

open SMCharges

open SMACCs

open BigOperators

/-- The ACC system for the standard model without RHN and without the gravitational ACC. -/
@[simps!] def SMNoGrav (n : ℕ) : ACCSystem

namespace SMNoGrav

variable {n : ℕ}

/-- An element of `charges` which satisfies the linear ACCs gives us a element of `AnomalyFreeLinear`. -/
def chargeToLinear (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0) :
    (SMNoGrav n).LinSols
  := ⟨S, by
      intro i
      match i with
      | ⟨0, _⟩ => exact hSU2
      | ⟨1, _⟩ => exact hSU3⟩

/-- An element of `AnomalyFreeLinear` which satisfies the quadratic ACCs gives us a element of `AnomalyFreeQuad`. -/
def linearToQuad (S : (SMNoGrav n).LinSols) : (SMNoGrav n).QuadSols
  := ⟨S, by
      intro i
      exact Fin.elim0 i⟩

/-- An element of `AnomalyFreeQuad` which satisfies the quadratic ACCs gives us a element of `AnomalyFree`. -/
def quadToAF (S : (SMNoGrav n).QuadSols) (hc : accCube S.val = 0) :
    (SMNoGrav n).Sols
  := ⟨S, hc⟩

/-- An element of `charges` which satisfies the linear and quadratic ACCs gives us a element of `AnomalyFreeQuad`. -/
def chargeToQuad (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0) :
    (SMNoGrav n).QuadSols
  := linearToQuad $ chargeToLinear S hSU2 hSU3

/-- An element of `charges` which satisfies the linear, quadratic and cubic ACCs gives us a element of `AnomalyFree`. -/
def chargeToAF (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0)
    (hc : accCube S = 0) : (SMNoGrav n).Sols
  := quadToAF (chargeToQuad S hSU2 hSU3) hc

/-- An element of `AnomalyFreeLinear` which satisfies the quadratic and cubic ACCs gives us a element of `AnomalyFree`. -/
def linearToAF (S : (SMNoGrav n).LinSols)
    (hc : accCube S.val = 0) : (SMNoGrav n).Sols
  := quadToAF (linearToQuad S) hc

end SMNoGrav

end SM
```

## Particles/StandardModel/AnomalyCancellation/NoGrav/One/LinearParameterization.lean
```lean
namespace SM

namespace SMNoGrav

namespace One

open SMCharges

open SMACCs

open BigOperators

/-- The parameters for a linear parameterization to the solution of the linear ACCs. -/
structure linearParameters
 where
  /-- The parameter `Q'`. -/
  Q' : ℚ
  /-- The parameter `Y`. -/
  Y : ℚ
  /-- The parameter `E'`. -/
  E' : ℚ

namespace linearParameters

/-- The map from the linear parameters to elements of `(SMNoGrav 1).charges`. -/
def asCharges (S : linearParameters) : (SMNoGrav 1).Charges
  := fun i =>
    match i with
    | (0 : Fin 5) => S.Q'
    | (1 : Fin 5) => S.Y - S.Q'
    | (2 : Fin 5) => - (S.Y + S.Q')
    | (3: Fin 5) => - 3 * S.Q'
    | (4 : Fin 5) => S.E'

/-- The map from the linear parameters to elements of `(SMNoGrav 1).LinSols`. -/
def asLinear (S : linearParameters) : (SMNoGrav 1).LinSols
  := chargeToLinear S.asCharges (by
      simp only [accSU2, toSpecies_apply_asCharges, Fin.isValue, sum_SMSpecies_numberCharges_one,
        LinearMap.coe_mk, AddHom.coe_mk]
      simp [asCharges])
      (by
      simp only [accSU3, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one,
        LinearMap.coe_mk, AddHom.coe_mk, speciesVal, asCharges, neg_add_rev]
      ring)

/-- The bijection between the type of linear parameters and `(SMNoGrav 1).LinSols`. -/
def bijection : linearParameters ≃ (SMNoGrav 1).LinSols

/-- The bijection between the linear parameters and `(SMNoGrav 1).LinSols` in the special case when Q and E are both not zero. -/
def bijectionQEZero : {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0} ≃
    {S : (SMNoGrav 1).LinSols // Q S.val (0 : Fin 1) ≠ 0 ∧ E S.val (0 : Fin 1) ≠ 0}

end linearParameters

/-- The parameters for solutions to the linear ACCs with the condition that Q and E are non-zero. -/
structure linearParametersQENeqZero
 where
  /-- The parameter `x`. -/
  x : ℚ
  /-- The parameter `v`. -/
  v : ℚ
  /-- The parameter `w`. -/
  w : ℚ
  hx : x ≠ 0
  hvw : v + w ≠ 0

namespace linearParametersQENeqZero

/-- A map from `linearParametersQENeqZero` to `linearParameters`. -/
@[simps!] def toLinearParameters (S : linearParametersQENeqZero) :
    {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}
  := ⟨⟨S.x, 3 * S.x * (S.v - S.w) / (S.v + S.w), - 6 * S.x / (S.v + S.w)⟩,
      by
        apply And.intro S.hx
        simp only [neg_mul, ne_eq, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
          false_or]
        rw [not_or]
        exact And.intro S.hx S.hvw⟩

/-- A map from `linearParameters` to `linearParametersQENeqZero` in the special case when `Q'` and `E'` of the linear parameters are non-zero. -/
@[simps!] def tolinearParametersQNeqZero (S : {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}) :
    linearParametersQENeqZero
  := ⟨S.1.Q', - (3 * S.1.Q' + S.1.Y) / S.1.E', - (3 * S.1.Q' - S.1.Y)/ S.1.E', S.2.1,
      by
        simp only [ne_eq, neg_add_rev, neg_sub]
        field_simp
        ring_nf
        simp only [neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, or_false]
        simpa using S.2⟩

/-- A bijection between the type `linearParametersQENeqZero` and linear parameters with `Q'` and `E'` non-zero. -/
@[simps!] def bijectionLinearParameters :
    linearParametersQENeqZero ≃ {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}

/-- The bijection between `linearParametersQENeqZero` and `LinSols` with `Q` and `E` non-zero. -/
def bijection : linearParametersQENeqZero ≃
    {S : (SMNoGrav 1).LinSols // Q S.val (0 : Fin 1) ≠ 0 ∧ E S.val (0 : Fin 1) ≠ 0}
  := bijectionLinearParameters.trans (linearParameters.bijectionQEZero)

end linearParametersQENeqZero

end One

end SMNoGrav

end SM
```

## QFT/AnomalyCancellation/Basic.lean
```lean
/-- A system of charges, specified by the number of charges. -/
structure ACCSystemCharges
 where
  /-- The number of charges. -/
  numberCharges : ℕ

namespace ACCSystemCharges

/-- The charges as functions from `Fin χ.numberCharges → ℚ`. -/
def Charges (χ : ACCSystemCharges) : Type
  := Fin χ.numberCharges → ℚ

/-- An instance to provide the necessary operations and properties for `charges` to form an additive commutative monoid. -/
@[simps!] instance chargesAddCommMonoid (χ : ACCSystemCharges) : AddCommMonoid χ.Charges

/-- An instance to provide the necessary operations and properties for `charges` to form a module over the field `ℚ`. -/
@[simps!] instance chargesModule (χ : ACCSystemCharges) : Module ℚ χ.Charges

instance ChargesAddCommGroup (χ : ACCSystemCharges) : AddCommGroup χ.Charges

/-- The module `χ.Charges` over `ℚ` is finite. -/
instance (χ : ACCSystemCharges) : Module.Finite ℚ χ.Charges

end ACCSystemCharges

/-- The type of charges plus the linear ACCs. -/
structure ACCSystemLinear extends ACCSystemCharges
 where
  /-- The number of linear ACCs. -/
  numberLinear : ℕ
  /-- The linear ACCs. -/
  linearACCs : Fin numberLinear → (toACCSystemCharges.Charges →ₗ[ℚ] ℚ)

namespace ACCSystemLinear

/-- The type of solutions to the linear ACCs. -/
structure LinSols (χ : ACCSystemLinear)
 where
  /-- The underlying charge. -/
  val : χ.1.Charges
  /-- The condition that the charge satisfies the linear ACCs. -/
  linearSol : ∀ i : Fin χ.numberLinear, χ.linearACCs i val = 0

/-- An instance providing the operations and properties for `LinSols` to form an additive commutative monoid. -/
@[simps!] instance linSolsAddCommMonoid (χ : ACCSystemLinear) :
    AddCommMonoid χ.LinSols

/-- An instance providing the operations and properties for `LinSols` to form a module over `ℚ`. -/
@[simps!] instance linSolsModule (χ : ACCSystemLinear) : Module ℚ χ.LinSols

instance linSolsAddCommGroup (χ : ACCSystemLinear) : AddCommGroup χ.LinSols

/-- The inclusion of `LinSols` into `charges`. -/
def linSolsIncl (χ : ACCSystemLinear) : χ.LinSols →ₗ[ℚ] χ.Charges

end ACCSystemLinear

/-- The type of charges plus the linear ACCs plus the quadratic ACCs. -/
structure ACCSystemQuad extends ACCSystemLinear
 where
  /-- The number of quadratic ACCs. -/
  numberQuadratic : ℕ
  /-- The quadratic ACCs. -/
  quadraticACCs : Fin numberQuadratic → HomogeneousQuadratic toACCSystemCharges.Charges

namespace ACCSystemQuad

/-- The type of solutions to the linear and quadratic ACCs. -/
structure QuadSols (χ : ACCSystemQuad) extends χ.LinSols
 where
  /-- The condition that the charge satisfies the quadratic ACCs. -/
  quadSol : ∀ i : Fin χ.numberQuadratic, (χ.quadraticACCs i) val = 0

/-- An instance giving the properties and structures to define an action of `ℚ` on `QuadSols`. -/
instance quadSolsMulAction (χ : ACCSystemQuad) : MulAction ℚ χ.QuadSols

/-- The inclusion of quadratic solutions into linear solutions. -/
def quadSolsInclLinSols (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.LinSols

/-- The inclusion of the linear solutions into the quadratic solutions, where there is no quadratic equations (i.e. no U(1)'s in the underlying gauge group). -/
def linSolsInclQuadSolsZero (χ : ACCSystemQuad) (h : χ.numberQuadratic = 0) :
    χ.LinSols →[ℚ] χ.QuadSols

/-- The inclusion of quadratic solutions into all charges. -/
def quadSolsIncl (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.Charges
  := MulActionHom.comp χ.linSolsIncl.toMulActionHom χ.quadSolsInclLinSols

end ACCSystemQuad

/-- The type of charges plus the anomaly cancellation conditions. In many physical settings these conditions are derived formally from the gauge group and the fermionic representations. They arise from triangle Feynman diagrams, and can also be obtained using index-theoretic or characteristic-class constructions. In this file, we take the resulting conditions as input data: linear, quadratic and cubic homogeneous forms on the space of rational charges. -/
structure ACCSystem extends ACCSystemQuad
 where
  /-- The cubic ACC. -/
  cubicACC : HomogeneousCubic toACCSystemCharges.Charges

namespace ACCSystem

/-- The type of solutions to the anomaly cancellation conditions. -/
structure Sols (χ : ACCSystem) extends χ.QuadSols
 where
  /-- The condition that the charge satisfies the cubic ACC. -/
  cubicSol : χ.cubicACC val = 0

/-- A charge `S` is a solution if it extends to a solution. -/
def IsSolution (χ : ACCSystem) (S : χ.Charges) : Prop
  := ∃ (sol : χ.Sols), sol.val = S

/-- An instance giving the properties and structures to define an action of `ℚ` on `Sols`. -/
instance solsMulAction (χ : ACCSystem) : MulAction ℚ χ.Sols

/-- The inclusion of `Sols` into `QuadSols`. -/
def solsInclQuadSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.QuadSols

/-- The inclusion of `Sols` into `LinSols`. -/
def solsInclLinSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.LinSols
  := MulActionHom.comp χ.quadSolsInclLinSols χ.solsInclQuadSols

/-- The inclusion of `Sols` into `LinSols`. -/
def solsIncl (χ : ACCSystem) : χ.Sols →[ℚ] χ.Charges
  := MulActionHom.comp χ.quadSolsIncl χ.solsInclQuadSols

/-- The structure of a map between two ACCSystems. -/
structure Hom (χ η : ACCSystem)
 where
  /-- The linear map between vector spaces of charges. -/
  charges : χ.Charges →ₗ[ℚ] η.Charges
  /-- The map between solutions. -/
  anomalyFree : χ.Sols → η.Sols
  /-- The condition that the map commutes with the relevant inclusions. -/
  commute : charges ∘ χ.solsIncl = η.solsIncl ∘ anomalyFree

/-- The definition of composition between two ACCSystems. -/
def Hom.comp {χ η ε : ACCSystem} (g : Hom η ε) (f : Hom χ η) : Hom χ ε

end ACCSystem
```

<!--LASPACK-NAMES-->
N	SMCharges	SMCharges	def
N	SMSpecies	SMSpecies	def
N	SMCharges.toSpeciesEquiv	toSpeciesEquiv	def
N	SMCharges.toSpecies	toSpecies	def
N	SMCharges.Q	Q	abbrev
N	SMCharges.U	U	abbrev
N	SMCharges.D	D	abbrev
N	SMCharges.L	L	abbrev
N	SMCharges.E	E	abbrev
N	SMACCs.accGrav	accGrav	def
N	SMACCs.accSU2	accSU2	def
N	SMACCs.accSU3	accSU3	def
N	SMACCs.accYY	accYY	def
N	SMACCs.quadBiLin	quadBiLin	def
N	SMACCs.accQuad	accQuad	def
N	SMACCs.cubeTriLin	cubeTriLin	def
N	SMACCs.accCube	accCube	def
N	SM.SMNoGrav	SMNoGrav	def
N	SM.SMNoGrav.chargeToLinear	chargeToLinear	def
N	SM.SMNoGrav.linearToQuad	linearToQuad	def
N	SM.SMNoGrav.quadToAF	quadToAF	def
N	SM.SMNoGrav.chargeToQuad	chargeToQuad	def
N	SM.SMNoGrav.chargeToAF	chargeToAF	def
N	SM.SMNoGrav.linearToAF	linearToAF	def
N	SM.SMNoGrav.One.linearParameters	linearParameters	structure
N	SM.SMNoGrav.One.linearParameters.asCharges	asCharges	def
N	SM.SMNoGrav.One.linearParameters.asLinear	asLinear	def
N	SM.SMNoGrav.One.linearParameters.bijection	bijection	def
N	SM.SMNoGrav.One.linearParameters.bijectionQEZero	bijectionQEZero	def
N	SM.SMNoGrav.One.linearParametersQENeqZero	linearParametersQENeqZero	structure
N	SM.SMNoGrav.One.linearParametersQENeqZero.toLinearParameters	toLinearParameters	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.tolinearParametersQNeqZero	tolinearParametersQNeqZero	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.bijectionLinearParameters	bijectionLinearParameters	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.bijection	bijection	def
N	ACCSystemCharges	ACCSystemCharges	structure
N	ACCSystemCharges.Charges	Charges	def
N	ACCSystemLinear	ACCSystemLinear	structure
N	ACCSystemLinear.LinSols	LinSols	structure
N	ACCSystemLinear.linSolsIncl	linSolsIncl	def
N	ACCSystemQuad	ACCSystemQuad	structure
N	ACCSystemQuad.QuadSols	QuadSols	structure
N	ACCSystemQuad.quadSolsInclLinSols	quadSolsInclLinSols	def
N	ACCSystemQuad.linSolsInclQuadSolsZero	linSolsInclQuadSolsZero	def
N	ACCSystemQuad.quadSolsIncl	quadSolsIncl	def
N	ACCSystem	ACCSystem	structure
N	ACCSystem.Sols	Sols	structure
N	ACCSystem.IsSolution	IsSolution	def
N	ACCSystem.solsInclQuadSols	solsInclQuadSols	def
N	ACCSystem.solsInclLinSols	solsInclLinSols	def
N	ACCSystem.solsIncl	solsIncl	def
N	ACCSystem.Hom	Hom	structure
N	ACCSystem.Hom.comp	Hom.comp	def
F	SM.SMNoGrav.One.linearParameters	Q'
F	SM.SMNoGrav.One.linearParameters	Y
F	SM.SMNoGrav.One.linearParameters	E'
F	SM.SMNoGrav.One.linearParametersQENeqZero	x
F	SM.SMNoGrav.One.linearParametersQENeqZero	v
F	SM.SMNoGrav.One.linearParametersQENeqZero	w
F	SM.SMNoGrav.One.linearParametersQENeqZero	hx
F	SM.SMNoGrav.One.linearParametersQENeqZero	hvw
F	ACCSystemCharges	numberCharges
F	ACCSystemLinear	numberLinear
F	ACCSystemLinear	linearACCs
F	ACCSystemLinear.LinSols	val
F	ACCSystemLinear.LinSols	linearSol
F	ACCSystemQuad	numberQuadratic
F	ACCSystemQuad	quadraticACCs
F	ACCSystemQuad.QuadSols	quadSol
F	ACCSystem	cubicACC
F	ACCSystem.Sols	cubicSol
F	ACCSystem.Hom	charges
F	ACCSystem.Hom	anomalyFree
F	ACCSystem.Hom	commute
S	SMCharges	ℕ
S	SMSpecies	ℕ
S	SMCharges.toSpecies	Fin
S	SM.SMNoGrav	ℕ
S	SM.SMNoGrav.One.linearParameters.asCharges	linearParameters
S	SM.SMNoGrav.One.linearParameters.asLinear	linearParameters
S	SM.SMNoGrav.One.linearParametersQENeqZero.toLinearParameters	linearParametersQENeqZero
S	SM.SMNoGrav.One.linearParametersQENeqZero.tolinearParametersQNeqZero	{S
S	ACCSystemCharges.Charges	ACCSystemCharges
S	ACCSystemLinear.linSolsIncl	ACCSystemLinear
S	ACCSystemQuad.quadSolsInclLinSols	ACCSystemQuad
S	ACCSystemQuad.linSolsInclQuadSolsZero	ACCSystemQuad
S	ACCSystemQuad.quadSolsIncl	ACCSystemQuad
S	ACCSystem.IsSolution	ACCSystem
S	ACCSystem.solsInclQuadSols	ACCSystem
S	ACCSystem.solsInclLinSols	ACCSystem
S	ACCSystem.solsIncl	ACCSystem
<!--/LASPACK-NAMES-->
# Пакет определений: 2HDM (автосборка las_pack.py)

Источник: PhysLib, файлов: 5. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 43).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 0.
Объявлений в пакете: 61.

## Particles/StandardModel/AnomalyCancellation/Basic.lean
```lean
open Nat

open BigOperators

/-- Associate to each (including RHN) SM fermion a set of charges -/
@[simps!] def SMCharges (n : ℕ) : ACCSystemCharges
  := ⟨5 * n⟩

/-- The vector space associated with a single species of fermions. -/
@[simps!] def SMSpecies (n : ℕ) : ACCSystemCharges
  := ⟨n⟩

namespace SMCharges

variable {n : ℕ}

/-- An equivalence between the set `(SMCharges n).charges` and the set `(Fin 5 → Fin n → ℚ)`. -/
@[simps!] def toSpeciesEquiv : (SMCharges n).Charges ≃ (Fin 5 → Fin (SMSpecies n).numberCharges → ℚ)
  := ((Equiv.curry _ _ _).symm.trans ((@finProdFinEquiv 5
      (SMSpecies n).numberCharges).arrowCongr (Equiv.refl ℚ))).symm

/-- For a given `i ∈ Fin 5`, the projection of a charge onto that species. -/
@[simps!] def toSpecies (i : Fin 5) : (SMCharges n).Charges →ₗ[ℚ] (SMSpecies n).Charges
  where
    toFun S := toSpeciesEquiv S i
    map_add' _ _ := by rfl
    map_smul' _ _ := by rfl

/-- The `Q` charges as a map `Fin n → ℚ`. -/
abbrev Q
  := @toSpecies n 0

/-- The `U` charges as a map `Fin n → ℚ`. -/
abbrev U
  := @toSpecies n 1

/-- The `D` charges as a map `Fin n → ℚ`. -/
abbrev D
  := @toSpecies n 2

/-- The `L` charges as a map `Fin n → ℚ`. -/
abbrev L
  := @toSpecies n 3

/-- The `E` charges as a map `Fin n → ℚ`. -/
abbrev E
  := @toSpecies n 4

end SMCharges

namespace SMACCs

open SMCharges

variable {n : ℕ}

/-- The gravitational anomaly equation. -/
def accGrav : (SMCharges n).Charges →ₗ[ℚ] ℚ
  where
    toFun S := ∑ i, (6 * Q S i + 3 * U S i + 3 * D S i + 2 * L S i + E S i)
    map_add' S T := by
      repeat rw [map_add]
      simp only [ACCSystemCharges.chargesAddCommMonoid_add, toSpecies_apply,
        Fin.isValue, mul_add]
      repeat rw [Finset.sum_add_distrib]
      ring
    map_smul' a S := by
      repeat rw [map_smul]
      simp only [HSMul.hSMul, SMul.smul, toSpecies_apply, Fin.isValue,
        eq_ratCast, Rat.cast_eq_id, id_eq]
    -- …

/-- The `SU(2)` anomaly equation. -/
def accSU2 : (SMCharges n).Charges →ₗ[ℚ] ℚ
  where
    toFun S := ∑ i, (3 * Q S i + L S i)
    map_add' S T := by
      repeat rw [map_add]
      simp only [ACCSystemCharges.chargesAddCommMonoid_add, toSpecies_apply,
        Fin.isValue, mul_add]
      repeat rw [Finset.sum_add_distrib]
      ring
    map_smul' a S := by
      repeat rw [map_smul]
      simp only [ HSMul.hSMul, SMul.smul, toSpecies_apply, Fin.isValue,
        eq_ratCast, Rat.cast_eq_id, id_eq]
    -- …

/-- The `SU(3)` anomaly equations. -/
def accSU3 : (SMCharges n).Charges →ₗ[ℚ] ℚ
  where
    toFun S := ∑ i, (2 * Q S i + U S i + D S i)
    map_add' S T := by
      repeat rw [map_add]
      simp only [ACCSystemCharges.chargesAddCommMonoid_add, toSpecies_apply,
        Fin.isValue, mul_add]
      repeat rw [Finset.sum_add_distrib]
      ring
    map_smul' a S := by
      repeat rw [map_smul]
      simp only [HSMul.hSMul, SMul.smul, toSpecies_apply, Fin.isValue,
        eq_ratCast, Rat.cast_eq_id, id_eq]
    -- …

/-- The `Y²` anomaly equation. -/
def accYY : (SMCharges n).Charges →ₗ[ℚ] ℚ
  where
    toFun S := ∑ i, (Q S i + 8 * U S i + 2 * D S i + 3 * L S i
      + 6 * E S i)
    map_add' S T := by
      repeat rw [map_add]
      simp only [ACCSystemCharges.chargesAddCommMonoid_add, toSpecies_apply,
        Fin.isValue, mul_add]
      repeat rw [Finset.sum_add_distrib]
      ring
    map_smul' a S := by
      repeat rw [map_smul]
      simp only [HSMul.hSMul, SMul.smul, toSpecies_apply, Fin.isValue,
    -- …

/-- The quadratic bilinear map. -/
@[simps!] def quadBiLin : BiLinearSymm (SMCharges n).Charges
  := BiLinearSymm.mk₂
    (fun S => ∑ i, (Q S.1 i * Q S.2 i +
      - 2 * (U S.1 i * U S.2 i) +
      D S.1 i * D S.2 i +
      (- 1) * (L S.1 i * L S.2 i) +
      E S.1 i * E S.2 i))
    (by
      intro a S T
      simp only
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro i
    -- …

/-- The quadratic anomaly cancellation condition. -/
@[simp] def accQuad : HomogeneousQuadratic (SMCharges n).Charges
  := (@quadBiLin n).toHomogeneousQuad

/-- The trilinear function defining the cubic. -/
@[simps!] def cubeTriLin : TriLinearSymm (SMCharges n).Charges
  := TriLinearSymm.mk₃
    (fun S => ∑ i, (6 * ((Q S.1 i) * (Q S.2.1 i) * (Q S.2.2 i))
      + 3 * ((U S.1 i) * (U S.2.1 i) * (U S.2.2 i))
      + 3 * ((D S.1 i) * (D S.2.1 i) * (D S.2.2 i))
      + 2 * ((L S.1 i) * (L S.2.1 i) * (L S.2.2 i))
      + ((E S.1 i) * (E S.2.1 i) * (E S.2.2 i))))
    (by
      intro a S T R
      simp only
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro i
    -- …

/-- The cubic acc. -/
@[simp] def accCube : HomogeneousCubic (SMCharges n).Charges
  := cubeTriLin.toCubic

end SMACCs
```

## Particles/StandardModel/AnomalyCancellation/NoGrav/Basic.lean
```lean
namespace SM

open SMCharges

open SMACCs

open BigOperators

/-- The ACC system for the standard model without RHN and without the gravitational ACC. -/
@[simps!] def SMNoGrav (n : ℕ) : ACCSystem
  where
    toACCSystemCharges := SMCharges n
    numberLinear := 2
    linearACCs := fun i =>
      match i with
      | 0 => @accSU2 n
      | 1 => accSU3
    numberQuadratic := 0
    quadraticACCs := by
      intro i
      exact Fin.elim0 i
    cubicACC := accCube

namespace SMNoGrav

variable {n : ℕ}

/-- An element of `charges` which satisfies the linear ACCs gives us a element of `AnomalyFreeLinear`. -/
def chargeToLinear (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0) :
    (SMNoGrav n).LinSols
  := ⟨S, by
      intro i
      match i with
      | ⟨0, _⟩ => exact hSU2
      | ⟨1, _⟩ => exact hSU3⟩

/-- An element of `AnomalyFreeLinear` which satisfies the quadratic ACCs gives us a element of `AnomalyFreeQuad`. -/
def linearToQuad (S : (SMNoGrav n).LinSols) : (SMNoGrav n).QuadSols
  := ⟨S, by
      intro i
      exact Fin.elim0 i⟩

/-- An element of `AnomalyFreeQuad` which satisfies the quadratic ACCs gives us a element of `AnomalyFree`. -/
def quadToAF (S : (SMNoGrav n).QuadSols) (hc : accCube S.val = 0) :
    (SMNoGrav n).Sols
  := ⟨S, hc⟩

/-- An element of `charges` which satisfies the linear and quadratic ACCs gives us a element of `AnomalyFreeQuad`. -/
def chargeToQuad (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0) :
    (SMNoGrav n).QuadSols
  := linearToQuad $ chargeToLinear S hSU2 hSU3

/-- An element of `charges` which satisfies the linear, quadratic and cubic ACCs gives us a element of `AnomalyFree`. -/
def chargeToAF (S : (SMNoGrav n).Charges) (hSU2 : accSU2 S = 0) (hSU3 : accSU3 S = 0)
    (hc : accCube S = 0) : (SMNoGrav n).Sols
  := quadToAF (chargeToQuad S hSU2 hSU3) hc

/-- An element of `AnomalyFreeLinear` which satisfies the quadratic and cubic ACCs gives us a element of `AnomalyFree`. -/
def linearToAF (S : (SMNoGrav n).LinSols)
    (hc : accCube S.val = 0) : (SMNoGrav n).Sols
  := quadToAF (linearToQuad S) hc

end SMNoGrav

end SM
```

## Particles/StandardModel/AnomalyCancellation/NoGrav/One/LinearParameterization.lean
```lean
namespace SM

namespace SMNoGrav

namespace One

open SMCharges

open SMACCs

open BigOperators

/-- The parameters for a linear parameterization to the solution of the linear ACCs. -/
structure linearParameters
 where
  /-- The parameter `Q'`. -/
  Q' : ℚ
  /-- The parameter `Y`. -/
  Y : ℚ
  /-- The parameter `E'`. -/
  E' : ℚ

namespace linearParameters

/-- The map from the linear parameters to elements of `(SMNoGrav 1).charges`. -/
def asCharges (S : linearParameters) : (SMNoGrav 1).Charges
  := fun i =>
    match i with
    | (0 : Fin 5) => S.Q'
    | (1 : Fin 5) => S.Y - S.Q'
    | (2 : Fin 5) => - (S.Y + S.Q')
    | (3: Fin 5) => - 3 * S.Q'
    | (4 : Fin 5) => S.E'

/-- The map from the linear parameters to elements of `(SMNoGrav 1).LinSols`. -/
def asLinear (S : linearParameters) : (SMNoGrav 1).LinSols
  := chargeToLinear S.asCharges (by
      simp only [accSU2, toSpecies_apply_asCharges, Fin.isValue, sum_SMSpecies_numberCharges_one,
        LinearMap.coe_mk, AddHom.coe_mk]
      simp [asCharges])
      (by
      simp only [accSU3, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one,
        LinearMap.coe_mk, AddHom.coe_mk, speciesVal, asCharges, neg_add_rev]
      ring)

/-- The bijection between the type of linear parameters and `(SMNoGrav 1).LinSols`. -/
def bijection : linearParameters ≃ (SMNoGrav 1).LinSols
  where
    toFun S := S.asLinear
    invFun S := ⟨SMCharges.Q S.val (0 : Fin 1), (SMCharges.U S.val (0 : Fin 1) -
        SMCharges.D S.val (0 : Fin 1))/2,
        SMCharges.E S.val (0 : Fin 1)⟩
    left_inv S := by
      apply linearParameters.ext
      · rfl
      · simp only [Fin.isValue]
        rw [asLinear_val]
        simp only [toSpecies_apply_eq, Fin.isValue]
        rw [speciesVal]
    -- …

/-- The bijection between the linear parameters and `(SMNoGrav 1).LinSols` in the special case when Q and E are both not zero. -/
def bijectionQEZero : {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0} ≃
    {S : (SMNoGrav 1).LinSols // Q S.val (0 : Fin 1) ≠ 0 ∧ E S.val (0 : Fin 1) ≠ 0}
  where
    toFun S := ⟨bijection S, S.2⟩
    invFun S := ⟨bijection.symm S, S.2⟩
    left_inv S := Subtype.ext (bijection.left_inv S.1)
    right_inv S := Subtype.ext (bijection.right_inv S.1)

end linearParameters

/-- The parameters for solutions to the linear ACCs with the condition that Q and E are non-zero. -/
structure linearParametersQENeqZero
 where
  /-- The parameter `x`. -/
  x : ℚ
  /-- The parameter `v`. -/
  v : ℚ
  /-- The parameter `w`. -/
  w : ℚ
  hx : x ≠ 0
  hvw : v + w ≠ 0

namespace linearParametersQENeqZero

/-- A map from `linearParametersQENeqZero` to `linearParameters`. -/
@[simps!] def toLinearParameters (S : linearParametersQENeqZero) :
    {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}
  := ⟨⟨S.x, 3 * S.x * (S.v - S.w) / (S.v + S.w), - 6 * S.x / (S.v + S.w)⟩,
      by
        apply And.intro S.hx
        simp only [neg_mul, ne_eq, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
          false_or]
        rw [not_or]
        exact And.intro S.hx S.hvw⟩

/-- A map from `linearParameters` to `linearParametersQENeqZero` in the special case when `Q'` and `E'` of the linear parameters are non-zero. -/
@[simps!] def tolinearParametersQNeqZero (S : {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}) :
    linearParametersQENeqZero
  := ⟨S.1.Q', - (3 * S.1.Q' + S.1.Y) / S.1.E', - (3 * S.1.Q' - S.1.Y)/ S.1.E', S.2.1,
      by
        simp only [ne_eq, neg_add_rev, neg_sub]
        field_simp
        ring_nf
        simp only [neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, or_false]
        simpa using S.2⟩

/-- A bijection between the type `linearParametersQENeqZero` and linear parameters with `Q'` and `E'` non-zero. -/
@[simps!] def bijectionLinearParameters :
    linearParametersQENeqZero ≃ {S : linearParameters // S.Q' ≠ 0 ∧ S.E' ≠ 0}
  where
    toFun := toLinearParameters
    invFun := tolinearParametersQNeqZero
    left_inv S := by
      have hvw := S.hvw
      have hQ := S.hx
      apply linearParametersQENeqZero.ext
      · rfl
      · simp only [tolinearParametersQNeqZero_v, toLinearParameters_coe_Y, toLinearParameters_coe_Q',
        toLinearParameters_coe_E']
        field_simp
        ring
    -- …

/-- The bijection between `linearParametersQENeqZero` and `LinSols` with `Q` and `E` non-zero. -/
def bijection : linearParametersQENeqZero ≃
    {S : (SMNoGrav 1).LinSols // Q S.val (0 : Fin 1) ≠ 0 ∧ E S.val (0 : Fin 1) ≠ 0}
  := bijectionLinearParameters.trans (linearParameters.bijectionQEZero)

end linearParametersQENeqZero

end One

end SMNoGrav

end SM
```

## QFT/AnomalyCancellation/Basic.lean
```lean
/-- A system of charges, specified by the number of charges. -/
structure ACCSystemCharges
 where
  /-- The number of charges. -/
  numberCharges : ℕ

namespace ACCSystemCharges

/-- The charges as functions from `Fin χ.numberCharges → ℚ`. -/
def Charges (χ : ACCSystemCharges) : Type
  := Fin χ.numberCharges → ℚ

/-- An instance to provide the necessary operations and properties for `charges` to form an additive commutative monoid. -/
@[simps!] instance chargesAddCommMonoid (χ : ACCSystemCharges) : AddCommMonoid χ.Charges

/-- An instance to provide the necessary operations and properties for `charges` to form a module over the field `ℚ`. -/
@[simps!] instance chargesModule (χ : ACCSystemCharges) : Module ℚ χ.Charges

instance ChargesAddCommGroup (χ : ACCSystemCharges) : AddCommGroup χ.Charges

/-- The module `χ.Charges` over `ℚ` is finite. -/
instance (χ : ACCSystemCharges) : Module.Finite ℚ χ.Charges

end ACCSystemCharges

/-- The type of charges plus the linear ACCs. -/
structure ACCSystemLinear extends ACCSystemCharges
 where
  /-- The number of linear ACCs. -/
  numberLinear : ℕ
  /-- The linear ACCs. -/
  linearACCs : Fin numberLinear → (toACCSystemCharges.Charges →ₗ[ℚ] ℚ)

namespace ACCSystemLinear

/-- The type of solutions to the linear ACCs. -/
structure LinSols (χ : ACCSystemLinear)
 where
  /-- The underlying charge. -/
  val : χ.1.Charges
  /-- The condition that the charge satisfies the linear ACCs. -/
  linearSol : ∀ i : Fin χ.numberLinear, χ.linearACCs i val = 0

/-- An instance providing the operations and properties for `LinSols` to form an additive commutative monoid. -/
@[simps!] instance linSolsAddCommMonoid (χ : ACCSystemLinear) :
    AddCommMonoid χ.LinSols

/-- An instance providing the operations and properties for `LinSols` to form a module over `ℚ`. -/
@[simps!] instance linSolsModule (χ : ACCSystemLinear) : Module ℚ χ.LinSols

instance linSolsAddCommGroup (χ : ACCSystemLinear) : AddCommGroup χ.LinSols

/-- The inclusion of `LinSols` into `charges`. -/
def linSolsIncl (χ : ACCSystemLinear) : χ.LinSols →ₗ[ℚ] χ.Charges
  where
    toFun S := S.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl

end ACCSystemLinear

/-- The type of charges plus the linear ACCs plus the quadratic ACCs. -/
structure ACCSystemQuad extends ACCSystemLinear
 where
  /-- The number of quadratic ACCs. -/
  numberQuadratic : ℕ
  /-- The quadratic ACCs. -/
  quadraticACCs : Fin numberQuadratic → HomogeneousQuadratic toACCSystemCharges.Charges

namespace ACCSystemQuad

/-- The type of solutions to the linear and quadratic ACCs. -/
structure QuadSols (χ : ACCSystemQuad) extends χ.LinSols
 where
  /-- The condition that the charge satisfies the quadratic ACCs. -/
  quadSol : ∀ i : Fin χ.numberQuadratic, (χ.quadraticACCs i) val = 0

/-- An instance giving the properties and structures to define an action of `ℚ` on `QuadSols`. -/
instance quadSolsMulAction (χ : ACCSystemQuad) : MulAction ℚ χ.QuadSols

/-- The inclusion of quadratic solutions into linear solutions. -/
def quadSolsInclLinSols (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.LinSols
  where
    toFun := QuadSols.toLinSols
    map_smul' _ _ := rfl

/-- The inclusion of the linear solutions into the quadratic solutions, where there is no quadratic equations (i.e. no U(1)'s in the underlying gauge group). -/
def linSolsInclQuadSolsZero (χ : ACCSystemQuad) (h : χ.numberQuadratic = 0) :
    χ.LinSols →[ℚ] χ.QuadSols
  where
    toFun S := ⟨S, by intro i; rw [h] at i; exact Fin.elim0 i⟩
    map_smul' _ _ := rfl

/-- The inclusion of quadratic solutions into all charges. -/
def quadSolsIncl (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.Charges
  := MulActionHom.comp χ.linSolsIncl.toMulActionHom χ.quadSolsInclLinSols

end ACCSystemQuad

/-- The type of charges plus the anomaly cancellation conditions. In many physical settings these conditions are derived formally from the gauge group and the fermionic representations. They arise from triangle Feynman diagrams, and can also be obtained using index-theoretic or characteristic-class constructions. In this file, we take the resulting conditions as input data: linear, quadratic and cubic homogeneous forms on the space of rational charges. -/
structure ACCSystem extends ACCSystemQuad
 where
  /-- The cubic ACC. -/
  cubicACC : HomogeneousCubic toACCSystemCharges.Charges

namespace ACCSystem

/-- The type of solutions to the anomaly cancellation conditions. -/
structure Sols (χ : ACCSystem) extends χ.QuadSols
 where
  /-- The condition that the charge satisfies the cubic ACC. -/
  cubicSol : χ.cubicACC val = 0

/-- A charge `S` is a solution if it extends to a solution. -/
def IsSolution (χ : ACCSystem) (S : χ.Charges) : Prop
  := ∃ (sol : χ.Sols), sol.val = S

/-- An instance giving the properties and structures to define an action of `ℚ` on `Sols`. -/
instance solsMulAction (χ : ACCSystem) : MulAction ℚ χ.Sols

/-- The inclusion of `Sols` into `QuadSols`. -/
def solsInclQuadSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.QuadSols
  where
    toFun := Sols.toQuadSols
    map_smul' _ _ := rfl

/-- The inclusion of `Sols` into `LinSols`. -/
def solsInclLinSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.LinSols
  := MulActionHom.comp χ.quadSolsInclLinSols χ.solsInclQuadSols

/-- The inclusion of `Sols` into `LinSols`. -/
def solsIncl (χ : ACCSystem) : χ.Sols →[ℚ] χ.Charges
  := MulActionHom.comp χ.quadSolsIncl χ.solsInclQuadSols

/-- The structure of a map between two ACCSystems. -/
structure Hom (χ η : ACCSystem)
 where
  /-- The linear map between vector spaces of charges. -/
  charges : χ.Charges →ₗ[ℚ] η.Charges
  /-- The map between solutions. -/
  anomalyFree : χ.Sols → η.Sols
  /-- The condition that the map commutes with the relevant inclusions. -/
  commute : charges ∘ χ.solsIncl = η.solsIncl ∘ anomalyFree

/-- The definition of composition between two ACCSystems. -/
def Hom.comp {χ η ε : ACCSystem} (g : Hom η ε) (f : Hom χ η) : Hom χ ε
  where
    charges := LinearMap.comp g.charges f.charges
    anomalyFree := g.anomalyFree ∘ f.anomalyFree
    commute := by rw [LinearMap.coe_comp, Function.comp_assoc, f.commute,
      ← Function.comp_assoc, g.commute, Function.comp_assoc]

end ACCSystem
```

<!--LASPACK-NAMES-->
N	SMCharges	SMCharges	def
N	SMSpecies	SMSpecies	def
N	SMCharges.toSpeciesEquiv	toSpeciesEquiv	def
N	SMCharges.toSpecies	toSpecies	def
N	SMCharges.Q	Q	abbrev
N	SMCharges.U	U	abbrev
N	SMCharges.D	D	abbrev
N	SMCharges.L	L	abbrev
N	SMCharges.E	E	abbrev
N	SMACCs.accGrav	accGrav	def
N	SMACCs.accSU2	accSU2	def
N	SMACCs.accSU3	accSU3	def
N	SMACCs.accYY	accYY	def
N	SMACCs.quadBiLin	quadBiLin	def
N	SMACCs.accQuad	accQuad	def
N	SMACCs.cubeTriLin	cubeTriLin	def
N	SMACCs.accCube	accCube	def
N	SM.SMNoGrav	SMNoGrav	def
N	SM.SMNoGrav.chargeToLinear	chargeToLinear	def
N	SM.SMNoGrav.linearToQuad	linearToQuad	def
N	SM.SMNoGrav.quadToAF	quadToAF	def
N	SM.SMNoGrav.chargeToQuad	chargeToQuad	def
N	SM.SMNoGrav.chargeToAF	chargeToAF	def
N	SM.SMNoGrav.linearToAF	linearToAF	def
N	SM.SMNoGrav.One.linearParameters	linearParameters	structure
N	SM.SMNoGrav.One.linearParameters.asCharges	asCharges	def
N	SM.SMNoGrav.One.linearParameters.asLinear	asLinear	def
N	SM.SMNoGrav.One.linearParameters.bijection	bijection	def
N	SM.SMNoGrav.One.linearParameters.bijectionQEZero	bijectionQEZero	def
N	SM.SMNoGrav.One.linearParametersQENeqZero	linearParametersQENeqZero	structure
N	SM.SMNoGrav.One.linearParametersQENeqZero.toLinearParameters	toLinearParameters	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.tolinearParametersQNeqZero	tolinearParametersQNeqZero	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.bijectionLinearParameters	bijectionLinearParameters	def
N	SM.SMNoGrav.One.linearParametersQENeqZero.bijection	bijection	def
N	ACCSystemCharges	ACCSystemCharges	structure
N	ACCSystemCharges.Charges	Charges	def
N	ACCSystemLinear	ACCSystemLinear	structure
N	ACCSystemLinear.LinSols	LinSols	structure
N	ACCSystemLinear.linSolsIncl	linSolsIncl	def
N	ACCSystemQuad	ACCSystemQuad	structure
N	ACCSystemQuad.QuadSols	QuadSols	structure
N	ACCSystemQuad.quadSolsInclLinSols	quadSolsInclLinSols	def
N	ACCSystemQuad.linSolsInclQuadSolsZero	linSolsInclQuadSolsZero	def
N	ACCSystemQuad.quadSolsIncl	quadSolsIncl	def
N	ACCSystem	ACCSystem	structure
N	ACCSystem.Sols	Sols	structure
N	ACCSystem.IsSolution	IsSolution	def
N	ACCSystem.solsInclQuadSols	solsInclQuadSols	def
N	ACCSystem.solsInclLinSols	solsInclLinSols	def
N	ACCSystem.solsIncl	solsIncl	def
N	ACCSystem.Hom	Hom	structure
N	ACCSystem.Hom.comp	Hom.comp	def
F	SM.SMNoGrav.One.linearParameters	Q'
F	SM.SMNoGrav.One.linearParameters	Y
F	SM.SMNoGrav.One.linearParameters	E'
F	SM.SMNoGrav.One.linearParametersQENeqZero	x
F	SM.SMNoGrav.One.linearParametersQENeqZero	v
F	SM.SMNoGrav.One.linearParametersQENeqZero	w
F	SM.SMNoGrav.One.linearParametersQENeqZero	hx
F	SM.SMNoGrav.One.linearParametersQENeqZero	hvw
F	ACCSystemCharges	numberCharges
F	ACCSystemLinear	numberLinear
F	ACCSystemLinear	linearACCs
F	ACCSystemLinear.LinSols	val
F	ACCSystemLinear.LinSols	linearSol
F	ACCSystemQuad	numberQuadratic
F	ACCSystemQuad	quadraticACCs
F	ACCSystemQuad.QuadSols	quadSol
F	ACCSystem	cubicACC
F	ACCSystem.Sols	cubicSol
F	ACCSystem.Hom	charges
F	ACCSystem.Hom	anomalyFree
F	ACCSystem.Hom	commute
S	SMCharges	ℕ
S	SMSpecies	ℕ
S	SMCharges.toSpecies	Fin
S	SM.SMNoGrav	ℕ
S	SM.SMNoGrav.One.linearParameters.asCharges	linearParameters
S	SM.SMNoGrav.One.linearParameters.asLinear	linearParameters
S	SM.SMNoGrav.One.linearParametersQENeqZero.toLinearParameters	linearParametersQENeqZero
S	SM.SMNoGrav.One.linearParametersQENeqZero.tolinearParametersQNeqZero	{S
S	ACCSystemCharges.Charges	ACCSystemCharges
S	ACCSystemLinear.linSolsIncl	ACCSystemLinear
S	ACCSystemQuad.quadSolsInclLinSols	ACCSystemQuad
S	ACCSystemQuad.linSolsInclQuadSolsZero	ACCSystemQuad
S	ACCSystemQuad.quadSolsIncl	ACCSystemQuad
S	ACCSystem.IsSolution	ACCSystem
S	ACCSystem.solsInclQuadSols	ACCSystem
S	ACCSystem.solsInclLinSols	ACCSystem
S	ACCSystem.solsIncl	ACCSystem
<!--/LASPACK-NAMES-->
# Пакет определений: QED-AC (автосборка las_pack.py)

Источник: PhysLib, файлов: 17. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 259).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 0.
Объявлений в пакете: 113.

## QFT/AnomalyCancellation/Basic.lean
```lean
/-- A system of charges, specified by the number of charges. -/
structure ACCSystemCharges
 where
  /-- The number of charges. -/
  numberCharges : ℕ

namespace ACCSystemCharges

/-- The charges as functions from `Fin χ.numberCharges → ℚ`. -/
def Charges (χ : ACCSystemCharges) : Type
  := Fin χ.numberCharges → ℚ

/-- An instance to provide the necessary operations and properties for `charges` to form an additive commutative monoid. -/
@[simps!] instance chargesAddCommMonoid (χ : ACCSystemCharges) : AddCommMonoid χ.Charges

/-- An instance to provide the necessary operations and properties for `charges` to form a module over the field `ℚ`. -/
@[simps!] instance chargesModule (χ : ACCSystemCharges) : Module ℚ χ.Charges

instance ChargesAddCommGroup (χ : ACCSystemCharges) : AddCommGroup χ.Charges

/-- The module `χ.Charges` over `ℚ` is finite. -/
instance (χ : ACCSystemCharges) : Module.Finite ℚ χ.Charges

end ACCSystemCharges

/-- The type of charges plus the linear ACCs. -/
structure ACCSystemLinear extends ACCSystemCharges
 where
  /-- The number of linear ACCs. -/
  numberLinear : ℕ
  /-- The linear ACCs. -/
  linearACCs : Fin numberLinear → (toACCSystemCharges.Charges →ₗ[ℚ] ℚ)

namespace ACCSystemLinear

/-- The type of solutions to the linear ACCs. -/
structure LinSols (χ : ACCSystemLinear)
 where
  /-- The underlying charge. -/
  val : χ.1.Charges
  /-- The condition that the charge satisfies the linear ACCs. -/
  linearSol : ∀ i : Fin χ.numberLinear, χ.linearACCs i val = 0

/-- An instance providing the operations and properties for `LinSols` to form an additive commutative monoid. -/
@[simps!] instance linSolsAddCommMonoid (χ : ACCSystemLinear) :
    AddCommMonoid χ.LinSols

/-- An instance providing the operations and properties for `LinSols` to form a module over `ℚ`. -/
@[simps!] instance linSolsModule (χ : ACCSystemLinear) : Module ℚ χ.LinSols

instance linSolsAddCommGroup (χ : ACCSystemLinear) : AddCommGroup χ.LinSols

/-- The inclusion of `LinSols` into `charges`. -/
def linSolsIncl (χ : ACCSystemLinear) : χ.LinSols →ₗ[ℚ] χ.Charges
  where
    toFun S := S.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl

end ACCSystemLinear

/-- The type of charges plus the linear ACCs plus the quadratic ACCs. -/
structure ACCSystemQuad extends ACCSystemLinear
 where
  /-- The number of quadratic ACCs. -/
  numberQuadratic : ℕ
  /-- The quadratic ACCs. -/
  quadraticACCs : Fin numberQuadratic → HomogeneousQuadratic toACCSystemCharges.Charges

namespace ACCSystemQuad

/-- The type of solutions to the linear and quadratic ACCs. -/
structure QuadSols (χ : ACCSystemQuad) extends χ.LinSols
 where
  /-- The condition that the charge satisfies the quadratic ACCs. -/
  quadSol : ∀ i : Fin χ.numberQuadratic, (χ.quadraticACCs i) val = 0

/-- An instance giving the properties and structures to define an action of `ℚ` on `QuadSols`. -/
instance quadSolsMulAction (χ : ACCSystemQuad) : MulAction ℚ χ.QuadSols

/-- The inclusion of quadratic solutions into linear solutions. -/
def quadSolsInclLinSols (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.LinSols
  where
    toFun := QuadSols.toLinSols
    map_smul' _ _ := rfl

/-- The inclusion of the linear solutions into the quadratic solutions, where there is no quadratic equations (i.e. no U(1)'s in the underlying gauge group). -/
def linSolsInclQuadSolsZero (χ : ACCSystemQuad) (h : χ.numberQuadratic = 0) :
    χ.LinSols →[ℚ] χ.QuadSols
  where
    toFun S := ⟨S, by intro i; rw [h] at i; exact Fin.elim0 i⟩
    map_smul' _ _ := rfl

/-- The inclusion of quadratic solutions into all charges. -/
def quadSolsIncl (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.Charges
  := MulActionHom.comp χ.linSolsIncl.toMulActionHom χ.quadSolsInclLinSols

end ACCSystemQuad

/-- The type of charges plus the anomaly cancellation conditions. In many physical settings these conditions are derived formally from the gauge group and the fermionic representations. They arise from triangle Feynman diagrams, and can also be obtained using index-theoretic or characteristic-class constructions. In this file, we take the resulting conditions as input data: linear, quadratic and cubic homogeneous forms on the space of rational charges. -/
structure ACCSystem extends ACCSystemQuad
 where
  /-- The cubic ACC. -/
  cubicACC : HomogeneousCubic toACCSystemCharges.Charges

namespace ACCSystem

/-- The type of solutions to the anomaly cancellation conditions. -/
structure Sols (χ : ACCSystem) extends χ.QuadSols
 where
  /-- The condition that the charge satisfies the cubic ACC. -/
  cubicSol : χ.cubicACC val = 0

/-- A charge `S` is a solution if it extends to a solution. -/
def IsSolution (χ : ACCSystem) (S : χ.Charges) : Prop
  := ∃ (sol : χ.Sols), sol.val = S

/-- An instance giving the properties and structures to define an action of `ℚ` on `Sols`. -/
instance solsMulAction (χ : ACCSystem) : MulAction ℚ χ.Sols

/-- The inclusion of `Sols` into `QuadSols`. -/
def solsInclQuadSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.QuadSols
  where
    toFun := Sols.toQuadSols
    map_smul' _ _ := rfl

/-- The inclusion of `Sols` into `LinSols`. -/
def solsInclLinSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.LinSols
  := MulActionHom.comp χ.quadSolsInclLinSols χ.solsInclQuadSols

/-- The inclusion of `Sols` into `LinSols`. -/
def solsIncl (χ : ACCSystem) : χ.Sols →[ℚ] χ.Charges
  := MulActionHom.comp χ.quadSolsIncl χ.solsInclQuadSols

/-- The structure of a map between two ACCSystems. -/
structure Hom (χ η : ACCSystem)
 where
  /-- The linear map between vector spaces of charges. -/
  charges : χ.Charges →ₗ[ℚ] η.Charges
  /-- The map between solutions. -/
  anomalyFree : χ.Sols → η.Sols
  /-- The condition that the map commutes with the relevant inclusions. -/
  commute : charges ∘ χ.solsIncl = η.solsIncl ∘ anomalyFree

/-- The definition of composition between two ACCSystems. -/
def Hom.comp {χ η ε : ACCSystem} (g : Hom η ε) (f : Hom χ η) : Hom χ ε
  where
    charges := LinearMap.comp g.charges f.charges
    anomalyFree := g.anomalyFree ∘ f.anomalyFree
    commute := by rw [LinearMap.coe_comp, Function.comp_assoc, f.commute,
      ← Function.comp_assoc, g.commute, Function.comp_assoc]

end ACCSystem
```

## QFT/QED/AnomalyCancellation/Basic.lean
```lean
open Nat

open Finset

namespace PureU1

open BigOperators

/-- The vector space of charges. -/
@[simps!] def PureU1Charges (n : ℕ) : ACCSystemCharges
  := ⟨n⟩

open BigOperators in

/-- The gravitational anomaly. -/
def accGrav (n : ℕ) : ((PureU1Charges n).Charges →ₗ[ℚ] ℚ)
  where
    toFun S := ∑ i : Fin n, S i
    map_add' S T := Finset.sum_add_distrib
    map_smul' a S := by
      simp only [HSMul.hSMul, SMul.smul, eq_ratCast, Rat.cast_eq_id, id_eq]
      rw [← Finset.mul_sum]

/-- The symmetric trilinear form used to define the cubic anomaly. -/
@[simps!] def accCubeTriLinSymm {n : ℕ} : TriLinearSymm (PureU1Charges n).Charges
  := TriLinearSymm.mk₃
    (fun S => ∑ i, S.1 i * S.2.1 i * S.2.2 i)
    (by
      intro a S L T
      simp only [HSMul.hSMul, ACCSystemCharges.chargesModule_smul]
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro i
      ring)
    (by
      intro S L T R
      simp only [ACCSystemCharges.chargesAddCommMonoid_add]
    -- …

/-- The cubic anomaly equation. -/
@[simp] def accCube (n : ℕ) : HomogeneousCubic ((PureU1Charges n).Charges)
  := (accCubeTriLinSymm).toCubic

end PureU1

/-- The ACC system for a pure $U(1)$ gauge theory with $n$ fermions. -/
@[simps!] def PureU1 (n : ℕ) : ACCSystem
  where
    numberCharges := n
    numberLinear := 1
    linearACCs := fun i =>
      match i with
      | 0 => PureU1.accGrav n
    numberQuadratic := 0
    quadraticACCs := Fin.elim0
    cubicACC := PureU1.accCube n

/-- An equivalence of vector spaces of charges when the number of fermions is equal. -/
def pureU1EqCharges {n m : ℕ} (h : n = m) :
    (PureU1 n).Charges ≃ₗ[ℚ] (PureU1 m).Charges
  where
    toFun f := f ∘ Fin.cast h.symm
    invFun f := f ∘ Fin.cast h
    map_add' _ _ := rfl
    map_smul' _ _:= rfl
    left_inv _ := rfl
    right_inv _ := rfl

open BigOperators

namespace PureU1

end PureU1
```

## QFT/QED/AnomalyCancellation/BasisLinear.lean
```lean
namespace PureU1

open BigOperators Module

variable {n : ℕ}

namespace BasisLinear

/-- The basis elements as charges, defined to have a `1` in the `j`th position and a `-1` in the last position. -/
def asCharges (j : Fin n) : (PureU1 n.succ).Charges
  := (fun i =>
      if i = j.castSucc then 1
      else if i = Fin.last n then
          - 1
        else 0)

/-- The basis elements as `LinSols`. -/
@[simps!] def asLinSols (j : Fin n) : (PureU1 n.succ).LinSols
  := ⟨asCharges j, by
      intro i
      match i with
      | ⟨0, _⟩=>
      simp only [PureU1_linearACCs, accGrav,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.sum_univ_castSucc]
      rw [Finset.sum_eq_single j]
      · simp only [asCharges, ↓reduceIte]
        have hn : ¬ (Fin.last n = Fin.castSucc j) := Fin.ne_of_gt j.prop
        split
        · rename_i ht
    -- …

def coordinateMap : (PureU1 n.succ).LinSols ≃ₗ[ℚ] Fin n →₀ ℚ
  where
    toFun S := (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin n)).symm (S.1 ∘ Fin.castSucc)
    map_add' S T := by
      rw [← map_add]
      rfl
    map_smul' a S := by
      rw [← map_smul]
      rfl
    invFun f := ∑ i : Fin n, f i • asLinSols i
    left_inv S := by
      simp only [Nat.succ_eq_add_one,
        Finsupp.linearEquivFunOnFinite_symm_apply, Function.comp_apply]
    -- …

def asBasis : Basis (Fin n) ℚ ((PureU1 n.succ).LinSols)
  where
    repr := coordinateMap

/-- The module over `ℚ` defined by linear solutions to the pure `U(1)` ACCs is finite. -/
instance : Module.Finite ℚ ((PureU1 n.succ).LinSols)

end BasisLinear

end PureU1
```

## QFT/QED/AnomalyCancellation/ConstAbs.lean
```lean
open Nat

open Finset

open BigOperators

namespace PureU1

variable {n : ℕ}

/-- The condition for two rationals to have the same square (equivalent to same abs). -/
def ConstAbsProp : ℚ × ℚ → Prop
  := fun s => s.1^2 = s.2^2

/-- The condition on a charge assignment `S` to have constant absolute value among charges. -/
@[simp] def ConstAbs (S : (PureU1 n).Charges) : Prop
  := ∀ i j, (S i) ^ 2 = (S j) ^ 2

/-- The condition for a set of charges to be `sorted`, and have `constAbs` -/
def ConstAbsSorted (S : (PureU1 n).Charges) : Prop
  := ConstAbs S ∧ Sorted S

namespace ConstAbsSorted

section charges

variable {S : (PureU1 n.succ).Charges} {A : (PureU1 n.succ).LinSols}

variable (hS : ConstAbsSorted S) (hA : ConstAbsSorted A.val)

/-- A boundary of `S : (PureU1 n.succ).charges` (assumed sorted, constAbs and non-zero) is defined as a element of `k ∈ Fin n` such that `S k.castSucc` and `S k.succ` are different signs. -/
@[simp] def Boundary (S : (PureU1 n.succ).Charges) (k : Fin n) : Prop
  := S k.castSucc < 0 ∧ 0 < S k.succ

/-- A `S ∈ charges` has a boundary if there exists a `k ∈ Fin n` which is a boundary. -/
@[simp] def HasBoundary (S : (PureU1 n.succ).Charges) : Prop
  := ∃ (k : Fin n), Boundary S k

end charges

end ConstAbsSorted

namespace ConstAbs

end ConstAbs

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/BasisLinear.lean
```lean
open Nat Module Finset BigOperators

namespace PureU1

variable {n : ℕ}

namespace VectorLikeEvenPlane

/-- The inclusion of `Fin n.succ` into `Fin (n.succ + n.succ)` via the first `n.succ`, casted into `Fin (2 * n.succ)`. -/
def evenFst (j : Fin n.succ) : Fin (2 * n.succ)
  := Fin.cast (split_equal n.succ) (Fin.castAdd n.succ j)

/-- The inclusion of `Fin n.succ` into `Fin (n.succ + n.succ)` via the second `n.succ`, casted into `Fin (2 * n.succ)`. -/
def evenSnd (j : Fin n.succ) : Fin (2 * n.succ)
  := Fin.cast (split_equal n.succ) (Fin.natAdd n.succ j)

/-- The inclusion of `Fin n` into `Fin (1 + (n + n + 1))` via the first `n`, casted into `Fin (2 * n.succ)`. -/
def evenShiftFst (j : Fin n) : Fin (2 * n.succ)
  := Fin.cast (n_cond₂ n)
    (Fin.natAdd 1 (Fin.castAdd 1 (Fin.castAdd n j)))

/-- The inclusion of `Fin n` into `Fin (1 + (n + n + 1))` via the second `n`, casted into `Fin (2 * n.succ)`. -/
def evenShiftSnd (j : Fin n) : Fin (2 * n.succ)
  := Fin.cast (n_cond₂ n)
    (Fin.natAdd 1 (Fin.castAdd 1 (Fin.natAdd n j)))

/-- The element of `Fin (1 + (n + n + 1))` corresponding to the first `1`, casted into `Fin (2 * n.succ)`. -/
def evenShiftZero : Fin (2 * n.succ)
  := (Fin.cast (n_cond₂ n) (Fin.castAdd ((n + n) + 1) 0))

/-- The element of `Fin (1 + (n + n + 1))` corresponding to the second `1`, casted into `Fin (2 * n.succ)`. -/
def evenShiftLast : Fin (2 * n.succ)
  := (Fin.cast (n_cond₂ n) (Fin.natAdd 1 (Fin.natAdd (n + n) 0)))

namespace Unshifted

/-- The unshifted part of the basis as charges. -/
def basisAsCharges (j : Fin n.succ) : (PureU1 (2 * n.succ)).Charges
  := fun i =>
    if i = evenFst j then
      1
    else
      if i = evenSnd j then
        - 1
      else
        0

/-- The unshifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n.succ) : (PureU1 (2 * n.succ)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the unshifted part of the basis as a charge. -/
def planeCharges (f : Fin n.succ → ℚ) : (PureU1 (2 * n.succ)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the unshifted part of the basis. -/
def planeLinSols (f : Fin n.succ → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basis i

end Unshifted

namespace Shifted

/-- The shifted part of the basis as charges. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n.succ)).Charges
  := fun i =>
    if i = evenShiftFst j then
      1
    else
      if i = evenShiftSnd j then
        - 1
      else
        0

/-- The shifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n.succ)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the shifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n.succ)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the shifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basis i

end Shifted

/-- The whole basis as `LinSols`. -/
def basisa : (Fin n.succ) ⊕ (Fin n) → (PureU1 (2 * n.succ)).LinSols
  := fun i =>
    match i with
    | .inl i => Unshifted.basis i
    | .inr i => Shifted.basis i

/-- A point in the span of the basis as a charge. -/
def Pa (f : Fin n.succ → ℚ) (g : Fin n → ℚ) : (PureU1 (2 * n.succ)).Charges
  := Unshifted.planeCharges f + Shifted.planeCharges g

/-- A point in the span of the whole basis. -/
def Pa' (f : (Fin n.succ) ⊕ (Fin n) → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basisa i

/-- The basis formed out of our `basisa` vectors. -/
noncomputable def basisaAsBasis :
    Basis (Fin (succ n) ⊕ Fin n) ℚ (PureU1 (2 * succ n)).LinSols
  := basisOfLinearIndependentOfCardEqFinrank (@basisa_linear_independent n) basisa_card

end VectorLikeEvenPlane

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/LineInCubic.lean
```lean
namespace PureU1

namespace Even

open BigOperators

variable {n : ℕ}

open VectorLikeEvenPlane

/-- A property on `LinSols`, satisfied if every point on the line between the two planes in the basis through that point is in the cubic. -/
def LineInCubic (S : (PureU1 (2 * n.succ)).LinSols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (_ : S.val = Pa g f) (a b : ℚ),
    accCube (2 * n.succ) (a • Unshifted.planeCharges g + b • Shifted.planeCharges f) = 0

/-- A `LinSol` satisfies `LineInCubicPerm` if all its permutations satisfy `lineInCubic`. -/
def LineInCubicPerm (S : (PureU1 (2 * n.succ)).LinSols) : Prop
  := ∀ (M : (FamilyPermutations (2 * n.succ)).group),
    LineInCubic ((FamilyPermutations (2 * n.succ)).linSolRep M S)

end Even

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/Parameterization.lean
```lean
namespace PureU1

namespace Even

open BigOperators

variable {n : ℕ}

open VectorLikeEvenPlane

/-- Given coefficients `g` of a point in the unshifted plane and `f` of a point in the shifted plane, and a rational, we get a rational `a ∈ ℚ`, we get a point in `(PureU1 (2 * n.succ)).AnomalyFreeLinear`, which we will later show extends to an anomaly free point. -/
def parameterizationAsLinear (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n.succ)).LinSols
  := a •
      ((accCubeTriLinSymm (Shifted.planeCharges f) (Shifted.planeCharges f)
          (Unshifted.planeCharges g)) • Unshifted.planeLinSols g +
        (- accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
          (Shifted.planeCharges f)) • Shifted.planeLinSols f)

/-- The construction of a `Sol` from a `Fin n.succ → ℚ`, a `Fin n → ℚ` and a `ℚ`. -/
def parameterization (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n.succ)).Sols
  := ⟨⟨parameterizationAsLinear g f a, fun i => Fin.elim0 i⟩,
    parameterizationCharge_cube g f a⟩

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case our parameterization above will be able to recover this point. -/
def GenericCase (S : (PureU1 (2 * n.succ)).Sols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) ≠ 0

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) = 0`. -/
def SpecialCase (S : (PureU1 (2 * n.succ)).Sols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) = 0

end Even

end PureU1
```

## QFT/QED/AnomalyCancellation/LineInPlaneCond.lean
```lean
namespace PureU1

open BigOperators

variable {n : ℕ}

/-- The proposition on three rationals to satisfy the `linInPlane` condition. -/
def LineInPlaneProp : ℚ × ℚ × ℚ → Prop
  := fun s =>
    s.1 = s.2.1 ∨ s.1 = - s.2.1 ∨ 2 * s.2.2 + s.1 + s.2.1 = 0

/-- The proposition on a `LinSol` to satisfy the `linInPlane` condition. -/
def LineInPlaneCond (S : (PureU1 n).LinSols) : Prop
  := ∀ (i1 i2 i3 : Fin n) (_ : i1 ≠ i2) (_ : i2 ≠ i3) (_ : i1 ≠ i3),
    LineInPlaneProp (S.val i1, (S.val i2, S.val i3))

end PureU1
```

## QFT/QED/AnomalyCancellation/LowDim/Three.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

namespace Three

/-- Given a `LinSol` with a charge equal to zero a `Sol`. -/
def solOfLinear (S : (PureU1 3).LinSols)
    (hS : S.val (0 : Fin 3) = 0 ∨ S.val (1 : Fin 3) = 0 ∨ S.val (2 : Fin 3) = 0) :
    (PureU1 3).Sols
  := ⟨⟨S, fun i => Fin.elim0 i⟩,
      (cube_for_linSol S).mp hS⟩

end Three

end PureU1
```

## QFT/QED/AnomalyCancellation/LowDim/Two.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

namespace Two

/-- An equivalence between `LinSols` and `Sols`. -/
def equiv : (PureU1 2).LinSols ≃ (PureU1 2).Sols
  where
    toFun S := ⟨⟨S, fun i => Fin.elim0 i⟩, by
      have hLin := pureU1_linear S
      simp only [Fin.sum_univ_two, Fin.isValue] at hLin
      refine (accCube_explicit 2 _).trans ?_
      simp only [Fin.sum_univ_two, Fin.isValue]
      rw [show S.val (0 : Fin 2) = - S.val (1 : Fin 2) from eq_neg_of_add_eq_zero_left hLin]
      ring⟩
    invFun S := S.1.1
    left_inv S := rfl
    right_inv S := rfl

end Two

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean
```lean
open Module Nat Finset BigOperators

namespace PureU1

variable {n : ℕ}

namespace VectorLikeOddPlane

section theDeltas

/-- The inclusion of `Fin n` into `Fin ((n + 1) + n)` via the first `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddFst (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.castAdd n (Fin.castAdd 1 j))

/-- The inclusion of `Fin n` into `Fin ((n + 1) + n)` via the second `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddSnd (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.natAdd (n+1) j)

/-- The element representing `1` in `Fin ((n + 1) + n)`. This is then casted to `Fin (2 * n + 1)`. -/
def oddMid : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.castAdd n (Fin.natAdd n 1))

/-- The inclusion of `Fin n` into `Fin (1 + n + n)` via the first `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftFst (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.castAdd n (Fin.natAdd 1 j))

/-- The inclusion of `Fin n` into `Fin (1 + n + n)` via the second `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftSnd (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.natAdd (1 + n) j)

/-- The element representing the `1` in `Fin (1 + n + n)`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftZero : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.castAdd n (Fin.castAdd n 1))

/-- The element representing the first `1` in `Fin (1 + n + 1 + n.succ)` casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftZero : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.castAdd 1 (Fin.castAdd n 1)))

/-- The inclusion of `Fin n` into `Fin (1 + n + 1 + n.succ)` via the first `n` and casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftFst (j : Fin n) : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.castAdd 1 (Fin.natAdd 1 j)))

/-- The element representing the second `1` in `Fin (1 + n + 1 + n.succ)` casted to `2 * n.succ + 1`. -/
def oddShiftShiftMid : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.natAdd (1+n) 1))

/-- The inclusion of `Fin n.succ` into `Fin (1 + n + 1 + n.succ)` via the `n.succ` and casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftSnd (j : Fin n.succ) : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.natAdd ((1+n)+1) j)

end theDeltas

namespace Unshifted

/-- The unshifted part of the basis as charge assignments. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n + 1)).Charges
  := fun i =>
    if i = oddFst j then
      1
    else
      if i = oddSnd j then
        - 1
      else
        0

/-- The unshifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n + 1)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the unshifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the unshifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basis i

end Unshifted

namespace Shifted

/-- The shifted part of the basis as charge assignments. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n + 1)).Charges
  := fun i =>
    if i = oddShiftFst j then
      1
    else
      if i = oddShiftSnd j then
        - 1
      else
        0

/-- The shifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n + 1)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the shifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the shifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basis i

end Shifted

/-- The whole Unshifted.basis as `LinSols`. -/
def basisa : Fin n ⊕ Fin n → (PureU1 (2 * n + 1)).LinSols
  := fun i =>
    match i with
    | .inl i => Unshifted.basis i
    | .inr i => Shifted.basis i

/-- A point in the span of the Unshifted.basis as a charge. -/
def Pa (f : Fin n → ℚ) (g : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := Unshifted.planeCharges f + Shifted.planeCharges g

/-- A point in the span of the whole Unshifted.basis. -/
def Pa' (f : (Fin n) ⊕ (Fin n) → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basisa i

/-- The Unshifted.basis formed out of our basisa vectors. -/
noncomputable def basisaAsBasis :
    Basis (Fin n.succ ⊕ Fin n.succ) ℚ (PureU1 (2 * n.succ + 1)).LinSols
  := basisOfLinearIndependentOfCardEqFinrank (@basisa_linear_independent n) basisa_card

end VectorLikeOddPlane

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/LineInCubic.lean
```lean
namespace PureU1

namespace Odd

open BigOperators

variable {n : ℕ}

open VectorLikeOddPlane

/-- A property on `LinSols`, satisfied if every point on the line between the two planes in the basis through that point is in the cubic. -/
def LineInCubic (S : (PureU1 (2 * n + 1)).LinSols) : Prop
  := ∀ (g f : Fin n → ℚ) (_ : S.val = Pa g f) (a b : ℚ),
    accCube (2 * n + 1) (a • Unshifted.planeCharges g + b • Shifted.planeCharges f) = 0

/-- A `LinSol` satisfies `lineInCubicPerm` if all its permutations satisfy `lineInCubic`. -/
def LineInCubicPerm (S : (PureU1 (2 * n + 1)).LinSols) : Prop
  := ∀ (M : (FamilyPermutations (2 * n + 1)).group),
      LineInCubic ((FamilyPermutations (2 * n + 1)).linSolRep M S)

end Odd

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/Parameterization.lean
```lean
namespace PureU1

namespace Odd

open BigOperators

variable {n : ℕ}

open VectorLikeOddPlane

/-- Given a `g f : Fin n → ℚ` and a `a : ℚ` we form a linear solution. We will later show that this can be extended to a complete solution. -/
def parameterizationAsLinear (g f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n + 1)).LinSols
  := a •
      ((accCubeTriLinSymm (Shifted.planeCharges f) (Shifted.planeCharges f)
          (Unshifted.planeCharges g)) • Unshifted.planeLinSols g +
        (- accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
          (Shifted.planeCharges f)) • Shifted.planeLinSols f)

/-- Given a `g f : Fin n → ℚ` and a `a : ℚ` we form a solution. -/
def parameterization (g f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n + 1)).Sols
  := ⟨⟨parameterizationAsLinear g f a, fun i => Fin.elim0 i⟩,
    parameterizationCharge_cube g f a⟩

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case our parameterization above will be able to recover this point. -/
def GenericCase (S : (PureU1 (2 * n.succ + 1)).Sols) : Prop
  := ∀ (g f : Fin n.succ → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) ≠ 0

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case we will show that S is zero if it is true for all permutations. -/
def SpecialCase (S : (PureU1 (2 * n.succ + 1)).Sols) : Prop
  := ∀ (g f : Fin n.succ → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) = 0

end Odd

end PureU1
```

## QFT/QED/AnomalyCancellation/Permutations.lean
```lean
open Nat

open Finset

namespace PureU1

/-- The permutation group of the n-fermions. -/
@[simp] def PermGroup (n : ℕ)
  := Equiv.Perm (Fin n)

/-- The type `PermGroup n` inherits the instance of a group from `Equiv.Perm`. -/
instance {n : ℕ} : Group (PermGroup n)

section Charges

/-- The image of an element of `permGroup` under the representation on charges. -/
@[simps!] def chargeMap {n : ℕ} (f : PermGroup n) :
    (PureU1 n).Charges →ₗ[ℚ] (PureU1 n).Charges
  where
    toFun S := S ∘ f.toFun
    map_add' _ _ := rfl
    map_smul' _ _:= rfl

/-- The representation of `permGroup` acting on the vector space of charges. -/
@[simp] def permCharges {n : ℕ} : Representation ℚ (PermGroup n) (PureU1 n).Charges
  where
    toFun f := chargeMap f⁻¹
    map_mul' f g := by rfl
    map_one' := by rfl

open BigOperators

end Charges

/-- The permutations acting on the ACC system. -/
@[simp] def FamilyPermutations (n : ℕ) : ACCSystemGroupAction (PureU1 n)
  where
    group := PermGroup n
    groupInst := inferInstance
    rep := permCharges
    linearInvariant := by
      intro i
      match i with
      | ⟨0, _⟩ => exact accGrav_invariant
    quadInvariant := by
      intro i
      simp only [PureU1_numberQuadratic] at i
      exact Fin.elim0 i
    -- …

/-- A permutation of fermions which takes one ordered subset into another. -/
noncomputable def permOfInjection (f g : Fin m ↪ Fin n) : (FamilyPermutations n).group
  := Equiv.extendSubtype (g.toEquivRange.symm.trans f.toEquivRange)

section permTwo

variable {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j')

/-- Given two distinct elements, an embedding of `Fin 2` into `Fin n`. -/
def permTwoInj : Fin 2 ↪ Fin n
  where
    toFun s := match s with
      | 0 => i
      | 1 => j
    inj' s1 s2 := by
      aesop

/-- A permutation which swaps `i` with `i'` and `j` with `j'`. -/
noncomputable def permTwo : (FamilyPermutations n).group
  := permOfInjection (permTwoInj hij) (permTwoInj hij')

end permTwo

section permThree

variable {i j k i' j' k' : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hij' : i' ≠ j')

/-- Given three distinct elements an embedding of `Fin 3` into `Fin n`. -/
def permThreeInj : Fin 3 ↪ Fin n
  where
    toFun s := match s with
      | 0 => i
      | 1 => j
      | 2 => k
    inj' s1 s2 := by
      aesop

/-- A permutation which swaps three distinct elements with another three. -/
noncomputable def permThree : (FamilyPermutations n).group
  := permOfInjection (permThreeInj hij hjk hik) (permThreeInj hij' hjk' hik')

end permThree

end PureU1
```

## QFT/QED/AnomalyCancellation/Sorts.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

/-- A charge is sorted if for all `i ≤ j`, then `S i ≤ S j`. -/
@[simp] def Sorted {n : ℕ} (S : (PureU1 n).Charges) : Prop
  := ∀ i j (_ : i ≤ j), S i ≤ S j

/-- Given a charge assignment `S`, the corresponding sorted charge assignment. -/
@[simp] def sort {n : ℕ} (S : (PureU1 n).Charges) : (PureU1 n).Charges
  := ((FamilyPermutations n).rep (Tuple.sort S).symm S)

/-- The sort function acting on `LinSols`. -/
def sortAFL {n : ℕ} (S : (PureU1 n).LinSols) : (PureU1 n).LinSols
  := ((FamilyPermutations n).linSolRep (Tuple.sort S.val).symm S)

end PureU1
```

## QFT/QED/AnomalyCancellation/VectorLike.lean
```lean
open Nat

open Finset

open BigOperators

namespace PureU1

variable {n : ℕ}

/-- A charge configuration for n even is vector like if when sorted the `i`th element is equal to the negative of the `n + i`th element. -/
def VectorLikeEven (S : (PureU1 (2 * n)).Charges) : Prop
  := ∀ (i : Fin n), (sort S) (Fin.cast (split_equal n) (Fin.castAdd n i))
    = - (sort S) (Fin.cast (split_equal n) (Fin.natAdd n i))

end PureU1
```

<!--LASPACK-NAMES-->
N	ACCSystemCharges	ACCSystemCharges	structure
N	ACCSystemCharges.Charges	Charges	def
N	ACCSystemLinear	ACCSystemLinear	structure
N	ACCSystemLinear.LinSols	LinSols	structure
N	ACCSystemLinear.linSolsIncl	linSolsIncl	def
N	ACCSystemQuad	ACCSystemQuad	structure
N	ACCSystemQuad.QuadSols	QuadSols	structure
N	ACCSystemQuad.quadSolsInclLinSols	quadSolsInclLinSols	def
N	ACCSystemQuad.linSolsInclQuadSolsZero	linSolsInclQuadSolsZero	def
N	ACCSystemQuad.quadSolsIncl	quadSolsIncl	def
N	ACCSystem	ACCSystem	structure
N	ACCSystem.Sols	Sols	structure
N	ACCSystem.IsSolution	IsSolution	def
N	ACCSystem.solsInclQuadSols	solsInclQuadSols	def
N	ACCSystem.solsInclLinSols	solsInclLinSols	def
N	ACCSystem.solsIncl	solsIncl	def
N	ACCSystem.Hom	Hom	structure
N	ACCSystem.Hom.comp	Hom.comp	def
N	PureU1.PureU1Charges	PureU1Charges	def
N	PureU1.accGrav	accGrav	def
N	PureU1.accCubeTriLinSymm	accCubeTriLinSymm	def
N	PureU1.accCube	accCube	def
N	PureU1	PureU1	def
N	pureU1EqCharges	pureU1EqCharges	def
N	PureU1.BasisLinear.asCharges	asCharges	def
N	PureU1.BasisLinear.asLinSols	asLinSols	def
N	PureU1.BasisLinear.coordinateMap	coordinateMap	def
N	PureU1.BasisLinear.asBasis	asBasis	def
N	PureU1.ConstAbsProp	ConstAbsProp	def
N	PureU1.ConstAbs	ConstAbs	def
N	PureU1.ConstAbsSorted	ConstAbsSorted	def
N	PureU1.ConstAbsSorted.Boundary	Boundary	def
N	PureU1.ConstAbsSorted.HasBoundary	HasBoundary	def
N	PureU1.VectorLikeEvenPlane.evenFst	evenFst	def
N	PureU1.VectorLikeEvenPlane.evenSnd	evenSnd	def
N	PureU1.VectorLikeEvenPlane.evenShiftFst	evenShiftFst	def
N	PureU1.VectorLikeEvenPlane.evenShiftSnd	evenShiftSnd	def
N	PureU1.VectorLikeEvenPlane.evenShiftZero	evenShiftZero	def
N	PureU1.VectorLikeEvenPlane.evenShiftLast	evenShiftLast	def
N	PureU1.VectorLikeEvenPlane.Unshifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeEvenPlane.Unshifted.basis	basis	def
N	PureU1.VectorLikeEvenPlane.Unshifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeEvenPlane.Unshifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeEvenPlane.Shifted.basis	basis	def
N	PureU1.VectorLikeEvenPlane.Shifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeEvenPlane.Shifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeEvenPlane.basisa	basisa	def
N	PureU1.VectorLikeEvenPlane.Pa	Pa	def
N	PureU1.VectorLikeEvenPlane.Pa'	Pa'	def
N	PureU1.VectorLikeEvenPlane.basisaAsBasis	basisaAsBasis	def
N	PureU1.Even.LineInCubic	LineInCubic	def
N	PureU1.Even.LineInCubicPerm	LineInCubicPerm	def
N	PureU1.Even.parameterizationAsLinear	parameterizationAsLinear	def
N	PureU1.Even.parameterization	parameterization	def
N	PureU1.Even.GenericCase	GenericCase	def
N	PureU1.Even.SpecialCase	SpecialCase	def
N	PureU1.LineInPlaneProp	LineInPlaneProp	def
N	PureU1.LineInPlaneCond	LineInPlaneCond	def
N	PureU1.Three.solOfLinear	solOfLinear	def
N	PureU1.Two.equiv	equiv	def
N	PureU1.VectorLikeOddPlane.oddFst	oddFst	def
N	PureU1.VectorLikeOddPlane.oddSnd	oddSnd	def
N	PureU1.VectorLikeOddPlane.oddMid	oddMid	def
N	PureU1.VectorLikeOddPlane.oddShiftFst	oddShiftFst	def
N	PureU1.VectorLikeOddPlane.oddShiftSnd	oddShiftSnd	def
N	PureU1.VectorLikeOddPlane.oddShiftZero	oddShiftZero	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftZero	oddShiftShiftZero	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftFst	oddShiftShiftFst	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftMid	oddShiftShiftMid	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftSnd	oddShiftShiftSnd	def
N	PureU1.VectorLikeOddPlane.Unshifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeOddPlane.Unshifted.basis	basis	def
N	PureU1.VectorLikeOddPlane.Unshifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeOddPlane.Unshifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeOddPlane.Shifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeOddPlane.Shifted.basis	basis	def
N	PureU1.VectorLikeOddPlane.Shifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeOddPlane.Shifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeOddPlane.basisa	basisa	def
N	PureU1.VectorLikeOddPlane.Pa	Pa	def
N	PureU1.VectorLikeOddPlane.Pa'	Pa'	def
N	PureU1.VectorLikeOddPlane.basisaAsBasis	basisaAsBasis	def
N	PureU1.Odd.LineInCubic	LineInCubic	def
N	PureU1.Odd.LineInCubicPerm	LineInCubicPerm	def
N	PureU1.Odd.parameterizationAsLinear	parameterizationAsLinear	def
N	PureU1.Odd.parameterization	parameterization	def
N	PureU1.Odd.GenericCase	GenericCase	def
N	PureU1.Odd.SpecialCase	SpecialCase	def
N	PureU1.PermGroup	PermGroup	def
N	PureU1.chargeMap	chargeMap	def
N	PureU1.permCharges	permCharges	def
N	PureU1.FamilyPermutations	FamilyPermutations	def
N	PureU1.permOfInjection	permOfInjection	def
N	PureU1.permTwoInj	permTwoInj	def
N	PureU1.permTwo	permTwo	def
N	PureU1.permThreeInj	permThreeInj	def
N	PureU1.permThree	permThree	def
N	PureU1.Sorted	Sorted	def
N	PureU1.sort	sort	def
N	PureU1.sortAFL	sortAFL	def
N	PureU1.VectorLikeEven	VectorLikeEven	def
F	ACCSystemCharges	numberCharges
F	ACCSystemLinear	numberLinear
F	ACCSystemLinear	linearACCs
F	ACCSystemLinear.LinSols	val
F	ACCSystemLinear.LinSols	linearSol
F	ACCSystemQuad	numberQuadratic
F	ACCSystemQuad	quadraticACCs
F	ACCSystemQuad.QuadSols	quadSol
F	ACCSystem	cubicACC
F	ACCSystem.Sols	cubicSol
F	ACCSystem.Hom	charges
F	ACCSystem.Hom	anomalyFree
F	ACCSystem.Hom	commute
S	ACCSystemCharges.Charges	ACCSystemCharges
S	ACCSystemLinear.linSolsIncl	ACCSystemLinear
S	ACCSystemQuad.quadSolsInclLinSols	ACCSystemQuad
S	ACCSystemQuad.linSolsInclQuadSolsZero	ACCSystemQuad
S	ACCSystemQuad.quadSolsIncl	ACCSystemQuad
S	ACCSystem.IsSolution	ACCSystem
S	ACCSystem.solsInclQuadSols	ACCSystem
S	ACCSystem.solsInclLinSols	ACCSystem
S	ACCSystem.solsIncl	ACCSystem
S	PureU1.PureU1Charges	ℕ
S	PureU1.accGrav	ℕ
S	PureU1.accCube	ℕ
S	PureU1	ℕ
S	PureU1.BasisLinear.asCharges	Fin
S	PureU1.BasisLinear.asLinSols	Fin
S	PureU1.VectorLikeEvenPlane.evenFst	Fin
S	PureU1.VectorLikeEvenPlane.evenSnd	Fin
S	PureU1.VectorLikeEvenPlane.evenShiftFst	Fin
S	PureU1.VectorLikeEvenPlane.evenShiftSnd	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.basisAsCharges	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.basis	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.planeCharges	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.planeLinSols	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.basis	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.planeCharges	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.planeLinSols	Fin
S	PureU1.VectorLikeEvenPlane.Pa	Fin
S	PureU1.Even.parameterizationAsLinear	Fin
S	PureU1.Even.parameterization	Fin
S	PureU1.VectorLikeOddPlane.oddFst	Fin
S	PureU1.VectorLikeOddPlane.oddSnd	Fin
S	PureU1.VectorLikeOddPlane.oddShiftFst	Fin
S	PureU1.VectorLikeOddPlane.oddShiftSnd	Fin
S	PureU1.VectorLikeOddPlane.oddShiftShiftFst	Fin
S	PureU1.VectorLikeOddPlane.oddShiftShiftSnd	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.basisAsCharges	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.basis	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.planeCharges	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.planeLinSols	Fin
S	PureU1.VectorLikeOddPlane.Shifted.basisAsCharges	Fin
S	PureU1.VectorLikeOddPlane.Shifted.basis	Fin
S	PureU1.VectorLikeOddPlane.Shifted.planeCharges	Fin
S	PureU1.VectorLikeOddPlane.Shifted.planeLinSols	Fin
S	PureU1.VectorLikeOddPlane.Pa	Fin
S	PureU1.Odd.parameterizationAsLinear	Fin
S	PureU1.Odd.parameterization	Fin
S	PureU1.PermGroup	ℕ
S	PureU1.FamilyPermutations	ℕ
S	PureU1.permOfInjection	Fin
<!--/LASPACK-NAMES-->
# Пакет определений: QED-AC (автосборка las_pack.py)

Источник: PhysLib, файлов: 17. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 259).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 0.
Объявлений в пакете: 113.

## QFT/AnomalyCancellation/Basic.lean
```lean
/-- A system of charges, specified by the number of charges. -/
structure ACCSystemCharges
 where
  /-- The number of charges. -/
  numberCharges : ℕ

namespace ACCSystemCharges

/-- The charges as functions from `Fin χ.numberCharges → ℚ`. -/
def Charges (χ : ACCSystemCharges) : Type
  := Fin χ.numberCharges → ℚ

/-- An instance to provide the necessary operations and properties for `charges` to form an additive commutative monoid. -/
@[simps!] instance chargesAddCommMonoid (χ : ACCSystemCharges) : AddCommMonoid χ.Charges

/-- An instance to provide the necessary operations and properties for `charges` to form a module over the field `ℚ`. -/
@[simps!] instance chargesModule (χ : ACCSystemCharges) : Module ℚ χ.Charges

instance ChargesAddCommGroup (χ : ACCSystemCharges) : AddCommGroup χ.Charges

/-- The module `χ.Charges` over `ℚ` is finite. -/
instance (χ : ACCSystemCharges) : Module.Finite ℚ χ.Charges

end ACCSystemCharges

/-- The type of charges plus the linear ACCs. -/
structure ACCSystemLinear extends ACCSystemCharges
 where
  /-- The number of linear ACCs. -/
  numberLinear : ℕ
  /-- The linear ACCs. -/
  linearACCs : Fin numberLinear → (toACCSystemCharges.Charges →ₗ[ℚ] ℚ)

namespace ACCSystemLinear

/-- The type of solutions to the linear ACCs. -/
structure LinSols (χ : ACCSystemLinear)
 where
  /-- The underlying charge. -/
  val : χ.1.Charges
  /-- The condition that the charge satisfies the linear ACCs. -/
  linearSol : ∀ i : Fin χ.numberLinear, χ.linearACCs i val = 0

/-- An instance providing the operations and properties for `LinSols` to form an additive commutative monoid. -/
@[simps!] instance linSolsAddCommMonoid (χ : ACCSystemLinear) :
    AddCommMonoid χ.LinSols

/-- An instance providing the operations and properties for `LinSols` to form a module over `ℚ`. -/
@[simps!] instance linSolsModule (χ : ACCSystemLinear) : Module ℚ χ.LinSols

instance linSolsAddCommGroup (χ : ACCSystemLinear) : AddCommGroup χ.LinSols

/-- The inclusion of `LinSols` into `charges`. -/
def linSolsIncl (χ : ACCSystemLinear) : χ.LinSols →ₗ[ℚ] χ.Charges

end ACCSystemLinear

/-- The type of charges plus the linear ACCs plus the quadratic ACCs. -/
structure ACCSystemQuad extends ACCSystemLinear
 where
  /-- The number of quadratic ACCs. -/
  numberQuadratic : ℕ
  /-- The quadratic ACCs. -/
  quadraticACCs : Fin numberQuadratic → HomogeneousQuadratic toACCSystemCharges.Charges

namespace ACCSystemQuad

/-- The type of solutions to the linear and quadratic ACCs. -/
structure QuadSols (χ : ACCSystemQuad) extends χ.LinSols
 where
  /-- The condition that the charge satisfies the quadratic ACCs. -/
  quadSol : ∀ i : Fin χ.numberQuadratic, (χ.quadraticACCs i) val = 0

/-- An instance giving the properties and structures to define an action of `ℚ` on `QuadSols`. -/
instance quadSolsMulAction (χ : ACCSystemQuad) : MulAction ℚ χ.QuadSols

/-- The inclusion of quadratic solutions into linear solutions. -/
def quadSolsInclLinSols (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.LinSols

/-- The inclusion of the linear solutions into the quadratic solutions, where there is no quadratic equations (i.e. no U(1)'s in the underlying gauge group). -/
def linSolsInclQuadSolsZero (χ : ACCSystemQuad) (h : χ.numberQuadratic = 0) :
    χ.LinSols →[ℚ] χ.QuadSols

/-- The inclusion of quadratic solutions into all charges. -/
def quadSolsIncl (χ : ACCSystemQuad) : χ.QuadSols →[ℚ] χ.Charges
  := MulActionHom.comp χ.linSolsIncl.toMulActionHom χ.quadSolsInclLinSols

end ACCSystemQuad

/-- The type of charges plus the anomaly cancellation conditions. In many physical settings these conditions are derived formally from the gauge group and the fermionic representations. They arise from triangle Feynman diagrams, and can also be obtained using index-theoretic or characteristic-class constructions. In this file, we take the resulting conditions as input data: linear, quadratic and cubic homogeneous forms on the space of rational charges. -/
structure ACCSystem extends ACCSystemQuad
 where
  /-- The cubic ACC. -/
  cubicACC : HomogeneousCubic toACCSystemCharges.Charges

namespace ACCSystem

/-- The type of solutions to the anomaly cancellation conditions. -/
structure Sols (χ : ACCSystem) extends χ.QuadSols
 where
  /-- The condition that the charge satisfies the cubic ACC. -/
  cubicSol : χ.cubicACC val = 0

/-- A charge `S` is a solution if it extends to a solution. -/
def IsSolution (χ : ACCSystem) (S : χ.Charges) : Prop
  := ∃ (sol : χ.Sols), sol.val = S

/-- An instance giving the properties and structures to define an action of `ℚ` on `Sols`. -/
instance solsMulAction (χ : ACCSystem) : MulAction ℚ χ.Sols

/-- The inclusion of `Sols` into `QuadSols`. -/
def solsInclQuadSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.QuadSols

/-- The inclusion of `Sols` into `LinSols`. -/
def solsInclLinSols (χ : ACCSystem) : χ.Sols →[ℚ] χ.LinSols
  := MulActionHom.comp χ.quadSolsInclLinSols χ.solsInclQuadSols

/-- The inclusion of `Sols` into `LinSols`. -/
def solsIncl (χ : ACCSystem) : χ.Sols →[ℚ] χ.Charges
  := MulActionHom.comp χ.quadSolsIncl χ.solsInclQuadSols

/-- The structure of a map between two ACCSystems. -/
structure Hom (χ η : ACCSystem)
 where
  /-- The linear map between vector spaces of charges. -/
  charges : χ.Charges →ₗ[ℚ] η.Charges
  /-- The map between solutions. -/
  anomalyFree : χ.Sols → η.Sols
  /-- The condition that the map commutes with the relevant inclusions. -/
  commute : charges ∘ χ.solsIncl = η.solsIncl ∘ anomalyFree

/-- The definition of composition between two ACCSystems. -/
def Hom.comp {χ η ε : ACCSystem} (g : Hom η ε) (f : Hom χ η) : Hom χ ε

end ACCSystem
```

## QFT/QED/AnomalyCancellation/Basic.lean
```lean
open Nat

open Finset

namespace PureU1

open BigOperators

/-- The vector space of charges. -/
@[simps!] def PureU1Charges (n : ℕ) : ACCSystemCharges
  := ⟨n⟩

open BigOperators in

/-- The gravitational anomaly. -/
def accGrav (n : ℕ) : ((PureU1Charges n).Charges →ₗ[ℚ] ℚ)

/-- The symmetric trilinear form used to define the cubic anomaly. -/
@[simps!] def accCubeTriLinSymm {n : ℕ} : TriLinearSymm (PureU1Charges n).Charges
  := TriLinearSymm.mk₃
    (fun S => ∑ i, S.1 i * S.2.1 i * S.2.2 i)
    (by
      intro a S L T
      simp only [HSMul.hSMul, ACCSystemCharges.chargesModule_smul]
      rw [Finset.mul_sum]
    -- …

/-- The cubic anomaly equation. -/
@[simp] def accCube (n : ℕ) : HomogeneousCubic ((PureU1Charges n).Charges)
  := (accCubeTriLinSymm).toCubic

end PureU1

/-- The ACC system for a pure $U(1)$ gauge theory with $n$ fermions. -/
@[simps!] def PureU1 (n : ℕ) : ACCSystem

/-- An equivalence of vector spaces of charges when the number of fermions is equal. -/
def pureU1EqCharges {n m : ℕ} (h : n = m) :
    (PureU1 n).Charges ≃ₗ[ℚ] (PureU1 m).Charges

open BigOperators

namespace PureU1

end PureU1
```

## QFT/QED/AnomalyCancellation/BasisLinear.lean
```lean
namespace PureU1

open BigOperators Module

variable {n : ℕ}

namespace BasisLinear

/-- The basis elements as charges, defined to have a `1` in the `j`th position and a `-1` in the last position. -/
def asCharges (j : Fin n) : (PureU1 n.succ).Charges
  := (fun i =>
      if i = j.castSucc then 1
      else if i = Fin.last n then
          - 1
        else 0)

/-- The basis elements as `LinSols`. -/
@[simps!] def asLinSols (j : Fin n) : (PureU1 n.succ).LinSols
  := ⟨asCharges j, by
      intro i
      match i with
      | ⟨0, _⟩=>
      simp only [PureU1_linearACCs, accGrav,
        LinearMap.coe_mk, AddHom.coe_mk]
    -- …

def coordinateMap : (PureU1 n.succ).LinSols ≃ₗ[ℚ] Fin n →₀ ℚ

def asBasis : Basis (Fin n) ℚ ((PureU1 n.succ).LinSols)

/-- The module over `ℚ` defined by linear solutions to the pure `U(1)` ACCs is finite. -/
instance : Module.Finite ℚ ((PureU1 n.succ).LinSols)

end BasisLinear

end PureU1
```

## QFT/QED/AnomalyCancellation/ConstAbs.lean
```lean
open Nat

open Finset

open BigOperators

namespace PureU1

variable {n : ℕ}

/-- The condition for two rationals to have the same square (equivalent to same abs). -/
def ConstAbsProp : ℚ × ℚ → Prop
  := fun s => s.1^2 = s.2^2

/-- The condition on a charge assignment `S` to have constant absolute value among charges. -/
@[simp] def ConstAbs (S : (PureU1 n).Charges) : Prop
  := ∀ i j, (S i) ^ 2 = (S j) ^ 2

/-- The condition for a set of charges to be `sorted`, and have `constAbs` -/
def ConstAbsSorted (S : (PureU1 n).Charges) : Prop
  := ConstAbs S ∧ Sorted S

namespace ConstAbsSorted

section charges

variable {S : (PureU1 n.succ).Charges} {A : (PureU1 n.succ).LinSols}

variable (hS : ConstAbsSorted S) (hA : ConstAbsSorted A.val)

/-- A boundary of `S : (PureU1 n.succ).charges` (assumed sorted, constAbs and non-zero) is defined as a element of `k ∈ Fin n` such that `S k.castSucc` and `S k.succ` are different signs. -/
@[simp] def Boundary (S : (PureU1 n.succ).Charges) (k : Fin n) : Prop
  := S k.castSucc < 0 ∧ 0 < S k.succ

/-- A `S ∈ charges` has a boundary if there exists a `k ∈ Fin n` which is a boundary. -/
@[simp] def HasBoundary (S : (PureU1 n.succ).Charges) : Prop
  := ∃ (k : Fin n), Boundary S k

end charges

end ConstAbsSorted

namespace ConstAbs

end ConstAbs

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/BasisLinear.lean
```lean
open Nat Module Finset BigOperators

namespace PureU1

variable {n : ℕ}

namespace VectorLikeEvenPlane

/-- The inclusion of `Fin n.succ` into `Fin (n.succ + n.succ)` via the first `n.succ`, casted into `Fin (2 * n.succ)`. -/
def evenFst (j : Fin n.succ) : Fin (2 * n.succ)
  := Fin.cast (split_equal n.succ) (Fin.castAdd n.succ j)

/-- The inclusion of `Fin n.succ` into `Fin (n.succ + n.succ)` via the second `n.succ`, casted into `Fin (2 * n.succ)`. -/
def evenSnd (j : Fin n.succ) : Fin (2 * n.succ)
  := Fin.cast (split_equal n.succ) (Fin.natAdd n.succ j)

/-- The inclusion of `Fin n` into `Fin (1 + (n + n + 1))` via the first `n`, casted into `Fin (2 * n.succ)`. -/
def evenShiftFst (j : Fin n) : Fin (2 * n.succ)
  := Fin.cast (n_cond₂ n)
    (Fin.natAdd 1 (Fin.castAdd 1 (Fin.castAdd n j)))

/-- The inclusion of `Fin n` into `Fin (1 + (n + n + 1))` via the second `n`, casted into `Fin (2 * n.succ)`. -/
def evenShiftSnd (j : Fin n) : Fin (2 * n.succ)
  := Fin.cast (n_cond₂ n)
    (Fin.natAdd 1 (Fin.castAdd 1 (Fin.natAdd n j)))

/-- The element of `Fin (1 + (n + n + 1))` corresponding to the first `1`, casted into `Fin (2 * n.succ)`. -/
def evenShiftZero : Fin (2 * n.succ)
  := (Fin.cast (n_cond₂ n) (Fin.castAdd ((n + n) + 1) 0))

/-- The element of `Fin (1 + (n + n + 1))` corresponding to the second `1`, casted into `Fin (2 * n.succ)`. -/
def evenShiftLast : Fin (2 * n.succ)
  := (Fin.cast (n_cond₂ n) (Fin.natAdd 1 (Fin.natAdd (n + n) 0)))

namespace Unshifted

/-- The unshifted part of the basis as charges. -/
def basisAsCharges (j : Fin n.succ) : (PureU1 (2 * n.succ)).Charges
  := fun i =>
    if i = evenFst j then
      1
    else
      if i = evenSnd j then
        - 1
      else
        0

/-- The unshifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n.succ) : (PureU1 (2 * n.succ)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the unshifted part of the basis as a charge. -/
def planeCharges (f : Fin n.succ → ℚ) : (PureU1 (2 * n.succ)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the unshifted part of the basis. -/
def planeLinSols (f : Fin n.succ → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basis i

end Unshifted

namespace Shifted

/-- The shifted part of the basis as charges. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n.succ)).Charges
  := fun i =>
    if i = evenShiftFst j then
      1
    else
      if i = evenShiftSnd j then
        - 1
      else
        0

/-- The shifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n.succ)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the shifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n.succ)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the shifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basis i

end Shifted

/-- The whole basis as `LinSols`. -/
def basisa : (Fin n.succ) ⊕ (Fin n) → (PureU1 (2 * n.succ)).LinSols
  := fun i =>
    match i with
    | .inl i => Unshifted.basis i
    | .inr i => Shifted.basis i

/-- A point in the span of the basis as a charge. -/
def Pa (f : Fin n.succ → ℚ) (g : Fin n → ℚ) : (PureU1 (2 * n.succ)).Charges
  := Unshifted.planeCharges f + Shifted.planeCharges g

/-- A point in the span of the whole basis. -/
def Pa' (f : (Fin n.succ) ⊕ (Fin n) → ℚ) : (PureU1 (2 * n.succ)).LinSols
  := ∑ i, f i • basisa i

/-- The basis formed out of our `basisa` vectors. -/
noncomputable def basisaAsBasis :
    Basis (Fin (succ n) ⊕ Fin n) ℚ (PureU1 (2 * succ n)).LinSols
  := basisOfLinearIndependentOfCardEqFinrank (@basisa_linear_independent n) basisa_card

end VectorLikeEvenPlane

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/LineInCubic.lean
```lean
namespace PureU1

namespace Even

open BigOperators

variable {n : ℕ}

open VectorLikeEvenPlane

/-- A property on `LinSols`, satisfied if every point on the line between the two planes in the basis through that point is in the cubic. -/
def LineInCubic (S : (PureU1 (2 * n.succ)).LinSols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (_ : S.val = Pa g f) (a b : ℚ),
    accCube (2 * n.succ) (a • Unshifted.planeCharges g + b • Shifted.planeCharges f) = 0

/-- A `LinSol` satisfies `LineInCubicPerm` if all its permutations satisfy `lineInCubic`. -/
def LineInCubicPerm (S : (PureU1 (2 * n.succ)).LinSols) : Prop
  := ∀ (M : (FamilyPermutations (2 * n.succ)).group),
    LineInCubic ((FamilyPermutations (2 * n.succ)).linSolRep M S)

end Even

end PureU1
```

## QFT/QED/AnomalyCancellation/Even/Parameterization.lean
```lean
namespace PureU1

namespace Even

open BigOperators

variable {n : ℕ}

open VectorLikeEvenPlane

/-- Given coefficients `g` of a point in the unshifted plane and `f` of a point in the shifted plane, and a rational, we get a rational `a ∈ ℚ`, we get a point in `(PureU1 (2 * n.succ)).AnomalyFreeLinear`, which we will later show extends to an anomaly free point. -/
def parameterizationAsLinear (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n.succ)).LinSols
  := a •
      ((accCubeTriLinSymm (Shifted.planeCharges f) (Shifted.planeCharges f)
          (Unshifted.planeCharges g)) • Unshifted.planeLinSols g +
        (- accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
          (Shifted.planeCharges f)) • Shifted.planeLinSols f)

/-- The construction of a `Sol` from a `Fin n.succ → ℚ`, a `Fin n → ℚ` and a `ℚ`. -/
def parameterization (g : Fin n.succ → ℚ) (f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n.succ)).Sols
  := ⟨⟨parameterizationAsLinear g f a, fun i => Fin.elim0 i⟩,
    parameterizationCharge_cube g f a⟩

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case our parameterization above will be able to recover this point. -/
def GenericCase (S : (PureU1 (2 * n.succ)).Sols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) ≠ 0

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) = 0`. -/
def SpecialCase (S : (PureU1 (2 * n.succ)).Sols) : Prop
  := ∀ (g : Fin n.succ → ℚ) (f : Fin n → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) = 0

end Even

end PureU1
```

## QFT/QED/AnomalyCancellation/LineInPlaneCond.lean
```lean
namespace PureU1

open BigOperators

variable {n : ℕ}

/-- The proposition on three rationals to satisfy the `linInPlane` condition. -/
def LineInPlaneProp : ℚ × ℚ × ℚ → Prop
  := fun s =>
    s.1 = s.2.1 ∨ s.1 = - s.2.1 ∨ 2 * s.2.2 + s.1 + s.2.1 = 0

/-- The proposition on a `LinSol` to satisfy the `linInPlane` condition. -/
def LineInPlaneCond (S : (PureU1 n).LinSols) : Prop
  := ∀ (i1 i2 i3 : Fin n) (_ : i1 ≠ i2) (_ : i2 ≠ i3) (_ : i1 ≠ i3),
    LineInPlaneProp (S.val i1, (S.val i2, S.val i3))

end PureU1
```

## QFT/QED/AnomalyCancellation/LowDim/Three.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

namespace Three

/-- Given a `LinSol` with a charge equal to zero a `Sol`. -/
def solOfLinear (S : (PureU1 3).LinSols)
    (hS : S.val (0 : Fin 3) = 0 ∨ S.val (1 : Fin 3) = 0 ∨ S.val (2 : Fin 3) = 0) :
    (PureU1 3).Sols
  := ⟨⟨S, fun i => Fin.elim0 i⟩,
      (cube_for_linSol S).mp hS⟩

end Three

end PureU1
```

## QFT/QED/AnomalyCancellation/LowDim/Two.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

namespace Two

/-- An equivalence between `LinSols` and `Sols`. -/
def equiv : (PureU1 2).LinSols ≃ (PureU1 2).Sols

end Two

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean
```lean
open Module Nat Finset BigOperators

namespace PureU1

variable {n : ℕ}

namespace VectorLikeOddPlane

section theDeltas

/-- The inclusion of `Fin n` into `Fin ((n + 1) + n)` via the first `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddFst (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.castAdd n (Fin.castAdd 1 j))

/-- The inclusion of `Fin n` into `Fin ((n + 1) + n)` via the second `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddSnd (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.natAdd (n+1) j)

/-- The element representing `1` in `Fin ((n + 1) + n)`. This is then casted to `Fin (2 * n + 1)`. -/
def oddMid : Fin (2 * n + 1)
  := Fin.cast (split_odd n) (Fin.castAdd n (Fin.natAdd n 1))

/-- The inclusion of `Fin n` into `Fin (1 + n + n)` via the first `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftFst (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.castAdd n (Fin.natAdd 1 j))

/-- The inclusion of `Fin n` into `Fin (1 + n + n)` via the second `n`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftSnd (j : Fin n) : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.natAdd (1 + n) j)

/-- The element representing the `1` in `Fin (1 + n + n)`. This is then casted to `Fin (2 * n + 1)`. -/
def oddShiftZero : Fin (2 * n + 1)
  := Fin.cast (odd_shift_eq n) (Fin.castAdd n (Fin.castAdd n 1))

/-- The element representing the first `1` in `Fin (1 + n + 1 + n.succ)` casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftZero : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.castAdd 1 (Fin.castAdd n 1)))

/-- The inclusion of `Fin n` into `Fin (1 + n + 1 + n.succ)` via the first `n` and casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftFst (j : Fin n) : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.castAdd 1 (Fin.natAdd 1 j)))

/-- The element representing the second `1` in `Fin (1 + n + 1 + n.succ)` casted to `2 * n.succ + 1`. -/
def oddShiftShiftMid : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.castAdd n.succ (Fin.natAdd (1+n) 1))

/-- The inclusion of `Fin n.succ` into `Fin (1 + n + 1 + n.succ)` via the `n.succ` and casted to `Fin (2 * n.succ + 1)`. -/
def oddShiftShiftSnd (j : Fin n.succ) : Fin (2 * n.succ + 1)
  := Fin.cast (odd_shift_shift_eq n) (Fin.natAdd ((1+n)+1) j)

end theDeltas

namespace Unshifted

/-- The unshifted part of the basis as charge assignments. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n + 1)).Charges
  := fun i =>
    if i = oddFst j then
      1
    else
      if i = oddSnd j then
        - 1
      else
        0

/-- The unshifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n + 1)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the unshifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the unshifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basis i

end Unshifted

namespace Shifted

/-- The shifted part of the basis as charge assignments. -/
def basisAsCharges (j : Fin n) : (PureU1 (2 * n + 1)).Charges
  := fun i =>
    if i = oddShiftFst j then
      1
    else
      if i = oddShiftSnd j then
        - 1
      else
        0

/-- The shifted part of the basis as `LinSols`. -/
@[simps!] def basis (j : Fin n) : (PureU1 (2 * n + 1)).LinSols
  := ⟨basisAsCharges j, by
      intro i
      match i with
      | ⟨0, _⟩ => exact basis_linearACC j⟩

/-- A point in the span of the shifted part of the basis as a charge. -/
def planeCharges (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := ∑ i, f i • basisAsCharges i

/-- A point in the span of the shifted part of the basis. -/
def planeLinSols (f : Fin n → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basis i

end Shifted

/-- The whole Unshifted.basis as `LinSols`. -/
def basisa : Fin n ⊕ Fin n → (PureU1 (2 * n + 1)).LinSols
  := fun i =>
    match i with
    | .inl i => Unshifted.basis i
    | .inr i => Shifted.basis i

/-- A point in the span of the Unshifted.basis as a charge. -/
def Pa (f : Fin n → ℚ) (g : Fin n → ℚ) : (PureU1 (2 * n + 1)).Charges
  := Unshifted.planeCharges f + Shifted.planeCharges g

/-- A point in the span of the whole Unshifted.basis. -/
def Pa' (f : (Fin n) ⊕ (Fin n) → ℚ) : (PureU1 (2 * n + 1)).LinSols
  := ∑ i, f i • basisa i

/-- The Unshifted.basis formed out of our basisa vectors. -/
noncomputable def basisaAsBasis :
    Basis (Fin n.succ ⊕ Fin n.succ) ℚ (PureU1 (2 * n.succ + 1)).LinSols
  := basisOfLinearIndependentOfCardEqFinrank (@basisa_linear_independent n) basisa_card

end VectorLikeOddPlane

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/LineInCubic.lean
```lean
namespace PureU1

namespace Odd

open BigOperators

variable {n : ℕ}

open VectorLikeOddPlane

/-- A property on `LinSols`, satisfied if every point on the line between the two planes in the basis through that point is in the cubic. -/
def LineInCubic (S : (PureU1 (2 * n + 1)).LinSols) : Prop
  := ∀ (g f : Fin n → ℚ) (_ : S.val = Pa g f) (a b : ℚ),
    accCube (2 * n + 1) (a • Unshifted.planeCharges g + b • Shifted.planeCharges f) = 0

/-- A `LinSol` satisfies `lineInCubicPerm` if all its permutations satisfy `lineInCubic`. -/
def LineInCubicPerm (S : (PureU1 (2 * n + 1)).LinSols) : Prop
  := ∀ (M : (FamilyPermutations (2 * n + 1)).group),
      LineInCubic ((FamilyPermutations (2 * n + 1)).linSolRep M S)

end Odd

end PureU1
```

## QFT/QED/AnomalyCancellation/Odd/Parameterization.lean
```lean
namespace PureU1

namespace Odd

open BigOperators

variable {n : ℕ}

open VectorLikeOddPlane

/-- Given a `g f : Fin n → ℚ` and a `a : ℚ` we form a linear solution. We will later show that this can be extended to a complete solution. -/
def parameterizationAsLinear (g f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n + 1)).LinSols
  := a •
      ((accCubeTriLinSymm (Shifted.planeCharges f) (Shifted.planeCharges f)
          (Unshifted.planeCharges g)) • Unshifted.planeLinSols g +
        (- accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
          (Shifted.planeCharges f)) • Shifted.planeLinSols f)

/-- Given a `g f : Fin n → ℚ` and a `a : ℚ` we form a solution. -/
def parameterization (g f : Fin n → ℚ) (a : ℚ) :
    (PureU1 (2 * n + 1)).Sols
  := ⟨⟨parameterizationAsLinear g f a, fun i => Fin.elim0 i⟩,
    parameterizationCharge_cube g f a⟩

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case our parameterization above will be able to recover this point. -/
def GenericCase (S : (PureU1 (2 * n.succ + 1)).Sols) : Prop
  := ∀ (g f : Fin n.succ → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) ≠ 0

/-- A proposition on a solution which is true if `accCubeTriLinSymm (Unshifted.planeCharges g, Unshifted.planeCharges g, Shifted.planeCharges f) ≠ 0`. In this case we will show that S is zero if it is true for all permutations. -/
def SpecialCase (S : (PureU1 (2 * n.succ + 1)).Sols) : Prop
  := ∀ (g f : Fin n.succ → ℚ)
      (_ : S.val = Unshifted.planeCharges g + Shifted.planeCharges f),
    accCubeTriLinSymm (Unshifted.planeCharges g) (Unshifted.planeCharges g)
      (Shifted.planeCharges f) = 0

end Odd

end PureU1
```

## QFT/QED/AnomalyCancellation/Permutations.lean
```lean
open Nat

open Finset

namespace PureU1

/-- The permutation group of the n-fermions. -/
@[simp] def PermGroup (n : ℕ)
  := Equiv.Perm (Fin n)

/-- The type `PermGroup n` inherits the instance of a group from `Equiv.Perm`. -/
instance {n : ℕ} : Group (PermGroup n)

section Charges

/-- The image of an element of `permGroup` under the representation on charges. -/
@[simps!] def chargeMap {n : ℕ} (f : PermGroup n) :
    (PureU1 n).Charges →ₗ[ℚ] (PureU1 n).Charges

/-- The representation of `permGroup` acting on the vector space of charges. -/
@[simp] def permCharges {n : ℕ} : Representation ℚ (PermGroup n) (PureU1 n).Charges

open BigOperators

end Charges

/-- The permutations acting on the ACC system. -/
@[simp] def FamilyPermutations (n : ℕ) : ACCSystemGroupAction (PureU1 n)

/-- A permutation of fermions which takes one ordered subset into another. -/
noncomputable def permOfInjection (f g : Fin m ↪ Fin n) : (FamilyPermutations n).group
  := Equiv.extendSubtype (g.toEquivRange.symm.trans f.toEquivRange)

section permTwo

variable {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j')

/-- Given two distinct elements, an embedding of `Fin 2` into `Fin n`. -/
def permTwoInj : Fin 2 ↪ Fin n

/-- A permutation which swaps `i` with `i'` and `j` with `j'`. -/
noncomputable def permTwo : (FamilyPermutations n).group
  := permOfInjection (permTwoInj hij) (permTwoInj hij')

end permTwo

section permThree

variable {i j k i' j' k' : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hij' : i' ≠ j')

/-- Given three distinct elements an embedding of `Fin 3` into `Fin n`. -/
def permThreeInj : Fin 3 ↪ Fin n

/-- A permutation which swaps three distinct elements with another three. -/
noncomputable def permThree : (FamilyPermutations n).group
  := permOfInjection (permThreeInj hij hjk hik) (permThreeInj hij' hjk' hik')

end permThree

end PureU1
```

## QFT/QED/AnomalyCancellation/Sorts.lean
```lean
open Nat

open Finset

namespace PureU1

variable {n : ℕ}

/-- A charge is sorted if for all `i ≤ j`, then `S i ≤ S j`. -/
@[simp] def Sorted {n : ℕ} (S : (PureU1 n).Charges) : Prop
  := ∀ i j (_ : i ≤ j), S i ≤ S j

/-- Given a charge assignment `S`, the corresponding sorted charge assignment. -/
@[simp] def sort {n : ℕ} (S : (PureU1 n).Charges) : (PureU1 n).Charges
  := ((FamilyPermutations n).rep (Tuple.sort S).symm S)

/-- The sort function acting on `LinSols`. -/
def sortAFL {n : ℕ} (S : (PureU1 n).LinSols) : (PureU1 n).LinSols
  := ((FamilyPermutations n).linSolRep (Tuple.sort S.val).symm S)

end PureU1
```

## QFT/QED/AnomalyCancellation/VectorLike.lean
```lean
open Nat

open Finset

open BigOperators

namespace PureU1

variable {n : ℕ}

/-- A charge configuration for n even is vector like if when sorted the `i`th element is equal to the negative of the `n + i`th element. -/
def VectorLikeEven (S : (PureU1 (2 * n)).Charges) : Prop
  := ∀ (i : Fin n), (sort S) (Fin.cast (split_equal n) (Fin.castAdd n i))
    = - (sort S) (Fin.cast (split_equal n) (Fin.natAdd n i))

end PureU1
```

<!--LASPACK-NAMES-->
N	ACCSystemCharges	ACCSystemCharges	structure
N	ACCSystemCharges.Charges	Charges	def
N	ACCSystemLinear	ACCSystemLinear	structure
N	ACCSystemLinear.LinSols	LinSols	structure
N	ACCSystemLinear.linSolsIncl	linSolsIncl	def
N	ACCSystemQuad	ACCSystemQuad	structure
N	ACCSystemQuad.QuadSols	QuadSols	structure
N	ACCSystemQuad.quadSolsInclLinSols	quadSolsInclLinSols	def
N	ACCSystemQuad.linSolsInclQuadSolsZero	linSolsInclQuadSolsZero	def
N	ACCSystemQuad.quadSolsIncl	quadSolsIncl	def
N	ACCSystem	ACCSystem	structure
N	ACCSystem.Sols	Sols	structure
N	ACCSystem.IsSolution	IsSolution	def
N	ACCSystem.solsInclQuadSols	solsInclQuadSols	def
N	ACCSystem.solsInclLinSols	solsInclLinSols	def
N	ACCSystem.solsIncl	solsIncl	def
N	ACCSystem.Hom	Hom	structure
N	ACCSystem.Hom.comp	Hom.comp	def
N	PureU1.PureU1Charges	PureU1Charges	def
N	PureU1.accGrav	accGrav	def
N	PureU1.accCubeTriLinSymm	accCubeTriLinSymm	def
N	PureU1.accCube	accCube	def
N	PureU1	PureU1	def
N	pureU1EqCharges	pureU1EqCharges	def
N	PureU1.BasisLinear.asCharges	asCharges	def
N	PureU1.BasisLinear.asLinSols	asLinSols	def
N	PureU1.BasisLinear.coordinateMap	coordinateMap	def
N	PureU1.BasisLinear.asBasis	asBasis	def
N	PureU1.ConstAbsProp	ConstAbsProp	def
N	PureU1.ConstAbs	ConstAbs	def
N	PureU1.ConstAbsSorted	ConstAbsSorted	def
N	PureU1.ConstAbsSorted.Boundary	Boundary	def
N	PureU1.ConstAbsSorted.HasBoundary	HasBoundary	def
N	PureU1.VectorLikeEvenPlane.evenFst	evenFst	def
N	PureU1.VectorLikeEvenPlane.evenSnd	evenSnd	def
N	PureU1.VectorLikeEvenPlane.evenShiftFst	evenShiftFst	def
N	PureU1.VectorLikeEvenPlane.evenShiftSnd	evenShiftSnd	def
N	PureU1.VectorLikeEvenPlane.evenShiftZero	evenShiftZero	def
N	PureU1.VectorLikeEvenPlane.evenShiftLast	evenShiftLast	def
N	PureU1.VectorLikeEvenPlane.Unshifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeEvenPlane.Unshifted.basis	basis	def
N	PureU1.VectorLikeEvenPlane.Unshifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeEvenPlane.Unshifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeEvenPlane.Shifted.basis	basis	def
N	PureU1.VectorLikeEvenPlane.Shifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeEvenPlane.Shifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeEvenPlane.basisa	basisa	def
N	PureU1.VectorLikeEvenPlane.Pa	Pa	def
N	PureU1.VectorLikeEvenPlane.Pa'	Pa'	def
N	PureU1.VectorLikeEvenPlane.basisaAsBasis	basisaAsBasis	def
N	PureU1.Even.LineInCubic	LineInCubic	def
N	PureU1.Even.LineInCubicPerm	LineInCubicPerm	def
N	PureU1.Even.parameterizationAsLinear	parameterizationAsLinear	def
N	PureU1.Even.parameterization	parameterization	def
N	PureU1.Even.GenericCase	GenericCase	def
N	PureU1.Even.SpecialCase	SpecialCase	def
N	PureU1.LineInPlaneProp	LineInPlaneProp	def
N	PureU1.LineInPlaneCond	LineInPlaneCond	def
N	PureU1.Three.solOfLinear	solOfLinear	def
N	PureU1.Two.equiv	equiv	def
N	PureU1.VectorLikeOddPlane.oddFst	oddFst	def
N	PureU1.VectorLikeOddPlane.oddSnd	oddSnd	def
N	PureU1.VectorLikeOddPlane.oddMid	oddMid	def
N	PureU1.VectorLikeOddPlane.oddShiftFst	oddShiftFst	def
N	PureU1.VectorLikeOddPlane.oddShiftSnd	oddShiftSnd	def
N	PureU1.VectorLikeOddPlane.oddShiftZero	oddShiftZero	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftZero	oddShiftShiftZero	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftFst	oddShiftShiftFst	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftMid	oddShiftShiftMid	def
N	PureU1.VectorLikeOddPlane.oddShiftShiftSnd	oddShiftShiftSnd	def
N	PureU1.VectorLikeOddPlane.Unshifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeOddPlane.Unshifted.basis	basis	def
N	PureU1.VectorLikeOddPlane.Unshifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeOddPlane.Unshifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeOddPlane.Shifted.basisAsCharges	basisAsCharges	def
N	PureU1.VectorLikeOddPlane.Shifted.basis	basis	def
N	PureU1.VectorLikeOddPlane.Shifted.planeCharges	planeCharges	def
N	PureU1.VectorLikeOddPlane.Shifted.planeLinSols	planeLinSols	def
N	PureU1.VectorLikeOddPlane.basisa	basisa	def
N	PureU1.VectorLikeOddPlane.Pa	Pa	def
N	PureU1.VectorLikeOddPlane.Pa'	Pa'	def
N	PureU1.VectorLikeOddPlane.basisaAsBasis	basisaAsBasis	def
N	PureU1.Odd.LineInCubic	LineInCubic	def
N	PureU1.Odd.LineInCubicPerm	LineInCubicPerm	def
N	PureU1.Odd.parameterizationAsLinear	parameterizationAsLinear	def
N	PureU1.Odd.parameterization	parameterization	def
N	PureU1.Odd.GenericCase	GenericCase	def
N	PureU1.Odd.SpecialCase	SpecialCase	def
N	PureU1.PermGroup	PermGroup	def
N	PureU1.chargeMap	chargeMap	def
N	PureU1.permCharges	permCharges	def
N	PureU1.FamilyPermutations	FamilyPermutations	def
N	PureU1.permOfInjection	permOfInjection	def
N	PureU1.permTwoInj	permTwoInj	def
N	PureU1.permTwo	permTwo	def
N	PureU1.permThreeInj	permThreeInj	def
N	PureU1.permThree	permThree	def
N	PureU1.Sorted	Sorted	def
N	PureU1.sort	sort	def
N	PureU1.sortAFL	sortAFL	def
N	PureU1.VectorLikeEven	VectorLikeEven	def
F	ACCSystemCharges	numberCharges
F	ACCSystemLinear	numberLinear
F	ACCSystemLinear	linearACCs
F	ACCSystemLinear.LinSols	val
F	ACCSystemLinear.LinSols	linearSol
F	ACCSystemQuad	numberQuadratic
F	ACCSystemQuad	quadraticACCs
F	ACCSystemQuad.QuadSols	quadSol
F	ACCSystem	cubicACC
F	ACCSystem.Sols	cubicSol
F	ACCSystem.Hom	charges
F	ACCSystem.Hom	anomalyFree
F	ACCSystem.Hom	commute
S	ACCSystemCharges.Charges	ACCSystemCharges
S	ACCSystemLinear.linSolsIncl	ACCSystemLinear
S	ACCSystemQuad.quadSolsInclLinSols	ACCSystemQuad
S	ACCSystemQuad.linSolsInclQuadSolsZero	ACCSystemQuad
S	ACCSystemQuad.quadSolsIncl	ACCSystemQuad
S	ACCSystem.IsSolution	ACCSystem
S	ACCSystem.solsInclQuadSols	ACCSystem
S	ACCSystem.solsInclLinSols	ACCSystem
S	ACCSystem.solsIncl	ACCSystem
S	PureU1.PureU1Charges	ℕ
S	PureU1.accGrav	ℕ
S	PureU1.accCube	ℕ
S	PureU1	ℕ
S	PureU1.BasisLinear.asCharges	Fin
S	PureU1.BasisLinear.asLinSols	Fin
S	PureU1.VectorLikeEvenPlane.evenFst	Fin
S	PureU1.VectorLikeEvenPlane.evenSnd	Fin
S	PureU1.VectorLikeEvenPlane.evenShiftFst	Fin
S	PureU1.VectorLikeEvenPlane.evenShiftSnd	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.basisAsCharges	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.basis	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.planeCharges	Fin
S	PureU1.VectorLikeEvenPlane.Unshifted.planeLinSols	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.basis	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.planeCharges	Fin
S	PureU1.VectorLikeEvenPlane.Shifted.planeLinSols	Fin
S	PureU1.VectorLikeEvenPlane.Pa	Fin
S	PureU1.Even.parameterizationAsLinear	Fin
S	PureU1.Even.parameterization	Fin
S	PureU1.VectorLikeOddPlane.oddFst	Fin
S	PureU1.VectorLikeOddPlane.oddSnd	Fin
S	PureU1.VectorLikeOddPlane.oddShiftFst	Fin
S	PureU1.VectorLikeOddPlane.oddShiftSnd	Fin
S	PureU1.VectorLikeOddPlane.oddShiftShiftFst	Fin
S	PureU1.VectorLikeOddPlane.oddShiftShiftSnd	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.basisAsCharges	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.basis	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.planeCharges	Fin
S	PureU1.VectorLikeOddPlane.Unshifted.planeLinSols	Fin
S	PureU1.VectorLikeOddPlane.Shifted.basisAsCharges	Fin
S	PureU1.VectorLikeOddPlane.Shifted.basis	Fin
S	PureU1.VectorLikeOddPlane.Shifted.planeCharges	Fin
S	PureU1.VectorLikeOddPlane.Shifted.planeLinSols	Fin
S	PureU1.VectorLikeOddPlane.Pa	Fin
S	PureU1.Odd.parameterizationAsLinear	Fin
S	PureU1.Odd.parameterization	Fin
S	PureU1.PermGroup	ℕ
S	PureU1.FamilyPermutations	ℕ
S	PureU1.permOfInjection	Fin
<!--/LASPACK-NAMES-->
