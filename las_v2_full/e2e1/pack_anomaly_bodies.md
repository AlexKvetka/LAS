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
