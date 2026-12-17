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
