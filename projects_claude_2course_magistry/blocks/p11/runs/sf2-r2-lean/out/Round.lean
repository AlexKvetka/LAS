import Physlib
import Lean
open Lean Elab Command
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 40000
universe u u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 v w

-- Parse a model response as one term. Rebase its locations onto this command
-- so --json diagnostics can be attributed to the correct row of the batch.
elab "p11_prop " id:ident input:str : command => do
  let env ← getEnv
  let code := input.getString
  match Parser.runParserCategory env `term code with
  | .error msg => throwErrorAt input msg
  | .ok parsed =>
    let pos := input.raw.getPos?.getD 0
    let endPos := input.raw.getTailPos?.getD pos
    let proposition : TSyntax `term :=
      ⟨parsed.rewriteBottomUp fun stx => stx.setInfo (.synthetic pos endPos true)⟩
    elabCommand (← `(command| abbrev $id : Prop := $proposition))
noncomputable section
namespace StandardModel.HiggsVec
open Manifold
open Matrix
open Complex
open ComplexConjugate
open SpaceTime
open scoped ContDiff
open InnerProductSpace
open HiggsVec
p11_prop p11_c_0 "∀ (v : StandardModel.HiggsVec) (hv : v ≠ 0), Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0 ∧\n    Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0"
p11_prop p11_r_0 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_0 : p11_r_0 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_0 (h : p11_r_0) : p11_c_0 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_0 (h : p11_c_0) : p11_r_0 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end StandardModel.HiggsVec
end
noncomputable section
namespace StandardModel.HiggsVec
open Manifold
open Matrix
open Complex
open ComplexConjugate
open SpaceTime
open scoped ContDiff
open InnerProductSpace
open HiggsVec
p11_prop p11_c_1 "∀ (v : StandardModel.HiggsVec) (hv : v ≠ 0), Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0 ∧\n    Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0"
p11_prop p11_r_1 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_1 : p11_r_1 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_1 (h : p11_r_1) : p11_c_1 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_1 (h : p11_c_1) : p11_r_1 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end StandardModel.HiggsVec
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_2 "∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = Matrix.det fun i j => ↑δ[g i,j]"
p11_prop p11_r_2 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_2 : p11_r_2 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_2 (h : p11_r_2) : p11_c_2 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_2 (h : p11_c_2) : p11_r_2 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_3 "∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i : Fin n, ∏ j : Fin n,\n      if i < j then sign (g j - g i) else 1"
p11_prop p11_r_3 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_3 : p11_r_3 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_3 (h : p11_r_3) : p11_c_3 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_3 (h : p11_c_3) : p11_r_3 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_4 "∀ {U : Type*} [MulAction ℝ U] [PositiveRealUnitCore U]\n    {X : U} (hX : X ≠ 0) (T : U) (hT : T ≠ 0), X • (X.mag / T.mag) = T"
p11_prop p11_r_4 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_4 : p11_r_4 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_4 (h : p11_r_4) : p11_c_4 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_4 (h : p11_c_4) : p11_r_4 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_5 "∀ {U : Type} [MulAction ℝ U] [PositiveRealUnitCore U] {X : U}\n    (hX : X ≠ 0), X • (1 / X.mag) = X"
p11_prop p11_r_5 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_5 : p11_r_5 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_5 (h : p11_r_5) : p11_c_5 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_5 (h : p11_c_5) : p11_r_5 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end PositiveRealUnitCore
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_6 "∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)\n    (p q r s : Fin n) (hqr : q ≠ r) (hps : p ≠ s), A p p - A r r ∈ Submodule.span ℂ {X | ∃ g : SULieAlgebra.AdjointGroup ℂ, X = g • (A p q + A r s)}"
p11_prop p11_r_6 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_6 : p11_r_6 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_6 (h : p11_r_6) : p11_c_6 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_6 (h : p11_c_6) : p11_r_6 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_7 "∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)\n    (p q r s : Fin n) (hqr : q ≠ r) (hps : p ≠ s), A p p - A r r ∈ Submodule.span ℂ {X | ∃ g : SULieAlgebra.AdjointGroup ℂ, X = ↑g • (A p q + A r s)}"
p11_prop p11_r_7 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_7 : p11_r_7 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_7 (h : p11_r_7) : p11_c_7 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_7 (h : p11_c_7) : p11_r_7 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end SULieAlgebra
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_8 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d}\n    [h : Fact frame.Orthonormal] (v w : frame.Vector), v • w = ∑ i, (v.components i) * (w.components i)"
p11_prop p11_r_8 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_8 : p11_r_8 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_8 (h : p11_r_8) : p11_c_8 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_8 (h : p11_c_8) : p11_r_8 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_9 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d}\n    [h : Fact frame.Orthonormal] (v w : frame.Vector), v ∙ w = ∑ i, (v.components i) * (w.components i)"
p11_prop p11_r_9 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_9 : p11_r_9 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_9 (h : p11_r_9) : p11_c_9 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_9 (h : p11_c_9) : p11_r_9 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_10 "∀ {n : ℕ} (hn : 2 ≤ n), Irreducible (SULieAlgebra.adjointℂ n)"
p11_prop p11_r_10 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_10 : p11_r_10 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_10 (h : p11_r_10) : p11_c_10 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_10 (h : p11_c_10) : p11_r_10 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_11 "∀ {n : ℕ} (hn : 2 ≤ n), Irreducible (SULieAlgebra.adjointℂ n)"
p11_prop p11_r_11 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_11 : p11_r_11 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_11 (h : p11_r_11) : p11_c_11 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_11 (h : p11_c_11) : p11_r_11 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end SULieAlgebra
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_12 "∀ (F : FTheory.SU5.FluxesFive)\n    (hF : F>NoExotics), ∀ (ci ∈ F.chiralIndicesOfD), ci ≤ 3"
p11_prop p11_r_12 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_12 : p11_r_12 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_12 (h : p11_r_12) : p11_c_12 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_12 (h : p11_c_12) : p11_r_12 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_13 "∀ (F : FTheory)\n    (hF : F.NoExotics), (∀ (ci ∈ F#chiralIndicesOfD), ci ≤ 3) ∧\n    (∀ (ci ∈ F#chiralIndicesOfL), ci ≤ 3) ∧\n    (∀ (ci ∈ F#chiralIndicesOfE), ci ≤ 3) ∧\n    (∀ (ci ∈ F#chiralIndicesOfQ), ci ≤ 3) ∧\n    (∀ (ci ∈ F#chiralIndicesOfU), ci ≤ 3) ∧\n    (F#chiralIndicesOfD.sum = 3) ∧\n    (F#chiralIndicesOfL.sum = 3) ∧\n    (F#chiralIndicesOfE.sum = 3) ∧\n    (F#chiralIndicesOfQ.sum = 3) ∧\n    (F#chiralIndicesOfU.sum = 3)"
p11_prop p11_r_13 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_13 : p11_r_13 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_13 (h : p11_r_13) : p11_c_13 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_13 (h : p11_c_13) : p11_r_13 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
p11_prop p11_c_14 "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\n    (h : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep (Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) (PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S'), S'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j"
p11_prop p11_r_14 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_14 : p11_r_14 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_14 (h : p11_r_14) : p11_c_14 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_14 (h : p11_c_14) : p11_r_14 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
p11_prop p11_c_15 "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols}\n    (j : Fin n) (hS : S.val = S'.val) (hS' : S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\n      S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j) = S'.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\n      S'.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)), S'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\n      S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n      (PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j)"
p11_prop p11_r_15 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_15 : p11_r_15 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_15 (h : p11_r_15) : p11_c_15 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_15 (h : p11_c_15) : p11_r_15 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_16 "∀ {d : ℕ} {G : Type*} [inst : Group G]\n  {Σ : Type*} [instΣ : Fintype Σ] {rep : G →* (Fin d → ℂ)}\n  {x : Σ → Fin d → ℂ} {q : Fin d → ℂ} {m : ℕ}, (∑ i : Fin d, (q i) ^ m) = (∑ i : Fin d, (rep (↑1) i • x (↑1) i) ^ m)"
p11_prop p11_r_16 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_16 : p11_r_16 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_16 (h : p11_r_16) : p11_c_16 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_16 (h : p11_c_16) : p11_r_16 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end SM
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_18 "∀ {d : ℕ} (u : Lorentz.Vector d)\n    (h : Lorentz.Vector.causallyFollows_zero u), ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_18 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_18 : p11_r_18 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_18 (h : p11_r_18) : p11_c_18 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_18 (h : p11_c_18) : p11_r_18 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_19 "∀ (d : ℕ) (hd : d ≥ 3) (u : Lorentz.Vector d)\n    (hu : Lorentz.Vector.causallyFollows_zero u), ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_19 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_19 : p11_r_19 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_19 (h : p11_r_19) : p11_c_19 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_19 (h : p11_c_19) : p11_r_19 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Lorentz.Vector
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_20 "∀ (f : ℝ → ℂ)\n    (hf : Function.HasTemperateGrowth f), (QuantumMechanics.SpaceDQuantumSystem.mulOperator (Space 3) (↑f)).domain = ⊤"
p11_prop p11_r_20 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_20 : p11_r_20 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_20 (h : p11_r_20) : p11_c_20 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_20 (h : p11_c_20) : p11_r_20 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_21 "∀ {d : ℕ} (fd : d ≥ 3) (f : ℝ → ℂ)\n    (hf : Function.HasTemperateGrowth f), ∀ (g : ℝ → ℂ), (QuantumMechanics.SpaceDQuantumSystem.SchwartzMap (Space d) ℂ).mem g →\n      (QuantumMechanics.SpaceDQuantumSystem.mulOperator (Space d) (↑f)).domain = ⊤"
p11_prop p11_r_21 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_21 : p11_r_21 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_21 (h : p11_r_21) : p11_c_21 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_21 (h : p11_c_21) : p11_r_21 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_22 "∀ {B : (Fermion.RightHandedWeyl.rep.tprod Fermion.DualRightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)}, ∃ z, B = z • Fermion.RightHandedWeyl.contr"
p11_prop p11_r_22 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_22 : p11_r_22 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_22 (h : p11_r_22) : p11_c_22 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_22 (h : p11_c_22) : p11_r_22 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_23 "∀ {B : (Fermion.RightHandedWeyl.rep.tprod Fermion.DualRightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)}, ∃ z, B = z • Fermion.RightHandedWeyl.contr"
p11_prop p11_r_23 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_23 : p11_r_23 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_23 (h : p11_r_23) : p11_c_23 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_23 (h : p11_c_23) : p11_r_23 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_24 "∀ (b : TensorSpecies.Tensor.ComponentIdx ![Color, Color, Color, Color]), (↑(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv (b i)) id)) (fun i => finSumFinEquiv i) =\n    ∏ᶠ ⟨i, j⟩ : Fin (Nat.succ 0).succ.succ.succ × Fin (Nat.succ 0).succ.succ.succ,\n      if i < j then sign (b j - b i) else 1"
p11_prop p11_r_24 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_24 : p11_r_24 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_24 (h : p11_r_24) : p11_c_24 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_24 (h : p11_c_24) : p11_r_24 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_25 "∀ (b : Fin 4 → ℂ), ∀ i j, i ≠ j → (↑(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv (b i)) id)) (fun i => finSumFinEquiv i) =\n    ∑ i, ∑ j, if i < j then sign (b j - b i) else 1"
p11_prop p11_r_25 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_25 : p11_r_25 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_25 (h : p11_r_25) : p11_c_25 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_25 (h : p11_c_25) : p11_r_25 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end complexLorentzTensor
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_26 "(∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr)"
p11_prop p11_r_26 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_26 : p11_r_26 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_26 (h : p11_r_26) : p11_c_26 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_26 (h : p11_c_26) : p11_r_26 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_27 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_27 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_27 : p11_r_27 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_27 (h : p11_r_27) : p11_c_27 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_27 (h : p11_c_27) : p11_r_27 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_28 "Module.finrank ℝ (spaceTime.γ CliffordAlgebra spaceTime.γ.diracForm) = ((2 : ℝ) ^ 4)"
p11_prop p11_r_28 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_28 : p11_r_28 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_28 (h : p11_r_28) : p11_c_28 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_28 (h : p11_c_28) : p11_r_28 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_29 "Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = ((2 : ℝ) ^ 4)"
p11_prop p11_r_29 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_29 : p11_r_29 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_29 (h : p11_r_29) : p11_c_29 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_29 (h : p11_c_29) : p11_r_29 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end spaceTime.γ
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_30 "∀ {d : ℕ} (u v : Lorentz.Vector d)\n    (hu : causallyFollows 0 u) (hv : causallyFollows 0 v), (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)) ↔\n    (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ ∈ Set.Icc 0 1, v = μ • u)"
p11_prop p11_r_30 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_30 : p11_r_30 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_30 (h : p11_r_30) : p11_c_30 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_30 (h : p11_c_30) : p11_r_30 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_31 "∀ {d : ℕ} (u v : Lorentz.Vector d)\n    (hu : causallyFollows 0 u) (hv : causallyFollows 0 v), (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)) ↔\n    (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ ∈ Set.Icc 0 1, v = μ • u)"
p11_prop p11_r_31 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_31 : p11_r_31 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_31 (h : p11_r_31) : p11_c_31 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_31 (h : p11_c_31) : p11_r_31 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Lorentz.Vector
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_32 "∀ (c : realLorentzTensor.Color), realLorentzTensor.HasContrDualBases c (c.dual)"
p11_prop p11_r_32 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_32 : p11_r_32 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_32 (h : p11_r_32) : p11_c_32 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_32 (h : p11_c_32) : p11_r_32 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_33 "∀ (c : realLorentzTensor.Color), realLorentzTensor.HasContrDualBases c (c.dual)"
p11_prop p11_r_33 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_33 : p11_r_33 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_33 (h : p11_r_33) : p11_c_33 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_33 (h : p11_c_33) : p11_r_33 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end realLorentzTensor
end
run_cmd Lean.logInfo "P11_BATCH_COMPLETE"
