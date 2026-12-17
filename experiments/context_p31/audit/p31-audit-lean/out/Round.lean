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
open KroneckerDelta
p11_prop p11_c_0 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_0 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_0 : p11_r_0 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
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
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_1 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_1 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_1 : p11_r_1 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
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
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_2 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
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
p11_prop p11_c_3 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_3 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_3 : p11_r_3 := @_root_.leviCivitaSymbol_eq_zero_of_eq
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
open KroneckerDelta
p11_prop p11_c_4 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_4 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_4 : p11_r_4 := @_root_.leviCivitaSymbol_eq_zero_of_eq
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
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_5 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_5 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_5 : p11_r_5 := @_root_.leviCivitaSymbol_eq_zero_of_eq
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
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_6 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_6 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_6 : p11_r_6 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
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
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_7 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_7 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_7 : p11_r_7 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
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
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_8 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_8 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_8 : p11_r_8 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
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
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_9 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_9 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_9 : p11_r_9 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_10 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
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
p11_prop p11_c_11 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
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
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_12 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_12 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_12 : p11_r_12 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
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
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_13 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_13 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_13 : p11_r_13 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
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
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_14 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_14 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_14 : p11_r_14 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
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
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_15 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_15 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_15 : p11_r_15 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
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
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_16 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_16 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_16 : p11_r_16 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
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
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_17 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_17 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_17 : p11_r_17 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_17 (h : p11_r_17) : p11_c_17 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_17 (h : p11_c_17) : p11_r_17 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace Space
p11_prop p11_c_18 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_18 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_18 : p11_r_18 := @_root_.Space.deriv_dual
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
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_19 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_19 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_19 : p11_r_19 := @_root_.Space.deriv_dual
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
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_20 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_20 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_20 : p11_r_20 := @_root_.Space.deriv_dual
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
end Space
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
p11_prop p11_c_21 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_21 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_21 : p11_r_21 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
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
p11_prop p11_c_22 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_22 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_22 : p11_r_22 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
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
p11_prop p11_c_23 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_23 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_23 : p11_r_23 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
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
end StandardModel.HiggsVec
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_24 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_24 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_24 : p11_r_24 := @_root_.SM.toSpecies_sum_invariant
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
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_25 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_25 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_25 : p11_r_25 := @_root_.SM.toSpecies_sum_invariant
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
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_26 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_26 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_26 : p11_r_26 := @_root_.SM.toSpecies_sum_invariant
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
end SM
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_27 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_27 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_27 : p11_r_27 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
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
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_28 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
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
p11_prop p11_c_29 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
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
p11_prop p11_c_30 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_30 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_30 : p11_r_30 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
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
p11_prop p11_c_31 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_31 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_31 : p11_r_31 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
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
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_32 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_32 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_32 : p11_r_32 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_33 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_33 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_33 : p11_r_33 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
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
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_34 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_34 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_34 : p11_r_34 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_34 (h : p11_r_34) : p11_c_34 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_34 (h : p11_c_34) : p11_r_34 := by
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
p11_prop p11_c_35 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_35 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_35 : p11_r_35 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_35 (h : p11_r_35) : p11_c_35 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_35 (h : p11_c_35) : p11_r_35 := by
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
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_36 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_36 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_36 : p11_r_36 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_36 (h : p11_r_36) : p11_c_36 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_36 (h : p11_c_36) : p11_r_36 := by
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
p11_prop p11_c_37 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_37 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_37 : p11_r_37 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_37 (h : p11_r_37) : p11_c_37 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_37 (h : p11_c_37) : p11_r_37 := by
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
p11_prop p11_c_38 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_38 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_38 : p11_r_38 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_38 (h : p11_r_38) : p11_c_38 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_38 (h : p11_c_38) : p11_r_38 := by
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
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_39 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_39 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_39 : p11_r_39 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_39 (h : p11_r_39) : p11_c_39 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_39 (h : p11_c_39) : p11_r_39 := by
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
p11_prop p11_c_40 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_40 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_40 : p11_r_40 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_40 (h : p11_r_40) : p11_c_40 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_40 (h : p11_c_40) : p11_r_40 := by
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
p11_prop p11_c_41 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_41 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_41 : p11_r_41 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_41 (h : p11_r_41) : p11_c_41 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_41 (h : p11_c_41) : p11_r_41 := by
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
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_42 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_42 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_42 : p11_r_42 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_42 (h : p11_r_42) : p11_c_42 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_42 (h : p11_c_42) : p11_r_42 := by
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
p11_prop p11_c_43 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_43 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_43 : p11_r_43 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_43 (h : p11_r_43) : p11_c_43 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_43 (h : p11_c_43) : p11_r_43 := by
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
p11_prop p11_c_44 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_44 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_44 : p11_r_44 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_44 (h : p11_r_44) : p11_c_44 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_44 (h : p11_c_44) : p11_r_44 := by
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
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
p11_prop p11_c_45 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_45 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_45 : p11_r_45 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_45 (h : p11_r_45) : p11_c_45 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_45 (h : p11_c_45) : p11_r_45 := by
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
p11_prop p11_c_46 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_46 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_46 : p11_r_46 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_46 (h : p11_r_46) : p11_c_46 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_46 (h : p11_c_46) : p11_r_46 := by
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
p11_prop p11_c_47 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_47 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_47 : p11_r_47 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_47 (h : p11_r_47) : p11_c_47 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_47 (h : p11_c_47) : p11_r_47 := by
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
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_48 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_48 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_48 : p11_r_48 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_48 (h : p11_r_48) : p11_c_48 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_48 (h : p11_c_48) : p11_r_48 := by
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
p11_prop p11_c_49 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_49 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_49 : p11_r_49 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_49 (h : p11_r_49) : p11_c_49 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_49 (h : p11_c_49) : p11_r_49 := by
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
p11_prop p11_c_50 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_50 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_50 : p11_r_50 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_50 (h : p11_r_50) : p11_c_50 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_50 (h : p11_c_50) : p11_r_50 := by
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
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_51 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_51 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_51 : p11_r_51 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_51 (h : p11_r_51) : p11_c_51 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_51 (h : p11_c_51) : p11_r_51 := by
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
p11_prop p11_c_52 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_52 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_52 : p11_r_52 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_52 (h : p11_r_52) : p11_c_52 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_52 (h : p11_c_52) : p11_r_52 := by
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
p11_prop p11_c_53 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_53 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_53 : p11_r_53 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_53 (h : p11_r_53) : p11_c_53 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_53 (h : p11_c_53) : p11_r_53 := by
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
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_54 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_54 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_54 : p11_r_54 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_54 (h : p11_r_54) : p11_c_54 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_54 (h : p11_c_54) : p11_r_54 := by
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
p11_prop p11_c_55 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_55 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_55 : p11_r_55 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_55 (h : p11_r_55) : p11_c_55 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_55 (h : p11_c_55) : p11_r_55 := by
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
p11_prop p11_c_56 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_56 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_56 : p11_r_56 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_56 (h : p11_r_56) : p11_c_56 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_56 (h : p11_c_56) : p11_r_56 := by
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
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_57 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_57 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_57 : p11_r_57 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_57 (h : p11_r_57) : p11_c_57 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_57 (h : p11_c_57) : p11_r_57 := by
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
p11_prop p11_c_58 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_58 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_58 : p11_r_58 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_58 (h : p11_r_58) : p11_c_58 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_58 (h : p11_c_58) : p11_r_58 := by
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
p11_prop p11_c_59 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_59 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_59 : p11_r_59 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_59 (h : p11_r_59) : p11_c_59 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_59 (h : p11_c_59) : p11_r_59 := by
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
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_60 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_60 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_60 : p11_r_60 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_60 (h : p11_r_60) : p11_c_60 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_60 (h : p11_c_60) : p11_r_60 := by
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
p11_prop p11_c_61 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_61 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_61 : p11_r_61 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_61 (h : p11_r_61) : p11_c_61 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_61 (h : p11_c_61) : p11_r_61 := by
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
p11_prop p11_c_62 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_62 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_62 : p11_r_62 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_62 (h : p11_r_62) : p11_c_62 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_62 (h : p11_c_62) : p11_r_62 := by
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
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_63 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_63 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_63 : p11_r_63 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_63 (h : p11_r_63) : p11_c_63 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_63 (h : p11_c_63) : p11_r_63 := by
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
p11_prop p11_c_64 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_64 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_64 : p11_r_64 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_64 (h : p11_r_64) : p11_c_64 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_64 (h : p11_c_64) : p11_r_64 := by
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
p11_prop p11_c_65 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_65 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_65 : p11_r_65 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_65 (h : p11_r_65) : p11_c_65 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_65 (h : p11_c_65) : p11_r_65 := by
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
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_66 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_66 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_66 : p11_r_66 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_66 (h : p11_r_66) : p11_c_66 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_66 (h : p11_c_66) : p11_r_66 := by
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
p11_prop p11_c_67 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_67 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_67 : p11_r_67 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_67 (h : p11_r_67) : p11_c_67 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_67 (h : p11_c_67) : p11_r_67 := by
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
p11_prop p11_c_68 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_68 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_68 : p11_r_68 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_68 (h : p11_r_68) : p11_c_68 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_68 (h : p11_c_68) : p11_r_68 := by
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
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_69 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_69 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_69 : p11_r_69 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_69 (h : p11_r_69) : p11_c_69 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_69 (h : p11_c_69) : p11_r_69 := by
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
p11_prop p11_c_70 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_70 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_70 : p11_r_70 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_70 (h : p11_r_70) : p11_c_70 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_70 (h : p11_c_70) : p11_r_70 := by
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
p11_prop p11_c_71 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_71 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_71 : p11_r_71 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_71 (h : p11_r_71) : p11_c_71 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_71 (h : p11_c_71) : p11_r_71 := by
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
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_72 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_72 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_72 : p11_r_72 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_72 (h : p11_r_72) : p11_c_72 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_72 (h : p11_c_72) : p11_r_72 := by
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
p11_prop p11_c_73 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_73 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_73 : p11_r_73 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_73 (h : p11_r_73) : p11_c_73 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_73 (h : p11_c_73) : p11_r_73 := by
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
p11_prop p11_c_74 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_74 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_74 : p11_r_74 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_74 (h : p11_r_74) : p11_c_74 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_74 (h : p11_c_74) : p11_r_74 := by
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
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_75 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_75 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_75 : p11_r_75 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_75 (h : p11_r_75) : p11_c_75 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_75 (h : p11_c_75) : p11_r_75 := by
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
p11_prop p11_c_76 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_76 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_76 : p11_r_76 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_76 (h : p11_r_76) : p11_c_76 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_76 (h : p11_c_76) : p11_r_76 := by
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
p11_prop p11_c_77 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_77 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_77 : p11_r_77 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_77 (h : p11_r_77) : p11_c_77 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_77 (h : p11_c_77) : p11_r_77 := by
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
p11_prop p11_c_78 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_78 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_78 : p11_r_78 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_78 (h : p11_r_78) : p11_c_78 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_78 (h : p11_c_78) : p11_r_78 := by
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
p11_prop p11_c_79 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_79 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_79 : p11_r_79 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_79 (h : p11_r_79) : p11_c_79 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_79 (h : p11_c_79) : p11_r_79 := by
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
p11_prop p11_c_80 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_80 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_80 : p11_r_80 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_80 (h : p11_r_80) : p11_c_80 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_80 (h : p11_c_80) : p11_r_80 := by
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
open KroneckerDelta
p11_prop p11_c_81 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_81 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_81 : p11_r_81 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_81 (h : p11_r_81) : p11_c_81 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_81 (h : p11_c_81) : p11_r_81 := by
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
p11_prop p11_c_82 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_82 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_82 : p11_r_82 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_82 (h : p11_r_82) : p11_c_82 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_82 (h : p11_c_82) : p11_r_82 := by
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
p11_prop p11_c_83 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_83 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_83 : p11_r_83 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_83 (h : p11_r_83) : p11_c_83 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_83 (h : p11_c_83) : p11_r_83 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_84 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_84 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_84 : p11_r_84 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_84 (h : p11_r_84) : p11_c_84 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_84 (h : p11_c_84) : p11_r_84 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_85 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_85 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_85 : p11_r_85 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_85 (h : p11_r_85) : p11_c_85 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_85 (h : p11_c_85) : p11_r_85 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_86 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_86 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_86 : p11_r_86 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_86 (h : p11_r_86) : p11_c_86 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_86 (h : p11_c_86) : p11_r_86 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_87 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_87 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_87 : p11_r_87 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_87 (h : p11_r_87) : p11_c_87 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_87 (h : p11_c_87) : p11_r_87 := by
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
p11_prop p11_c_88 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_88 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_88 : p11_r_88 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_88 (h : p11_r_88) : p11_c_88 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_88 (h : p11_c_88) : p11_r_88 := by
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
p11_prop p11_c_89 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_89 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_89 : p11_r_89 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_89 (h : p11_r_89) : p11_c_89 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_89 (h : p11_c_89) : p11_r_89 := by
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
p11_prop p11_c_90 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_90 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_90 : p11_r_90 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_90 (h : p11_r_90) : p11_c_90 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_90 (h : p11_c_90) : p11_r_90 := by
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
p11_prop p11_c_91 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_91 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_91 : p11_r_91 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_91 (h : p11_r_91) : p11_c_91 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_91 (h : p11_c_91) : p11_r_91 := by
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
p11_prop p11_c_92 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_92 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_92 : p11_r_92 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_92 (h : p11_r_92) : p11_c_92 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_92 (h : p11_c_92) : p11_r_92 := by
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
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_93 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_93 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_93 : p11_r_93 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_93 (h : p11_r_93) : p11_c_93 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_93 (h : p11_c_93) : p11_r_93 := by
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
p11_prop p11_c_94 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_94 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_94 : p11_r_94 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_94 (h : p11_r_94) : p11_c_94 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_94 (h : p11_c_94) : p11_r_94 := by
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
p11_prop p11_c_95 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_95 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_95 : p11_r_95 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_95 (h : p11_r_95) : p11_c_95 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_95 (h : p11_c_95) : p11_r_95 := by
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
namespace Space
p11_prop p11_c_96 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_96 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_96 : p11_r_96 := @_root_.Space.deriv_dual
theorem p11_fw_96 (h : p11_r_96) : p11_c_96 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_96 (h : p11_c_96) : p11_r_96 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_97 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_97 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_97 : p11_r_97 := @_root_.Space.deriv_dual
theorem p11_fw_97 (h : p11_r_97) : p11_c_97 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_97 (h : p11_c_97) : p11_r_97 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_98 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_98 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_98 : p11_r_98 := @_root_.Space.deriv_dual
theorem p11_fw_98 (h : p11_r_98) : p11_c_98 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_98 (h : p11_c_98) : p11_r_98 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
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
p11_prop p11_c_99 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_99 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_99 : p11_r_99 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_99 (h : p11_r_99) : p11_c_99 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_99 (h : p11_c_99) : p11_r_99 := by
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
p11_prop p11_c_100 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_100 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_100 : p11_r_100 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_100 (h : p11_r_100) : p11_c_100 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_100 (h : p11_c_100) : p11_r_100 := by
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
p11_prop p11_c_101 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_101 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_101 : p11_r_101 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_101 (h : p11_r_101) : p11_c_101 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_101 (h : p11_c_101) : p11_r_101 := by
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
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_102 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_102 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_102 : p11_r_102 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_102 (h : p11_r_102) : p11_c_102 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_102 (h : p11_c_102) : p11_r_102 := by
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
p11_prop p11_c_103 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_103 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_103 : p11_r_103 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_103 (h : p11_r_103) : p11_c_103 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_103 (h : p11_c_103) : p11_r_103 := by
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
p11_prop p11_c_104 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_104 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_104 : p11_r_104 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_104 (h : p11_r_104) : p11_c_104 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_104 (h : p11_c_104) : p11_r_104 := by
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
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_105 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_105 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_105 : p11_r_105 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_105 (h : p11_r_105) : p11_c_105 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_105 (h : p11_c_105) : p11_r_105 := by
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
p11_prop p11_c_106 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_106 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_106 : p11_r_106 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_106 (h : p11_r_106) : p11_c_106 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_106 (h : p11_c_106) : p11_r_106 := by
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
p11_prop p11_c_107 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_107 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_107 : p11_r_107 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_107 (h : p11_r_107) : p11_c_107 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_107 (h : p11_c_107) : p11_r_107 := by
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
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_108 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_108 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_108 : p11_r_108 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_108 (h : p11_r_108) : p11_c_108 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_108 (h : p11_c_108) : p11_r_108 := by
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
p11_prop p11_c_109 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_109 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_109 : p11_r_109 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_109 (h : p11_r_109) : p11_c_109 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_109 (h : p11_c_109) : p11_r_109 := by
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
p11_prop p11_c_110 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_110 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_110 : p11_r_110 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_110 (h : p11_r_110) : p11_c_110 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_110 (h : p11_c_110) : p11_r_110 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_111 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_111 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_111 : p11_r_111 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_111 (h : p11_r_111) : p11_c_111 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_111 (h : p11_c_111) : p11_r_111 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_112 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_112 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_112 : p11_r_112 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_112 (h : p11_r_112) : p11_c_112 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_112 (h : p11_c_112) : p11_r_112 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_113 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_113 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_113 : p11_r_113 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_113 (h : p11_r_113) : p11_c_113 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_113 (h : p11_c_113) : p11_r_113 := by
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
open KroneckerDelta
p11_prop p11_c_114 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_114 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_114 : p11_r_114 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_114 (h : p11_r_114) : p11_c_114 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_114 (h : p11_c_114) : p11_r_114 := by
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
p11_prop p11_c_115 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_115 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_115 : p11_r_115 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_115 (h : p11_r_115) : p11_c_115 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_115 (h : p11_c_115) : p11_r_115 := by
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
p11_prop p11_c_116 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_116 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_116 : p11_r_116 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_116 (h : p11_r_116) : p11_c_116 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_116 (h : p11_c_116) : p11_r_116 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
p11_prop p11_c_117 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_117 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_117 : p11_r_117 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_117 (h : p11_r_117) : p11_c_117 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_117 (h : p11_c_117) : p11_r_117 := by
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
p11_prop p11_c_118 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_118 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_118 : p11_r_118 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_118 (h : p11_r_118) : p11_c_118 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_118 (h : p11_c_118) : p11_r_118 := by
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
p11_prop p11_c_119 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_119 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_119 : p11_r_119 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_119 (h : p11_r_119) : p11_c_119 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_119 (h : p11_c_119) : p11_r_119 := by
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
namespace Space
p11_prop p11_c_120 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_120 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_120 : p11_r_120 := @_root_.Space.deriv_dual
theorem p11_fw_120 (h : p11_r_120) : p11_c_120 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_120 (h : p11_c_120) : p11_r_120 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_121 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_121 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_121 : p11_r_121 := @_root_.Space.deriv_dual
theorem p11_fw_121 (h : p11_r_121) : p11_c_121 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_121 (h : p11_c_121) : p11_r_121 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_122 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_122 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_122 : p11_r_122 := @_root_.Space.deriv_dual
theorem p11_fw_122 (h : p11_r_122) : p11_c_122 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_122 (h : p11_c_122) : p11_r_122 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_123 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_123 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_123 : p11_r_123 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_123 (h : p11_r_123) : p11_c_123 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_123 (h : p11_c_123) : p11_r_123 := by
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
p11_prop p11_c_124 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_124 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_124 : p11_r_124 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_124 (h : p11_r_124) : p11_c_124 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_124 (h : p11_c_124) : p11_r_124 := by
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
p11_prop p11_c_125 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_125 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_125 : p11_r_125 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_125 (h : p11_r_125) : p11_c_125 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_125 (h : p11_c_125) : p11_r_125 := by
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
namespace StandardModel.HiggsVec
open Manifold
open Matrix
open Complex
open ComplexConjugate
open SpaceTime
open scoped ContDiff
open InnerProductSpace
open HiggsVec
p11_prop p11_c_126 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_126 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_126 : p11_r_126 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_126 (h : p11_r_126) : p11_c_126 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_126 (h : p11_c_126) : p11_r_126 := by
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
p11_prop p11_c_127 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_127 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_127 : p11_r_127 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_127 (h : p11_r_127) : p11_c_127 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_127 (h : p11_c_127) : p11_r_127 := by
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
p11_prop p11_c_128 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_128 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_128 : p11_r_128 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_128 (h : p11_r_128) : p11_c_128 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_128 (h : p11_c_128) : p11_r_128 := by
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
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_129 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_129 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_129 : p11_r_129 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_129 (h : p11_r_129) : p11_c_129 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_129 (h : p11_c_129) : p11_r_129 := by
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
p11_prop p11_c_130 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_130 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_130 : p11_r_130 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_130 (h : p11_r_130) : p11_c_130 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_130 (h : p11_c_130) : p11_r_130 := by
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
p11_prop p11_c_131 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_131 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_131 : p11_r_131 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_131 (h : p11_r_131) : p11_c_131 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_131 (h : p11_c_131) : p11_r_131 := by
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
open KroneckerDelta
p11_prop p11_c_132 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_132 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_132 : p11_r_132 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_132 (h : p11_r_132) : p11_c_132 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_132 (h : p11_c_132) : p11_r_132 := by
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
p11_prop p11_c_133 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_133 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_133 : p11_r_133 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_133 (h : p11_r_133) : p11_c_133 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_133 (h : p11_c_133) : p11_r_133 := by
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
p11_prop p11_c_134 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_134 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_134 : p11_r_134 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_134 (h : p11_r_134) : p11_c_134 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_134 (h : p11_c_134) : p11_r_134 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_135 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_135 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_135 : p11_r_135 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_135 (h : p11_r_135) : p11_c_135 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_135 (h : p11_c_135) : p11_r_135 := by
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
p11_prop p11_c_136 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_136 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_136 : p11_r_136 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_136 (h : p11_r_136) : p11_c_136 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_136 (h : p11_c_136) : p11_r_136 := by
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
p11_prop p11_c_137 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_137 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_137 : p11_r_137 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_137 (h : p11_r_137) : p11_c_137 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_137 (h : p11_c_137) : p11_r_137 := by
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
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_138 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_138 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_138 : p11_r_138 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_138 (h : p11_r_138) : p11_c_138 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_138 (h : p11_c_138) : p11_r_138 := by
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
p11_prop p11_c_139 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_139 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_139 : p11_r_139 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_139 (h : p11_r_139) : p11_c_139 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_139 (h : p11_c_139) : p11_r_139 := by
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
p11_prop p11_c_140 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_140 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_140 : p11_r_140 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_140 (h : p11_r_140) : p11_c_140 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_140 (h : p11_c_140) : p11_r_140 := by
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
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_141 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_141 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_141 : p11_r_141 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_141 (h : p11_r_141) : p11_c_141 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_141 (h : p11_c_141) : p11_r_141 := by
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
p11_prop p11_c_142 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_142 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_142 : p11_r_142 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_142 (h : p11_r_142) : p11_c_142 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_142 (h : p11_c_142) : p11_r_142 := by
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
p11_prop p11_c_143 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_143 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_143 : p11_r_143 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_143 (h : p11_r_143) : p11_c_143 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_143 (h : p11_c_143) : p11_r_143 := by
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
p11_prop p11_c_144 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_144 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_144 : p11_r_144 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_144 (h : p11_r_144) : p11_c_144 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_144 (h : p11_c_144) : p11_r_144 := by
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
p11_prop p11_c_145 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_145 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_145 : p11_r_145 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_145 (h : p11_r_145) : p11_c_145 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_145 (h : p11_c_145) : p11_r_145 := by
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
p11_prop p11_c_146 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_146 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_146 : p11_r_146 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_146 (h : p11_r_146) : p11_c_146 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_146 (h : p11_c_146) : p11_r_146 := by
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
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_147 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_147 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_147 : p11_r_147 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_147 (h : p11_r_147) : p11_c_147 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_147 (h : p11_c_147) : p11_r_147 := by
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
p11_prop p11_c_148 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_148 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_148 : p11_r_148 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_148 (h : p11_r_148) : p11_c_148 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_148 (h : p11_c_148) : p11_r_148 := by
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
p11_prop p11_c_149 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_149 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_149 : p11_r_149 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_149 (h : p11_r_149) : p11_c_149 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_149 (h : p11_c_149) : p11_r_149 := by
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
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
p11_prop p11_c_150 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_150 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_150 : p11_r_150 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_150 (h : p11_r_150) : p11_c_150 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_150 (h : p11_c_150) : p11_r_150 := by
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
p11_prop p11_c_151 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_151 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_151 : p11_r_151 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_151 (h : p11_r_151) : p11_c_151 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_151 (h : p11_c_151) : p11_r_151 := by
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
p11_prop p11_c_152 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_152 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_152 : p11_r_152 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_152 (h : p11_r_152) : p11_c_152 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_152 (h : p11_c_152) : p11_r_152 := by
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
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_153 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_153 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_153 : p11_r_153 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_153 (h : p11_r_153) : p11_c_153 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_153 (h : p11_c_153) : p11_r_153 := by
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
p11_prop p11_c_154 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_154 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_154 : p11_r_154 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_154 (h : p11_r_154) : p11_c_154 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_154 (h : p11_c_154) : p11_r_154 := by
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
p11_prop p11_c_155 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_155 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_155 : p11_r_155 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_155 (h : p11_r_155) : p11_c_155 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_155 (h : p11_c_155) : p11_r_155 := by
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
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_156 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_156 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_156 : p11_r_156 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_156 (h : p11_r_156) : p11_c_156 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_156 (h : p11_c_156) : p11_r_156 := by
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
p11_prop p11_c_157 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_157 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_157 : p11_r_157 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_157 (h : p11_r_157) : p11_c_157 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_157 (h : p11_c_157) : p11_r_157 := by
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
p11_prop p11_c_158 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_158 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_158 : p11_r_158 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_158 (h : p11_r_158) : p11_c_158 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_158 (h : p11_c_158) : p11_r_158 := by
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
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_159 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_159 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_159 : p11_r_159 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_159 (h : p11_r_159) : p11_c_159 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_159 (h : p11_c_159) : p11_r_159 := by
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
p11_prop p11_c_160 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_160 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_160 : p11_r_160 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_160 (h : p11_r_160) : p11_c_160 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_160 (h : p11_c_160) : p11_r_160 := by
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
p11_prop p11_c_161 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_161 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_161 : p11_r_161 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_161 (h : p11_r_161) : p11_c_161 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_161 (h : p11_c_161) : p11_r_161 := by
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
open KroneckerDelta
p11_prop p11_c_162 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_162 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_162 : p11_r_162 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_162 (h : p11_r_162) : p11_c_162 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_162 (h : p11_c_162) : p11_r_162 := by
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
p11_prop p11_c_163 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_163 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_163 : p11_r_163 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_163 (h : p11_r_163) : p11_c_163 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_163 (h : p11_c_163) : p11_r_163 := by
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
p11_prop p11_c_164 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_164 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_164 : p11_r_164 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_164 (h : p11_r_164) : p11_c_164 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_164 (h : p11_c_164) : p11_r_164 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_165 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_165 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_165 : p11_r_165 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_165 (h : p11_r_165) : p11_c_165 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_165 (h : p11_c_165) : p11_r_165 := by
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
p11_prop p11_c_166 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_166 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_166 : p11_r_166 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_166 (h : p11_r_166) : p11_c_166 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_166 (h : p11_c_166) : p11_r_166 := by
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
p11_prop p11_c_167 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_167 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_167 : p11_r_167 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_167 (h : p11_r_167) : p11_c_167 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_167 (h : p11_c_167) : p11_r_167 := by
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
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_168 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_168 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_168 : p11_r_168 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_168 (h : p11_r_168) : p11_c_168 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_168 (h : p11_c_168) : p11_r_168 := by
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
p11_prop p11_c_169 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_169 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_169 : p11_r_169 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_169 (h : p11_r_169) : p11_c_169 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_169 (h : p11_c_169) : p11_r_169 := by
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
p11_prop p11_c_170 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_170 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_170 : p11_r_170 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_170 (h : p11_r_170) : p11_c_170 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_170 (h : p11_c_170) : p11_r_170 := by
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
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_171 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_171 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_171 : p11_r_171 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_171 (h : p11_r_171) : p11_c_171 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_171 (h : p11_c_171) : p11_r_171 := by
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
p11_prop p11_c_172 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_172 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_172 : p11_r_172 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_172 (h : p11_r_172) : p11_c_172 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_172 (h : p11_c_172) : p11_r_172 := by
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
p11_prop p11_c_173 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_173 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_173 : p11_r_173 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_173 (h : p11_r_173) : p11_c_173 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_173 (h : p11_c_173) : p11_r_173 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_174 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_174 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_174 : p11_r_174 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_174 (h : p11_r_174) : p11_c_174 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_174 (h : p11_c_174) : p11_r_174 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_175 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_175 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_175 : p11_r_175 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_175 (h : p11_r_175) : p11_c_175 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_175 (h : p11_c_175) : p11_r_175 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_176 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_176 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_176 : p11_r_176 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_176 (h : p11_r_176) : p11_c_176 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_176 (h : p11_c_176) : p11_r_176 := by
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
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_177 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_177 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_177 : p11_r_177 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_177 (h : p11_r_177) : p11_c_177 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_177 (h : p11_c_177) : p11_r_177 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_178 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_178 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_178 : p11_r_178 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_178 (h : p11_r_178) : p11_c_178 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_178 (h : p11_c_178) : p11_r_178 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_179 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_179 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_179 : p11_r_179 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_179 (h : p11_r_179) : p11_c_179 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_179 (h : p11_c_179) : p11_r_179 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_180 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_180 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_180 : p11_r_180 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_180 (h : p11_r_180) : p11_c_180 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_180 (h : p11_c_180) : p11_r_180 := by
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
p11_prop p11_c_181 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_181 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_181 : p11_r_181 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_181 (h : p11_r_181) : p11_c_181 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_181 (h : p11_c_181) : p11_r_181 := by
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
p11_prop p11_c_182 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_182 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_182 : p11_r_182 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
theorem p11_fw_182 (h : p11_r_182) : p11_c_182 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_182 (h : p11_c_182) : p11_r_182 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_183 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_183 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_183 : p11_r_183 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_183 (h : p11_r_183) : p11_c_183 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_183 (h : p11_c_183) : p11_r_183 := by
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
p11_prop p11_c_184 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_184 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_184 : p11_r_184 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_184 (h : p11_r_184) : p11_c_184 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_184 (h : p11_c_184) : p11_r_184 := by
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
p11_prop p11_c_185 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_185 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_185 : p11_r_185 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
theorem p11_fw_185 (h : p11_r_185) : p11_c_185 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_185 (h : p11_c_185) : p11_r_185 := by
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
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_186 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_186 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_186 : p11_r_186 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_186 (h : p11_r_186) : p11_c_186 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_186 (h : p11_c_186) : p11_r_186 := by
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
p11_prop p11_c_187 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_187 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_187 : p11_r_187 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_187 (h : p11_r_187) : p11_c_187 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_187 (h : p11_c_187) : p11_r_187 := by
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
p11_prop p11_c_188 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_188 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_188 : p11_r_188 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
theorem p11_fw_188 (h : p11_r_188) : p11_c_188 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_188 (h : p11_c_188) : p11_r_188 := by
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
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_189 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_189 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_189 : p11_r_189 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_189 (h : p11_r_189) : p11_c_189 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_189 (h : p11_c_189) : p11_r_189 := by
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
p11_prop p11_c_190 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_190 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_190 : p11_r_190 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_190 (h : p11_r_190) : p11_c_190 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_190 (h : p11_c_190) : p11_r_190 := by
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
p11_prop p11_c_191 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_191 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_191 : p11_r_191 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
theorem p11_fw_191 (h : p11_r_191) : p11_c_191 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_191 (h : p11_c_191) : p11_r_191 := by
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
namespace Space
p11_prop p11_c_192 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_192 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_192 : p11_r_192 := @_root_.Space.deriv_dual
theorem p11_fw_192 (h : p11_r_192) : p11_c_192 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_192 (h : p11_c_192) : p11_r_192 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_193 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_193 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_193 : p11_r_193 := @_root_.Space.deriv_dual
theorem p11_fw_193 (h : p11_r_193) : p11_c_193 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_193 (h : p11_c_193) : p11_r_193 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_194 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_194 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_194 : p11_r_194 := @_root_.Space.deriv_dual
theorem p11_fw_194 (h : p11_r_194) : p11_c_194 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_194 (h : p11_c_194) : p11_r_194 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end Space
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_195 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_195 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_195 : p11_r_195 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_195 (h : p11_r_195) : p11_c_195 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_195 (h : p11_c_195) : p11_r_195 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_196 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_196 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_196 : p11_r_196 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_196 (h : p11_r_196) : p11_c_196 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_196 (h : p11_c_196) : p11_r_196 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_197 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
p11_prop p11_r_197 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_197 : p11_r_197 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
theorem p11_fw_197 (h : p11_r_197) : p11_c_197 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_197 (h : p11_c_197) : p11_r_197 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end ClassicalMechanics
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_198 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_198 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_198 : p11_r_198 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_198 (h : p11_r_198) : p11_c_198 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_198 (h : p11_c_198) : p11_r_198 := by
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
p11_prop p11_c_199 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_199 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_199 : p11_r_199 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_199 (h : p11_r_199) : p11_c_199 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_199 (h : p11_c_199) : p11_r_199 := by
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
p11_prop p11_c_200 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_200 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_200 : p11_r_200 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
theorem p11_fw_200 (h : p11_r_200) : p11_c_200 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_200 (h : p11_c_200) : p11_r_200 := by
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
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_201 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_201 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_201 : p11_r_201 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_201 (h : p11_r_201) : p11_c_201 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_201 (h : p11_c_201) : p11_r_201 := by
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
p11_prop p11_c_202 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
p11_prop p11_r_202 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_202 : p11_r_202 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_202 (h : p11_r_202) : p11_c_202 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_202 (h : p11_c_202) : p11_r_202 := by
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
p11_prop p11_c_203 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
p11_prop p11_r_203 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_203 : p11_r_203 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
theorem p11_fw_203 (h : p11_r_203) : p11_c_203 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_203 (h : p11_c_203) : p11_r_203 := by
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
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_204 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_204 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_204 : p11_r_204 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_204 (h : p11_r_204) : p11_c_204 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_204 (h : p11_c_204) : p11_r_204 := by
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
p11_prop p11_c_205 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_205 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_205 : p11_r_205 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_205 (h : p11_r_205) : p11_c_205 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_205 (h : p11_c_205) : p11_r_205 := by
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
p11_prop p11_c_206 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_206 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_206 : p11_r_206 := @_root_.realLorentzTensor.isContrDualMatching_refl
theorem p11_fw_206 (h : p11_r_206) : p11_c_206 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_206 (h : p11_c_206) : p11_r_206 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_207 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_207 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_207 : p11_r_207 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_207 (h : p11_r_207) : p11_c_207 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_207 (h : p11_c_207) : p11_r_207 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_208 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_208 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_208 : p11_r_208 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_208 (h : p11_r_208) : p11_c_208 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_208 (h : p11_c_208) : p11_r_208 := by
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_209 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
p11_prop p11_r_209 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_209 : p11_r_209 := @_root_.SM.toSpecies_sum_invariant
theorem p11_fw_209 (h : p11_r_209) : p11_c_209 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_209 (h : p11_c_209) : p11_r_209 := by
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
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_210 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_210 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_210 : p11_r_210 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_210 (h : p11_r_210) : p11_c_210 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_210 (h : p11_c_210) : p11_r_210 := by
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
p11_prop p11_c_211 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
p11_prop p11_r_211 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_211 : p11_r_211 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_211 (h : p11_r_211) : p11_c_211 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_211 (h : p11_c_211) : p11_r_211 := by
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
p11_prop p11_c_212 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
p11_prop p11_r_212 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_212 : p11_r_212 := @_root_.PositiveRealUnitCore.scale_div
theorem p11_fw_212 (h : p11_r_212) : p11_c_212 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_212 (h : p11_c_212) : p11_r_212 := by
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
namespace StandardModel.HiggsVec
open Manifold
open Matrix
open Complex
open ComplexConjugate
open SpaceTime
open scoped ContDiff
open InnerProductSpace
open HiggsVec
p11_prop p11_c_213 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_213 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_213 : p11_r_213 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_213 (h : p11_r_213) : p11_c_213 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_213 (h : p11_c_213) : p11_r_213 := by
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
p11_prop p11_c_214 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_214 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_214 : p11_r_214 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_214 (h : p11_r_214) : p11_c_214 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_214 (h : p11_c_214) : p11_r_214 := by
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
p11_prop p11_c_215 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_215 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_215 : p11_r_215 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
theorem p11_fw_215 (h : p11_r_215) : p11_c_215 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_215 (h : p11_c_215) : p11_r_215 := by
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
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_216 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_216 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_216 : p11_r_216 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_216 (h : p11_r_216) : p11_c_216 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_216 (h : p11_c_216) : p11_r_216 := by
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
p11_prop p11_c_217 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_217 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_217 : p11_r_217 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_217 (h : p11_r_217) : p11_c_217 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_217 (h : p11_c_217) : p11_r_217 := by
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
p11_prop p11_c_218 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_218 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_218 : p11_r_218 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
theorem p11_fw_218 (h : p11_r_218) : p11_c_218 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_218 (h : p11_c_218) : p11_r_218 := by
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
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
p11_prop p11_c_219 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_219 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_219 : p11_r_219 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_219 (h : p11_r_219) : p11_c_219 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_219 (h : p11_c_219) : p11_r_219 := by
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
p11_prop p11_c_220 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
p11_prop p11_r_220 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_220 : p11_r_220 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_220 (h : p11_r_220) : p11_c_220 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_220 (h : p11_c_220) : p11_r_220 := by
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
p11_prop p11_c_221 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
p11_prop p11_r_221 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
theorem p11_rt_221 : p11_r_221 := @_root_.PureU1.VectorLikeOddPlane.Shifted.swap_as_add
theorem p11_fw_221 (h : p11_r_221) : p11_c_221 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_221 (h : p11_c_221) : p11_r_221 := by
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
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_222 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_222 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_222 : p11_r_222 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_222 (h : p11_r_222) : p11_c_222 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_222 (h : p11_c_222) : p11_r_222 := by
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
p11_prop p11_c_223 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_223 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_223 : p11_r_223 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_223 (h : p11_r_223) : p11_c_223 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_223 (h : p11_c_223) : p11_r_223 := by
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
p11_prop p11_c_224 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
p11_prop p11_r_224 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_224 : p11_r_224 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
theorem p11_fw_224 (h : p11_r_224) : p11_c_224 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_224 (h : p11_c_224) : p11_r_224 := by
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
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_225 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_225 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_225 : p11_r_225 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_225 (h : p11_r_225) : p11_c_225 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_225 (h : p11_c_225) : p11_r_225 := by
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
p11_prop p11_c_226 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
p11_prop p11_r_226 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_226 : p11_r_226 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_226 (h : p11_r_226) : p11_c_226 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_226 (h : p11_c_226) : p11_r_226 := by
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
p11_prop p11_c_227 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
p11_prop p11_r_227 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_227 : p11_r_227 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
theorem p11_fw_227 (h : p11_r_227) : p11_c_227 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_227 (h : p11_c_227) : p11_r_227 := by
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
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_228 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_228 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_228 : p11_r_228 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_228 (h : p11_r_228) : p11_c_228 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_228 (h : p11_c_228) : p11_r_228 := by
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
p11_prop p11_c_229 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
p11_prop p11_r_229 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_229 : p11_r_229 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_229 (h : p11_r_229) : p11_c_229 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_229 (h : p11_c_229) : p11_r_229 := by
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
p11_prop p11_c_230 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_230 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_230 : p11_r_230 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
theorem p11_fw_230 (h : p11_r_230) : p11_c_230 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_230 (h : p11_c_230) : p11_r_230 := by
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
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_231 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_231 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_231 : p11_r_231 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_231 (h : p11_r_231) : p11_c_231 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_231 (h : p11_c_231) : p11_r_231 := by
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
p11_prop p11_c_232 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
p11_prop p11_r_232 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_232 : p11_r_232 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_232 (h : p11_r_232) : p11_c_232 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_232 (h : p11_c_232) : p11_r_232 := by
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
p11_prop p11_c_233 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_233 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_233 : p11_r_233 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
theorem p11_fw_233 (h : p11_r_233) : p11_c_233 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_233 (h : p11_c_233) : p11_r_233 := by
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
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_234 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_234 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_234 : p11_r_234 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_234 (h : p11_r_234) : p11_c_234 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_234 (h : p11_c_234) : p11_r_234 := by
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
p11_prop p11_c_235 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
p11_prop p11_r_235 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_235 : p11_r_235 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_235 (h : p11_r_235) : p11_c_235 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_235 (h : p11_c_235) : p11_r_235 := by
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
p11_prop p11_c_236 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_236 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_236 : p11_r_236 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
theorem p11_fw_236 (h : p11_r_236) : p11_c_236 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_236 (h : p11_c_236) : p11_r_236 := by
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
open KroneckerDelta
p11_prop p11_c_237 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_237 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_237 : p11_r_237 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_237 (h : p11_r_237) : p11_c_237 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_237 (h : p11_c_237) : p11_r_237 := by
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
p11_prop p11_c_238 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
p11_prop p11_r_238 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_238 : p11_r_238 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_238 (h : p11_r_238) : p11_c_238 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_238 (h : p11_c_238) : p11_r_238 := by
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
p11_prop p11_c_239 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
p11_prop p11_r_239 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_239 : p11_r_239 := @_root_.leviCivitaSymbol_eq_zero_of_eq
theorem p11_fw_239 (h : p11_r_239) : p11_c_239 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
theorem p11_bw_239 (h : p11_c_239) : p11_r_239 := by
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
end
run_cmd Lean.logInfo "P11_BATCH_COMPLETE"
