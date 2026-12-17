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
p11_prop p11_c_0 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
p11_prop p11_r_0 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_0 : p11_r_0 := @_root_.leviCivitaSymbol_eq_zero_of_eq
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
p11_prop p11_c_1 "∀ {b : Fin 4 → realLorentzTensor.Color.up} (i j : Fin 4) (hij : i ≠ j)\n    (hb : b i = b j), TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up,\n      realLorentzTensor.Color.up, realLorentzTensor.Color.up].repr\n      realLorentzTensor.leviCivita b i j = 0"
p11_prop p11_r_1 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_1 : p11_r_1 := @_root_.leviCivitaSymbol_eq_zero_of_eq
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
p11_prop p11_c_2 "∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up])\n    (i j : Fin 4) (hij : i ≠ j) (hb : b i = b j), ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"
p11_prop p11_r_2 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
theorem p11_rt_2 : p11_r_2 := @_root_.leviCivitaSymbol_eq_zero_of_eq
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
p11_prop p11_c_3 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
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
p11_prop p11_c_4 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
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
namespace StandardModel.HiggsVec
open Manifold
open Matrix
open Complex
open ComplexConjugate
open SpaceTime
open scoped ContDiff
open InnerProductSpace
open HiggsVec
p11_prop p11_c_5 "∀ (v : StandardModel.HiggsVec) (hv : v ≠ 0), Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0 ∧\n    Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0"
p11_prop p11_r_5 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_5 : p11_r_5 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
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
p11_prop p11_c_6 "∀ (v : StandardModel.HiggsVec), v ≠ 0 ↔\n      (let M := !![v.ofLp 1 / ↑‖v‖, -v.ofLp 0 / ↑‖v‖; (starRingEnd ((fun x => ℂ) 0)) (v.ofLp 0) / ↑‖v‖, (starRingEnd ((fun x => ℂ) 1)) (v.ofLp 1) / ↑‖v‖];\n      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0)"
p11_prop p11_r_6 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_6 : p11_r_6 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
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
p11_prop p11_c_7 "∀ (v : StandardModel.HiggsVec) (hv : v ≠ 0)\n    (h : StandardModel.HiggsVec.toRealGroupElem_toSU2_of_ne_zero v = !![v.ofLp 1 / ↑‖v‖, -v.ofLp 0 / ↑‖v‖; (starRingEnd ((fun x => ℂ) 0)) (v.ofLp 0) / ↑‖v‖, (starRingEnd ((fun x => ℂ) 1)) (v.ofLp 1) / ↑‖v‖]), ∀ (j k : Fin 2), (↑(Lorentz.SL2C.rotationZToAxis_zero_inv_apply j k))⁻¹ * (v.ofLp (j : ℕ)) / ↑‖v‖ = ((↑√2)⁻¹ • !![1, 1; -1, 1]) j k"
p11_prop p11_r_7 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_7 : p11_r_7 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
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
p11_prop p11_c_8 "∀ (v : StandardModel.HiggsVec) (hv : v ≠ 0), Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0 ∧\n    Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0"
p11_prop p11_r_8 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_8 : p11_r_8 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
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
p11_prop p11_c_9 "∀ (v : StandardModel.HiggsVec) (hv : v ≠ 0), Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0 ∧\n    Matrix.dist (↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem)) (0 : Matrix (Fin 2) (Fin 2) ℂ) > 0"
p11_prop p11_r_9 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
theorem p11_rt_9 : p11_r_9 := @_root_.StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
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
end StandardModel.HiggsVec
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_10 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_10 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_10 : p11_r_10 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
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
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_13 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_13 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_13 : p11_r_13 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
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
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
p11_prop p11_c_14 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
p11_prop p11_r_14 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
theorem p11_rt_14 : p11_r_14 := @_root_.ClassicalMechanics.poissonBracket_const_mul_right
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
end ClassicalMechanics
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_15 "∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i : Fin n, ∏ j : Fin n,\n      if i < j then (sign (g j - g i)) else 1"
p11_prop p11_r_15 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_15 : p11_r_15 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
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
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_16 "∀ {n : ℕ} [NeZero n] (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = (∏ i, ∏ j, if i < j then (sign (↑(g j - g i))) else 1)"
p11_prop p11_r_16 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_16 : p11_r_16 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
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
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_17 "∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = ∏ ⟨i, j⟩ in (Finset.Icc 1 n).powerset.filter (fun k => k.card = 2), sign (g j - g i)"
p11_prop p11_r_17 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_17 : p11_r_17 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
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
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_18 "∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i : Fin n, ∏ j : Fin n,\n      if i < j then (sign (g j - g i)) else 1"
p11_prop p11_r_18 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_18 : p11_r_18 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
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
end
noncomputable section
open KroneckerDelta
p11_prop p11_c_19 "∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i : Fin n, ∏ j : Fin n,\n      if i < j then (sign (g j - g i)) else 1"
p11_prop p11_r_19 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
theorem p11_rt_19 : p11_r_19 := @_root_.leviCivitaSymbol_eq_prod_prod_Ioi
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
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_20 "∀ {U : Type} [MulAction ℝ U] [PositiveRealUnitCore U] {X : U}\n    (hX : X ≠ 0), X • (1 / X.mag) = X"
p11_prop p11_r_20 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_20 : p11_r_20 := @_root_.PositiveRealUnitCore.scale_div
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
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_21 "∀ {U : Type*} [MulAction NNRealˣ U] (x y : U), x • (y / x) = y"
p11_prop p11_r_21 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_21 : p11_r_21 := @_root_.PositiveRealUnitCore.scale_div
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
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_22 "∀ {U : Type*} [MulAction ℝ≥0 U] (x : U) (u : ℝ≥0), (u • x) • (1 / u) = x"
p11_prop p11_r_22 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_22 : p11_r_22 := @_root_.PositiveRealUnitCore.scale_div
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
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_23 "∀ {U : Type} [MulAction ℝ U] [PositiveRealUnitCore U] {X : U}\n    (hX : X ≠ 0), X • (1 / X.mag) = X"
p11_prop p11_r_23 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_23 : p11_r_23 := @_root_.PositiveRealUnitCore.scale_div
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
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
p11_prop p11_c_24 "∀ {U : Type} [MulAction ℝ U] [PositiveRealUnitCore U] {X : U}\n    (hX : X ≠ 0), X • (1 / X.mag) = X"
p11_prop p11_r_24 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
theorem p11_rt_24 : p11_r_24 := @_root_.PositiveRealUnitCore.scale_div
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
end PositiveRealUnitCore
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_25 "∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)\n    (p q r s : Fin n) (hqr : q ≠ r) (hps : p ≠ s), A p p - A r r ∈ Submodule.span ℂ {X | ∃ g : SULieAlgebra.AdjointGroup ℂ, X = g • (A p q + A r s)}"
p11_prop p11_r_25 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_25 : p11_r_25 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_26 "∀ (A B : Matrix (Fin 2) (Fin 2) ℂ)\n    (hA : ∀ i j, i ≠ j → A i j = 0)\n    (hB : ∀ i j, i ≠ j → B i j = 0)\n    (p q : Fin 2)\n    (hp : p ≠ q), ∃ X, X ∈ (SULieAlgebra.adjoint ℂ (A + B)) ∧ X p q = A p p - A q q"
p11_prop p11_r_26 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_26 : p11_r_26 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_27 "∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}\n    (hA : ∀ i j, i ≠ j → A i j = 0), ∀ p q : Fin n, p ≠ q →\n      ∃ g : SULieAlgebra.Complexification n, g ≠ 0 ∧\n        SULieAlgebra.singleℂ p q (SULieAlgebra.toMatrixℂ g p q) ∈\n          Submodule.span ℂ {A' : SULieAlgebra.Complexification n | ∃ r s : Fin n, r ≠ s ∧ SULieAlgebra.toMatrixℂ A' r s ≠ 0}"
p11_prop p11_r_27 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_27 : p11_r_27 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_28 "∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)\n    (p q r s : Fin n) (hqr : q ≠ r) (hps : p ≠ s), A p p - A r r ∈ Submodule.span ℂ {X | ∃ g : SULieAlgebra.AdjointGroup ℂ, X = g • (A p q + A r s)}"
p11_prop p11_r_28 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_28 : p11_r_28 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_29 "∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)\n    (p q r s : Fin n) (hqr : q ≠ r) (hps : p ≠ s), A p p - A r r ∈ Submodule.span ℂ {X | ∃ g : SULieAlgebra.AdjointGroup ℂ, X = g • (A p q + A r s)}"
p11_prop p11_r_29 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
theorem p11_rt_29 : p11_r_29 := @_root_.SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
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
end SULieAlgebra
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_30 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d}\n    [h : Fact frame.Orthonormal] (v w : frame.Vector), v ∙ w = ∑ i, (v.components i) * (w.components i)"
p11_prop p11_r_30 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_30 : p11_r_30 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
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
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_31 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d}\n    [Fact frame.Orthonormal] (u v : frame.Vector), inner u v = ∑ i, u.components i * v.components i"
p11_prop p11_r_31 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_31 : p11_r_31 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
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
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_32 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d}\n    [h : Fact frame.Orthonormal] (u v : frame.Vector), ⟪u, v⟫_ℝ = ∑ i, u.components i * v.components i"
p11_prop p11_r_32 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
theorem p11_rt_32 : p11_r_32 := @_root_.ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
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
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
p11_prop p11_c_33 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d}\n    [h : Fact frame.Orthonormal] (v w : frame.Vector), v ∙ w = ∑ i, (v.components i) * (w.components i)"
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
p11_prop p11_c_34 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d}\n    [h : Fact frame.Orthonormal] (v w : frame.Vector), v ∙ w = ∑ i, (v.components i) * (w.components i)"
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
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_35 "∀ {n : ℕ} (hn : 2 ≤ n), Irreducible (SULieAlgebra.adjointℂ n)"
p11_prop p11_r_35 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_35 : p11_r_35 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_36 "∀ {n : ℕ} (hn : 2 ≤ n), IsIrreducible (SULieAlgebra.adjointℂ n)"
p11_prop p11_r_36 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_36 : p11_r_36 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_37 "∀ {n : ℕ} (hn : 2 ≤ n), Irreducible (SULieAlgebra.adjointℂ n)"
p11_prop p11_r_37 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_37 : p11_r_37 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_38 "∀ {n : ℕ} (hn : 2 ≤ n), Irreducible (SULieAlgebra.adjointℂ n)"
p11_prop p11_r_38 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_38 : p11_r_38 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
p11_prop p11_c_39 "∀ {n : ℕ} (hn : 2 ≤ n), Irreducible (SULieAlgebra.adjointℂ n)"
p11_prop p11_r_39 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
theorem p11_rt_39 : p11_r_39 := @_root_.SULieAlgebra.isIrreducible_adjointℂ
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
end SULieAlgebra
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_40 "∀ (F : FTheory.SU5.FluxesFive)\n    (hF : F.NoExotics), ∀ (ci ∈ F.chiralIndicesOfD), ci ≤ 3"
p11_prop p11_r_40 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_40 : p11_r_40 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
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
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_41 "∀ (F : FTheory.SU5.FluxesFive)\n    (hF : F_NoExotics), ∀ (ci : ℤ), ci ∈ F_chiralIndicesOfE → ci ≤ 3"
p11_prop p11_r_41 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_41 : p11_r_41 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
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
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_42 "∀ {E : FTheory.SU5.FluxesFive}\n    (hE : E = ((⟨⟨1, 1⟩, 1⟩ : FTheory.SU5.FluxesFive.ty) : FTheory.SU5.FluxesFive )), ∀ (F : FTheory.SU5.FluxesFive), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
p11_prop p11_r_42 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_42 : p11_r_42 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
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
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_43 "∀ (F : FTheory.SU5.FluxesFive)\n    (hF : F.NoExotics), ∀ (ci ∈ F.chiralIndicesOfD), ci ≤ 3"
p11_prop p11_r_43 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_43 : p11_r_43 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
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
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
p11_prop p11_c_44 "∀ (F : FTheory.SU5.FluxesFive)\n    (hF : F.NoExotics), ∀ (ci ∈ F.chiralIndicesOfD), ci ≤ 3"
p11_prop p11_r_44 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
theorem p11_rt_44 : p11_r_44 := @_root_.FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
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
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
p11_prop p11_c_47 "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\n    (hoddshift : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep (Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) (PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S'), S'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j"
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
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_50 "∀ {d : ℕ} {G : Type*} [inst : Group G] [Fin d : Fintype]\n  {Σ : Type*} [instΣ : Fintype Σ] {rep : G →* (Fin d → ℂ)} {x : Σ → Fin d → ℂ}\n  {q : Fin d → ℂ} {m : ℕ}, (∑ i : Fin d, (q i) ^ m) = (∑ i : Fin d, (rep (↑1) i • x (↑1) i) ^ m)"
p11_prop p11_r_50 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_50 : p11_r_50 := @_root_.SM.toSpecies_sum_invariant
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
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_51 "∀ (G : Type*) [inst : Group G] (n : ℕ) (Q : Fin n → G)\n    (GAct : GroupAction G (Fin n → G)) (m : ℕ), IsInvariant (fun q ↦ ∑ i : Fin n, (q i)^m) GAct"
p11_prop p11_r_51 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_51 : p11_r_51 := @_root_.SM.toSpecies_sum_invariant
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
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_52 "∀ (G : Type*) [Group G] (f : ℂ → ℂ) (m : ℕ)\n    (Gact : G → ℂ → ℂ) (hGact : ∀ g : G, ∀ c : ℂ, Gact g c = c ^ m), ∀ g : G, ∑ c : ℂ, f (Gact g c) = ∑ c : ℂ, f c"
p11_prop p11_r_52 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_52 : p11_r_52 := @_root_.SM.toSpecies_sum_invariant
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
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_53 "∀ {d : ℕ} {G : Type*} [inst : Group G] [Fin d : Fintype]\n  {Σ : Type*} [instΣ : Fintype Σ] {rep : G →* (Fin d → ℂ)} {x : Σ → Fin d → ℂ}\n  {q : Fin d → ℂ} {m : ℕ}, (∑ i : Fin d, (q i) ^ m) = (∑ i : Fin d, (rep (↑1) i • x (↑1) i) ^ m)"
p11_prop p11_r_53 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_53 : p11_r_53 := @_root_.SM.toSpecies_sum_invariant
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
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_54 "∀ {d : ℕ} {G : Type*} [inst : Group G] [Fin d : Fintype]\n  {Σ : Type*} [instΣ : Fintype Σ] {rep : G →* (Fin d → ℂ)} {x : Σ → Fin d → ℂ}\n  {q : Fin d → ℂ} {m : ℕ}, (∑ i : Fin d, (q i) ^ m) = (∑ i : Fin d, (rep (↑1) i • x (↑1) i) ^ m)"
p11_prop p11_r_54 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
theorem p11_rt_54 : p11_r_54 := @_root_.SM.toSpecies_sum_invariant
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
end SM
end
noncomputable section
namespace Space
p11_prop p11_c_55 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
p11_prop p11_r_55 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_55 : p11_r_55 := @_root_.Space.deriv_dual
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
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_56 "∀ (d : ℕ) (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (fun k => k • x) k = x i"
p11_prop p11_r_56 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_56 : p11_r_56 := @_root_.Space.deriv_dual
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
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_57 "∀ {d : ℕ} (i : Fin d) (k x : VectorSpace ℝ d), Space.deriv i (k ⬝ᵥ x) = x.val i"
p11_prop p11_r_57 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_57 : p11_r_57 := @_root_.Space.deriv_dual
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
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_58 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
p11_prop p11_r_58 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_58 : p11_r_58 := @_root_.Space.deriv_dual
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
end Space
end
noncomputable section
namespace Space
p11_prop p11_c_59 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
p11_prop p11_r_59 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
theorem p11_rt_59 : p11_r_59 := @_root_.Space.deriv_dual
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
end Space
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_60 "∀ (d : ℕ) (u : Lorentz.Vector d)\n    (h : Lorentz.Vector.causallyFollows_zero u), ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_60 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_60 : p11_r_60 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_61 "∀ {d : ℕ} (u : Lorentz.Vector d) (h : Lorentz.Vector.causallyFollows_zero u), (u.spatialPart).norm ≤ u.timeComponent"
p11_prop p11_r_61 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_61 : p11_r_61 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_62 "∀ {u : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u), ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_62 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_62 : p11_r_62 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_63 "∀ (d : ℕ) (u : Lorentz.Vector d)\n    (h : Lorentz.Vector.causallyFollows_zero u), ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_63 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_63 : p11_r_63 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_64 "∀ (d : ℕ) (u : Lorentz.Vector d)\n    (h : Lorentz.Vector.causallyFollows_zero u), ‖u.spatialPart‖ ≤ u.timeComponent"
p11_prop p11_r_64 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
theorem p11_rt_64 : p11_r_64 := @_root_.Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_65 "∀ (fmap : (f : ℝ → ℂ) → L[ℂ] (ℝ → ℂ))\n    (hfmap : fmap = fun f ↦ (QuantumMechanics.SpaceDQuantumSystem.mulOperator (Space 3) (↑f)))\n    (f : ℝ → ℂ)\n    (hf : Function.HasTemperateGrowth f), (fmap f).domain = ⊤"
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
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_66 "∀ {d : ℕ} (Q : QuantumMechanics.SpaceDQuantumSystem d)\n    (Q_potential : SchwartzMap (Space d) ℂ) (hQ_potential : Function.HasTemperateGrowth Q_potential), ∀ (μ : MeasureTheory.Measure (Space d)), ∀ (f : Space d → ℂ),\n      (QuantumMechanics.SpaceDHilbertSpace.MulOperator (↑(Q_potential)) (↑f)).domain =\n        (QuantumMechanics.SpaceDHilbertSpace.MulOperator (↑Q_potential) (↑f)).domain"
p11_prop p11_r_66 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_66 : p11_r_66 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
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
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_67 "∀ {f : ℝ → ℝ} (hf : Function.HasTemperateGrowth f), ∀ (Q : SchwartzMap (Space 1) ℝ), Q ∈ mulOperator f .domain"
p11_prop p11_r_67 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_67 : p11_r_67 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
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
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_68 "∀ (fmap : (f : ℝ → ℂ) → L[ℂ] (ℝ → ℂ))\n    (hfmap : fmap = fun f ↦ (QuantumMechanics.SpaceDQuantumSystem.mulOperator (Space 3) (↑f)))\n    (f : ℝ → ℂ)\n    (hf : Function.HasTemperateGrowth f), (fmap f).domain = ⊤"
p11_prop p11_r_68 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_68 : p11_r_68 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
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
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
p11_prop p11_c_69 "∀ (fmap : (f : ℝ → ℂ) → L[ℂ] (ℝ → ℂ))\n    (hfmap : fmap = fun f ↦ (QuantumMechanics.SpaceDQuantumSystem.mulOperator (Space 3) (↑f)))\n    (f : ℝ → ℂ)\n    (hf : Function.HasTemperateGrowth f), (fmap f).domain = ⊤"
p11_prop p11_r_69 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
theorem p11_rt_69 : p11_r_69 := @_root_.QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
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
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_70 "∀ {B : (Fermion.RightHandedWeyl.rep.tprod Fermion.DualRightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)}, ∃ z, B = z • Fermion.RightHandedWeyl.contr"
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
p11_prop p11_c_71 "∀ (B : (Fermion.RightHandedWeyl.rep.tprod Fermion.DualRightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ))\n    (hB : ∀ i j, B ((i : Matrix.SpecialLinearGroup (Fin 2) ℂ) • j) = B (j • (i : Matrix.SpecialLinearGroup (Fin 2) ℂ))), ∃ z, B = z • Fermion.RightHandedWeyl.contr"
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
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_72 "∀ (B : (Fermion.RightHandedWeyl.rep.tprod Fermion.DualRightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.RightHandedWeyl.contr"
p11_prop p11_r_72 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_72 : p11_r_72 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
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
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_73 "∀ {B : (Fermion.RightHandedWeyl.rep.tprod Fermion.DualRightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)}, ∃ z, B = z • Fermion.RightHandedWeyl.contr"
p11_prop p11_r_73 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_73 : p11_r_73 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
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
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_74 "∀ {B : (Fermion.RightHandedWeyl.rep.tprod Fermion.DualRightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)}, ∃ z, B = z • Fermion.RightHandedWeyl.contr"
p11_prop p11_r_74 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
theorem p11_rt_74 : p11_r_74 := @_root_.Fermion.DualRightHandedWeyl.eq_smul_contr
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
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_75 "∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]), (↑(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv (b i)) id)) (fun i => finSumFinEquiv i) =\n    ∑ i, ∑ j, if i < j then sign (b j - b i) else 1"
p11_prop p11_r_75 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_75 : p11_r_75 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_76 "∀ (b : Fin 4 → ℂ), LeviCivita b = ∑ i, ∑ j, if i < j then sign (b j - b i) else 0"
p11_prop p11_r_76 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_76 : p11_r_76 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_77 "∀ (b : Fin 4 → ℂ), (fun b ↦ ∏ i, ∏ j, if i < j then (sign (b j - b i)) else 1) b =\n    ↑(leviCivitaSymbol fun i => finSumFinEquiv (b i))"
p11_prop p11_r_77 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_77 : p11_r_77 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_78 "∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]), (↑(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv (b i)) id)) (fun i => finSumFinEquiv i) =\n    ∑ i, ∑ j, if i < j then sign (b j - b i) else 1"
p11_prop p11_r_78 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_78 : p11_r_78 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
p11_prop p11_c_79 "∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]), (↑(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv (b i)) id)) (fun i => finSumFinEquiv i) =\n    ∑ i, ∑ j, if i < j then sign (b j - b i) else 1"
p11_prop p11_r_79 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
theorem p11_rt_79 : p11_r_79 := @_root_.complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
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
end complexLorentzTensor
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_80 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_80 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_80 : p11_r_80 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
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
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_81 "∀ {B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)}\n    (hB : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, B (g • (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).act g) =\n      (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).act g • B), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_81 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_81 : p11_r_81 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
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
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_82 "∀ B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_82 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_82 : p11_r_82 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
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
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_83 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_83 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_83 : p11_r_83 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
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
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
p11_prop p11_c_84 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
p11_prop p11_r_84 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
theorem p11_rt_84 : p11_r_84 := @_root_.Fermion.LeftHandedWeyl.eq_smul_contr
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
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_85 "spaceTime.γ.finrank_diracAlgebra = ((2 : ℝ) ^ 4)"
p11_prop p11_r_85 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_85 : p11_r_85 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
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
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_86 "Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = 16"
p11_prop p11_r_86 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_86 : p11_r_86 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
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
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_87 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 2 ^ 4"
p11_prop p11_r_87 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_87 : p11_r_87 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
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
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_88 "spaceTime.γ.finrank_diracAlgebra = ((2 : ℝ) ^ 4)"
p11_prop p11_r_88 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_88 : p11_r_88 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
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
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
p11_prop p11_c_89 "spaceTime.γ.finrank_diracAlgebra = ((2 : ℝ) ^ 4)"
p11_prop p11_r_89 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
theorem p11_rt_89 : p11_r_89 := @_root_.spaceTime.γ.finrank_cliffordAlgebra_diracForm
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
end spaceTime.γ
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_90 "∀ {d : ℕ} (u v : Lorentz.Vector d)\n    (hu : causallyFollows 0 u) (hv : causallyFollows 0 v), (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)) ↔\n    (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ ∈ Set.Icc 0 1, v = μ • u)"
p11_prop p11_r_90 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_90 : p11_r_90 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_91 "∀ {d : ℕ} {u v : Lorentz.Vector d}\n    (hd : d > 0) (hu : Lorentz.Vector.causallyFollows 0 u)\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)"
p11_prop p11_r_91 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_91 : p11_r_91 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_92 "∀ {u v : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u)\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)"
p11_prop p11_r_92 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_92 : p11_r_92 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_93 "∀ {d : ℕ} (u v : Lorentz.Vector d)\n    (hu : causallyFollows 0 u) (hv : causallyFollows 0 v), (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)) ↔\n    (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ ∈ Set.Icc 0 1, v = μ • u)"
p11_prop p11_r_93 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_93 : p11_r_93 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
p11_prop p11_c_94 "∀ {d : ℕ} (u v : Lorentz.Vector d)\n    (hu : causallyFollows 0 u) (hv : causallyFollows 0 v), (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)) ↔\n    (⟪u, v⟫_m = √⟪u, u⟫_m * √⟪v, v⟫_m ↔\n      ∃ μ ∈ Set.Icc 0 1, v = μ • u)"
p11_prop p11_r_94 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
theorem p11_rt_94 : p11_r_94 := @_root_.Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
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
end Lorentz.Vector
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_95 "∀ (c : realLorentzTensor.Color), realLorentzTensor.HasContrDualBases c (c.dual)"
p11_prop p11_r_95 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_95 : p11_r_95 := @_root_.realLorentzTensor.isContrDualMatching_refl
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
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_96 "∀ (RealLorentzColor : Type)\n(basis : ComplexLorentzColor → Fin n → (Fin n) → K)\n(contr_basis : ComplexLorentzColor → Fin n → (Fin n) → K)\n(c.dual : ComplexLorentzColor → ComplexLorentzColor)\n(c.dual_dual : ComplexLorentzColor → ComplexLorentzColor → Prop)\n(c.dual_dual_def : ∀ c : ComplexLorentzColor, c.dual_dual c c = True)\n(c.dual_dual_def' : ∀ c : ComplexLorentzColor, c.dual_dual c (c.dual) = False)\n(c.dual_dual_def'' : ∀ c : ComplexLorentzColor, c.dual_dual (c.dual) c = False)\n(c.dual_dual_def''' : ∀ c : ComplexLorentzColor, c.dual_dual (c.dual) (c.dual) = True), ∀ c : RealLorentzColor, ∀ μ ν : Fin (n : ℕ), basis c μ ν = contr_basis c μ ν"
p11_prop p11_r_96 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_96 : p11_r_96 := @_root_.realLorentzTensor.isContrDualMatching_refl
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
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_97 "∀ (c : RealLorentzTensor.Color), ∀ (μ ν : RealLorentzTensor.basis c), (RealLorentzTensor.contr (RealLorentzTensor.dual c)) (RealLorentzTensor.basis c μ) (RealLorentzTensor.basis (RealLorentzTensor.dual c) ν) = if μ = ν then 1 else 0"
p11_prop p11_r_97 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_97 : p11_r_97 := @_root_.realLorentzTensor.isContrDualMatching_refl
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
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_98 "∀ (c : realLorentzTensor.Color), realLorentzTensor.HasContrDualBases c (c.dual)"
p11_prop p11_r_98 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_98 : p11_r_98 := @_root_.realLorentzTensor.isContrDualMatching_refl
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
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
p11_prop p11_c_99 "∀ (c : realLorentzTensor.Color), realLorentzTensor.HasContrDualBases c (c.dual)"
p11_prop p11_r_99 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
theorem p11_rt_99 : p11_r_99 := @_root_.realLorentzTensor.isContrDualMatching_refl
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
end realLorentzTensor
end
run_cmd Lean.logInfo "P11_BATCH_COMPLETE"
