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
p11_prop p11_c_0 "∀ {b : Fin 4 → Fin 4} (i j : Fin 4) (hij : i ≠ j)\n    (hb : b i = b j), lediCivitaSymbol b = 0"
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
p11_prop p11_c_2 "∀ (b : Fin 4 → ℝ)\n    (i j : Fin 4)\n    (hij : i ≠ j)\n    (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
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
p11_prop p11_c_3 "∀ {i j : Fin 4} {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} (hi : i ≠ j) (hb : b i = b j), realLorentzTensor.leviCivita b = 0"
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
p11_prop p11_c_4 "∀ {ι : Type*} [inst : DecidableEq ι] [inst_1 : Fintype ι]\n    (g : ι → ι) (i j : ι) (hij : i ≠ j) (hg : g i = g j), leviCivita g = 0"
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
p11_prop p11_c_5 "∀ (v : StandardModel.HiggsVec) (M : Matrix (Fin 2) (Fin 2) ℂ)\n    (hM : M = StandardModel.HiggsVec.toRealGroupElem_toSU2_of_ne_zero v.toRealGroupElem)\n    (C : ℝ) (n : WithTop ℕ∞) (hC : C > 0), (∀ i j : Fin 2, M i j ≠ 0) ∧\n    (∀ i j : Fin 2, M i j = C ^ n)"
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
run_cmd Lean.logInfo "P11_BATCH_COMPLETE"
