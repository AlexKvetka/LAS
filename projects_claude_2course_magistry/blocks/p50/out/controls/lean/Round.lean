import P50Imports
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
namespace Lorentz.SL2C
open Matrix MatrixGroups Complex PauliMatrix
p11_prop p11_c_0 "∀ (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1), Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.cayleyKlein a b h) ∈ LorentzGroup.Rotations 3"
p11_prop p11_r_0 "∀ (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1), Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.cayleyKlein a b h) ∈ LorentzGroup.Rotations 3"
theorem p11_rt_0 : p11_r_0 := @_root_.Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations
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
end Lorentz.SL2C
end
noncomputable section
namespace Lorentz.SL2C
open Matrix MatrixGroups Complex PauliMatrix
p11_prop p11_c_1 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_1 "∀ (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1), Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.cayleyKlein a b h) ∈ LorentzGroup.Rotations 3"
theorem p11_rt_1 : p11_r_1 := @_root_.Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations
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
end Lorentz.SL2C
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
p11_prop p11_c_2 "∀ (f : Space → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 f → Space.curl f = 0 → f = Space.grad fun x => ∫ (t : ℝ) in 0..1, inner ℝ (f (t • x)) (Space.basis.repr x)"
p11_prop p11_r_2 "∀ (f : Space → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 f → Space.curl f = 0 → f = Space.grad fun x => ∫ (t : ℝ) in 0..1, inner ℝ (f (t • x)) (Space.basis.repr x)"
theorem p11_rt_2 : p11_r_2 := @_root_.Space.eq_grad_integral_of_curl_zero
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
end Space
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
p11_prop p11_c_3 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_3 "∀ (f : Space → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 f → Space.curl f = 0 → f = Space.grad fun x => ∫ (t : ℝ) in 0..1, inner ℝ (f (t • x)) (Space.basis.repr x)"
theorem p11_rt_3 : p11_r_3 := @_root_.Space.eq_grad_integral_of_curl_zero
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
end Space
end
noncomputable section
namespace Module.Basis
open TensorProduct
p11_prop p11_c_4 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N), (TensorProduct.curry (b.coordPairing b')).IsPerfPair"
p11_prop p11_r_4 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N), (TensorProduct.curry (b.coordPairing b')).IsPerfPair"
theorem p11_rt_4 : p11_r_4 := @_root_.Module.Basis.isPerfPair_coordPairing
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
end Module.Basis
end
noncomputable section
namespace Module.Basis
open TensorProduct
p11_prop p11_c_5 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_5 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N), (TensorProduct.curry (b.coordPairing b')).IsPerfPair"
theorem p11_rt_5 : p11_r_5 := @_root_.Module.Basis.isPerfPair_coordPairing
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
end Module.Basis
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_6 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.spectrum = Set.univ"
p11_prop p11_r_6 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.spectrum = Set.univ"
theorem p11_rt_6 : p11_r_6 := @_root_.LinearPMap.spectrum_eq_univ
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
end LinearPMap
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_7 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_7 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.spectrum = Set.univ"
theorem p11_rt_7 : p11_r_7 := @_root_.LinearPMap.spectrum_eq_univ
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
end LinearPMap
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_8 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.uRow = 0"
p11_prop p11_r_8 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.uRow = 0"
theorem p11_rt_8 : p11_r_8 := @_root_.CKMMatrix.cRow_uRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_9 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_9 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.uRow = 0"
theorem p11_rt_9 : p11_r_9 := @_root_.CKMMatrix.cRow_uRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_10 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.tRow = 0"
p11_prop p11_r_10 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.tRow = 0"
theorem p11_rt_10 : p11_r_10 := @_root_.CKMMatrix.cRow_tRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_11 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_11 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.tRow = 0"
theorem p11_rt_11 : p11_r_11 := @_root_.CKMMatrix.cRow_tRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_12 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) 0 Λ G c t"
p11_prop p11_r_12 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) 0 Λ G c t"
theorem p11_rt_12 : p11_r_12 := @_root_.Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_13 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_13 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) 0 Λ G c t"
theorem p11_rt_13 : p11_r_13 := @_root_.Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_14 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {v : Fin d → E},\n  LinearIndependent ℝ v → Function.Injective (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position"
p11_prop p11_r_14 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {v : Fin d → E},\n  LinearIndependent ℝ v → Function.Injective (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position"
theorem p11_rt_14 : p11_r_14 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_15 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_15 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {v : Fin d → E},\n  LinearIndependent ℝ v → Function.Injective (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position"
theorem p11_rt_15 : p11_r_15 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
p11_prop p11_c_16 "∀ (f : Space→d[ℝ] ℝ), Space.distCurl (Space.distGrad f) = 0"
p11_prop p11_r_16 "∀ (f : Space→d[ℝ] ℝ), Space.distCurl (Space.distGrad f) = 0"
theorem p11_rt_16 : p11_r_16 := @_root_.Space.distCurl_distGrad_eq_zero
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
end Space
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
p11_prop p11_c_17 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_17 "∀ (f : Space→d[ℝ] ℝ), Space.distCurl (Space.distGrad f) = 0"
theorem p11_rt_17 : p11_r_17 := @_root_.Space.distCurl_distGrad_eq_zero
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
end Space
end
noncomputable section
namespace ACCSystemLinear.LinSols
p11_prop p11_c_18 "∀ {χ : ACCSystemLinear} (self : χ.LinSols) (i : Fin χ.numberLinear), (χ.linearACCs i) self.val = 0"
p11_prop p11_r_18 "∀ {χ : ACCSystemLinear} (self : χ.LinSols) (i : Fin χ.numberLinear), (χ.linearACCs i) self.val = 0"
theorem p11_rt_18 : p11_r_18 := @_root_.ACCSystemLinear.LinSols.linearSol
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
end ACCSystemLinear.LinSols
end
noncomputable section
namespace ACCSystemLinear.LinSols
p11_prop p11_c_19 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_19 "∀ {χ : ACCSystemLinear} (self : χ.LinSols) (i : Fin χ.numberLinear), (χ.linearACCs i) self.val = 0"
theorem p11_rt_19 : p11_r_19 := @_root_.ACCSystemLinear.LinSols.linearSol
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
end ACCSystemLinear.LinSols
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_20 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.cRow = 1"
p11_prop p11_r_20 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.cRow = 1"
theorem p11_rt_20 : p11_r_20 := @_root_.CKMMatrix.cRow_normalized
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_21 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_21 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.cRow = 1"
theorem p11_rt_21 : p11_r_21 := @_root_.CKMMatrix.cRow_normalized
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
end CKMMatrix
end
noncomputable section
namespace Cosmology.FLRW
open Real Time
p11_prop p11_c_22 "∀ {a₀ σ Λ : ℝ} (G : ℝ) (c : SpeedOfLight), 0 < Λ → ∀ (ha₀ : 0 < a₀), σ = 1 ∨ σ = -1 → (Cosmology.FLRW.deSitter a₀ σ Λ c ha₀).FriedmannSolution Cosmology.CosmicFluid.empty Λ G c"
p11_prop p11_r_22 "∀ {a₀ σ Λ : ℝ} (G : ℝ) (c : SpeedOfLight), 0 < Λ → ∀ (ha₀ : 0 < a₀), σ = 1 ∨ σ = -1 → (Cosmology.FLRW.deSitter a₀ σ Λ c ha₀).FriedmannSolution Cosmology.CosmicFluid.empty Λ G c"
theorem p11_rt_22 : p11_r_22 := @_root_.Cosmology.FLRW.friedmannSolution_deSitter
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
end Cosmology.FLRW
end
noncomputable section
namespace Cosmology.FLRW
open Real Time
p11_prop p11_c_23 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_23 "∀ {a₀ σ Λ : ℝ} (G : ℝ) (c : SpeedOfLight), 0 < Λ → ∀ (ha₀ : 0 < a₀), σ = 1 ∨ σ = -1 → (Cosmology.FLRW.deSitter a₀ σ Λ c ha₀).FriedmannSolution Cosmology.CosmicFluid.empty Λ G c"
theorem p11_rt_23 : p11_r_23 := @_root_.Cosmology.FLRW.friedmannSolution_deSitter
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
end Cosmology.FLRW
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_24 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight}, a₀ ≠ 0 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.hubbleConstant (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = σ * √(Λ / 3) * c.val"
p11_prop p11_r_24 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight}, a₀ ≠ 0 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.hubbleConstant (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = σ * √(Λ / 3) * c.val"
theorem p11_rt_24 : p11_r_24 := @_root_.Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_25 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_25 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight}, a₀ ≠ 0 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.hubbleConstant (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = σ * √(Λ / 3) * c.val"
theorem p11_rt_25 : p11_r_25 := @_root_.Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_26 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (M.massDistribution t).mass = M.mass"
p11_prop p11_r_26 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (M.massDistribution t).mass = M.mass"
theorem p11_rt_26 : p11_r_26 := @_root_.RigidBodyMotion.massDistribution_mass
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_27 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_27 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (M.massDistribution t).mass = M.mass"
theorem p11_rt_27 : p11_r_27 := @_root_.RigidBodyMotion.massDistribution_mass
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
end RigidBodyMotion
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_28 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.cRow = 0"
p11_prop p11_r_28 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.cRow = 0"
theorem p11_rt_28 : p11_r_28 := @_root_.CKMMatrix.uRow_cRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_29 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_29 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.cRow = 0"
theorem p11_rt_29 : p11_r_29 := @_root_.CKMMatrix.uRow_cRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_30 "∀ {d : ℕ} (M : RigidBodyMotion d) (c : Space d), (M.comTrajectory = fun x => c) → M.centerOfMassVelocity = 0"
p11_prop p11_r_30 "∀ {d : ℕ} (M : RigidBodyMotion d) (c : Space d), (M.comTrajectory = fun x => c) → M.centerOfMassVelocity = 0"
theorem p11_rt_30 : p11_r_30 := @_root_.RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_31 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_31 "∀ {d : ℕ} (M : RigidBodyMotion d) (c : Space d), (M.comTrajectory = fun x => c) → M.centerOfMassVelocity = 0"
theorem p11_rt_31 : p11_r_31 := @_root_.RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const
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
end RigidBodyMotion
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_32 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.uRow = 1"
p11_prop p11_r_32 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.uRow = 1"
theorem p11_rt_32 : p11_r_32 := @_root_.CKMMatrix.uRow_normalized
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_33 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_33 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.uRow = 1"
theorem p11_rt_33 : p11_r_33 := @_root_.CKMMatrix.uRow_normalized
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
end CKMMatrix
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_34 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), HasGradientAt (fun y => y.ofLp i) (EuclideanSpace.single i 1) x"
p11_prop p11_r_34 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), HasGradientAt (fun y => y.ofLp i) (EuclideanSpace.single i 1) x"
theorem p11_rt_34 : p11_r_34 := @_root_.hasGradientAt_coord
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
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_35 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_35 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), HasGradientAt (fun y => y.ofLp i) (EuclideanSpace.single i 1) x"
theorem p11_rt_35 : p11_r_35 := @_root_.hasGradientAt_coord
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
end
noncomputable section
namespace Space
open SchwartzMap NNReal Physlib
open MeasureTheory
open Distribution
p11_prop p11_c_36 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_36 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
theorem p11_rt_36 : p11_r_36 := @_root_.Space.oddNormIteratedLaplacianCoeff_ne_zero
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
end Space
end
noncomputable section
namespace Space
open SchwartzMap NNReal Physlib
open MeasureTheory
open Distribution
p11_prop p11_c_37 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_37 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
theorem p11_rt_37 : p11_r_37 := @_root_.Space.oddNormIteratedLaplacianCoeff_ne_zero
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
end Space
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_38 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.tRow = 0"
p11_prop p11_r_38 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.tRow = 0"
theorem p11_rt_38 : p11_r_38 := @_root_.CKMMatrix.uRow_tRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_39 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_39 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.tRow = 0"
theorem p11_rt_39 : p11_r_39 := @_root_.CKMMatrix.uRow_tRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace ClassicalMechanics.VisViva
p11_prop p11_c_40 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg ^ 2 = sys.G * sys.M / cfg.r"
p11_prop p11_r_40 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg ^ 2 = sys.G * sys.M / cfg.r"
theorem p11_rt_40 : p11_r_40 := @_root_.ClassicalMechanics.VisViva.speedCircular_sq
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
end ClassicalMechanics.VisViva
end
noncomputable section
namespace ClassicalMechanics.VisViva
p11_prop p11_c_41 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_41 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg ^ 2 = sys.G * sys.M / cfg.r"
theorem p11_rt_41 : p11_r_41 := @_root_.ClassicalMechanics.VisViva.speedCircular_sq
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
end ClassicalMechanics.VisViva
end
noncomputable section
namespace ACCSystem.Sols
p11_prop p11_c_42 "∀ {χ : ACCSystem} {S T : χ.Sols}, S.val = T.val → S = T"
p11_prop p11_r_42 "∀ {χ : ACCSystem} {S T : χ.Sols}, S.val = T.val → S = T"
theorem p11_rt_42 : p11_r_42 := @_root_.ACCSystem.Sols.ext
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
end ACCSystem.Sols
end
noncomputable section
namespace ACCSystem.Sols
p11_prop p11_c_43 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_43 "∀ {χ : ACCSystem} {S T : χ.Sols}, S.val = T.val → S = T"
theorem p11_rt_43 : p11_r_43 := @_root_.ACCSystem.Sols.ext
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
end ACCSystem.Sols
end
noncomputable section
namespace Space
open MeasureTheory Function
p11_prop p11_c_44 "∀ (d : ℕ) (ε : ℝˣ) (s : ℝ) (x : Space d), 0 < Space.normRegularizedPow d (↑ε) s x"
p11_prop p11_r_44 "∀ (d : ℕ) (ε : ℝˣ) (s : ℝ) (x : Space d), 0 < Space.normRegularizedPow d (↑ε) s x"
theorem p11_rt_44 : p11_r_44 := @_root_.Space.normRegularizedPow_pos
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
end Space
end
noncomputable section
namespace Space
open MeasureTheory Function
p11_prop p11_c_45 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_45 "∀ (d : ℕ) (ε : ℝˣ) (s : ℝ) (x : Space d), 0 < Space.normRegularizedPow d (↑ε) s x"
theorem p11_rt_45 : p11_r_45 := @_root_.Space.normRegularizedPow_pos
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
end Space
end
noncomputable section
namespace ACCSystemQuad.QuadSols
p11_prop p11_c_46 "∀ {χ : ACCSystemQuad} (self : χ.QuadSols) (i : Fin χ.numberQuadratic), (χ.quadraticACCs i) self.val = 0"
p11_prop p11_r_46 "∀ {χ : ACCSystemQuad} (self : χ.QuadSols) (i : Fin χ.numberQuadratic), (χ.quadraticACCs i) self.val = 0"
theorem p11_rt_46 : p11_r_46 := @_root_.ACCSystemQuad.QuadSols.quadSol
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
end ACCSystemQuad.QuadSols
end
noncomputable section
namespace ACCSystemQuad.QuadSols
p11_prop p11_c_47 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_47 "∀ {χ : ACCSystemQuad} (self : χ.QuadSols) (i : Fin χ.numberQuadratic), (χ.quadraticACCs i) self.val = 0"
theorem p11_rt_47 : p11_r_47 := @_root_.ACCSystemQuad.QuadSols.quadSol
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
end ACCSystemQuad.QuadSols
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_48 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] (v : Fin d → E) (x : (Physlib.CondensedMatter.Crystal.bravais d).Site),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position x = ∑ j, x.cell j • v j"
p11_prop p11_r_48 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] (v : Fin d → E) (x : (Physlib.CondensedMatter.Crystal.bravais d).Site),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position x = ∑ j, x.cell j • v j"
theorem p11_rt_48 : p11_r_48 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_49 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_49 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] (v : Fin d → E) (x : (Physlib.CondensedMatter.Crystal.bravais d).Site),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position x = ∑ j, x.cell j • v j"
theorem p11_rt_49 : p11_r_49 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_50 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.decelerationParameter (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = -1"
p11_prop p11_r_50 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.decelerationParameter (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = -1"
theorem p11_rt_50 : p11_r_50 := @_root_.Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_51 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_51 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.decelerationParameter (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = -1"
theorem p11_rt_51 : p11_r_51 := @_root_.Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_52 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.tRow = 1"
p11_prop p11_r_52 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.tRow = 1"
theorem p11_rt_52 : p11_r_52 := @_root_.CKMMatrix.tRow_normalized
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_53 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_53 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.tRow = 1"
theorem p11_rt_53 : p11_r_53 := @_root_.CKMMatrix.tRow_normalized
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
end CKMMatrix
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_54 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : Fin d → E),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).IsSpaceFilling ↔ Submodule.span ℝ (Set.range v) = ⊤"
p11_prop p11_r_54 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : Fin d → E),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).IsSpaceFilling ↔ Submodule.span ℝ (Set.range v) = ⊤"
theorem p11_rt_54 : p11_r_54 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_55 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_55 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : Fin d → E),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).IsSpaceFilling ↔ Submodule.span ℝ (Set.range v) = ⊤"
theorem p11_rt_55 : p11_r_55 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_56 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.resolventSet = ∅"
p11_prop p11_r_56 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.resolventSet = ∅"
theorem p11_rt_56 : p11_r_56 := @_root_.LinearPMap.resolventSet_eq_empty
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
end LinearPMap
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_57 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_57 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.resolventSet = ∅"
theorem p11_rt_57 : p11_r_57 := @_root_.LinearPMap.resolventSet_eq_empty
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
end LinearPMap
end
noncomputable section
namespace ACCSystem.Hom
p11_prop p11_c_58 "∀ {χ η : ACCSystem} (self : χ.Hom η), ⇑self.charges ∘ ⇑χ.solsIncl = ⇑η.solsIncl ∘ self.anomalyFree"
p11_prop p11_r_58 "∀ {χ η : ACCSystem} (self : χ.Hom η), ⇑self.charges ∘ ⇑χ.solsIncl = ⇑η.solsIncl ∘ self.anomalyFree"
theorem p11_rt_58 : p11_r_58 := @_root_.ACCSystem.Hom.commute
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
end ACCSystem.Hom
end
noncomputable section
namespace ACCSystem.Hom
p11_prop p11_c_59 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_59 "∀ {χ η : ACCSystem} (self : χ.Hom η), ⇑self.charges ∘ ⇑χ.solsIncl = ⇑η.solsIncl ∘ self.anomalyFree"
theorem p11_rt_59 : p11_r_59 := @_root_.ACCSystem.Hom.commute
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
end ACCSystem.Hom
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_60 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (R : ↥(Matrix.specialOrthogonalGroup (Fin d) ℝ)), (M.orientation = fun x => R) → M.velocity y = M.centerOfMassVelocity"
p11_prop p11_r_60 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (R : ↥(Matrix.specialOrthogonalGroup (Fin d) ℝ)), (M.orientation = fun x => R) → M.velocity y = M.centerOfMassVelocity"
theorem p11_rt_60 : p11_r_60 := @_root_.RigidBodyMotion.velocity_of_orientation_const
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_61 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_61 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (R : ↥(Matrix.specialOrthogonalGroup (Fin d) ℝ)), (M.orientation = fun x => R) → M.velocity y = M.centerOfMassVelocity"
theorem p11_rt_61 : p11_r_61 := @_root_.RigidBodyMotion.velocity_of_orientation_const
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
end RigidBodyMotion
end
noncomputable section
open Matrix Complex
p11_prop p11_c_62 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_62 "(diagPhase fun x => 0) = 1"
theorem p11_rt_62 : p11_r_62 := @_root_.diagPhase_zero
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
end
noncomputable section
open Matrix Complex
p11_prop p11_c_63 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_63 "(diagPhase fun x => 0) = 1"
theorem p11_rt_63 : p11_r_63 := @_root_.diagPhase_zero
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
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_64 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.cRow = 0"
p11_prop p11_r_64 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.cRow = 0"
theorem p11_rt_64 : p11_r_64 := @_root_.CKMMatrix.tRow_cRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_65 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_65 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.cRow = 0"
theorem p11_rt_65 : p11_r_65 := @_root_.CKMMatrix.tRow_cRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_66 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), (SULieAlgebra.toMatrixℂ A).trace = 0"
p11_prop p11_r_66 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), (SULieAlgebra.toMatrixℂ A).trace = 0"
theorem p11_rt_66 : p11_r_66 := @_root_.SULieAlgebra.trace_toMatrixℂ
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
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_67 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_67 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), (SULieAlgebra.toMatrixℂ A).trace = 0"
theorem p11_rt_67 : p11_r_67 := @_root_.SULieAlgebra.trace_toMatrixℂ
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
namespace FluidDynamics.FluidFlow
open Space
open Time
p11_prop p11_c_68 "∀ (d : ℕ) (fluid : FluidDynamics.FluidFlow d), FluidDynamics.FluidFlow.SmoothContinuityEquation d fluid → FluidDynamics.FluidFlow.ClassicalContinuityEquation d fluid"
p11_prop p11_r_68 "∀ (d : ℕ) (fluid : FluidDynamics.FluidFlow d), FluidDynamics.FluidFlow.SmoothContinuityEquation d fluid → FluidDynamics.FluidFlow.ClassicalContinuityEquation d fluid"
theorem p11_rt_68 : p11_r_68 := @_root_.FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation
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
end FluidDynamics.FluidFlow
end
noncomputable section
namespace FluidDynamics.FluidFlow
open Space
open Time
p11_prop p11_c_69 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_69 "∀ (d : ℕ) (fluid : FluidDynamics.FluidFlow d), FluidDynamics.FluidFlow.SmoothContinuityEquation d fluid → FluidDynamics.FluidFlow.ClassicalContinuityEquation d fluid"
theorem p11_rt_69 : p11_r_69 := @_root_.FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation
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
end FluidDynamics.FluidFlow
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_70 "∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}, (∀ (x : SULieAlgebra n ℂ), Commute M ↑x) → ∀ (N : Matrix (Fin n) (Fin n) ℂ), Commute M N"
p11_prop p11_r_70 "∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}, (∀ (x : SULieAlgebra n ℂ), Commute M ↑x) → ∀ (N : Matrix (Fin n) (Fin n) ℂ), Commute M N"
theorem p11_rt_70 : p11_r_70 := @_root_.SULieAlgebra.commute_of_forall_commute_val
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_71 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_71 "∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}, (∀ (x : SULieAlgebra n ℂ), Commute M ↑x) → ∀ (N : Matrix (Fin n) (Fin n) ℂ), Commute M N"
theorem p11_rt_71 : p11_r_71 := @_root_.SULieAlgebra.commute_of_forall_commute_val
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
end SULieAlgebra
end
noncomputable section
namespace LinearPMap.IsClosed
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_72 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, T.IsClosed → T.resolventSet = T.regularityDomain ∩ T.defectNumber ⁻¹' {0}"
p11_prop p11_r_72 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, T.IsClosed → T.resolventSet = T.regularityDomain ∩ T.defectNumber ⁻¹' {0}"
theorem p11_rt_72 : p11_r_72 := @_root_.LinearPMap.IsClosed.resolventSet_eq'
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
end LinearPMap.IsClosed
end
noncomputable section
namespace LinearPMap.IsClosed
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_73 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_73 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, T.IsClosed → T.resolventSet = T.regularityDomain ∩ T.defectNumber ⁻¹' {0}"
theorem p11_rt_73 : p11_r_73 := @_root_.LinearPMap.IsClosed.resolventSet_eq'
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
end LinearPMap.IsClosed
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_74 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.uRow = 0"
p11_prop p11_r_74 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.uRow = 0"
theorem p11_rt_74 : p11_r_74 := @_root_.CKMMatrix.tRow_uRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_75 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_75 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.uRow = 0"
theorem p11_rt_75 : p11_r_75 := @_root_.CKMMatrix.tRow_uRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_76 "∀ (V : CKMMatrix), LinearIndependent ℂ V.rows"
p11_prop p11_r_76 "∀ (V : CKMMatrix), LinearIndependent ℂ V.rows"
theorem p11_rt_76 : p11_r_76 := @_root_.CKMMatrix.rows_linearly_independent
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_77 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_77 "∀ (V : CKMMatrix), LinearIndependent ℂ V.rows"
theorem p11_rt_77 : p11_r_77 := @_root_.CKMMatrix.rows_linearly_independent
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
end CKMMatrix
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_78 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ} {c : ℝ}, T.IsLowerBound z c → Metric.ball z c ⊆ T.regularityDomain"
p11_prop p11_r_78 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ} {c : ℝ}, T.IsLowerBound z c → Metric.ball z c ⊆ T.regularityDomain"
theorem p11_rt_78 : p11_r_78 := @_root_.LinearPMap.ball_subset_regularityDomain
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
end LinearPMap
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_79 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_79 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ} {c : ℝ}, T.IsLowerBound z c → Metric.ball z c ⊆ T.regularityDomain"
theorem p11_rt_79 : p11_r_79 := @_root_.LinearPMap.ball_subset_regularityDomain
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
end LinearPMap
end
run_cmd Lean.logInfo "P11_BATCH_COMPLETE"
