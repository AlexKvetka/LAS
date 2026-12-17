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
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_0 "∀ (centerOfMass : ℝ → ℝ)\n    (hstationary : ∀ t, centerOfMass t = centerOfMass 0) (t : ℝ), deriv centerOfMass t = 0"
p11_prop p11_r_0 "∀ {d : ℕ} (M : RigidBodyMotion d) (c : Space d), (M.comTrajectory = fun x => c) → M.centerOfMassVelocity = 0"
theorem p11_rt_0 : p11_r_0 := @_root_.RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_1 "∀ {P V : Type*} [AddGroup V]\n    (centerVelocity : V) (rotationalVelocity : P → V)\n    (pointVelocity : P → V)\n    (hvelocity : ∀ p, pointVelocity p = centerVelocity + rotationalVelocity p)\n    (hpureTranslation : ∀ p, rotationalVelocity p = 0) (p : P), pointVelocity p = centerVelocity"
p11_prop p11_r_1 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (R : ↥(Matrix.specialOrthogonalGroup (Fin d) ℝ)), (M.orientation = fun x => R) → M.velocity y = M.centerOfMassVelocity"
theorem p11_rt_1 : p11_r_1 := @_root_.RigidBodyMotion.velocity_of_orientation_const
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
end RigidBodyMotion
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
p11_prop p11_c_3 "∀ {X : Type*} [MetricSpace X]\n    (regularityDomain : Set X) (x : X) (lowerBound radius : ℝ)\n    (hcontrol : 0 < radius ∧ radius ≤ lowerBound)\n    (hregular : ∀ y, dist y x < radius → y ∈ regularityDomain), Metric.ball x radius ⊆ regularityDomain"
p11_prop p11_r_3 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ} {c : ℝ}, T.IsLowerBound z c → Metric.ball z c ⊆ T.regularityDomain"
theorem p11_rt_3 : p11_r_3 := @_root_.LinearPMap.ball_subset_regularityDomain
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
end LinearPMap
end
noncomputable section
namespace Space
open SchwartzMap NNReal Physlib
open MeasureTheory
open Distribution
p11_prop p11_c_4 "∀ (n : ℕ), (∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1)) ≠ 0"
p11_prop p11_r_4 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
theorem p11_rt_4 : p11_r_4 := @_root_.Space.oddNormIteratedLaplacianCoeff_ne_zero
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
end Space
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
p11_prop p11_c_5 "∀ (secondDerivative : Fin 3 → Fin 3 → ℝ)\n    (hcommute : ∀ i j, secondDerivative i j = secondDerivative j i), curlOfGradient secondDerivative = (0, 0, 0)"
p11_prop p11_r_5 "∀ (f : Space→d[ℝ] ℝ), Space.distCurl (Space.distGrad f) = 0"
theorem p11_rt_5 : p11_r_5 := @_root_.Space.distCurl_distGrad_eq_zero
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
end Space
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_6 "∀ {P : Type*} [Fintype P]\n    (mass : P → ℝ) (motion : ℝ → Equiv.Perm P) (t : ℝ), (∑ p : P, mass ((motion t) p)) = ∑ p : P, mass p"
p11_prop p11_r_6 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (M.massDistribution t).mass = M.mass"
theorem p11_rt_6 : p11_r_6 := @_root_.RigidBodyMotion.massDistribution_mass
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
end RigidBodyMotion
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
p11_prop p11_c_7 "∀ {Operator : Type*}\n    (closed : Operator → Prop) (resolvent : Operator → Set ℂ)\n    (spectrum : Operator → Set ℂ)\n    (hspectrum : ∀ T z, z ∈ spectrum T ↔ z ∉ resolvent T)\n    (hresolvent_closed : ∀ T z, z ∈ resolvent T → closed T)\n    (T : Operator) (hnotClosed : ¬ closed T), spectrum T = Set.univ"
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
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_8 "∀ {A B : Type*}\n    (underlyingMatrix : A → B) (trace : B → ℂ)\n    (complexification : A → Prop)\n    (htraceless : ∀ x, complexification x → trace (underlyingMatrix x) = 0)\n    (x : A) (hx : complexification x), trace (underlyingMatrix x) = 0"
p11_prop p11_r_8 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), (SULieAlgebra.toMatrixℂ A).trace = 0"
theorem p11_rt_8 : p11_r_8 := @_root_.SULieAlgebra.trace_toMatrixℂ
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
end SULieAlgebra
end
noncomputable section
namespace Module.Basis
open TensorProduct
p11_prop p11_c_9 "∀ {I : Type*} [DecidableEq I]\n    (pairing : I → I → ℤ)\n    (hcoordinate : ∀ i j, pairing i j = if i = j then 1 else 0)\n    (i : I), ∃! j : I, pairing i j = 1"
p11_prop p11_r_9 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N), (TensorProduct.curry (b.coordPairing b')).IsPerfPair"
theorem p11_rt_9 : p11_r_9 := @_root_.Module.Basis.isPerfPair_coordPairing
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
end Module.Basis
end
noncomputable section
namespace HasGradientAt
open InnerProductSpace
p11_prop p11_c_10 "∀ (f g : ℝ → ℝ) (x f' g' : ℝ)\n    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x), deriv (fun t => f t * g t) x = f' * g x + f x * g'"
p11_prop p11_r_10 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y * g y) (f x • g' + g x • f') x"
theorem p11_rt_10 : p11_r_10 := @_root_.HasGradientAt.mul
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
end HasGradientAt
end
noncomputable section
namespace Space
open MeasureTheory Function
p11_prop p11_c_11 "∀ (x ε : ℝ) (n : ℕ) (hn : 0 < n)\n    (hε : ε ≠ 0), 0 < (x ^ 2 + ε ^ 2) ^ n"
p11_prop p11_r_11 "∀ (d : ℕ) (ε : ℝˣ) (s : ℝ) (x : Space d), 0 < Space.normRegularizedPow d (↑ε) s x"
theorem p11_rt_11 : p11_r_11 := @_root_.Space.normRegularizedPow_pos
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
end Space
end
noncomputable section
namespace ClassicalMechanics.VisViva
p11_prop p11_c_12 "∀ (G M r v : ℝ) (hr : r ≠ 0)\n    (hcentripetal : v ^ 2 * r = G * M), v ^ 2 = G * M / r"
p11_prop p11_r_12 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg ^ 2 = sys.G * sys.M / cfg.r"
theorem p11_rt_12 : p11_r_12 := @_root_.ClassicalMechanics.VisViva.speedCircular_sq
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
end ClassicalMechanics.VisViva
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
p11_prop p11_c_13 "∀ {Operator : Type*}\n    (closed : Operator → Prop) (resolvent : Operator → Set ℂ)\n    (hresolvent_closed : ∀ T z, z ∈ resolvent T → closed T)\n    (T : Operator) (hnotClosed : ¬ closed T), resolvent T = ∅"
p11_prop p11_r_13 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.resolventSet = ∅"
theorem p11_rt_13 : p11_r_13 := @_root_.LinearPMap.resolventSet_eq_empty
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
end LinearPMap
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_15 "∀ {I : Type*} [Fintype I]\n    (CKM : Fin 3 → I → ℂ)\n    (hunitaryRows : ∀ i k : Fin 3,\n      (∑ j : I, CKM i j * star (CKM k j)) = if i = k then 1 else 0), (∑ j : I, CKM 2 j * star (CKM 0 j)) = 0"
p11_prop p11_r_15 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.uRow = 0"
theorem p11_rt_15 : p11_r_15 := @_root_.CKMMatrix.tRow_uRow_orthog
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
end CKMMatrix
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
p11_prop p11_c_16 "∀ {Operator : Type*}\n    (closed : Operator → Prop) (resolvent regular : Operator → Set ℂ)\n    (defectNumber : Operator → ℂ → ℕ)\n    (hcharacterization : ∀ T z, closed T →\n      (z ∈ resolvent T ↔ z ∈ regular T ∧ defectNumber T z = 0))\n    (T : Operator) (hclosed : closed T), resolvent T = {z | z ∈ regular T ∧ defectNumber T z = 0}"
p11_prop p11_r_16 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, T.IsClosed → T.resolventSet = T.regularityDomain ∩ T.defectNumber ⁻¹' {0}"
theorem p11_rt_16 : p11_r_16 := @_root_.LinearPMap.IsClosed.resolventSet_eq'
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
end LinearPMap.IsClosed
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_17 "∀ (Λ H : ℝ) (a : ℝ → ℝ) (t : ℝ)\n    (hΛ : 0 < Λ) (hH : H ^ 2 = Λ / 3)\n    (hdeSitter : deriv a t = H * a t), (deriv a t) ^ 2 = (Λ / 3) * (a t) ^ 2"
p11_prop p11_r_17 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) 0 Λ G c t"
theorem p11_rt_17 : p11_r_17 := @_root_.Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_18 "∀ {V : Type*} [NormedAddGroup V]\n    (centered : V), ‖centered‖ = 0 ↔ centered = 0"
p11_prop p11_r_18 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.standardDeviation ψ = 0 ↔ T.centered ψ = 0"
theorem p11_rt_18 : p11_r_18 := @_root_.LinearPMap.standardDeviation_eq_zero_iff_centered_eq_zero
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
end LinearPMap
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_20 "∀ {I : Type*} [Fintype I]\n    (row : I → I → ℂ)\n    (horthonormal : ∀ i k : I,\n      (∑ j : I, row i j * star (row k j)) = if i = k then 1 else 0)\n    (coeff : I → ℂ)\n    (hcombination : ∀ j : I, (∑ i : I, coeff i * row i j) = 0), ∀ k : I, coeff k = 0"
p11_prop p11_r_20 "∀ (V : CKMMatrix), LinearIndependent ℂ V.rows"
theorem p11_rt_20 : p11_r_20 := @_root_.CKMMatrix.rows_linearly_independent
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
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_21 "∀ (n : ℕ) (suRealDim complexificationDim : ℕ)\n    (hreal : suRealDim = n ^ 2 - 1)\n    (hcomplex : complexificationDim = suRealDim), suRealDim = n ^ 2 - 1 ∧ complexificationDim = n ^ 2 - 1"
p11_prop p11_r_21 "∀ {n : ℕ}, Module.finrank ℝ (SULieAlgebra n ℂ) = n ^ 2 - 1"
theorem p11_rt_21 : p11_r_21 := @_root_.SULieAlgebra.finrank_eq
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
end SULieAlgebra
end
noncomputable section
namespace SM.SMNoGrav.One
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_22 "∀ {Solution : Type*} (oneFamilyACC gravitationalACC : Solution → Prop)\n    (h : ∀ s, oneFamilyACC s → gravitationalACC s)\n    (s : Solution) (hs : oneFamilyACC s), gravitationalACC s"
p11_prop p11_r_22 "∀ {S : (SM.SMNoGrav 1).Sols}, SMACCs.accGrav S.val = 0"
theorem p11_rt_22 : p11_r_22 := @_root_.SM.SMNoGrav.One.accGravSatisfied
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
end SM.SMNoGrav.One
end
noncomputable section
namespace Lorentz.SL2C
open Matrix MatrixGroups Complex PauliMatrix
p11_prop p11_c_23 "∀ {CayleyKlein Rotation : Type*} (image : CayleyKlein → Rotation)\n    (isRotation : Rotation → Prop)\n    (h : ∀ c, isRotation (image c)) (c : CayleyKlein), isRotation (image c)"
p11_prop p11_r_23 "∀ (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1), Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.cayleyKlein a b h) ∈ LorentzGroup.Rotations 3"
theorem p11_rt_23 : p11_r_23 := @_root_.Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations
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
end Lorentz.SL2C
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_24 "∀ (σ Λ c : ℝ) (H : ℝ → ℝ)\n    (hdeSitter : ∀ t, H t = σ * Real.sqrt (Λ / 3) * c), ∀ t, H t = σ * Real.sqrt (Λ / 3) * c"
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
namespace LinearPMap.IsClosable
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
p11_prop p11_c_25 "∀ {Ω : Type*} (sameComponent : Ω → Ω → Prop)\n    (defect : Ω → ℤ)\n    (hlocal : ∀ x y, sameComponent x y → defect x = defect y), ∀ x y, sameComponent x y → defect x = defect y"
p11_prop p11_r_25 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H},\n  T.IsClosable → ∀ {z₁ z₂ : ℂ}, z₂ ∈ connectedComponentIn T.regularityDomain z₁ → T.defectNumber z₁ = T.defectNumber z₂"
theorem p11_rt_25 : p11_r_25 := @_root_.LinearPMap.IsClosable.defectNumber_const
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
end LinearPMap.IsClosable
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
p11_prop p11_c_26 "∀ (T : E →L[ℂ] E) (z : ℂ), IsRegularPoint T z ↔\n      HasBoundedInverse (T - z • ContinuousLinearMap.id ℂ E)"
p11_prop p11_r_26 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ}, z ∈ T.regularityDomain ↔ (T - z • 1).toFun.ker = ⊥ ∧ Continuous ↑(T.resolvent z)"
theorem p11_rt_26 : p11_r_26 := @_root_.LinearPMap.mem_regularityDomain_iff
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
end LinearPMap
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_27 "∀ (Vcd Vcs Vcb : ℂ)\n    (hunitary : ‖Vcd‖ ^ 2 + ‖Vcs‖ ^ 2 + ‖Vcb‖ ^ 2 = 1), ‖Vcd‖ ^ 2 + ‖Vcs‖ ^ 2 + ‖Vcb‖ ^ 2 = 1"
p11_prop p11_r_27 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.cRow = 1"
theorem p11_rt_27 : p11_r_27 := @_root_.CKMMatrix.cRow_normalized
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
end CKMMatrix
end
noncomputable section
namespace Cosmology.FLRW
open Real Time
p11_prop p11_c_28 "∀ (Λ c σ : ℝ) (hΛ : 0 < Λ) (hσ : σ = 1 ∨ σ = -1)\n    (hsqrt : (Real.sqrt (Λ / 3)) ^ 2 = Λ / 3), EmptyFluidFriedmann (σ * Real.sqrt (Λ / 3) * c) Λ c"
p11_prop p11_r_28 "∀ {a₀ σ Λ : ℝ} (G : ℝ) (c : SpeedOfLight), 0 < Λ → ∀ (ha₀ : 0 < a₀), σ = 1 ∨ σ = -1 → (Cosmology.FLRW.deSitter a₀ σ Λ c ha₀).FriedmannSolution Cosmology.CosmicFluid.empty Λ G c"
theorem p11_rt_28 : p11_r_28 := @_root_.Cosmology.FLRW.friedmannSolution_deSitter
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
end Cosmology.FLRW
end
noncomputable section
namespace UnitaryOneParameterGroup
p11_prop p11_c_29 "∀ {H : Type*} (generator : H) (SelfAdjoint : H → Prop)\n    (stone : SelfAdjoint generator), SelfAdjoint generator"
p11_prop p11_r_29 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (U : UnitaryOneParameterGroup H), IsSelfAdjoint U.generator"
theorem p11_rt_29 : p11_r_29 := @_root_.UnitaryOneParameterGroup.generator_isSelfAdjoint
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
end UnitaryOneParameterGroup
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_30 "∀ (a aPrime aSecond : ℝ)\n    (hPrime : aPrime ≠ 0)\n    (hdeSitter : a * aSecond = aPrime ^ 2), DecelerationParameter a aPrime aSecond = -1"
p11_prop p11_r_30 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.decelerationParameter (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = -1"
theorem p11_rt_30 : p11_r_30 := @_root_.Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_31 "∀ (gradient : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ))\n    (hconstant : ∀ c : ℝ, gradient (fun _ => c) = 0)\n    (f : ℝ → ℝ) (c : ℝ), gradient (fun x => f x + c) = gradient f"
p11_prop p11_r_31 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} (c : ℝ) (x : F), gradient (fun y => f y + c) x = gradient f x"
theorem p11_rt_31 : p11_r_31 := @_root_.gradient_add_const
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
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_32 "∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]\n    (A : H →L[ℂ] H) (ψ : H) (μ : ℂ) (hnorm : ‖ψ‖ = 1), ‖A ψ - μ • ψ‖ = 0 ↔ A ψ = μ • ψ"
p11_prop p11_r_32 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), ‖↑ψ‖ = 1 → (T.standardDeviation ψ = 0 ↔ T.IsEigenvector ψ ↑(T.expectedValue ψ))"
theorem p11_rt_32 : p11_r_32 := @_root_.LinearPMap.standardDeviation_eq_zero_iff_isEigenvector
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
end LinearPMap
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_33 "∀ (Vud Vus Vub Vcd Vcs Vcb : ℂ)\n    (hunitary : Vud * star Vcd + Vus * star Vcs + Vub * star Vcb = 0), Vud * star Vcd + Vus * star Vcs + Vub * star Vcb = 0"
p11_prop p11_r_33 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.cRow = 0"
theorem p11_rt_33 : p11_r_33 := @_root_.CKMMatrix.uRow_cRow_orthog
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
p11_prop p11_c_34 "∀ (gradient : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ))\n    (f g : ℝ → ℝ), gradient (f + g) = gradient f + gradient g"
p11_prop p11_r_34 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {x : F},\n  DifferentiableAt ℝ f x → DifferentiableAt ℝ g x → gradient (fun y => f y + g y) x = gradient f x + gradient g x"
theorem p11_rt_34 : p11_r_34 := @_root_.gradient_add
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
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_35 "∀ {Element MatrixType : Type*}\n    (matrix : Element → MatrixType) (trace : MatrixType → ℂ)\n    (himage : ∀ M, (∃ x, matrix x = M) ↔ trace M = 0), ∀ M, (∃ x, matrix x = M) ↔ trace M = 0"
p11_prop p11_r_35 "∀ {n : ℕ}, SULieAlgebra.toMatrixℂ.range = (Matrix.traceLinearMap (Fin n) ℂ ℂ).ker"
theorem p11_rt_35 : p11_r_35 := @_root_.SULieAlgebra.range_toMatrixℂ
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
namespace HasGradientAt
open InnerProductSpace
p11_prop p11_c_36 "∀ (gradient : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ))\n    (f g : ℝ → ℝ), gradient (f - g) = gradient f - gradient g"
p11_prop p11_r_36 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y - g y) (f' - g') x"
theorem p11_rt_36 : p11_r_36 := @_root_.HasGradientAt.sub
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
end HasGradientAt
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_37 "∀ (gradient : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ))\n    (c : ℝ) (f : ℝ → ℝ), gradient (c • f) = c • gradient f"
p11_prop p11_r_37 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {x : F} (c : ℝ),\n  DifferentiableAt ℝ f x → gradient (fun y => c * f y) x = c • gradient f x"
theorem p11_rt_37 : p11_r_37 := @_root_.gradient_const_mul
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
end
noncomputable section
namespace ClassicalMechanics.VisViva
p11_prop p11_c_38 "∀ (radius angularRate : ℝ) (hpositive : 0 ≤ angularRate), radius * |angularRate| = radius * angularRate"
p11_prop p11_r_38 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg = cfg.r * √(sys.G * sys.M / cfg.r ^ 3)"
theorem p11_rt_38 : p11_r_38 := @_root_.ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate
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
end ClassicalMechanics.VisViva
end
noncomputable section
namespace ACCSystemLinear.LinSols
p11_prop p11_c_39 "∀ {Solution Charge : Type*} (charge : Solution → Charge)\n    (hinjective : Function.Injective charge) (s₁ s₂ : Solution)\n    (hcharge : charge s₁ = charge s₂), s₁ = s₂"
p11_prop p11_r_39 "∀ {χ : ACCSystemLinear} {S T : χ.LinSols}, S.val = T.val → S = T"
theorem p11_rt_39 : p11_r_39 := @_root_.ACCSystemLinear.LinSols.ext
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
end ACCSystemLinear.LinSols
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_40 "∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]\n    (gradientNorm : E → E)\n    (hgradient : ∀ x : E, x ≠ 0 → gradientNorm x = ‖x‖⁻¹ • x)\n    (x : E) (hx : x ≠ 0), gradientNorm x = ‖x‖⁻¹ • x"
p11_prop p11_r_40 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {x : F}, x ≠ 0 → HasGradientAt (fun y => ‖y‖) (‖x‖⁻¹ • x) x"
theorem p11_rt_40 : p11_r_40 := @_root_.hasGradientAt_norm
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
end
noncomputable section
namespace ACCSystem.Hom
p11_prop p11_c_41 "∀ {A B C D : Type*} (i : A → B) (j : C → D)\n    (f : A → C) (g : B → D), (g ∘ i = j ∘ f) ↔ ∀ x : A, g (i x) = j (f x)"
p11_prop p11_r_41 "∀ {χ η : ACCSystem} (self : χ.Hom η), ⇑self.charges ∘ ⇑χ.solsIncl = ⇑η.solsIncl ∘ self.anomalyFree"
theorem p11_rt_41 : p11_r_41 := @_root_.ACCSystem.Hom.commute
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
end ACCSystem.Hom
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_42 "∀ {n : ℕ} (i : Fin n) (v : Fin n → ℝ), ∑ j, coordinateGradient i j * v j = v i"
p11_prop p11_r_42 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), gradient (fun y => y.ofLp i) x = EuclideanSpace.single i 1"
theorem p11_rt_42 : p11_r_42 := @_root_.gradient_coord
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
end
noncomputable section
namespace HasGradientAt
open InnerProductSpace
p11_prop p11_c_43 "∀ {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}\n    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x), HasFDerivAt (fun y => f y + g y) (f' + g') x"
p11_prop p11_r_43 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y + g y) (f' + g') x"
theorem p11_rt_43 : p11_r_43 := @_root_.HasGradientAt.add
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
end HasGradientAt
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_44 "∀ {n : ℕ} (x : Fin n → ℝ), variance x = 0 ↔ centered x = 0"
p11_prop p11_r_44 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.variance ψ = 0 ↔ T.centered ψ = 0"
theorem p11_rt_44 : p11_r_44 := @_root_.LinearPMap.variance_eq_zero_iff_centered_eq_zero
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
end LinearPMap
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_46 "∀ (S : Submodule ℂ V)\n    (hspan : Submodule.span ℂ (Set.range offDiagonal ∪ Set.range diagonalDifference) = ⊤)\n    (hoff : ∀ i, offDiagonal i ∈ S)\n    (hdiag : ∀ i, diagonalDifference i ∈ S), S = ⊤"
p11_prop p11_r_46 "∀ {n : ℕ} {W : Submodule ℂ (SULieAlgebra.Complexification n)}, (∀ (p q : Fin n) (h : p ≠ q), SULieAlgebra.singleℂ p q h ∈ W) → (∀ (p q : Fin n), SULieAlgebra.diagDiffℂ p q ∈ W) → W = ⊤"
theorem p11_rt_46 : p11_r_46 := @_root_.SULieAlgebra.submodule_eq_top_of_singleℂ_mem_of_diagDiffℂ_mem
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
end SULieAlgebra
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_47 "∀ (hunit : ∀ i j : Fin 3, ∑ d, V i d * star (V j d) = if i = j then 1 else 0), ∑ d, V 0 d * star (V 2 d) = 0"
p11_prop p11_r_47 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.tRow = 0"
theorem p11_rt_47 : p11_r_47 := @_root_.CKMMatrix.uRow_tRow_orthog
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
end CKMMatrix
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_48 "∀ {n : ℕ} (i : Fin n) (v : Fin n → ℝ), ∑ j, coordinateGradient i j * v j = v i"
p11_prop p11_r_48 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), HasGradientAt (fun y => y.ofLp i) (EuclideanSpace.single i 1) x"
theorem p11_rt_48 : p11_r_48 := @_root_.hasGradientAt_coord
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
end
noncomputable section
namespace Tensor.Color
p11_prop p11_c_50 "∀ (c : Color), c.dual.dual = c"
p11_prop p11_r_50 "∀ {K : Type} (c : Tensor.Color K), c.dual.dual = c"
theorem p11_rt_50 : p11_r_50 := @_root_.Tensor.Color.dual_dual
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
end Tensor.Color
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_51 "∀ (hunit : ∀ i j : Fin 3, ∑ d, V i d * star (V j d) = if i = j then 1 else 0), ∑ d, V 0 d * star (V 0 d) = 1"
p11_prop p11_r_51 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.uRow = 1"
theorem p11_rt_51 : p11_r_51 := @_root_.CKMMatrix.uRow_normalized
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
end CKMMatrix
end
noncomputable section
open Matrix Complex
p11_prop p11_c_53 "∀ {n : Type*} [Fintype n] [DecidableEq n], phaseMatrix (fun _ : n => 0) = 1"
p11_prop p11_r_53 "(diagPhase fun x => 0) = 1"
theorem p11_rt_53 : p11_r_53 := @_root_.diagPhase_zero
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
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_54 "∀ (T : E →ₗ[ℝ] E) (ψ : E)\n    (hunit : inner ψ ψ = (1 : ℝ))\n    (hsymm : inner (T ψ) ψ = inner ψ (T ψ)), inner (T ψ - (inner ψ (T ψ)) • ψ) ψ = 0"
p11_prop p11_r_54 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H), T.IsSymmetric → ∀ (ψ : ↥T.domain), ‖↑ψ‖ = 1 → inner ℂ (↑ψ) (T.centered ψ) = 0"
theorem p11_rt_54 : p11_r_54 := @_root_.LinearPMap.inner_state_centered_eq_zero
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
end LinearPMap
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_55 "∀ (hlin : LinearIndependent ℝ primitive)\n    (a b : ι →₀ ℝ)\n    (hpos : a.sum (fun i c => c • primitive i) =\n            b.sum (fun i c => c • primitive i)), a = b"
p11_prop p11_r_55 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {v : Fin d → E},\n  LinearIndependent ℝ v → Function.Injective (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position"
theorem p11_rt_55 : p11_r_55 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective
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
namespace StandardModel.HiggsField.EffectivePotential.IsInvariant
open SpaceTime
p11_prop p11_c_57 "∀ (potential : X → ℝ)\n    (hinvariant : ∀ g : G, ∀ x : X, potential (g • x) = potential x)\n    (g : G) (x : X), potential (g • x) = potential x"
p11_prop p11_r_57 "∀ {φ1 φ2 : StandardModel.HiggsVec} {V : StandardModel.HiggsField.EffectivePotential}, V.IsInvariant → (∃ g, (StandardModel.HiggsVec.repGaugeGroupI g) φ2 = φ1) → V φ1 = V φ2"
theorem p11_rt_57 : p11_r_57 := @_root_.StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_on_orbits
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
end StandardModel.HiggsField.EffectivePotential.IsInvariant
end
noncomputable section
namespace ACCSystem.Sols
p11_prop p11_c_58 "∀ (a b : Solution valid)\n    (hcharge : a.val = b.val), a = b"
p11_prop p11_r_58 "∀ {χ : ACCSystem} {S T : χ.Sols}, S.val = T.val → S = T"
theorem p11_rt_58 : p11_r_58 := @_root_.ACCSystem.Sols.ext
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
end ACCSystem.Sols
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_59 "∀ (primitive : ι → V) (cell : ι →₀ ℤ), sitePosition primitive cell =\n      cell.sum (fun i c => (c : ℝ) • primitive i)"
p11_prop p11_r_59 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] (v : Fin d → E) (x : (Physlib.CondensedMatter.Crystal.bravais d).Site),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position x = ∑ j, x.cell j • v j"
theorem p11_rt_59 : p11_r_59 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_60 "∀ (hunit : ∀ i j : Fin 3, ∑ d, V i d * star (V j d) = if i = j then 1 else 0), ∑ d, V 2 d * star (V 1 d) = 0"
p11_prop p11_r_60 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.cRow = 0"
theorem p11_rt_60 : p11_r_60 := @_root_.CKMMatrix.tRow_cRow_orthog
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
end CKMMatrix
end
noncomputable section
p11_prop p11_c_61 "∀ (f : ℝ → ℝ → E) (x y : ℝ)\n    (hC2 :\n      deriv (fun a => deriv (fun b => f a b) y) x =\n      deriv (fun b => deriv (fun a => f a b) x) y), deriv (fun a => deriv (fun b => f a b) y) x =\n      deriv (fun b => deriv (fun a => f a b) x) y"
p11_prop p11_r_61 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {H : ℝ × ℝ → F} {s τ : ℝ},\n  ContDiffAt ℝ 2 H (s, τ) → deriv (fun σ => (fderiv ℝ H (s, σ)) (1, 0)) τ = (fderiv ℝ (fun p => (fderiv ℝ H p) (0, 1)) (s, τ)) (1, 0)"
theorem p11_rt_61 : p11_r_61 := @_root_.deriv_fderiv_apply_comm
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
end
noncomputable section
open Matrix Complex
p11_prop p11_c_62 "∀ {n : Type*} [Fintype n] [DecidableEq n]\n    (φ ψ : n → ℝ), phaseMatrix φ * phaseMatrix ψ = phaseMatrix (φ + ψ)"
p11_prop p11_r_62 "∀ (θ φ : Fin 3 → ℝ), diagPhase θ * diagPhase φ = diagPhase (θ + φ)"
theorem p11_rt_62 : p11_r_62 := @_root_.diagPhase_mul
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
namespace Module.Basis
open TensorProduct
p11_prop p11_c_63 "∀ {ι : Type*} [Fintype ι] [DecidableEq ι]\n    (pair : (ι → ℂ) → (ι → ℂ) → ℂ)\n    (hExpand : ∀ x y, pair x y = ∑ i, ∑ j, x i * y j * pair (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0))\n    (hDual : ∀ i j, pair (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0) = if i = j then 1 else 0)\n    (x y : ι → ℂ), pair x y = ∑ i, x i * y i"
p11_prop p11_r_63 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N) (p : TensorProduct R M N →ₗ[R] R),\n  (∀ (I J : ι), p (b I ⊗ₜ[R] b' J) = if I = J then 1 else 0) → p = b.coordPairing b'"
theorem p11_rt_63 : p11_r_63 := @_root_.Module.Basis.eq_coordPairing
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
end Module.Basis
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
p11_prop p11_c_64 "∀ (F : ℝ → ℝ)\n    (hFundamental : ∀ x, deriv (StraightLinePotential F) x = F x), ∃ P : ℝ → ℝ, P = StraightLinePotential F ∧ ∀ x, deriv P x = F x"
p11_prop p11_r_64 "∀ (f : Space → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 f → Space.curl f = 0 → f = Space.grad fun x => ∫ (t : ℝ) in 0..1, inner ℝ (f (t • x)) (Space.basis.repr x)"
theorem p11_rt_64 : p11_r_64 := @_root_.Space.eq_grad_integral_of_curl_zero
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
end Space
end
noncomputable section
open Matrix Complex
p11_prop p11_c_65 "∀ (θ : ℝ), (⟨phaseShiftMatrix θ, ⟨θ, rfl⟩⟩ : PhaseShiftElement).matrix = phaseShiftMatrix θ"
p11_prop p11_r_65 "∀ (θ : Fin 3 → ℝ), ↑(diagPhaseUnitary θ) = diagPhase θ"
theorem p11_rt_65 : p11_r_65 := @_root_.diagPhaseShift_coe_matrix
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
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_66 "∀ (a₀ H Λ : ℝ)\n    (hΛ : 0 < Λ) (hH : H ^ 2 = Λ / 3)\n    (hSecond : ∀ t, deriv (deriv (deSitterScale a₀ H)) t =\n      H ^ 2 * deSitterScale a₀ H t) (t : ℝ), deriv (deriv (deSitterScale a₀ H)) t =\n      Λ / 3 * deSitterScale a₀ H t"
p11_prop p11_r_66 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ →\n    a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) (fun x => 0) Λ G c t"
theorem p11_rt_66 : p11_r_66 := @_root_.Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_67 "∀ {n : Type*} [Fintype n] [DecidableEq n]\n    (A B : Matrix n n ℂ), bracketMatrix A B = Complex.I • (A * B - B * A)"
p11_prop p11_r_67 "∀ {n : ℕ} (A B : SULieAlgebra.Complexification n),\n  SULieAlgebra.toMatrixℂ ⁅A, B⁆ = Complex.I • (SULieAlgebra.toMatrixℂ A * SULieAlgebra.toMatrixℂ B - SULieAlgebra.toMatrixℂ B * SULieAlgebra.toMatrixℂ A)"
theorem p11_rt_67 : p11_r_67 := @_root_.SULieAlgebra.toMatrixℂ_lie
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
p11_prop p11_c_68 "∀ (ρ j : ℝ → ℝ)\n    (h : SmoothContinuityEquation ρ j), GuardedClassicalContinuityEquation ρ j"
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
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_69 "∀ {E : Type*} [NormedAddCommGroup E]\n    [NormedSpace ℝ E] {ι : Type*} [Fintype ι]\n    (v : E → ι → ℝ)\n    (hSmooth : ContDiff ℝ ⊤ (fun x => ∑ i, (v x i) ^ 2)), ContDiff ℝ ⊤ (fun x => ∑ i, (v x i) ^ 2)"
p11_prop p11_r_69 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), ContDiff ℝ ⊤ fun y => inner ℝ (M.velocityClosedForm t y) (M.velocityClosedForm t y)"
theorem p11_rt_69 : p11_r_69 := @_root_.RigidBodyMotion.contDiff_velocityClosedForm_inner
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
end RigidBodyMotion
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_70 "∀ {d : Type*} [Fintype d] (V : CKMRows d), ∑ i, V.charm i * star (V.up i) = 0"
p11_prop p11_r_70 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.uRow = 0"
theorem p11_rt_70 : p11_r_70 := @_root_.CKMMatrix.cRow_uRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_71 "∀ {n : Type*} [Fintype n] [DecidableEq n]\n    (A : Matrix n n ℂ)\n    (hDecompose : ∀ B : Matrix n n ℂ, ∃ T : Matrix n n ℂ, ∃ c : ℂ,\n      B = T + c • (1 : Matrix n n ℂ) ∧ Matrix.trace T = 0)\n    (hTraceless : ∀ T : Matrix n n ℂ, Matrix.trace T = 0 → A * T = T * A)\n    (B : Matrix n n ℂ), A * B = B * A"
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
namespace StandardModel.HiggsField.EffectivePotential.IsInvariant
open SpaceTime
p11_prop p11_c_72 "∀ {H : Type*} [NormedAddCommGroup H]\n    (V : H → ℝ) (hInvariant : ∀ x y : H, ‖x‖ = ‖y‖ → V x = V y)\n    (x y : H) (h : ‖x‖ = ‖y‖), V x = V y"
p11_prop p11_r_72 "∀ {φ1 φ2 : StandardModel.HiggsVec} {V : StandardModel.HiggsField.EffectivePotential}, V.IsInvariant → ‖φ1‖ = ‖φ2‖ → V φ1 = V φ2"
theorem p11_rt_72 : p11_r_72 := @_root_.StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_of_norm_eq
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
end StandardModel.HiggsField.EffectivePotential.IsInvariant
end
noncomputable section
namespace HasGradientAt
open InnerProductSpace
p11_prop p11_c_73 "∀ {E : Type*} [NormedAddCommGroup E]\n    [InnerProductSpace ℝ E] (gradient : (E → ℝ) → E → E)\n    (hLinear : ∀ (c : ℝ) (f : E → ℝ) (x : E),\n      gradient (fun y => c * f y) x = c • gradient f x)\n    (c : ℝ) (f : E → ℝ) (x : E), gradient (fun y => c * f y) x = c • gradient f x"
p11_prop p11_r_73 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {f' x : F} (c : ℝ),\n  HasGradientAt f f' x → HasGradientAt (fun y => c * f y) (c • f') x"
theorem p11_rt_73 : p11_r_73 := @_root_.HasGradientAt.const_mul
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
end HasGradientAt
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_74 "∀ {d : Type*} [Fintype d] (V : CKMTopRow d), ∑ i, V.top i * star (V.top i) = 1"
p11_prop p11_r_74 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.tRow = 1"
theorem p11_rt_74 : p11_r_74 := @_root_.CKMMatrix.tRow_normalized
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
namespace InnerProductSpace
open ContinuousLinearMap Filter RCLike Real SchwartzMap
p11_prop p11_c_75 "∀ (f : ℝ → ℝ) (c x : ℝ), bundledExpProduct f c x = f x * Real.exp (c * x)"
p11_prop p11_r_75 "∀ {D : Type u_1} [inst : NormedAddCommGroup D] [inst_1 : InnerProductSpace ℝ D] {E : Type u_2} [inst_2 : NormedAddCommGroup E] [inst_3 : InnerProductSpace ℝ E] (𝕜 : Type u_3) [inst_4 : RCLike 𝕜]\n  (B : D ≃L[ℝ] E) (x₀ x : E) [inst_5 : CompleteSpace D] [inst_6 : CompleteSpace E] (v : E),\n  (InnerProductSpace.gaussianExpMul 𝕜 B x₀ v) x = ↑(Real.exp (inner ℝ v x)) * (InnerProductSpace.gaussian 𝕜 B x₀) x"
theorem p11_rt_75 : p11_r_75 := @_root_.InnerProductSpace.gaussianExpMul_apply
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
end InnerProductSpace
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_76 "∀ {d : Type*} [Fintype d]\n    (V : CKMCharmTopRows d), ∑ i, V.charm i * star (V.top i) = 0"
p11_prop p11_r_76 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.tRow = 0"
theorem p11_rt_76 : p11_r_76 := @_root_.CKMMatrix.cRow_tRow_orthog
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
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_77 "∀ {ι : Type*}\n    (trajectory : ℝ → ι → ℝ) (t : ℝ) (i : ι), bodyPointVelocity trajectory t i =\n      deriv (fun s => trajectory s i) t"
p11_prop p11_r_77 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (t : Time) (i : Fin d), (Differentiable ℝ fun s => M.displacement s y) → (M.velocity y t).ofLp i = Time.deriv (fun s => (M.displacement s y).val i) t"
theorem p11_rt_77 : p11_r_77 := @_root_.RigidBodyMotion.velocity_apply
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
end RigidBodyMotion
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
p11_prop p11_c_78 "∀ (resolventSet : Set ℂ)\n    (hOpen : IsOpen resolventSet), IsOpen resolventSet"
p11_prop p11_r_78 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H), IsOpen T.resolventSet"
theorem p11_rt_78 : p11_r_78 := @_root_.LinearPMap.resolventSet_isOpen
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
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_79 "∀ {ι E : Type*} [AddCommGroup E] [Module ℝ E]\n    (primitive : ι → E), IsSpaceFilling primitive ↔\n      Submodule.span ℝ (Set.range primitive) = ⊤"
p11_prop p11_r_79 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : Fin d → E),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).IsSpaceFilling ↔ Submodule.span ℝ (Set.range v) = ⊤"
theorem p11_rt_79 : p11_r_79 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace HasDerivAt
open InnerProductSpace
p11_prop p11_c_80 "∀ {E : Type*} [NormedAddCommGroup E]\n    [InnerProductSpace ℝ E] (gradient : (E → ℝ) → E → E)\n    (f : E → ℝ) (φ : ℝ → ℝ) (x : E)\n    (hChain : gradient (fun y => φ (f y)) x =\n      deriv φ (f x) • gradient f x), gradient (fun y => φ (f y)) x =\n      deriv φ (f x) • gradient f x"
p11_prop p11_r_80 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {f' x : F} {φ : ℝ → ℝ} {φ' : ℝ},\n  HasGradientAt f f' x → HasDerivAt φ φ' (f x) → HasGradientAt (fun y => φ (f y)) (φ' • f') x"
theorem p11_rt_80 : p11_r_80 := @_root_.HasDerivAt.comp_hasGradientAt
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
end HasDerivAt
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_81 "∀ {ι : Type*} [Fintype ι]\n    (x : ι → ℝ), vectorVariance x = ‖centeredVector x‖ ^ 2"
p11_prop p11_r_81 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.variance ψ = ‖T.centered ψ‖ ^ 2"
theorem p11_rt_81 : p11_r_81 := @_root_.LinearPMap.variance_eq_centered_norm_sq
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
end LinearPMap
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_82 "∀ (n : ℕ) (hn : 0 < n)\n    (traceless : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))\n    (hComplexification : Module.finrank ℂ traceless = n ^ 2 - 1), Module.finrank ℂ traceless = n ^ 2 - 1"
p11_prop p11_r_82 "∀ {n : ℕ}, Module.finrank ℂ (SULieAlgebra.Complexification n) = n ^ 2 - 1"
theorem p11_rt_82 : p11_r_82 := @_root_.SULieAlgebra.finrank_complexification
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
end SULieAlgebra
end
noncomputable section
namespace ACCSystem.Sols
p11_prop p11_c_83 "∀ {ι : Type*} [Fintype ι]\n    (charge : ι → ℤ), SatisfiesCubicACC charge ↔ ∑ i, (charge i) ^ 3 = 0"
p11_prop p11_r_83 "∀ {χ : ACCSystem} (self : χ.Sols), χ.cubicACC self.val = 0"
theorem p11_rt_83 : p11_r_83 := @_root_.ACCSystem.Sols.cubicSol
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
end ACCSystem.Sols
end
run_cmd Lean.logInfo "P11_BATCH_COMPLETE"
