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
namespace ACCSystem.Hom
p11_prop p11_c_0 "∀ {χ η : ACCSystem} (self : χ.Hom η), ⇑self.charges ∘ ⇑χ.solsIncl = ⇑η.solsIncl ∘ self.anomalyFree"
p11_prop p11_r_0 "∀ {χ η : ACCSystem} (self : χ.Hom η), ⇑self.charges ∘ ⇑χ.solsIncl = ⇑η.solsIncl ∘ self.anomalyFree"
theorem p11_rt_0 : p11_r_0 := @_root_.ACCSystem.Hom.commute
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
end ACCSystem.Hom
end
noncomputable section
namespace ACCSystem.Sols
p11_prop p11_c_1 "∀ {χ : ACCSystem} (self : χ.Sols), χ.cubicACC self.val = 0"
p11_prop p11_r_1 "∀ {χ : ACCSystem} (self : χ.Sols), χ.cubicACC self.val = 0"
theorem p11_rt_1 : p11_r_1 := @_root_.ACCSystem.Sols.cubicSol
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
end ACCSystem.Sols
end
noncomputable section
namespace ACCSystem.Sols
p11_prop p11_c_2 "∀ {χ : ACCSystem} {S T : χ.Sols}, S.val = T.val → S = T"
p11_prop p11_r_2 "∀ {χ : ACCSystem} {S T : χ.Sols}, S.val = T.val → S = T"
theorem p11_rt_2 : p11_r_2 := @_root_.ACCSystem.Sols.ext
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
end ACCSystem.Sols
end
noncomputable section
namespace ACCSystemLinear.LinSols
p11_prop p11_c_3 "∀ {χ : ACCSystemLinear} {S T : χ.LinSols}, S.val = T.val → S = T"
p11_prop p11_r_3 "∀ {χ : ACCSystemLinear} {S T : χ.LinSols}, S.val = T.val → S = T"
theorem p11_rt_3 : p11_r_3 := @_root_.ACCSystemLinear.LinSols.ext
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
end ACCSystemLinear.LinSols
end
noncomputable section
namespace ACCSystemLinear.LinSols
p11_prop p11_c_4 "∀ {χ : ACCSystemLinear} (self : χ.LinSols) (i : Fin χ.numberLinear), (χ.linearACCs i) self.val = 0"
p11_prop p11_r_4 "∀ {χ : ACCSystemLinear} (self : χ.LinSols) (i : Fin χ.numberLinear), (χ.linearACCs i) self.val = 0"
theorem p11_rt_4 : p11_r_4 := @_root_.ACCSystemLinear.LinSols.linearSol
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
end ACCSystemLinear.LinSols
end
noncomputable section
namespace ACCSystemQuad.QuadSols
p11_prop p11_c_5 "∀ {χ : ACCSystemQuad} (self : χ.QuadSols) (i : Fin χ.numberQuadratic), (χ.quadraticACCs i) self.val = 0"
p11_prop p11_r_5 "∀ {χ : ACCSystemQuad} (self : χ.QuadSols) (i : Fin χ.numberQuadratic), (χ.quadraticACCs i) self.val = 0"
theorem p11_rt_5 : p11_r_5 := @_root_.ACCSystemQuad.QuadSols.quadSol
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
end ACCSystemQuad.QuadSols
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_6 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.cRow = 1"
p11_prop p11_r_6 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.cRow = 1"
theorem p11_rt_6 : p11_r_6 := @_root_.CKMMatrix.cRow_normalized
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_7 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.tRow = 0"
p11_prop p11_r_7 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.tRow = 0"
theorem p11_rt_7 : p11_r_7 := @_root_.CKMMatrix.cRow_tRow_orthog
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
end CKMMatrix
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
p11_prop p11_c_9 "∀ (V : CKMMatrix), LinearIndependent ℂ V.rows"
p11_prop p11_r_9 "∀ (V : CKMMatrix), LinearIndependent ℂ V.rows"
theorem p11_rt_9 : p11_r_9 := @_root_.CKMMatrix.rows_linearly_independent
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
p11_prop p11_c_10 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.cRow = 0"
p11_prop p11_r_10 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.cRow = 0"
theorem p11_rt_10 : p11_r_10 := @_root_.CKMMatrix.tRow_cRow_orthog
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
p11_prop p11_c_11 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.tRow = 1"
p11_prop p11_r_11 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.tRow = 1"
theorem p11_rt_11 : p11_r_11 := @_root_.CKMMatrix.tRow_normalized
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
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_12 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.uRow = 0"
p11_prop p11_r_12 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.uRow = 0"
theorem p11_rt_12 : p11_r_12 := @_root_.CKMMatrix.tRow_uRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_13 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.cRow = 0"
p11_prop p11_r_13 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.cRow = 0"
theorem p11_rt_13 : p11_r_13 := @_root_.CKMMatrix.uRow_cRow_orthog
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_14 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.uRow = 1"
p11_prop p11_r_14 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.uRow = 1"
theorem p11_rt_14 : p11_r_14 := @_root_.CKMMatrix.uRow_normalized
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
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
p11_prop p11_c_15 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.tRow = 0"
p11_prop p11_r_15 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.tRow = 0"
theorem p11_rt_15 : p11_r_15 := @_root_.CKMMatrix.uRow_tRow_orthog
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
namespace ClassicalMechanics.LagrangianSystem
open Set intervalIntegral
open scoped Manifold ContDiff
p11_prop p11_c_16 "∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {H : Type u_2} [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : ClassicalMechanics.ConfigurationSpace I}\n  (S : ClassicalMechanics.LagrangianSystem I M) {γ : Time → M.carrier} {t₀ t₁ : Time}, ContMDiff (modelWithCornersSelf ℝ ℝ) I (↑⊤) γ → t₁ -ᵥ t₀ ≤ 0 → S.IsCriticalPoint γ t₀ t₁"
p11_prop p11_r_16 "∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {H : Type u_2} [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : ClassicalMechanics.ConfigurationSpace I}\n  (S : ClassicalMechanics.LagrangianSystem I M) {γ : Time → M.carrier} {t₀ t₁ : Time}, ContMDiff (modelWithCornersSelf ℝ ℝ) I (↑⊤) γ → t₁ -ᵥ t₀ ≤ 0 → S.IsCriticalPoint γ t₀ t₁"
theorem p11_rt_16 : p11_r_16 := @_root_.ClassicalMechanics.LagrangianSystem.isCriticalPoint_of_vsub_nonpos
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
end ClassicalMechanics.LagrangianSystem
end
noncomputable section
namespace ClassicalMechanics.VisViva
p11_prop p11_c_17 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg = cfg.r * √(sys.G * sys.M / cfg.r ^ 3)"
p11_prop p11_r_17 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg = cfg.r * √(sys.G * sys.M / cfg.r ^ 3)"
theorem p11_rt_17 : p11_r_17 := @_root_.ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate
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
end ClassicalMechanics.VisViva
end
noncomputable section
namespace ClassicalMechanics.VisViva
p11_prop p11_c_18 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg ^ 2 = sys.G * sys.M / cfg.r"
p11_prop p11_r_18 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg ^ 2 = sys.G * sys.M / cfg.r"
theorem p11_rt_18 : p11_r_18 := @_root_.ClassicalMechanics.VisViva.speedCircular_sq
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
end ClassicalMechanics.VisViva
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_19 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) 0 Λ G c t"
p11_prop p11_r_19 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) 0 Λ G c t"
theorem p11_rt_19 : p11_r_19 := @_root_.Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_20 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ →\n    a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) (fun x => 0) Λ G c t"
p11_prop p11_r_20 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ →\n    a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) (fun x => 0) Λ G c t"
theorem p11_rt_20 : p11_r_20 := @_root_.Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_21 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.decelerationParameter (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = -1"
p11_prop p11_r_21 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.decelerationParameter (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = -1"
theorem p11_rt_21 : p11_r_21 := @_root_.Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
p11_prop p11_c_22 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight}, a₀ ≠ 0 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.hubbleConstant (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = σ * √(Λ / 3) * c.val"
p11_prop p11_r_22 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight}, a₀ ≠ 0 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.hubbleConstant (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = σ * √(Λ / 3) * c.val"
theorem p11_rt_22 : p11_r_22 := @_root_.Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor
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
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW
open Real Time
p11_prop p11_c_23 "∀ {a₀ σ Λ : ℝ} (G : ℝ) (c : SpeedOfLight), 0 < Λ → ∀ (ha₀ : 0 < a₀), σ = 1 ∨ σ = -1 → (Cosmology.FLRW.deSitter a₀ σ Λ c ha₀).FriedmannSolution Cosmology.CosmicFluid.empty Λ G c"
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
namespace FluidDynamics.FluidFlow
open Space
open Time
p11_prop p11_c_24 "∀ (d : ℕ) (fluid : FluidDynamics.FluidFlow d), FluidDynamics.FluidFlow.SmoothContinuityEquation d fluid → FluidDynamics.FluidFlow.ClassicalContinuityEquation d fluid"
p11_prop p11_r_24 "∀ (d : ℕ) (fluid : FluidDynamics.FluidFlow d), FluidDynamics.FluidFlow.SmoothContinuityEquation d fluid → FluidDynamics.FluidFlow.ClassicalContinuityEquation d fluid"
theorem p11_rt_24 : p11_r_24 := @_root_.FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation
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
end FluidDynamics.FluidFlow
end
noncomputable section
namespace HasDerivAt
open InnerProductSpace
p11_prop p11_c_25 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {f' x : F} {φ : ℝ → ℝ} {φ' : ℝ},\n  HasGradientAt f f' x → HasDerivAt φ φ' (f x) → HasGradientAt (fun y => φ (f y)) (φ' • f') x"
p11_prop p11_r_25 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {f' x : F} {φ : ℝ → ℝ} {φ' : ℝ},\n  HasGradientAt f f' x → HasDerivAt φ φ' (f x) → HasGradientAt (fun y => φ (f y)) (φ' • f') x"
theorem p11_rt_25 : p11_r_25 := @_root_.HasDerivAt.comp_hasGradientAt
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
end HasDerivAt
end
noncomputable section
namespace HasGradientAt
open InnerProductSpace
p11_prop p11_c_26 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y + g y) (f' + g') x"
p11_prop p11_r_26 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y + g y) (f' + g') x"
theorem p11_rt_26 : p11_r_26 := @_root_.HasGradientAt.add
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
end HasGradientAt
end
noncomputable section
namespace HasGradientAt
open InnerProductSpace
p11_prop p11_c_27 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {f' x : F} (c : ℝ),\n  HasGradientAt f f' x → HasGradientAt (fun y => c * f y) (c • f') x"
p11_prop p11_r_27 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {f' x : F} (c : ℝ),\n  HasGradientAt f f' x → HasGradientAt (fun y => c * f y) (c • f') x"
theorem p11_rt_27 : p11_r_27 := @_root_.HasGradientAt.const_mul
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
end HasGradientAt
end
noncomputable section
namespace HasGradientAt
open InnerProductSpace
p11_prop p11_c_28 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y * g y) (f x • g' + g x • f') x"
p11_prop p11_r_28 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y * g y) (f x • g' + g x • f') x"
theorem p11_rt_28 : p11_r_28 := @_root_.HasGradientAt.mul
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
end HasGradientAt
end
noncomputable section
namespace HasGradientAt
open InnerProductSpace
p11_prop p11_c_29 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y - g y) (f' - g') x"
p11_prop p11_r_29 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {f' g' x : F},\n  HasGradientAt f f' x → HasGradientAt g g' x → HasGradientAt (fun y => f y - g y) (f' - g') x"
theorem p11_rt_29 : p11_r_29 := @_root_.HasGradientAt.sub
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
end HasGradientAt
end
noncomputable section
namespace InnerProductSpace
open ContinuousLinearMap Filter RCLike Real SchwartzMap
p11_prop p11_c_30 "∀ {D : Type u_1} [inst : NormedAddCommGroup D] [inst_1 : InnerProductSpace ℝ D] {E : Type u_2} [inst_2 : NormedAddCommGroup E] [inst_3 : InnerProductSpace ℝ E] (𝕜 : Type u_3) [inst_4 : RCLike 𝕜]\n  (B : D ≃L[ℝ] E) (x₀ x : E) [inst_5 : CompleteSpace D] [inst_6 : CompleteSpace E] (v : E),\n  (InnerProductSpace.gaussianExpMul 𝕜 B x₀ v) x = ↑(Real.exp (inner ℝ v x)) * (InnerProductSpace.gaussian 𝕜 B x₀) x"
p11_prop p11_r_30 "∀ {D : Type u_1} [inst : NormedAddCommGroup D] [inst_1 : InnerProductSpace ℝ D] {E : Type u_2} [inst_2 : NormedAddCommGroup E] [inst_3 : InnerProductSpace ℝ E] (𝕜 : Type u_3) [inst_4 : RCLike 𝕜]\n  (B : D ≃L[ℝ] E) (x₀ x : E) [inst_5 : CompleteSpace D] [inst_6 : CompleteSpace E] (v : E),\n  (InnerProductSpace.gaussianExpMul 𝕜 B x₀ v) x = ↑(Real.exp (inner ℝ v x)) * (InnerProductSpace.gaussian 𝕜 B x₀) x"
theorem p11_rt_30 : p11_r_30 := @_root_.InnerProductSpace.gaussianExpMul_apply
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
end InnerProductSpace
end
noncomputable section
namespace IsCompact
open Topology Metric
open scoped ContDiff
p11_prop p11_c_31 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [FiniteDimensional ℝ X] {K U : Set X},\n  IsCompact K → IsOpen U → K ⊆ U → ∃ χ N, ContDiff ℝ (↑⊤) χ ∧ IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧ (∀ y ∈ N, χ y = 1) ∧ tsupport χ ⊆ U"
p11_prop p11_r_31 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [FiniteDimensional ℝ X] {K U : Set X},\n  IsCompact K → IsOpen U → K ⊆ U → ∃ χ N, ContDiff ℝ (↑⊤) χ ∧ IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧ (∀ y ∈ N, χ y = 1) ∧ tsupport χ ⊆ U"
theorem p11_rt_31 : p11_r_31 := @_root_.IsCompact.exists_cutoff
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
end IsCompact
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
p11_prop p11_c_32 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H},\n  T.IsClosable → ∀ {z₁ z₂ : ℂ}, z₂ ∈ connectedComponentIn T.regularityDomain z₁ → T.defectNumber z₁ = T.defectNumber z₂"
p11_prop p11_r_32 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H},\n  T.IsClosable → ∀ {z₁ z₂ : ℂ}, z₂ ∈ connectedComponentIn T.regularityDomain z₁ → T.defectNumber z₁ = T.defectNumber z₂"
theorem p11_rt_32 : p11_r_32 := @_root_.LinearPMap.IsClosable.defectNumber_const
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
end LinearPMap.IsClosable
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
p11_prop p11_c_33 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H},\n  T.IsClosed → T.resolventSet = {z | (T - z • 1).toFun.ker = ⊥ ∧ (T - z • 1).toFun.range = ⊤}"
p11_prop p11_r_33 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H},\n  T.IsClosed → T.resolventSet = {z | (T - z • 1).toFun.ker = ⊥ ∧ (T - z • 1).toFun.range = ⊤}"
theorem p11_rt_33 : p11_r_33 := @_root_.LinearPMap.IsClosed.resolventSet_eq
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
p11_prop p11_c_34 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, T.IsClosed → T.resolventSet = T.regularityDomain ∩ T.defectNumber ⁻¹' {0}"
p11_prop p11_r_34 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, T.IsClosed → T.resolventSet = T.regularityDomain ∩ T.defectNumber ⁻¹' {0}"
theorem p11_rt_34 : p11_r_34 := @_root_.LinearPMap.IsClosed.resolventSet_eq'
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
end LinearPMap.IsClosed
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
p11_prop p11_c_35 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ} {c : ℝ}, T.IsLowerBound z c → Metric.ball z c ⊆ T.regularityDomain"
p11_prop p11_r_35 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ} {c : ℝ}, T.IsLowerBound z c → Metric.ball z c ⊆ T.regularityDomain"
theorem p11_rt_35 : p11_r_35 := @_root_.LinearPMap.ball_subset_regularityDomain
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
p11_prop p11_c_36 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H), (closure T.numericalRange)ᶜ ⊆ T.regularityDomain"
p11_prop p11_r_36 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H), (closure T.numericalRange)ᶜ ⊆ T.regularityDomain"
theorem p11_rt_36 : p11_r_36 := @_root_.LinearPMap.compl_closure_numericalRange_subset_regularityDomain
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
end LinearPMap
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_37 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H), T.IsSymmetric → ∀ (ψ : ↥T.domain), ‖↑ψ‖ = 1 → inner ℂ (↑ψ) (T.centered ψ) = 0"
p11_prop p11_r_37 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H), T.IsSymmetric → ∀ (ψ : ↥T.domain), ‖↑ψ‖ = 1 → inner ℂ (↑ψ) (T.centered ψ) = 0"
theorem p11_rt_37 : p11_r_37 := @_root_.LinearPMap.inner_state_centered_eq_zero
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
p11_prop p11_c_38 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ}, z ∈ T.regularityDomain ↔ (T - z • 1).toFun.ker = ⊥ ∧ Continuous ↑(T.resolvent z)"
p11_prop p11_r_38 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ}, z ∈ T.regularityDomain ↔ (T - z • 1).toFun.ker = ⊥ ∧ Continuous ↑(T.resolvent z)"
theorem p11_rt_38 : p11_r_38 := @_root_.LinearPMap.mem_regularityDomain_iff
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
p11_prop p11_c_39 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.resolventSet = ∅"
p11_prop p11_r_39 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.resolventSet = ∅"
theorem p11_rt_39 : p11_r_39 := @_root_.LinearPMap.resolventSet_eq_empty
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
p11_prop p11_c_40 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H), IsOpen T.resolventSet"
p11_prop p11_r_40 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H), IsOpen T.resolventSet"
theorem p11_rt_40 : p11_r_40 := @_root_.LinearPMap.resolventSet_isOpen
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
p11_prop p11_c_41 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.spectrum = Set.univ"
p11_prop p11_r_41 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.spectrum = Set.univ"
theorem p11_rt_41 : p11_r_41 := @_root_.LinearPMap.spectrum_eq_univ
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
p11_prop p11_c_42 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H), IsClosed T.spectrum"
p11_prop p11_r_42 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H), IsClosed T.spectrum"
theorem p11_rt_42 : p11_r_42 := @_root_.LinearPMap.spectrum_isClosed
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
end LinearPMap
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_43 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.standardDeviation ψ = 0 ↔ T.centered ψ = 0"
p11_prop p11_r_43 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.standardDeviation ψ = 0 ↔ T.centered ψ = 0"
theorem p11_rt_43 : p11_r_43 := @_root_.LinearPMap.standardDeviation_eq_zero_iff_centered_eq_zero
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
end LinearPMap
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_44 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), ‖↑ψ‖ = 1 → (T.standardDeviation ψ = 0 ↔ T.IsEigenvector ψ ↑(T.expectedValue ψ))"
p11_prop p11_r_44 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), ‖↑ψ‖ = 1 → (T.standardDeviation ψ = 0 ↔ T.IsEigenvector ψ ↑(T.expectedValue ψ))"
theorem p11_rt_44 : p11_r_44 := @_root_.LinearPMap.standardDeviation_eq_zero_iff_isEigenvector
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
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_45 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.variance ψ = ‖T.centered ψ‖ ^ 2"
p11_prop p11_r_45 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.variance ψ = ‖T.centered ψ‖ ^ 2"
theorem p11_rt_45 : p11_r_45 := @_root_.LinearPMap.variance_eq_centered_norm_sq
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
end LinearPMap
end
noncomputable section
namespace LinearPMap
open InnerProductSpace
p11_prop p11_c_46 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.variance ψ = 0 ↔ T.centered ψ = 0"
p11_prop p11_r_46 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : ↥T.domain), T.variance ψ = 0 ↔ T.centered ψ = 0"
theorem p11_rt_46 : p11_r_46 := @_root_.LinearPMap.variance_eq_zero_iff_centered_eq_zero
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
end LinearPMap
end
noncomputable section
namespace Lorentz.SL2C
open Matrix MatrixGroups Complex PauliMatrix
p11_prop p11_c_47 "∀ (n : Fin 3 → ℝ), n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → ∃ a b, ∃ (h : Complex.normSq a + Complex.normSq b = 1), ∀ (i : Fin 3), ↑↑(Lorentz.SL2C.cayleyKleinRotation a b h) (Sum.inr i) (Sum.inr 2) = n i"
p11_prop p11_r_47 "∀ (n : Fin 3 → ℝ), n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → ∃ a b, ∃ (h : Complex.normSq a + Complex.normSq b = 1), ∀ (i : Fin 3), ↑↑(Lorentz.SL2C.cayleyKleinRotation a b h) (Sum.inr i) (Sum.inr 2) = n i"
theorem p11_rt_47 : p11_r_47 := @_root_.Lorentz.SL2C.exists_cayleyKleinRotation_apply_two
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
end Lorentz.SL2C
end
noncomputable section
namespace Lorentz.SL2C
open Matrix MatrixGroups Complex PauliMatrix
p11_prop p11_c_48 "∀ (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1), Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.cayleyKlein a b h) ∈ LorentzGroup.Rotations 3"
p11_prop p11_r_48 "∀ (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1), Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.cayleyKlein a b h) ∈ LorentzGroup.Rotations 3"
theorem p11_rt_48 : p11_r_48 := @_root_.Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations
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
end Lorentz.SL2C
end
noncomputable section
namespace Module.Basis
open TensorProduct
p11_prop p11_c_49 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N) (p : TensorProduct R M N →ₗ[R] R),\n  (∀ (I J : ι), p (b I ⊗ₜ[R] b' J) = if I = J then 1 else 0) → p = b.coordPairing b'"
p11_prop p11_r_49 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N) (p : TensorProduct R M N →ₗ[R] R),\n  (∀ (I J : ι), p (b I ⊗ₜ[R] b' J) = if I = J then 1 else 0) → p = b.coordPairing b'"
theorem p11_rt_49 : p11_r_49 := @_root_.Module.Basis.eq_coordPairing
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
end Module.Basis
end
noncomputable section
namespace Module.Basis
open TensorProduct
p11_prop p11_c_50 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N), (TensorProduct.curry (b.coordPairing b')).IsPerfPair"
p11_prop p11_r_50 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N), (TensorProduct.curry (b.coordPairing b')).IsPerfPair"
theorem p11_rt_50 : p11_r_50 := @_root_.Module.Basis.isPerfPair_coordPairing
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
end Module.Basis
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_51 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : Fin d → E),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).IsSpaceFilling ↔ Submodule.span ℝ (Set.range v) = ⊤"
p11_prop p11_r_51 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : Fin d → E),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).IsSpaceFilling ↔ Submodule.span ℝ (Set.range v) = ⊤"
theorem p11_rt_51 : p11_r_51 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_52 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] (v : Fin d → E) (x : (Physlib.CondensedMatter.Crystal.bravais d).Site),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position x = ∑ j, x.cell j • v j"
p11_prop p11_r_52 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] (v : Fin d → E) (x : (Physlib.CondensedMatter.Crystal.bravais d).Site),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position x = ∑ j, x.cell j • v j"
theorem p11_rt_52 : p11_r_52 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
p11_prop p11_c_53 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {v : Fin d → E},\n  LinearIndependent ℝ v → Function.Injective (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position"
p11_prop p11_r_53 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {v : Fin d → E},\n  LinearIndependent ℝ v → Function.Injective (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position"
theorem p11_rt_53 : p11_r_53 := @_root_.Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective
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
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Site
p11_prop p11_c_54 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] {C : Physlib.CondensedMatter.Crystal G} (a : G) (x : C.Site), (a +ᵥ x).cell = a + x.cell"
p11_prop p11_r_54 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] {C : Physlib.CondensedMatter.Crystal G} (a : G) (x : C.Site), (a +ᵥ x).cell = a + x.cell"
theorem p11_rt_54 : p11_r_54 := @_root_.Physlib.CondensedMatter.Crystal.Site.cell_vadd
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
end Physlib.CondensedMatter.Crystal.Site
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Site
p11_prop p11_c_55 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] {C : Physlib.CondensedMatter.Crystal G} (x y : C.Site), y ∈ AddAction.orbit G x ↔ x.label = y.label"
p11_prop p11_r_55 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] {C : Physlib.CondensedMatter.Crystal G} (x y : C.Site), y ∈ AddAction.orbit G x ↔ x.label = y.label"
theorem p11_rt_55 : p11_r_55 := @_root_.Physlib.CondensedMatter.Crystal.Site.mem_orbit_iff_label_eq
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
end Physlib.CondensedMatter.Crystal.Site
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Site
p11_prop p11_c_56 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] {C : Physlib.CondensedMatter.Crystal G} (a : G) (x : C.Site), a +ᵥ x = { cell := a + x.cell, label := x.label }"
p11_prop p11_r_56 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] {C : Physlib.CondensedMatter.Crystal G} (a : G) (x : C.Site), a +ᵥ x = { cell := a + x.cell, label := x.label }"
theorem p11_rt_56 : p11_r_56 := @_root_.Physlib.CondensedMatter.Crystal.Site.vadd_def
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
end Physlib.CondensedMatter.Crystal.Site
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal
p11_prop p11_c_57 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] (C : Physlib.CondensedMatter.Crystal G) [Finite G], Finite C.Site"
p11_prop p11_r_57 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] (C : Physlib.CondensedMatter.Crystal G) [Finite G], Finite C.Site"
theorem p11_rt_57 : p11_r_57 := @_root_.Physlib.CondensedMatter.Crystal.instFiniteSite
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
end Physlib.CondensedMatter.Crystal
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal
p11_prop p11_c_58 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] (C : Physlib.CondensedMatter.Crystal G), IsCancelVAdd G C.Site"
p11_prop p11_r_58 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] (C : Physlib.CondensedMatter.Crystal G), IsCancelVAdd G C.Site"
theorem p11_rt_58 : p11_r_58 := @_root_.Physlib.CondensedMatter.Crystal.instIsCancelVAddSite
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
end Physlib.CondensedMatter.Crystal
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal
p11_prop p11_c_59 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] (C : Physlib.CondensedMatter.Crystal G), Nonempty C.Site"
p11_prop p11_r_59 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] (C : Physlib.CondensedMatter.Crystal G), Nonempty C.Site"
theorem p11_rt_59 : p11_r_59 := @_root_.Physlib.CondensedMatter.Crystal.instNonemptySite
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
end Physlib.CondensedMatter.Crystal
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal
p11_prop p11_c_60 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] (self : Physlib.CondensedMatter.Crystal G), Nonempty self.UnitCell"
p11_prop p11_r_60 "∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : AddGroup.FG G] (self : Physlib.CondensedMatter.Crystal G), Nonempty self.UnitCell"
theorem p11_rt_60 : p11_r_60 := @_root_.Physlib.CondensedMatter.Crystal.nonemptyUnitCell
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
end Physlib.CondensedMatter.Crystal
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_61 "∀ {P : ProbabilisticTheory} {A B : P.Observables} {r s : ℝ}, r ∈ ProbabilisticTheory.orderUnitBounds A → s ∈ ProbabilisticTheory.orderUnitBounds B → r + s ∈ ProbabilisticTheory.orderUnitBounds (A + B)"
p11_prop p11_r_61 "∀ {P : ProbabilisticTheory} {A B : P.Observables} {r s : ℝ}, r ∈ ProbabilisticTheory.orderUnitBounds A → s ∈ ProbabilisticTheory.orderUnitBounds B → r + s ∈ ProbabilisticTheory.orderUnitBounds (A + B)"
theorem p11_rt_61 : p11_r_61 := @_root_.ProbabilisticTheory.add_mem_orderUnitBounds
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_62 "∀ {P : ProbabilisticTheory}, ClosedIciTopology P.Observables"
p11_prop p11_r_62 "∀ {P : ProbabilisticTheory}, ClosedIciTopology P.Observables"
theorem p11_rt_62 : p11_r_62 := @_root_.ProbabilisticTheory.closedIciTopology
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_63 "∀ {P : ProbabilisticTheory} (A : P.Observables) {ε : ℝ}, 0 < ε → ∃ r ∈ ProbabilisticTheory.orderUnitBounds A, r < ProbabilisticTheory.orderUnitNorm A + ε"
p11_prop p11_r_63 "∀ {P : ProbabilisticTheory} (A : P.Observables) {ε : ℝ}, 0 < ε → ∃ r ∈ ProbabilisticTheory.orderUnitBounds A, r < ProbabilisticTheory.orderUnitNorm A + ε"
theorem p11_rt_63 : p11_r_63 := @_root_.ProbabilisticTheory.exists_orderUnitBound_lt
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_64 "∀ {P : ProbabilisticTheory}, IsClosed (Set.Ici 0)"
p11_prop p11_r_64 "∀ {P : ProbabilisticTheory}, IsClosed (Set.Ici 0)"
theorem p11_rt_64 : p11_r_64 := @_root_.ProbabilisticTheory.isClosed_Ici_zero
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_65 "∀ {P : ProbabilisticTheory} (A : P.Observables), A ≤ ProbabilisticTheory.orderUnitNorm A • 1"
p11_prop p11_r_65 "∀ {P : ProbabilisticTheory} (A : P.Observables), A ≤ ProbabilisticTheory.orderUnitNorm A • 1"
theorem p11_rt_65 : p11_r_65 := @_root_.ProbabilisticTheory.le_orderUnitNorm_smul_one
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_66 "∀ {P : ProbabilisticTheory} {A : P.Observables} {ε : ℝ}, ProbabilisticTheory.orderUnitNorm A < ε → A ≤ ε • 1"
p11_prop p11_r_66 "∀ {P : ProbabilisticTheory} {A : P.Observables} {ε : ℝ}, ProbabilisticTheory.orderUnitNorm A < ε → A ≤ ε • 1"
theorem p11_rt_66 : p11_r_66 := @_root_.ProbabilisticTheory.le_smul_one_of_orderUnitNorm_lt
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_67 "∀ {P : ProbabilisticTheory} (A : P.Observables), (∀ (ε : ℝ), 0 < ε → A ≤ ε • 1) → A ≤ 0"
p11_prop p11_r_67 "∀ {P : ProbabilisticTheory} (A : P.Observables), (∀ (ε : ℝ), 0 < ε → A ≤ ε • 1) → A ≤ 0"
theorem p11_rt_67 : p11_r_67 := @_root_.ProbabilisticTheory.le_zero_of_forall_pos_smul_one_le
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_68 "∀ {P : ProbabilisticTheory} (A : P.Observables), BddBelow (ProbabilisticTheory.orderUnitBounds A)"
p11_prop p11_r_68 "∀ {P : ProbabilisticTheory} (A : P.Observables), BddBelow (ProbabilisticTheory.orderUnitBounds A)"
theorem p11_rt_68 : p11_r_68 := @_root_.ProbabilisticTheory.orderUnitBounds_bddBelow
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_69 "∀ {P : ProbabilisticTheory} (A : P.Observables), ProbabilisticTheory.orderUnitBounds (-A) = ProbabilisticTheory.orderUnitBounds A"
p11_prop p11_r_69 "∀ {P : ProbabilisticTheory} (A : P.Observables), ProbabilisticTheory.orderUnitBounds (-A) = ProbabilisticTheory.orderUnitBounds A"
theorem p11_rt_69 : p11_r_69 := @_root_.ProbabilisticTheory.orderUnitBounds_neg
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_70 "∀ {P : ProbabilisticTheory} {A : P.Observables} {r : ℝ}, r ∈ ProbabilisticTheory.orderUnitBounds A → ProbabilisticTheory.orderUnitNorm A ≤ r"
p11_prop p11_r_70 "∀ {P : ProbabilisticTheory} {A : P.Observables} {r : ℝ}, r ∈ ProbabilisticTheory.orderUnitBounds A → ProbabilisticTheory.orderUnitNorm A ≤ r"
theorem p11_rt_70 : p11_r_70 := @_root_.ProbabilisticTheory.orderUnitNorm_le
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_71 "∀ {P : ProbabilisticTheory} {A : P.Observables} {r : ℝ}, ProbabilisticTheory.orderUnitNorm A ≤ r ↔ 0 ≤ r ∧ -(r • 1) ≤ A ∧ A ≤ r • 1"
p11_prop p11_r_71 "∀ {P : ProbabilisticTheory} {A : P.Observables} {r : ℝ}, ProbabilisticTheory.orderUnitNorm A ≤ r ↔ 0 ≤ r ∧ -(r • 1) ≤ A ∧ A ≤ r • 1"
theorem p11_rt_71 : p11_r_71 := @_root_.ProbabilisticTheory.orderUnitNorm_le_iff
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_72 "∀ {P : ProbabilisticTheory} (A : P.Observables), 0 ≤ ProbabilisticTheory.orderUnitNorm A"
p11_prop p11_r_72 "∀ {P : ProbabilisticTheory} (A : P.Observables), 0 ≤ ProbabilisticTheory.orderUnitNorm A"
theorem p11_rt_72 : p11_r_72 := @_root_.ProbabilisticTheory.orderUnitNorm_nonneg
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
end ProbabilisticTheory
end
noncomputable section
namespace ProbabilisticTheory
p11_prop p11_c_73 "∀ {P : ProbabilisticTheory} {r s : ℝ}, r ≤ s → r • 1 ≤ s • 1"
p11_prop p11_r_73 "∀ {P : ProbabilisticTheory} {r s : ℝ}, r ≤ s → r • 1 ≤ s • 1"
theorem p11_rt_73 : p11_r_73 := @_root_.ProbabilisticTheory.smul_one_mono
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
end ProbabilisticTheory
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_74 "∀ {d : ℕ} (M : RigidBodyMotion d) (c : Space d), (M.comTrajectory = fun x => c) → M.centerOfMassVelocity = 0"
p11_prop p11_r_74 "∀ {d : ℕ} (M : RigidBodyMotion d) (c : Space d), (M.comTrajectory = fun x => c) → M.centerOfMassVelocity = 0"
theorem p11_rt_74 : p11_r_74 := @_root_.RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_75 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), ContDiff ℝ ⊤ fun y => inner ℝ (M.velocityClosedForm t y) (M.velocityClosedForm t y)"
p11_prop p11_r_75 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), ContDiff ℝ ⊤ fun y => inner ℝ (M.velocityClosedForm t y) (M.velocityClosedForm t y)"
theorem p11_rt_75 : p11_r_75 := @_root_.RigidBodyMotion.contDiff_velocityClosedForm_inner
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_76 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (M.massDistribution t).mass = M.mass"
p11_prop p11_r_76 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (M.massDistribution t).mass = M.mass"
theorem p11_rt_76 : p11_r_76 := @_root_.RigidBodyMotion.massDistribution_mass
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_77 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (Differentiable ℝ fun s => ↑(M.orientation s)) → Differentiable ℝ M.comTrajectory → ∀ (y : Space d), M.velocityClosedForm t y = M.velocity y t"
p11_prop p11_r_77 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (Differentiable ℝ fun s => ↑(M.orientation s)) → Differentiable ℝ M.comTrajectory → ∀ (y : Space d), M.velocityClosedForm t y = M.velocity y t"
theorem p11_rt_77 : p11_r_77 := @_root_.RigidBodyMotion.velocityClosedForm_eq_velocity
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
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_78 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (t : Time) (i : Fin d), (Differentiable ℝ fun s => M.displacement s y) → (M.velocity y t).ofLp i = Time.deriv (fun s => (M.displacement s y).val i) t"
p11_prop p11_r_78 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (t : Time) (i : Fin d), (Differentiable ℝ fun s => M.displacement s y) → (M.velocity y t).ofLp i = Time.deriv (fun s => (M.displacement s y).val i) t"
theorem p11_rt_78 : p11_r_78 := @_root_.RigidBodyMotion.velocity_apply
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_79 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (t : Time) (i : Fin d),\n  (Differentiable ℝ fun s => ↑(M.orientation s)) →\n    Differentiable ℝ M.comTrajectory → (M.velocity y t).ofLp i = (Time.deriv (fun s => ↑(M.orientation s)) t).mulVec (fun j => y.val j - M.centerOfMass.val j) i + (M.centerOfMassVelocity t).ofLp i"
p11_prop p11_r_79 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (t : Time) (i : Fin d),\n  (Differentiable ℝ fun s => ↑(M.orientation s)) →\n    Differentiable ℝ M.comTrajectory → (M.velocity y t).ofLp i = (Time.deriv (fun s => ↑(M.orientation s)) t).mulVec (fun j => y.val j - M.centerOfMass.val j) i + (M.centerOfMassVelocity t).ofLp i"
theorem p11_rt_79 : p11_r_79 := @_root_.RigidBodyMotion.velocity_eq_deriv_orientation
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
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
p11_prop p11_c_80 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (R : ↥(Matrix.specialOrthogonalGroup (Fin d) ℝ)), (M.orientation = fun x => R) → M.velocity y = M.centerOfMassVelocity"
p11_prop p11_r_80 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (R : ↥(Matrix.specialOrthogonalGroup (Fin d) ℝ)), (M.orientation = fun x => R) → M.velocity y = M.centerOfMassVelocity"
theorem p11_rt_80 : p11_r_80 := @_root_.RigidBodyMotion.velocity_of_orientation_const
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
end RigidBodyMotion
end
noncomputable section
namespace SM.SMNoGrav.One
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_81 "∀ {S : (SM.SMNoGrav 1).Sols}, SMCharges.Q S.val 0 = 0 ↔ SMCharges.E S.val 0 = 0"
p11_prop p11_r_81 "∀ {S : (SM.SMNoGrav 1).Sols}, SMCharges.Q S.val 0 = 0 ↔ SMCharges.E S.val 0 = 0"
theorem p11_rt_81 : p11_r_81 := @_root_.SM.SMNoGrav.One.E_zero_iff_Q_zero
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
end SM.SMNoGrav.One
end
noncomputable section
namespace SM.SMNoGrav.One
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_82 "∀ {S : (SM.SMNoGrav 1).Sols}, SMACCs.accGrav S.val = 0"
p11_prop p11_r_82 "∀ {S : (SM.SMNoGrav 1).Sols}, SMACCs.accGrav S.val = 0"
theorem p11_rt_82 : p11_r_82 := @_root_.SM.SMNoGrav.One.accGravSatisfied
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
end SM.SMNoGrav.One
end
noncomputable section
namespace SM.SMNoGrav.One
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_83 "∀ {S : (SM.SMNoGrav 1).Sols}, SMCharges.Q S.val 0 ≠ 0 → SMACCs.accGrav S.val = 0"
p11_prop p11_r_83 "∀ {S : (SM.SMNoGrav 1).Sols}, SMCharges.Q S.val 0 ≠ 0 → SMACCs.accGrav S.val = 0"
theorem p11_rt_83 : p11_r_83 := @_root_.SM.SMNoGrav.One.accGrav_Q_ne_zero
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
end SM.SMNoGrav.One
end
noncomputable section
namespace SM.SMNoGrav.One
open SMCharges
open SMACCs
open BigOperators
p11_prop p11_c_84 "∀ {S : (SM.SMNoGrav 1).Sols}, SMCharges.Q S.val 0 = 0 → SMACCs.accGrav S.val = 0"
p11_prop p11_r_84 "∀ {S : (SM.SMNoGrav 1).Sols}, SMCharges.Q S.val 0 = 0 → SMACCs.accGrav S.val = 0"
theorem p11_rt_84 : p11_r_84 := @_root_.SM.SMNoGrav.One.accGrav_Q_zero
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
end SM.SMNoGrav.One
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_85 "∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}, (∀ (x : SULieAlgebra n ℂ), Commute M ↑x) → ∀ (N : Matrix (Fin n) (Fin n) ℂ), Commute M N"
p11_prop p11_r_85 "∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}, (∀ (x : SULieAlgebra n ℂ), Commute M ↑x) → ∀ (N : Matrix (Fin n) (Fin n) ℂ), Commute M N"
theorem p11_rt_85 : p11_r_85 := @_root_.SULieAlgebra.commute_of_forall_commute_val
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_86 "∀ {n : ℕ}, Module.finrank ℂ (SULieAlgebra.Complexification n) = n ^ 2 - 1"
p11_prop p11_r_86 "∀ {n : ℕ}, Module.finrank ℂ (SULieAlgebra.Complexification n) = n ^ 2 - 1"
theorem p11_rt_86 : p11_r_86 := @_root_.SULieAlgebra.finrank_complexification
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_87 "∀ {n : ℕ}, Module.finrank ℝ (SULieAlgebra n ℂ) = n ^ 2 - 1"
p11_prop p11_r_87 "∀ {n : ℕ}, Module.finrank ℝ (SULieAlgebra n ℂ) = n ^ 2 - 1"
theorem p11_rt_87 : p11_r_87 := @_root_.SULieAlgebra.finrank_eq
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_88 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), SULieAlgebra.ofTracelessℂ (SULieAlgebra.toMatrixℂ A) ⋯ = A"
p11_prop p11_r_88 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), SULieAlgebra.ofTracelessℂ (SULieAlgebra.toMatrixℂ A) ⋯ = A"
theorem p11_rt_88 : p11_r_88 := @_root_.SULieAlgebra.ofTracelessℂ_toMatrixℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_89 "∀ {n : ℕ}, SULieAlgebra.toMatrixℂ.range = (Matrix.traceLinearMap (Fin n) ℂ ℂ).ker"
p11_prop p11_r_89 "∀ {n : ℕ}, SULieAlgebra.toMatrixℂ.range = (Matrix.traceLinearMap (Fin n) ℂ ℂ).ker"
theorem p11_rt_89 : p11_r_89 := @_root_.SULieAlgebra.range_toMatrixℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_90 "∀ {n : ℕ} {R : Type u_1} [inst : CommRing R] [inst_1 : StarRing R] [inst_2 : Algebra ℝ R] [inst_3 : StarModule ℝ R] (x : SULieAlgebra n R), star ↑x = ↑x"
p11_prop p11_r_90 "∀ {n : ℕ} {R : Type u_1} [inst : CommRing R] [inst_1 : StarRing R] [inst_2 : Algebra ℝ R] [inst_3 : StarModule ℝ R] (x : SULieAlgebra n R), star ↑x = ↑x"
theorem p11_rt_90 : p11_r_90 := @_root_.SULieAlgebra.star_val_eq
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
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_91 "∀ {n : ℕ} {W : Submodule ℂ (SULieAlgebra.Complexification n)}, (∀ (p q : Fin n) (h : p ≠ q), SULieAlgebra.singleℂ p q h ∈ W) → (∀ (p q : Fin n), SULieAlgebra.diagDiffℂ p q ∈ W) → W = ⊤"
p11_prop p11_r_91 "∀ {n : ℕ} {W : Submodule ℂ (SULieAlgebra.Complexification n)}, (∀ (p q : Fin n) (h : p ≠ q), SULieAlgebra.singleℂ p q h ∈ W) → (∀ (p q : Fin n), SULieAlgebra.diagDiffℂ p q ∈ W) → W = ⊤"
theorem p11_rt_91 : p11_r_91 := @_root_.SULieAlgebra.submodule_eq_top_of_singleℂ_mem_of_diagDiffℂ_mem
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
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_92 "∀ {n : ℕ}, Function.Injective ⇑SULieAlgebra.toMatrixℂ"
p11_prop p11_r_92 "∀ {n : ℕ}, Function.Injective ⇑SULieAlgebra.toMatrixℂ"
theorem p11_rt_92 : p11_r_92 := @_root_.SULieAlgebra.toMatrixℂ_injective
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
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_93 "∀ {n : ℕ} (A B : SULieAlgebra.Complexification n),\n  SULieAlgebra.toMatrixℂ ⁅A, B⁆ = Complex.I • (SULieAlgebra.toMatrixℂ A * SULieAlgebra.toMatrixℂ B - SULieAlgebra.toMatrixℂ B * SULieAlgebra.toMatrixℂ A)"
p11_prop p11_r_93 "∀ {n : ℕ} (A B : SULieAlgebra.Complexification n),\n  SULieAlgebra.toMatrixℂ ⁅A, B⁆ = Complex.I • (SULieAlgebra.toMatrixℂ A * SULieAlgebra.toMatrixℂ B - SULieAlgebra.toMatrixℂ B * SULieAlgebra.toMatrixℂ A)"
theorem p11_rt_93 : p11_r_93 := @_root_.SULieAlgebra.toMatrixℂ_lie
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_94 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), (SULieAlgebra.toMatrixℂ A).trace = 0"
p11_prop p11_r_94 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), (SULieAlgebra.toMatrixℂ A).trace = 0"
theorem p11_rt_94 : p11_r_94 := @_root_.SULieAlgebra.trace_toMatrixℂ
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
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
p11_prop p11_c_95 "∀ {n : ℕ} {R : Type u_1} [inst : CommRing R] [inst_1 : StarRing R] [inst_2 : Algebra ℝ R] [inst_3 : StarModule ℝ R] (x : SULieAlgebra n R), (↑x).trace = 0"
p11_prop p11_r_95 "∀ {n : ℕ} {R : Type u_1} [inst : CommRing R] [inst_1 : StarRing R] [inst_2 : Algebra ℝ R] [inst_3 : StarModule ℝ R] (x : SULieAlgebra n R), (↑x).trace = 0"
theorem p11_rt_95 : p11_r_95 := @_root_.SULieAlgebra.trace_val_eq_zero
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
end SULieAlgebra
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
p11_prop p11_c_96 "∀ (f : Space→d[ℝ] ℝ), Space.distCurl (Space.distGrad f) = 0"
p11_prop p11_r_96 "∀ (f : Space→d[ℝ] ℝ), Space.distCurl (Space.distGrad f) = 0"
theorem p11_rt_96 : p11_r_96 := @_root_.Space.distCurl_distGrad_eq_zero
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
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
p11_prop p11_c_97 "∀ (f : Space → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 f → Space.curl f = 0 → f = Space.grad fun x => ∫ (t : ℝ) in 0..1, inner ℝ (f (t • x)) (Space.basis.repr x)"
p11_prop p11_r_97 "∀ (f : Space → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 f → Space.curl f = 0 → f = Space.grad fun x => ∫ (t : ℝ) in 0..1, inner ℝ (f (t • x)) (Space.basis.repr x)"
theorem p11_rt_97 : p11_r_97 := @_root_.Space.eq_grad_integral_of_curl_zero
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
open SchwartzMap NNReal Physlib
open MeasureTheory
open Distribution
p11_prop p11_c_98 "∀ (m : ℕ), (⇑Space.distLaplacian)^[m + 1] (Space.distOfFunction (fun x => ‖x‖ ^ 1) ⋯) = Space.oddNormIteratedLaplacianCoeff m • Physlib.Distribution.diracDelta ℝ 0"
p11_prop p11_r_98 "∀ (m : ℕ), (⇑Space.distLaplacian)^[m + 1] (Space.distOfFunction (fun x => ‖x‖ ^ 1) ⋯) = Space.oddNormIteratedLaplacianCoeff m • Physlib.Distribution.diracDelta ℝ 0"
theorem p11_rt_98 : p11_r_98 := @_root_.Space.iterated_distLaplacian_norm_zpow_odd_eq_smul_diracDelta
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
namespace Space
open MeasureTheory Function
p11_prop p11_c_99 "∀ (d : ℕ) (ε : ℝˣ) (s : ℝ) (x : Space d), 0 < Space.normRegularizedPow d (↑ε) s x"
p11_prop p11_r_99 "∀ (d : ℕ) (ε : ℝˣ) (s : ℝ) (x : Space d), 0 < Space.normRegularizedPow d (↑ε) s x"
theorem p11_rt_99 : p11_r_99 := @_root_.Space.normRegularizedPow_pos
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
end Space
end
noncomputable section
namespace Space
open SchwartzMap NNReal Physlib
open MeasureTheory
open Distribution
p11_prop p11_c_100 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
p11_prop p11_r_100 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
theorem p11_rt_100 : p11_r_100 := @_root_.Space.oddNormIteratedLaplacianCoeff_ne_zero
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
end Space
end
noncomputable section
namespace StandardModel.HiggsField.EffectivePotential.IsInvariant
open SpaceTime
p11_prop p11_c_101 "∀ {φ1 φ2 : StandardModel.HiggsVec} {V : StandardModel.HiggsField.EffectivePotential}, V.IsInvariant → ‖φ1‖ = ‖φ2‖ → V φ1 = V φ2"
p11_prop p11_r_101 "∀ {φ1 φ2 : StandardModel.HiggsVec} {V : StandardModel.HiggsField.EffectivePotential}, V.IsInvariant → ‖φ1‖ = ‖φ2‖ → V φ1 = V φ2"
theorem p11_rt_101 : p11_r_101 := @_root_.StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_of_norm_eq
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
end StandardModel.HiggsField.EffectivePotential.IsInvariant
end
noncomputable section
namespace StandardModel.HiggsField.EffectivePotential.IsInvariant
open SpaceTime
p11_prop p11_c_102 "∀ {φ1 φ2 : StandardModel.HiggsVec} {V : StandardModel.HiggsField.EffectivePotential}, V.IsInvariant → (∃ g, (StandardModel.HiggsVec.repGaugeGroupI g) φ2 = φ1) → V φ1 = V φ2"
p11_prop p11_r_102 "∀ {φ1 φ2 : StandardModel.HiggsVec} {V : StandardModel.HiggsField.EffectivePotential}, V.IsInvariant → (∃ g, (StandardModel.HiggsVec.repGaugeGroupI g) φ2 = φ1) → V φ1 = V φ2"
theorem p11_rt_102 : p11_r_102 := @_root_.StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_on_orbits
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
end StandardModel.HiggsField.EffectivePotential.IsInvariant
end
noncomputable section
namespace StandardModel.HiggsField.EffectivePotential
open SpaceTime
p11_prop p11_c_103 "∀ {V : StandardModel.HiggsField.EffectivePotential} {n : ℕ}, V.HasMaxMassDimLE n → V.IsInvariant → ∀ (φ : StandardModel.HiggsVec), ∃ c, V φ = ∑ m, c m • ‖φ‖ ^ (2 * ↑m)"
p11_prop p11_r_103 "∀ {V : StandardModel.HiggsField.EffectivePotential} {n : ℕ}, V.HasMaxMassDimLE n → V.IsInvariant → ∀ (φ : StandardModel.HiggsVec), ∃ c, V φ = ∑ m, c m • ‖φ‖ ^ (2 * ↑m)"
theorem p11_rt_103 : p11_r_103 := @_root_.StandardModel.HiggsField.EffectivePotential.apply_eq_sum_norm_pow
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
end StandardModel.HiggsField.EffectivePotential
end
noncomputable section
namespace SuperSymmetry.SU5.ChargeSpectrum
p11_prop p11_c_104 "SuperSymmetry.SU5.ChargeSpectrum.ZModCharges 5 = ∅"
p11_prop p11_r_104 "SuperSymmetry.SU5.ChargeSpectrum.ZModCharges 5 = ∅"
theorem p11_rt_104 : p11_r_104 := @_root_.SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_five_eq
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
end SuperSymmetry.SU5.ChargeSpectrum
end
noncomputable section
namespace SuperSymmetry.SU5.ChargeSpectrum
p11_prop p11_c_105 "SuperSymmetry.SU5.ChargeSpectrum.ZModCharges 1 = ∅"
p11_prop p11_r_105 "SuperSymmetry.SU5.ChargeSpectrum.ZModCharges 1 = ∅"
theorem p11_rt_105 : p11_r_105 := @_root_.SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_one_eq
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
end SuperSymmetry.SU5.ChargeSpectrum
end
noncomputable section
namespace SuperSymmetry.SU5.ChargeSpectrum
p11_prop p11_c_106 "SuperSymmetry.SU5.ChargeSpectrum.ZModCharges 3 = ∅"
p11_prop p11_r_106 "SuperSymmetry.SU5.ChargeSpectrum.ZModCharges 3 = ∅"
theorem p11_rt_106 : p11_r_106 := @_root_.SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_three_eq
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
end SuperSymmetry.SU5.ChargeSpectrum
end
noncomputable section
namespace SuperSymmetry.SU5.ChargeSpectrum
p11_prop p11_c_107 "SuperSymmetry.SU5.ChargeSpectrum.ZModCharges 2 = ∅"
p11_prop p11_r_107 "SuperSymmetry.SU5.ChargeSpectrum.ZModCharges 2 = ∅"
theorem p11_rt_107 : p11_r_107 := @_root_.SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_two_eq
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
end SuperSymmetry.SU5.ChargeSpectrum
end
noncomputable section
namespace Tensor.Color
p11_prop p11_c_108 "∀ {K : Type} (c : Tensor.Color K), c.dual.dual = c"
p11_prop p11_r_108 "∀ {K : Type} (c : Tensor.Color K), c.dual.dual = c"
theorem p11_rt_108 : p11_r_108 := @_root_.Tensor.Color.dual_dual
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
end Tensor.Color
end
noncomputable section
namespace UnitaryOneParameterGroup
p11_prop p11_c_109 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (U : UnitaryOneParameterGroup H) (t : ℝ), Commute U.generator (↑U t)"
p11_prop p11_r_109 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (U : UnitaryOneParameterGroup H) (t : ℝ), Commute U.generator (↑U t)"
theorem p11_rt_109 : p11_r_109 := @_root_.UnitaryOneParameterGroup.commute_generator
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
end UnitaryOneParameterGroup
end
noncomputable section
namespace UnitaryOneParameterGroup
p11_prop p11_c_110 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (self : UnitaryOneParameterGroup H), Continuous ⇑↑self"
p11_prop p11_r_110 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (self : UnitaryOneParameterGroup H), Continuous ⇑↑self"
theorem p11_rt_110 : p11_r_110 := @_root_.UnitaryOneParameterGroup.continuous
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
end UnitaryOneParameterGroup
end
noncomputable section
namespace UnitaryOneParameterGroup
p11_prop p11_c_111 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (U : UnitaryOneParameterGroup H), IsSelfAdjoint U.generator"
p11_prop p11_r_111 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (U : UnitaryOneParameterGroup H), IsSelfAdjoint U.generator"
theorem p11_rt_111 : p11_r_111 := @_root_.UnitaryOneParameterGroup.generator_isSelfAdjoint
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
end UnitaryOneParameterGroup
end
noncomputable section
namespace UnitaryOneParameterGroup
p11_prop p11_c_112 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (self : UnitaryOneParameterGroup H) (t : ℝ), ↑self t ∈ unitary (H →L[ℂ] H)"
p11_prop p11_r_112 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (self : UnitaryOneParameterGroup H) (t : ℝ), ↑self t ∈ unitary (H →L[ℂ] H)"
theorem p11_rt_112 : p11_r_112 := @_root_.UnitaryOneParameterGroup.mem_unitary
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
end UnitaryOneParameterGroup
end
noncomputable section
namespace WickContraction
open FieldSpecification
open Physlib.List
open FieldStatistic
open Nat
p11_prop p11_c_113 "∀ {n : ℕ}, Even n → Fintype.card { c // c.IsFull } = (n - 1).doubleFactorial"
p11_prop p11_r_113 "∀ {n : ℕ}, Even n → Fintype.card { c // c.IsFull } = (n - 1).doubleFactorial"
theorem p11_rt_113 : p11_r_113 := @_root_.WickContraction.card_of_isfull_even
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
end WickContraction
end
noncomputable section
namespace WickContraction
open FieldSpecification
open Physlib.List
open FieldStatistic
open Nat
p11_prop p11_c_114 "∀ {n : ℕ}, Odd n → Fintype.card { c // c.IsFull } = 0"
p11_prop p11_r_114 "∀ {n : ℕ}, Odd n → Fintype.card { c // c.IsFull } = 0"
theorem p11_rt_114 : p11_r_114 := @_root_.WickContraction.card_of_isfull_odd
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
end WickContraction
end
noncomputable section
namespace complexLorentzTensor
open Matrix
open MatrixGroups
open Complex
open TensorProduct
open TensorSpecies
open Tensor
p11_prop p11_c_115 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.coMetric) complexLorentzTensor.contrMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.coContrUnit"
p11_prop p11_r_115 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.coMetric) complexLorentzTensor.contrMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.coContrUnit"
theorem p11_rt_115 : p11_r_115 := @_root_.complexLorentzTensor.coMetric_contr_contrMetric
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Matrix
open MatrixGroups
open Complex
open TensorProduct
open TensorSpecies
open Tensor
p11_prop p11_c_116 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.contrMetric) complexLorentzTensor.coMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.contrCoUnit"
p11_prop p11_r_116 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.contrMetric) complexLorentzTensor.coMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.contrCoUnit"
theorem p11_rt_116 : p11_r_116 := @_root_.complexLorentzTensor.contrMetric_contr_coMetric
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Matrix
open MatrixGroups
open Complex
open TensorProduct
open TensorSpecies
open Tensor
p11_prop p11_c_117 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.dualLeftMetric) complexLorentzTensor.leftMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.dualLeftLeftUnit"
p11_prop p11_r_117 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.dualLeftMetric) complexLorentzTensor.leftMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.dualLeftLeftUnit"
theorem p11_rt_117 : p11_r_117 := @_root_.complexLorentzTensor.dualLeftMetric_contr_leftMetric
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Matrix
open MatrixGroups
open Complex
open TensorProduct
open TensorSpecies
open Tensor
p11_prop p11_c_118 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.dualRightMetric) complexLorentzTensor.rightMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.dualRightRightUnit"
p11_prop p11_r_118 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.dualRightMetric) complexLorentzTensor.rightMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.dualRightRightUnit"
theorem p11_rt_118 : p11_r_118 := @_root_.complexLorentzTensor.dualRightMetric_contr_rightMetric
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Matrix
open MatrixGroups
open Complex
open TensorProduct
open TensorSpecies
open Tensor
p11_prop p11_c_119 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.leftMetric) complexLorentzTensor.dualLeftMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.leftDualLeftUnit"
p11_prop p11_r_119 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.leftMetric) complexLorentzTensor.dualLeftMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.leftDualLeftUnit"
theorem p11_rt_119 : p11_r_119 := @_root_.complexLorentzTensor.leftMetric_contr_dualLeftMetric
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
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Matrix
open MatrixGroups
open Complex
open TensorProduct
open TensorSpecies
open Tensor
p11_prop p11_c_120 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.rightMetric) complexLorentzTensor.dualRightMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.rightDualRightUnit"
p11_prop p11_r_120 "(TensorSpecies.Tensor.contrT 2 1 2 ⋯) ((TensorSpecies.Tensor.prodT complexLorentzTensor.rightMetric) complexLorentzTensor.dualRightMetric) =\n  (TensorSpecies.Tensor.permT ![0, 1] ⋯) complexLorentzTensor.rightDualRightUnit"
theorem p11_rt_120 : p11_r_120 := @_root_.complexLorentzTensor.rightMetric_contr_dualRightMetric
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
end complexLorentzTensor
end
noncomputable section
p11_prop p11_c_121 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {H : ℝ × ℝ → F} {s τ : ℝ},\n  ContDiffAt ℝ 2 H (s, τ) → deriv (fun σ => (fderiv ℝ H (s, σ)) (1, 0)) τ = (fderiv ℝ (fun p => (fderiv ℝ H p) (0, 1)) (s, τ)) (1, 0)"
p11_prop p11_r_121 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {H : ℝ × ℝ → F} {s τ : ℝ},\n  ContDiffAt ℝ 2 H (s, τ) → deriv (fun σ => (fderiv ℝ H (s, σ)) (1, 0)) τ = (fderiv ℝ (fun p => (fderiv ℝ H p) (0, 1)) (s, τ)) (1, 0)"
theorem p11_rt_121 : p11_r_121 := @_root_.deriv_fderiv_apply_comm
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
end
noncomputable section
open Matrix Complex
p11_prop p11_c_122 "∀ (θ : Fin 3 → ℝ), ↑(diagPhaseUnitary θ) = diagPhase θ"
p11_prop p11_r_122 "∀ (θ : Fin 3 → ℝ), ↑(diagPhaseUnitary θ) = diagPhase θ"
theorem p11_rt_122 : p11_r_122 := @_root_.diagPhaseShift_coe_matrix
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
end
noncomputable section
open Matrix Complex
p11_prop p11_c_123 "∀ (θ φ : Fin 3 → ℝ), diagPhase θ * diagPhase φ = diagPhase (θ + φ)"
p11_prop p11_r_123 "∀ (θ φ : Fin 3 → ℝ), diagPhase θ * diagPhase φ = diagPhase (θ + φ)"
theorem p11_rt_123 : p11_r_123 := @_root_.diagPhase_mul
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
end
noncomputable section
open Matrix Complex
p11_prop p11_c_124 "(diagPhase fun x => 0) = 1"
p11_prop p11_r_124 "(diagPhase fun x => 0) = 1"
theorem p11_rt_124 : p11_r_124 := @_root_.diagPhase_zero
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
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_125 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {x : F},\n  DifferentiableAt ℝ f x → DifferentiableAt ℝ g x → gradient (fun y => f y + g y) x = gradient f x + gradient g x"
p11_prop p11_r_125 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f g : F → ℝ} {x : F},\n  DifferentiableAt ℝ f x → DifferentiableAt ℝ g x → gradient (fun y => f y + g y) x = gradient f x + gradient g x"
theorem p11_rt_125 : p11_r_125 := @_root_.gradient_add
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
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_126 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} (c : ℝ) (x : F), gradient (fun y => f y + c) x = gradient f x"
p11_prop p11_r_126 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} (c : ℝ) (x : F), gradient (fun y => f y + c) x = gradient f x"
theorem p11_rt_126 : p11_r_126 := @_root_.gradient_add_const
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
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_127 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {x : F} (c : ℝ),\n  DifferentiableAt ℝ f x → gradient (fun y => c * f y) x = c • gradient f x"
p11_prop p11_r_127 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {f : F → ℝ} {x : F} (c : ℝ),\n  DifferentiableAt ℝ f x → gradient (fun y => c * f y) x = c • gradient f x"
theorem p11_rt_127 : p11_r_127 := @_root_.gradient_const_mul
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
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_128 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), gradient (fun y => y.ofLp i) x = EuclideanSpace.single i 1"
p11_prop p11_r_128 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), gradient (fun y => y.ofLp i) x = EuclideanSpace.single i 1"
theorem p11_rt_128 : p11_r_128 := @_root_.gradient_coord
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
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_129 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), HasGradientAt (fun y => y.ofLp i) (EuclideanSpace.single i 1) x"
p11_prop p11_r_129 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), HasGradientAt (fun y => y.ofLp i) (EuclideanSpace.single i 1) x"
theorem p11_rt_129 : p11_r_129 := @_root_.hasGradientAt_coord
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
end
noncomputable section
open InnerProductSpace
p11_prop p11_c_130 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {x : F}, x ≠ 0 → HasGradientAt (fun y => ‖y‖) (‖x‖⁻¹ • x) x"
p11_prop p11_r_130 "∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : InnerProductSpace ℝ F] [inst_2 : CompleteSpace F] {x : F}, x ≠ 0 → HasGradientAt (fun y => ‖y‖) (‖x‖⁻¹ • x) x"
theorem p11_rt_130 : p11_r_130 := @_root_.hasGradientAt_norm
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
end
run_cmd Lean.logInfo "P11_BATCH_COMPLETE"
