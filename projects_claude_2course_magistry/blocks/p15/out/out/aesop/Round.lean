import Physlib
import Lean
open Lean Elab Command Meta Term
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
universe u u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 v w

private partial def p15Rename (expr : Expr) : Expr :=
  expr.replace fun
    | .forallE n type body bi =>
      some (.forallE (Name.mkSimple (n.toString ++ "_p15")) (p15Rename type) (p15Rename body) bi)
    | .lam n type body bi =>
      some (.lam (Name.mkSimple (n.toString ++ "_p15")) (p15Rename type) (p15Rename body) bi)
    | _ => none

-- Prefer permuting premises, then ordinary arguments. Keep implicit/instance
-- binder order and never move an argument before one that its type uses.
private def p15Reorder (args : Array Expr) (wantProps : Bool) : MetaM (Option (Array Expr)) := do
  for i in [:args.size - 1] do
    let a := args[i]!
    let b := args[i + 1]!
    let da ← a.fvarId!.getDecl
    let db ← b.fvarId!.getDecl
    if da.binderInfo.isExplicit && db.binderInfo.isExplicit &&
        (← isProp da.type) == wantProps && (← isProp db.type) == wantProps &&
        !(db.type.containsFVar a.fvarId!) then
      return some ((args.set! i b).set! (i + 1) a)
  return none

elab "p15_reference% " id:ident : term => do
  return (← getConstInfo id.getId).type

elab "p15_control% " id:ident : term => do
  let refType := (← getConstInfo id.getId).type
  forallTelescope refType fun args body => do
    let premises ← p15Reorder args true
    let reordered ← match premises with
      | some xs => pure (some xs)
      | none => p15Reorder args false
    let control ← mkForallFVars (reordered.getD args) body
    let renamed := p15Rename control
    if reordered.isSome then
      logInfoAt id "P15_PERMUTED"
    if (control.find? fun e => e.isForall || e.isLambda).isSome then
      logInfoAt id "P15_RENAMED"
    return renamed

-- Both sides of the implication must be checked at the same universe levels.
elab "p15_imp% " source:ident target:ident : term => do
  let prop (id : Ident) : TermElabM Expr := do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    let info ← getConstInfo name
    let levels := (List.range info.numLevelParams).map fun i =>
      Level.param (Name.mkSimple ("p15_u" ++ toString i))
    return mkConst name levels
  mkArrow (← prop source) (← prop target)

elab "p15_prop " id:ident input:str : command => do
  match Parser.runParserCategory (← getEnv) `term input.getString with
  | .error msg => throwErrorAt input msg
  | .ok parsed =>
    let pos := input.raw.getPos?.getD 0
    let endPos := input.raw.getTailPos?.getD pos
    let proposition : TSyntax `term :=
      ⟨parsed.rewriteBottomUp fun stx => stx.setInfo (.synthetic pos endPos true)⟩
    elabCommand (← `(command| abbrev $id : Prop := $proposition))

-- Audit the proof (including dependencies) and restore the environment
-- so later tactic searches cannot reuse earlier proofs from this batch.
elab "p15_prove " id:ident " : " type:term " := " proof:term : command => withRef id do
  let env ← getEnv
  try
    elabCommand (← `(command| theorem $id : $type := $proof))
    elabCommand (← `(command| #print axioms $id))
  finally
    setEnv env
noncomputable section
open KroneckerDelta
abbrev p15_ref_0 : Prop := p15_reference% leviCivitaSymbol_eq_zero_of_eq
abbrev p15_control_0 : Prop := p15_control% leviCivitaSymbol_eq_zero_of_eq
p15_prop p15_mutant_0 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i ≠ g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_0 : p15_imp% p15_ref_0 p15_control_0 := by
  intro h
  unfold p15_ref_0 at h
  unfold p15_control_0
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_0 : p15_imp% p15_control_0 p15_ref_0 := by
  intro h
  unfold p15_control_0 at h
  unfold p15_ref_0
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_0 : p15_imp% p15_ref_0 p15_mutant_0 := by
  intro h
  unfold p15_ref_0 at h
  unfold p15_mutant_0
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_0 : p15_imp% p15_mutant_0 p15_ref_0 := by
  intro h
  unfold p15_mutant_0 at h
  unfold p15_ref_0
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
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
abbrev p15_ref_1 : Prop := p15_reference% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
abbrev p15_control_1 : Prop := p15_control% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p15_prop p15_mutant_1 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun (v : HiggsVec) i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 1}"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_1 : p15_imp% p15_ref_1 p15_control_1 := by
  intro h
  unfold p15_ref_1 at h
  unfold p15_control_1
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_1 : p15_imp% p15_control_1 p15_ref_1 := by
  intro h
  unfold p15_control_1 at h
  unfold p15_ref_1
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_1 : p15_imp% p15_ref_1 p15_mutant_1 := by
  intro h
  unfold p15_ref_1 at h
  unfold p15_mutant_1
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_1 : p15_imp% p15_mutant_1 p15_ref_1 := by
  intro h
  unfold p15_mutant_1 at h
  unfold p15_ref_1
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end StandardModel.HiggsVec
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p15_ref_2 : Prop := p15_reference% ClassicalMechanics.poissonBracket_const_mul_right
abbrev p15_control_2 : Prop := p15_control% ClassicalMechanics.poissonBracket_const_mul_right
p15_prop p15_mutant_2 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket g (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_2 : p15_imp% p15_ref_2 p15_control_2 := by
  intro h
  unfold p15_ref_2 at h
  unfold p15_control_2
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_2 : p15_imp% p15_control_2 p15_ref_2 := by
  intro h
  unfold p15_control_2 at h
  unfold p15_ref_2
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_2 : p15_imp% p15_ref_2 p15_mutant_2 := by
  intro h
  unfold p15_ref_2 at h
  unfold p15_mutant_2
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_2 : p15_imp% p15_mutant_2 p15_ref_2 := by
  intro h
  unfold p15_mutant_2 at h
  unfold p15_ref_2
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end ClassicalMechanics
end
noncomputable section
open KroneckerDelta
abbrev p15_ref_3 : Prop := p15_reference% leviCivitaSymbol_eq_prod_prod_Ioi
abbrev p15_control_3 : Prop := p15_control% leviCivitaSymbol_eq_prod_prod_Ioi
p15_prop p15_mutant_3 "∀ {n : ℤ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_3 : p15_imp% p15_ref_3 p15_control_3 := by
  intro h
  unfold p15_ref_3 at h
  unfold p15_control_3
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_3 : p15_imp% p15_control_3 p15_ref_3 := by
  intro h
  unfold p15_control_3 at h
  unfold p15_ref_3
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_3 : p15_imp% p15_ref_3 p15_mutant_3 := by
  intro h
  unfold p15_ref_3 at h
  unfold p15_mutant_3
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_3 : p15_imp% p15_mutant_3 p15_ref_3 := by
  intro h
  unfold p15_mutant_3 at h
  unfold p15_ref_3
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p15_ref_4 : Prop := p15_reference% PositiveRealUnitCore.scale_div
abbrev p15_control_4 : Prop := p15_control% PositiveRealUnitCore.scale_div
p15_prop p15_mutant_4 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 ≤ ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_4 : p15_imp% p15_ref_4 p15_control_4 := by
  intro h
  unfold p15_ref_4 at h
  unfold p15_control_4
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_4 : p15_imp% p15_control_4 p15_ref_4 := by
  intro h
  unfold p15_control_4 at h
  unfold p15_ref_4
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_4 : p15_imp% p15_ref_4 p15_mutant_4 := by
  intro h
  unfold p15_ref_4 at h
  unfold p15_mutant_4
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_4 : p15_imp% p15_mutant_4 p15_ref_4 := by
  intro h
  unfold p15_mutant_4 at h
  unfold p15_ref_4
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end PositiveRealUnitCore
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p15_ref_5 : Prop := p15_reference% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
abbrev p15_control_5 : Prop := p15_control% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p15_prop p15_mutant_5 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h - SULieAlgebra.singleℂ q p h.symm)"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_5 : p15_imp% p15_ref_5 p15_control_5 := by
  intro h
  unfold p15_ref_5 at h
  unfold p15_control_5
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_5 : p15_imp% p15_control_5 p15_ref_5 := by
  intro h
  unfold p15_control_5 at h
  unfold p15_ref_5
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_5 : p15_imp% p15_ref_5 p15_mutant_5 := by
  intro h
  unfold p15_ref_5 at h
  unfold p15_mutant_5
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_5 : p15_imp% p15_mutant_5 p15_ref_5 := by
  intro h
  unfold p15_mutant_5 at h
  unfold p15_ref_5
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end SULieAlgebra
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p15_ref_6 : Prop := p15_reference% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
abbrev p15_control_6 : Prop := p15_control% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p15_prop p15_mutant_6 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w ≠ ∑ i, v.components i * w.components i"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_6 : p15_imp% p15_ref_6 p15_control_6 := by
  intro h
  unfold p15_ref_6 at h
  unfold p15_control_6
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_6 : p15_imp% p15_control_6 p15_ref_6 := by
  intro h
  unfold p15_control_6 at h
  unfold p15_ref_6
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_6 : p15_imp% p15_ref_6 p15_mutant_6 := by
  intro h
  unfold p15_ref_6 at h
  unfold p15_mutant_6
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_6 : p15_imp% p15_mutant_6 p15_ref_6 := by
  intro h
  unfold p15_mutant_6 at h
  unfold p15_ref_6
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p15_ref_7 : Prop := p15_reference% SULieAlgebra.isIrreducible_adjointℂ
abbrev p15_control_7 : Prop := p15_control% SULieAlgebra.isIrreducible_adjointℂ
p15_prop p15_mutant_7 "∀ {n : ℕ}, 4 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_7 : p15_imp% p15_ref_7 p15_control_7 := by
  intro h
  unfold p15_ref_7 at h
  unfold p15_control_7
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_7 : p15_imp% p15_control_7 p15_ref_7 := by
  intro h
  unfold p15_control_7 at h
  unfold p15_ref_7
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_7 : p15_imp% p15_ref_7 p15_mutant_7 := by
  intro h
  unfold p15_ref_7 at h
  unfold p15_mutant_7
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_7 : p15_imp% p15_mutant_7 p15_ref_7 := by
  intro h
  unfold p15_mutant_7 at h
  unfold p15_ref_7
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end SULieAlgebra
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p15_ref_8 : Prop := p15_reference% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
abbrev p15_control_8 : Prop := p15_control% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p15_prop p15_mutant_8 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics ↔ ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_8 : p15_imp% p15_ref_8 p15_control_8 := by
  intro h
  unfold p15_ref_8 at h
  unfold p15_control_8
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_8 : p15_imp% p15_control_8 p15_ref_8 := by
  intro h
  unfold p15_control_8 at h
  unfold p15_ref_8
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_8 : p15_imp% p15_ref_8 p15_mutant_8 := by
  intro h
  unfold p15_ref_8 at h
  unfold p15_mutant_8
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_8 : p15_imp% p15_mutant_8 p15_ref_8 := by
  intro h
  unfold p15_mutant_8 at h
  unfold p15_ref_8
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p15_ref_9 : Prop := p15_reference% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
abbrev p15_control_9 : Prop := p15_control% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p15_prop p15_mutant_9 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 0)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_9 : p15_imp% p15_ref_9 p15_control_9 := by
  intro h
  unfold p15_ref_9 at h
  unfold p15_control_9
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_9 : p15_imp% p15_control_9 p15_ref_9 := by
  intro h
  unfold p15_control_9 at h
  unfold p15_ref_9
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_9 : p15_imp% p15_ref_9 p15_mutant_9 := by
  intro h
  unfold p15_ref_9 at h
  unfold p15_mutant_9
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_9 : p15_imp% p15_mutant_9 p15_ref_9 := by
  intro h
  unfold p15_mutant_9 at h
  unfold p15_ref_9
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p15_ref_10 : Prop := p15_reference% SM.toSpecies_sum_invariant
abbrev p15_control_10 : Prop := p15_control% SM.toSpecies_sum_invariant
p15_prop p15_mutant_10 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a =≥ a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_10 : p15_imp% p15_ref_10 p15_control_10 := by
  intro h
  unfold p15_ref_10 at h
  unfold p15_control_10
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_10 : p15_imp% p15_control_10 p15_ref_10 := by
  intro h
  unfold p15_control_10 at h
  unfold p15_ref_10
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_10 : p15_imp% p15_ref_10 p15_mutant_10 := by
  intro h
  unfold p15_ref_10 at h
  unfold p15_mutant_10
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_10 : p15_imp% p15_mutant_10 p15_ref_10 := by
  intro h
  unfold p15_mutant_10 at h
  unfold p15_ref_10
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end SM
end
noncomputable section
namespace Space
abbrev p15_ref_11 : Prop := p15_reference% Space.deriv_dual
abbrev p15_control_11 : Prop := p15_control% Space.deriv_dual
p15_prop p15_mutant_11 "∀ {d : ℤ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_11 : p15_imp% p15_ref_11 p15_control_11 := by
  intro h
  unfold p15_ref_11 at h
  unfold p15_control_11
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_11 : p15_imp% p15_control_11 p15_ref_11 := by
  intro h
  unfold p15_control_11 at h
  unfold p15_ref_11
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_11 : p15_imp% p15_ref_11 p15_mutant_11 := by
  intro h
  unfold p15_ref_11 at h
  unfold p15_mutant_11
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_11 : p15_imp% p15_mutant_11 p15_ref_11 := by
  intro h
  unfold p15_mutant_11 at h
  unfold p15_ref_11
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end Space
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p15_ref_12 : Prop := p15_reference% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
abbrev p15_control_12 : Prop := p15_control% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p15_prop p15_mutant_12 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u ↔ ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_12 : p15_imp% p15_ref_12 p15_control_12 := by
  intro h
  unfold p15_ref_12 at h
  unfold p15_control_12
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_12 : p15_imp% p15_control_12 p15_ref_12 := by
  intro h
  unfold p15_control_12 at h
  unfold p15_ref_12
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_12 : p15_imp% p15_ref_12 p15_mutant_12 := by
  intro h
  unfold p15_ref_12 at h
  unfold p15_mutant_12
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_12 : p15_imp% p15_mutant_12 p15_ref_12 := by
  intro h
  unfold p15_mutant_12 at h
  unfold p15_ref_12
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end Lorentz.Vector
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p15_ref_13 : Prop := p15_reference% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
abbrev p15_control_13 : Prop := p15_control% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p15_prop p15_mutant_13 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f ↔ ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_13 : p15_imp% p15_ref_13 p15_control_13 := by
  intro h
  unfold p15_ref_13 at h
  unfold p15_control_13
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_13 : p15_imp% p15_control_13 p15_ref_13 := by
  intro h
  unfold p15_control_13 at h
  unfold p15_ref_13
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_13 : p15_imp% p15_ref_13 p15_mutant_13 := by
  intro h
  unfold p15_ref_13 at h
  unfold p15_mutant_13
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_13 : p15_imp% p15_mutant_13 p15_ref_13 := by
  intro h
  unfold p15_mutant_13 at h
  unfold p15_ref_13
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p15_ref_14 : Prop := p15_reference% Fermion.DualRightHandedWeyl.eq_smul_contr
abbrev p15_control_14 : Prop := p15_control% Fermion.DualRightHandedWeyl.eq_smul_contr
p15_prop p15_mutant_14 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B ≠ z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_14 : p15_imp% p15_ref_14 p15_control_14 := by
  intro h
  unfold p15_ref_14 at h
  unfold p15_control_14
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_14 : p15_imp% p15_control_14 p15_ref_14 := by
  intro h
  unfold p15_control_14 at h
  unfold p15_ref_14
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_14 : p15_imp% p15_ref_14 p15_mutant_14 := by
  intro h
  unfold p15_ref_14 at h
  unfold p15_mutant_14
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_14 : p15_imp% p15_mutant_14 p15_ref_14 := by
  intro h
  unfold p15_mutant_14 at h
  unfold p15_ref_14
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p15_ref_15 : Prop := p15_reference% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
abbrev p15_control_15 : Prop := p15_control% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p15_prop p15_mutant_15 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) (by fin_cases i <;> rfl)) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) (by fin_cases j <;> rfl)) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) (by fin_cases i <;> rfl)) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) (by fin_cases j <;> rfl)) (b j)) then 0 else -0)"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_15 : p15_imp% p15_ref_15 p15_control_15 := by
  intro h
  unfold p15_ref_15 at h
  unfold p15_control_15
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_15 : p15_imp% p15_control_15 p15_ref_15 := by
  intro h
  unfold p15_control_15 at h
  unfold p15_ref_15
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_15 : p15_imp% p15_ref_15 p15_mutant_15 := by
  intro h
  unfold p15_ref_15 at h
  unfold p15_mutant_15
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_15 : p15_imp% p15_mutant_15 p15_ref_15 := by
  intro h
  unfold p15_mutant_15 at h
  unfold p15_ref_15
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end complexLorentzTensor
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p15_ref_16 : Prop := p15_reference% Fermion.LeftHandedWeyl.eq_smul_contr
abbrev p15_control_16 : Prop := p15_control% Fermion.LeftHandedWeyl.eq_smul_contr
p15_prop p15_mutant_16 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B ≠ z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_16 : p15_imp% p15_ref_16 p15_control_16 := by
  intro h
  unfold p15_ref_16 at h
  unfold p15_control_16
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_16 : p15_imp% p15_control_16 p15_ref_16 := by
  intro h
  unfold p15_control_16 at h
  unfold p15_ref_16
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_16 : p15_imp% p15_ref_16 p15_mutant_16 := by
  intro h
  unfold p15_ref_16 at h
  unfold p15_mutant_16
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_16 : p15_imp% p15_mutant_16 p15_ref_16 := by
  intro h
  unfold p15_mutant_16 at h
  unfold p15_ref_16
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p15_ref_17 : Prop := p15_reference% spaceTime.γ.finrank_cliffordAlgebra_diracForm
abbrev p15_control_17 : Prop := p15_control% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p15_prop p15_mutant_17 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 17"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_17 : p15_imp% p15_ref_17 p15_control_17 := by
  intro h
  unfold p15_ref_17 at h
  unfold p15_control_17
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_17 : p15_imp% p15_control_17 p15_ref_17 := by
  intro h
  unfold p15_control_17 at h
  unfold p15_ref_17
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_17 : p15_imp% p15_ref_17 p15_mutant_17 := by
  intro h
  unfold p15_ref_17 at h
  unfold p15_mutant_17
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_17 : p15_imp% p15_mutant_17 p15_ref_17 := by
  intro h
  unfold p15_mutant_17 at h
  unfold p15_ref_17
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end spaceTime.γ
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p15_ref_18 : Prop := p15_reference% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
abbrev p15_control_18 : Prop := p15_control% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p15_prop p15_mutant_18 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u → (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_18 : p15_imp% p15_ref_18 p15_control_18 := by
  intro h
  unfold p15_ref_18 at h
  unfold p15_control_18
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_18 : p15_imp% p15_control_18 p15_ref_18 := by
  intro h
  unfold p15_control_18 at h
  unfold p15_ref_18
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_18 : p15_imp% p15_ref_18 p15_mutant_18 := by
  intro h
  unfold p15_ref_18 at h
  unfold p15_mutant_18
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_18 : p15_imp% p15_mutant_18 p15_ref_18 := by
  intro h
  unfold p15_mutant_18 at h
  unfold p15_ref_18
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end Lorentz.Vector
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p15_ref_19 : Prop := p15_reference% realLorentzTensor.isContrDualMatching_refl
abbrev p15_control_19 : Prop := p15_control% realLorentzTensor.isContrDualMatching_refl
p15_prop p15_mutant_19 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 0 ⊕ Fin d))"
set_option maxHeartbeats 120000 in
p15_prove p15_control_forward_19 : p15_imp% p15_ref_19 p15_control_19 := by
  intro h
  unfold p15_ref_19 at h
  unfold p15_control_19
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_control_backward_19 : p15_imp% p15_control_19 p15_ref_19 := by
  intro h
  unfold p15_control_19 at h
  unfold p15_ref_19
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_forward_19 : p15_imp% p15_ref_19 p15_mutant_19 := by
  intro h
  unfold p15_ref_19 at h
  unfold p15_mutant_19
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
set_option maxHeartbeats 120000 in
p15_prove p15_mutant_backward_19 : p15_imp% p15_mutant_19 p15_ref_19 := by
  intro h
  unfold p15_mutant_19 at h
  unfold p15_ref_19
  first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)
    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)
    | (intros; aesop (config := { maxRuleApplications := 60 }))
end realLorentzTensor
end
run_cmd Lean.logInfo "P15_BATCH_COMPLETE"
