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
abbrev p21_ref_0 : Prop := p15_reference% leviCivitaSymbol_eq_zero_of_eq
p15_prop p21_candidate_0 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_0 : p15_imp% p21_ref_0 p21_candidate_0 := by
  intro h
  unfold p21_ref_0 at h
  unfold p21_candidate_0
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
p15_prove p21_backward_0 : p15_imp% p21_candidate_0 p21_ref_0 := by
  intro h
  unfold p21_candidate_0 at h
  unfold p21_ref_0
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
open KroneckerDelta
abbrev p21_ref_1 : Prop := p15_reference% leviCivitaSymbol_eq_zero_of_eq
p15_prop p21_candidate_1 "∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up])\n    (i j : Fin 4) (hij : i ≠ j) (hb : b i = b j), ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_1 : p15_imp% p21_ref_1 p21_candidate_1 := by
  intro h
  unfold p21_ref_1 at h
  unfold p21_candidate_1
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
p15_prove p21_backward_1 : p15_imp% p21_candidate_1 p21_ref_1 := by
  intro h
  unfold p21_candidate_1 at h
  unfold p21_ref_1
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
open KroneckerDelta
abbrev p21_ref_2 : Prop := p15_reference% leviCivitaSymbol_eq_zero_of_eq
p15_prop p21_candidate_2 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_2 : p15_imp% p21_ref_2 p21_candidate_2 := by
  intro h
  unfold p21_ref_2 at h
  unfold p21_candidate_2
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
p15_prove p21_backward_2 : p15_imp% p21_candidate_2 p21_ref_2 := by
  intro h
  unfold p21_candidate_2 at h
  unfold p21_ref_2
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
open KroneckerDelta
abbrev p21_ref_3 : Prop := p15_reference% leviCivitaSymbol_eq_zero_of_eq
p15_prop p21_candidate_3 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_3 : p15_imp% p21_ref_3 p21_candidate_3 := by
  intro h
  unfold p21_ref_3 at h
  unfold p21_candidate_3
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
p15_prove p21_backward_3 : p15_imp% p21_candidate_3 p21_ref_3 := by
  intro h
  unfold p21_candidate_3 at h
  unfold p21_ref_3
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
abbrev p21_ref_4 : Prop := p15_reference% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p15_prop p21_candidate_4 "∀ (v : StandardModel.HiggsVec), v ≠ 0 ↔\n      (let M := !![v.ofLp 1 / ↑‖v‖, -v.ofLp 0 / ↑‖v‖; (starRingEnd ((fun x => ℂ) 0)) (v.ofLp 0) / ↑‖v‖, (starRingEnd ((fun x => ℂ) 1)) (v.ofLp 1) / ↑‖v‖];\n      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0)"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_4 : p15_imp% p21_ref_4 p21_candidate_4 := by
  intro h
  unfold p21_ref_4 at h
  unfold p21_candidate_4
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
p15_prove p21_backward_4 : p15_imp% p21_candidate_4 p21_ref_4 := by
  intro h
  unfold p21_candidate_4 at h
  unfold p21_ref_4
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
abbrev p21_ref_5 : Prop := p15_reference% ClassicalMechanics.poissonBracket_const_mul_right
p15_prop p21_candidate_5 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_5 : p15_imp% p21_ref_5 p21_candidate_5 := by
  intro h
  unfold p21_ref_5 at h
  unfold p21_candidate_5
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
p15_prove p21_backward_5 : p15_imp% p21_candidate_5 p21_ref_5 := by
  intro h
  unfold p21_candidate_5 at h
  unfold p21_ref_5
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
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p21_ref_6 : Prop := p15_reference% ClassicalMechanics.poissonBracket_const_mul_right
p15_prop p21_candidate_6 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_6 : p15_imp% p21_ref_6 p21_candidate_6 := by
  intro h
  unfold p21_ref_6 at h
  unfold p21_candidate_6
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
p15_prove p21_backward_6 : p15_imp% p21_candidate_6 p21_ref_6 := by
  intro h
  unfold p21_candidate_6 at h
  unfold p21_ref_6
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
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p21_ref_7 : Prop := p15_reference% ClassicalMechanics.poissonBracket_const_mul_right
p15_prop p21_candidate_7 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_7 : p15_imp% p21_ref_7 p21_candidate_7 := by
  intro h
  unfold p21_ref_7 at h
  unfold p21_candidate_7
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
p15_prove p21_backward_7 : p15_imp% p21_candidate_7 p21_ref_7 := by
  intro h
  unfold p21_candidate_7 at h
  unfold p21_ref_7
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
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p21_ref_8 : Prop := p15_reference% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p15_prop p21_candidate_8 "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\n    (hoddshift : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep (Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) (PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S'), S'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_8 : p15_imp% p21_ref_8 p21_candidate_8 := by
  intro h
  unfold p21_ref_8 at h
  unfold p21_candidate_8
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
p15_prove p21_backward_8 : p15_imp% p21_candidate_8 p21_ref_8 := by
  intro h
  unfold p21_candidate_8 at h
  unfold p21_ref_8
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
namespace Space
abbrev p21_ref_9 : Prop := p15_reference% Space.deriv_dual
p15_prop p21_candidate_9 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_9 : p15_imp% p21_ref_9 p21_candidate_9 := by
  intro h
  unfold p21_ref_9 at h
  unfold p21_candidate_9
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
p15_prove p21_backward_9 : p15_imp% p21_candidate_9 p21_ref_9 := by
  intro h
  unfold p21_candidate_9 at h
  unfold p21_ref_9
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
namespace Space
abbrev p21_ref_10 : Prop := p15_reference% Space.deriv_dual
p15_prop p21_candidate_10 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_10 : p15_imp% p21_ref_10 p21_candidate_10 := by
  intro h
  unfold p21_ref_10 at h
  unfold p21_candidate_10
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
p15_prove p21_backward_10 : p15_imp% p21_candidate_10 p21_ref_10 := by
  intro h
  unfold p21_candidate_10 at h
  unfold p21_ref_10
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
namespace Space
abbrev p21_ref_11 : Prop := p15_reference% Space.deriv_dual
p15_prop p21_candidate_11 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_11 : p15_imp% p21_ref_11 p21_candidate_11 := by
  intro h
  unfold p21_ref_11 at h
  unfold p21_candidate_11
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
p15_prove p21_backward_11 : p15_imp% p21_candidate_11 p21_ref_11 := by
  intro h
  unfold p21_candidate_11 at h
  unfold p21_ref_11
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
abbrev p21_ref_12 : Prop := p15_reference% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p15_prop p21_candidate_12 "∀ {u : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u), ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_12 : p15_imp% p21_ref_12 p21_candidate_12 := by
  intro h
  unfold p21_ref_12 at h
  unfold p21_candidate_12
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
p15_prove p21_backward_12 : p15_imp% p21_candidate_12 p21_ref_12 := by
  intro h
  unfold p21_candidate_12 at h
  unfold p21_ref_12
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
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p21_ref_13 : Prop := p15_reference% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p15_prop p21_candidate_13 "Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = 16"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_13 : p15_imp% p21_ref_13 p21_candidate_13 := by
  intro h
  unfold p21_ref_13 at h
  unfold p21_candidate_13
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
p15_prove p21_backward_13 : p15_imp% p21_candidate_13 p21_ref_13 := by
  intro h
  unfold p21_candidate_13 at h
  unfold p21_ref_13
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
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p21_ref_14 : Prop := p15_reference% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p15_prop p21_candidate_14 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 2 ^ 4"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_14 : p15_imp% p21_ref_14 p21_candidate_14 := by
  intro h
  unfold p21_ref_14 at h
  unfold p21_candidate_14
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
p15_prove p21_backward_14 : p15_imp% p21_candidate_14 p21_ref_14 := by
  intro h
  unfold p21_candidate_14 at h
  unfold p21_ref_14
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
abbrev p21_ref_15 : Prop := p15_reference% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p15_prop p21_candidate_15 "∀ {d : ℕ} {u v : Lorentz.Vector d}\n    (hd : d > 0) (hu : Lorentz.Vector.causallyFollows 0 u)\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_15 : p15_imp% p21_ref_15 p21_candidate_15 := by
  intro h
  unfold p21_ref_15 at h
  unfold p21_candidate_15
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
p15_prove p21_backward_15 : p15_imp% p21_candidate_15 p21_ref_15 := by
  intro h
  unfold p21_candidate_15 at h
  unfold p21_ref_15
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
namespace Lorentz.Vector
open InnerProductSpace
abbrev p21_ref_16 : Prop := p15_reference% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p15_prop p21_candidate_16 "∀ {u v : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u)\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)"
set_option maxHeartbeats 120000 in
p15_prove p21_forward_16 : p15_imp% p21_ref_16 p21_candidate_16 := by
  intro h
  unfold p21_ref_16 at h
  unfold p21_candidate_16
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
p15_prove p21_backward_16 : p15_imp% p21_candidate_16 p21_ref_16 := by
  intro h
  unfold p21_candidate_16 at h
  unfold p21_ref_16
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
run_cmd Lean.logInfo "P21_BATCH_COMPLETE"
