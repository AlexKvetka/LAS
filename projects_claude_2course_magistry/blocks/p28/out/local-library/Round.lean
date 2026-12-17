import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Lean
open Lean Elab Command Meta Term
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
universe u u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 v w

elab "p28_decl% " id:ident : term => return (← getConstInfo id.getId).type

private partial def p28Rename (e : Expr) : Expr :=
  e.replace fun
    | .forallE n t b bi => some (.forallE (n.appendAfter "_p28") (p28Rename t) (p28Rename b) bi)
    | .lam n t b bi => some (.lam (n.appendAfter "_p28") (p28Rename t) (p28Rename b) bi)
    | _ => none

elab "p28_same% " id:ident : term => do
  forallTelescope (← getConstInfo id.getId).type fun args body => do
    for i in [:args.size - 1] do
      let a ← args[i]!.fvarId!.getDecl
      let b ← args[i+1]!.fvarId!.getDecl
      if a.binderInfo.isExplicit && b.binderInfo.isExplicit &&
          (← isProp a.type) && (← isProp b.type) && !(b.type.containsFVar a.fvarId) then
        return p28Rename (← mkForallFVars ((args.set! i args[i+1]!).set! (i+1) args[i]!) body)
    return p28Rename (← mkForallFVars args body)

elab "p28_corrupt% " id:ident : term => do
  forallTelescope (← getConstInfo id.getId).type fun args _ =>
    mkForallFVars args (mkConst ``False)

elab "p28_prop " id:ident input:str : command => do
  match Parser.runParserCategory (← getEnv) `term input.getString with
  | .error msg => throwErrorAt input msg
  | .ok parsed =>
    let start := input.raw.getPos?.getD 0
    let stop := input.raw.getTailPos?.getD start
    let prop : TSyntax `term :=
      ⟨parsed.rewriteBottomUp fun stx => stx.setInfo (.synthetic start stop true)⟩
    elabCommand (← `(command| abbrev $id : Prop := $prop))

elab "p28_imp% " source:ident target:ident : term => do
  let prop (id : Ident) : TermElabM Expr := do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    let info ← getConstInfo name
    return mkConst name ((List.range info.numLevelParams).map fun i =>
      Level.param (Name.mkSimple ("p28_u" ++ toString i)))
  mkArrow (← prop source) (← prop target)

-- Unification may infer local arguments. Fill the rest only with introduced
-- variables, backtracking through local choices. No instance synthesis.
private partial def p28Arguments (locals : Array Expr) (args : List Expr) : MetaM Bool := do
  match args with
  | [] => return true
  | arg :: rest =>
    let arg ← instantiateMVars arg
    if locals.contains arg then
      p28Arguments locals rest
    else if arg.isMVar then
      for x in locals do
        let saved ← saveState
        if ← isDefEq (← inferType arg) (← inferType x) then
          arg.mvarId!.assign x
          if ← p28Arguments locals rest then
            return true
        saved.restore
      return false
    else
      return false

private def p28Apply (h source target : Expr) (locals : Array Expr) : MetaM (Option Expr) := do
  let (args, _, conclusion) ← forallMetaTelescope source
  if (← isDefEq conclusion target) && (← p28Arguments locals args.toList) then
    return some (← instantiateMVars (mkAppN h args))
  return none

private def p28Symmetry (target : Expr) : MetaM (Option Expr) := do
  let t ← whnf target
  let .const name levels := t.getAppFn | return none
  match name, t.getAppArgs.toList with
  | ``Eq, [α, a, b] => return some (mkAppN (mkConst ``Eq.symm levels) #[α, b, a])
  | ``HEq, [α, a, β, b] => return some (mkAppN (mkConst ``HEq.symm levels) #[β, b, α, a])
  | ``Iff, [a, b] => return some (mkAppN (mkConst ``Iff.symm levels) #[b, a])
  | _, _ => return none

syntax "p28_link%" : term

elab_rules : term <= expected
  | `(p28_link%) => do
    let type ← whnf expected
    withLocalDeclD `h type.bindingDomain! fun h => do
      let src ← (·.getD type.bindingDomain!) <$> unfoldDefinition? type.bindingDomain!
      let dst ← (·.getD type.bindingBody!) <$> unfoldDefinition? type.bindingBody!
      if ← isDefEq src dst then
        return ← mkLambdaFVars #[h] h
      let proof ← forallTelescope dst fun locals target => do
        let saved ← saveState
        if let some proof ← p28Apply h src target locals then
          return ← mkLambdaFVars locals proof
        saved.restore
        if let some sym ← p28Symmetry target then
          let symType ← whnf (← inferType sym)
          if let some proof ← p28Apply h src symType.bindingDomain! locals then
            return ← mkLambdaFVars locals (mkApp sym proof)
        throwError "no structural proof from the hypothesis"
      mkLambdaFVars #[h] proof

-- The proof spine must be h applied to introduced variables, optionally
-- inside a whitelist symmetry. Subject constants can occur in annotations
-- and in the parameters of a symmetry application.
private def p28Symmetries : List (Name × Nat) :=
  [(``Eq.symm, 4), (``HEq.symm, 5), (``Iff.symm, 3)]

private partial def p28Spine (e : Expr) (depth : Nat := 0) : Bool :=
  match e.consumeMData with
  | .lam _ _ body _ => p28Spine body (depth + 1)
  | body =>
    let args := body.getAppArgs
    match body.getAppFn with
    | .bvar i => depth > 0 && i == depth - 1 &&
        args.all (fun x => x.isBVar && x.bvarIdx! < i)
    | .const n _ => (p28Symmetries.lookup n).any (fun arity =>
        args.size == arity && p28Spine args.back! depth)
    | _ => false

elab "p28_prove " id:ident " forbid " ref:ident " : " type:term " := " proof:term : command =>
  withRef id do
    let env ← getEnv
    try
      elabCommand (← `(command| theorem $id : $type := $proof))
      let name := (← getCurrNamespace) ++ id.getId
      let info ← getConstInfo name
      let some value := info.value? (allowOpaque := true) | throwError "missing proof value"
      let allowed ← liftTermElabM do
        let src := info.type.bindingDomain!
        let dst := info.type.bindingBody!
        let a ← (·.getD src) <$> unfoldDefinition? src
        let b ← (·.getD dst) <$> unfoldDefinition? dst
        pure (a.getUsedConstants ++ b.getUsedConstants ++ src.getUsedConstants ++ dst.getUsedConstants)
      let used := value.getUsedConstants.qsort Name.quickLt
      let blocked := used.filter fun n => n == ref.getId || n == ``sorryAx ||
        !(allowed.contains n || (p28Symmetries.lookup n).isSome)
      let audit := Json.mkObj [
        ("proof", toJson id.getId.toString), ("constants", toJson (used.map Name.toString)),
        ("blocked", toJson (blocked.map Name.toString)), ("spine", toJson (p28Spine value))]
      logInfoAt id m!"P28_AUDIT {audit.compress}"
    finally
      setEnv env
noncomputable section
namespace Nat
abbrev p28_ref_0 : Prop := p28_decl% Nat.add_choose
p28_prop p28_cand_0 "p28_same% Nat.add_choose"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_0 forbid Nat.add_choose : p28_imp% p28_ref_0 p28_cand_0 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_0 forbid Nat.add_choose : p28_imp% p28_cand_0 p28_ref_0 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_1 : Prop := p28_decl% Nat.add_choose
p28_prop p28_cand_1 "p28_corrupt% Nat.add_choose"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_1 forbid Nat.add_choose : p28_imp% p28_ref_1 p28_cand_1 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_1 forbid Nat.add_choose : p28_imp% p28_cand_1 p28_ref_1 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_2 : Prop := p28_decl% Nat.add_choose
p28_prop p28_cand_2 "p28_decl% Nat.add_choose_mul_factorial_mul_factorial"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_2 forbid Nat.add_choose : p28_imp% p28_ref_2 p28_cand_2 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_2 forbid Nat.add_choose : p28_imp% p28_cand_2 p28_ref_2 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_3 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_prop p28_cand_3 "p28_same% Nat.add_choose_mul_factorial_mul_factorial"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_3 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_3 p28_cand_3 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_3 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_3 p28_ref_3 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_4 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_prop p28_cand_4 "p28_corrupt% Nat.add_choose_mul_factorial_mul_factorial"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_4 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_4 p28_cand_4 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_4 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_4 p28_ref_4 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_5 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_prop p28_cand_5 "p28_decl% Nat.add_choose"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_5 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_5 p28_cand_5 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_5 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_5 p28_ref_5 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_6 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_prop p28_cand_6 "p28_same% Nat.add_div_eq_of_le_mod_add_mod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_6 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_6 p28_cand_6 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_6 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_6 p28_ref_6 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_7 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_prop p28_cand_7 "p28_corrupt% Nat.add_div_eq_of_le_mod_add_mod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_7 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_7 p28_cand_7 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_7 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_7 p28_ref_7 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_8 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_prop p28_cand_8 "p28_decl% Nat.add_div_of_dvd_left"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_8 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_8 p28_cand_8 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_8 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_8 p28_ref_8 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_9 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_prop p28_cand_9 "p28_same% Nat.add_div_of_dvd_left"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_9 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_9 p28_cand_9 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_9 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_9 p28_ref_9 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_10 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_prop p28_cand_10 "p28_corrupt% Nat.add_div_of_dvd_left"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_10 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_10 p28_cand_10 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_10 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_10 p28_ref_10 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_11 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_prop p28_cand_11 "p28_decl% Nat.add_div_eq_of_le_mod_add_mod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_11 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_11 p28_cand_11 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_11 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_11 p28_ref_11 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_12 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_prop p28_cand_12 "p28_same% Nat.add_factorial_le_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_12 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_12 p28_cand_12 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_12 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_12 p28_ref_12 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_13 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_prop p28_cand_13 "p28_corrupt% Nat.add_factorial_le_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_13 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_13 p28_cand_13 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_13 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_13 p28_ref_13 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_14 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_prop p28_cand_14 "p28_decl% Nat.add_factorial_lt_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_14 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_14 p28_cand_14 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_14 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_14 p28_ref_14 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_15 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_prop p28_cand_15 "p28_same% Nat.add_factorial_lt_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_15 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_15 p28_cand_15 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_15 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_15 p28_ref_15 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_16 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_prop p28_cand_16 "p28_corrupt% Nat.add_factorial_lt_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_16 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_16 p28_cand_16 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_16 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_16 p28_ref_16 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_17 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_prop p28_cand_17 "p28_decl% Nat.add_factorial_le_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_17 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_17 p28_cand_17 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_17 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_17 p28_ref_17 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_18 : Prop := p28_decl% Nat.bit_lt_bit
p28_prop p28_cand_18 "p28_same% Nat.bit_lt_bit"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_18 forbid Nat.bit_lt_bit : p28_imp% p28_ref_18 p28_cand_18 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_18 forbid Nat.bit_lt_bit : p28_imp% p28_cand_18 p28_ref_18 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_19 : Prop := p28_decl% Nat.bit_lt_bit
p28_prop p28_cand_19 "p28_corrupt% Nat.bit_lt_bit"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_19 forbid Nat.bit_lt_bit : p28_imp% p28_ref_19 p28_cand_19 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_19 forbid Nat.bit_lt_bit : p28_imp% p28_cand_19 p28_ref_19 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_20 : Prop := p28_decl% Nat.bit_lt_bit
p28_prop p28_cand_20 "p28_decl% Nat.append_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_20 forbid Nat.bit_lt_bit : p28_imp% p28_ref_20 p28_cand_20 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_20 forbid Nat.bit_lt_bit : p28_imp% p28_cand_20 p28_ref_20 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_21 : Prop := p28_decl% Nat.append_lt
p28_prop p28_cand_21 "p28_same% Nat.append_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_21 forbid Nat.append_lt : p28_imp% p28_ref_21 p28_cand_21 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_21 forbid Nat.append_lt : p28_imp% p28_cand_21 p28_ref_21 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_22 : Prop := p28_decl% Nat.append_lt
p28_prop p28_cand_22 "p28_corrupt% Nat.append_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_22 forbid Nat.append_lt : p28_imp% p28_ref_22 p28_cand_22 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_22 forbid Nat.append_lt : p28_imp% p28_cand_22 p28_ref_22 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_23 : Prop := p28_decl% Nat.append_lt
p28_prop p28_cand_23 "p28_decl% Nat.bit_lt_bit"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_23 forbid Nat.append_lt : p28_imp% p28_ref_23 p28_cand_23 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_23 forbid Nat.append_lt : p28_imp% p28_cand_23 p28_ref_23 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_24 : Prop := p28_decl% Nat.bitIndices_nodup
p28_prop p28_cand_24 "p28_same% Nat.bitIndices_nodup"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_24 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_24 p28_cand_24 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_24 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_24 p28_ref_24 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_25 : Prop := p28_decl% Nat.bitIndices_nodup
p28_prop p28_cand_25 "p28_corrupt% Nat.bitIndices_nodup"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_25 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_25 p28_cand_25 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_25 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_25 p28_ref_25 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_26 : Prop := p28_decl% Nat.bitIndices_nodup
p28_prop p28_cand_26 "p28_decl% Nat.bitIndices_sorted"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_26 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_26 p28_cand_26 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_26 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_26 p28_ref_26 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_27 : Prop := p28_decl% Nat.bitIndices_sorted
p28_prop p28_cand_27 "p28_same% Nat.bitIndices_sorted"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_27 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_27 p28_cand_27 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_27 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_27 p28_ref_27 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_28 : Prop := p28_decl% Nat.bitIndices_sorted
p28_prop p28_cand_28 "p28_corrupt% Nat.bitIndices_sorted"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_28 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_28 p28_cand_28 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_28 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_28 p28_ref_28 := p28_link%
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_29 : Prop := p28_decl% Nat.bitIndices_sorted
p28_prop p28_cand_29 "p28_decl% Nat.bitIndices_nodup"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_29 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_29 p28_cand_29 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_29 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_29 p28_ref_29 := p28_link%
end Nat
end
noncomputable section
namespace List
abbrev p28_ref_30 : Prop := p28_decl% List.append_left_injective
p28_prop p28_cand_30 "p28_same% List.append_left_injective"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_30 forbid List.append_left_injective : p28_imp% p28_ref_30 p28_cand_30 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_30 forbid List.append_left_injective : p28_imp% p28_cand_30 p28_ref_30 := p28_link%
end List
end
noncomputable section
namespace List
abbrev p28_ref_31 : Prop := p28_decl% List.append_left_injective
p28_prop p28_cand_31 "p28_corrupt% List.append_left_injective"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_31 forbid List.append_left_injective : p28_imp% p28_ref_31 p28_cand_31 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_31 forbid List.append_left_injective : p28_imp% p28_cand_31 p28_ref_31 := p28_link%
end List
end
noncomputable section
namespace List
abbrev p28_ref_32 : Prop := p28_decl% List.append_left_injective
p28_prop p28_cand_32 "p28_decl% List.append_subset_of_subset_of_subset"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_32 forbid List.append_left_injective : p28_imp% p28_ref_32 p28_cand_32 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_32 forbid List.append_left_injective : p28_imp% p28_cand_32 p28_ref_32 := p28_link%
end List
end
noncomputable section
namespace List
abbrev p28_ref_33 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_prop p28_cand_33 "p28_same% List.append_subset_of_subset_of_subset"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_33 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_33 p28_cand_33 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_33 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_33 p28_ref_33 := p28_link%
end List
end
noncomputable section
namespace List
abbrev p28_ref_34 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_prop p28_cand_34 "p28_corrupt% List.append_subset_of_subset_of_subset"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_34 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_34 p28_cand_34 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_34 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_34 p28_ref_34 := p28_link%
end List
end
noncomputable section
namespace List
abbrev p28_ref_35 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_prop p28_cand_35 "p28_decl% List.append_left_injective"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_35 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_35 p28_cand_35 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_35 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_35 p28_ref_35 := p28_link%
end List
end
run_cmd Lean.logInfo "P28_BATCH_COMPLETE"
