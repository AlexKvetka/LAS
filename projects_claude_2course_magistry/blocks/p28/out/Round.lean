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

private def p28Edit (kind : String) (e : Expr) : MetaM (Option Expr) := do
  let head := e.getAppFn
  let args := e.getAppArgs
  if args.size == 4 && (head.isConstOf ``LE.le || head.isConstOf ``LT.lt) then
    if kind == "swap_inequality" && args[2]! != args[3]! then
      return some (mkAppN head (args.swapIfInBounds 2 3))
    if kind == "strictness" && !args[0]!.hasLooseBVars then
      let op := if head.isConstOf ``LE.le then ``LT.lt else ``LE.le
      let cls := if head.isConstOf ``LE.le then ``LT else ``LE
      let levels := head.constLevels!
      if let some inst ← synthInstance? (mkApp (mkConst cls levels) args[0]!) then
        return some (mkAppN (mkConst op levels) (args.set! 1 inst))
  if kind == "change_numeral" then
    if let some n := e.rawNatLit? then
      return some (mkRawNatLit (n + 1))
    if head.isConstOf ``OfNat.ofNat && args.size == 3 && !args[0]!.hasLooseBVars then
      if let some n := args[1]!.rawNatLit? then
        let next := mkRawNatLit (n + 1)
        if let some inst ← synthInstance? (mkApp2 (mkConst ``OfNat head.constLevels!) args[0]! next) then
          return some (mkApp3 head args[0]! next inst)
  return none

private partial def p28EditFirst (kind : String) (e : Expr) : StateRefT Bool MetaM Expr := do
  if ← get then return e
  if let some replacement ← p28Edit kind e then
    set true
    return replacement
  -- A numeral's encoded value and instance must change together.
  if e.isAppOfArity ``OfNat.ofNat 3 then return e
  e.traverseChildren (p28EditFirst kind)

private def p28Mutate (kind : String) (info : ConstantInfo) : MetaM (Option Expr) :=
  forallTelescope info.type fun args body => do
    if kind == "negate_conclusion" then
      return some (← mkForallFVars args (mkApp (mkConst ``Not) body))
    if kind == "iff_to_imp" then
      if body.isAppOfArity ``Iff 2 then
        let parts := body.getAppArgs
        return some (← mkForallFVars args (← mkArrow parts[0]! parts[1]!))
      return none
    if kind != "drop_premise" then
      let (edited, changed) ← (p28EditFirst kind body).run false
      if changed then return some (← mkForallFVars args edited)
    let proof := if kind == "drop_premise" then
      (info.value? (allowOpaque := true)).map (·.beta args)
      else none
    for i in [:args.size] do
      let arg := args[i]!
      let decl ← arg.fvarId!.getDecl
      if !decl.binderInfo.isExplicit || !(← isProp decl.type) then continue
      let rest := args.extract (i + 1) args.size
      let dependent ← rest.anyM fun later => do
        return (← inferType later).containsFVar arg.fvarId!
      if dependent || body.containsFVar arg.fvarId! then continue
      let kept := args.extract 0 i
      if kind == "drop_premise" then
        if proof.any (·.containsFVar arg.fvarId!) then
          return some (← mkForallFVars (kept ++ rest) body)
        continue
      let (edited, changed) ← (p28EditFirst kind decl.type).run false
      if changed then
        return some (← mkForallFVars kept (← mkArrow edited (← mkForallFVars rest body)))
    return none

elab "p28_mutate% " ref:ident kind:ident : term => do
  let some type ← p28Mutate kind.getId.toString (← getConstInfo ref.getId)
    | throwError "Mutation is inapplicable"
  return type

elab "p28_variant " id:ident ref:ident kind:str : command => withRef id do
  let info ← getConstInfo ref.getId
  let some type ← liftTermElabM (p28Mutate kind.getString info)
    | logInfo "P28_MUTATION_INAPPLICABLE"
  let name := (← getCurrNamespace) ++ id.getId
  liftCoreM <| addDecl (.defnDecl {
    name, levelParams := info.levelParams,
    type := mkSort .zero, value := type, hints := .abbrev, safety := .safe })

elab "p28_when " id:ident " in " cmd:command : command => do
  if let some info := (← getEnv).find? ((← getCurrNamespace) ++ id.getId) then
    if info.value?.any (·.hasSorry) then return
    elabCommand cmd

elab "p28_prop " id:ident input:str : command => do
  match Parser.runParserCategory (← getEnv) `term input.getString with
  | .error msg => throwErrorAt input msg
  | .ok parsed =>
    let start := input.raw.getPos?.getD 0
    let stop := input.raw.getTailPos?.getD start
    let prop : TSyntax `term :=
      ⟨parsed.rewriteBottomUp fun stx => stx.setInfo (.synthetic start stop true)⟩
    elabCommand (← `(command| abbrev $id : Prop := $prop))

private partial def p28Mentions (ref : String) (stx : Syntax) : Bool :=
  (stx.isIdent && (stx.getId.toString.splitOn ".").contains ref) ||
    stx.getArgs.any (p28Mentions ref)

private def p28Text (info : ConstantInfo) (ref : Name) : TermElabM (Except String String) := do
  let some original := info.value? | return .error "missing_candidate_value"
  let text ← withOptions (fun opts => opts.setBool `pp.fullNames true |>.setBool `pp.proofs true) do
    return (← ppExpr original).pretty 100
  let .ok stx ← pure (Parser.runParserCategory (← getEnv) `term text)
    | return .error "printed_parse_error"
  if original.getUsedConstants.contains ref || p28Mentions (ref.getString!) stx then
    return .error "reference_name_in_lean"
  try
    let roundtrip ← Term.withLevelNames info.levelParams do
      Term.withoutErrToSorry do
        let e ← Term.elabTermEnsuringType stx (some (mkSort .zero))
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
    if roundtrip.hasExprMVar || roundtrip.hasSorry then return .error "printed_elaboration_error"
    if !(← isDefEq original roundtrip) then return .error "printed_type_changed"
    let roundtrip ← instantiateMVars roundtrip
    if roundtrip.getUsedConstants.contains ref then return .error "reference_name_in_lean"
    checkWithKernel roundtrip
    return .ok text
  catch _ =>
    return .error "printed_elaboration_error"

elab "p28_export_start " : command => do
  let some file ← IO.getEnv "P28_CONTROLS_TEXT" | throwError "P28_CONTROLS_TEXT is missing"
  IO.FS.writeFile file ""

elab "p28_export " id:ident ref:ident metadata:str : command => withRef id do
  let info ← getConstInfo ((← getCurrNamespace) ++ id.getId)
  match ← liftTermElabM (p28Text info ref.getId) with
  | .error reason => logInfo m!"P28_TEXT_REJECTED {reason}"
  | .ok text =>
    let .ok row := Json.parse metadata.getString | throwError "Invalid control metadata"
    let row := row.setObjVal! "lean_type" (toJson text)
    let some file ← IO.getEnv "P28_CONTROLS_TEXT" | throwError "P28_CONTROLS_TEXT is missing"
    IO.FS.withFile file .append fun handle => handle.putStrLn row.compress
    logInfo "P28_TEXT_EXPORTED"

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
p28_export_start
noncomputable section
namespace Nat
abbrev p28_ref_0 : Prop := p28_decl% Nat.add_choose
p28_prop p28_cand_0 "p28_same% Nat.add_choose"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_0 forbid Nat.add_choose : p28_imp% p28_ref_0 p28_cand_0 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_0 forbid Nat.add_choose : p28_imp% p28_cand_0 p28_ref_0 := p28_link%
p28_when p28_ref_0 in p28_when p28_cand_0 in p28_export p28_cand_0 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_1 : Prop := p28_decl% Nat.add_choose
p28_prop p28_cand_1 "p28_decl% Nat.add_choose_mul_factorial_mul_factorial"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_1 forbid Nat.add_choose : p28_imp% p28_ref_1 p28_cand_1 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_1 forbid Nat.add_choose : p28_imp% p28_cand_1 p28_ref_1 := p28_link%
p28_when p28_ref_1 in p28_when p28_cand_1 in p28_export p28_cand_1 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_2 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_2 Nat.add_choose "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_2 in p28_when p28_cand_2 in p28_prove p28_forward_2 forbid Nat.add_choose : p28_imp% p28_ref_2 p28_cand_2 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_2 in p28_when p28_cand_2 in p28_prove p28_backward_2 forbid Nat.add_choose : p28_imp% p28_cand_2 p28_ref_2 := p28_link%
p28_when p28_ref_2 in p28_when p28_cand_2 in p28_export p28_cand_2 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_3 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_3 Nat.add_choose "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_3 in p28_when p28_cand_3 in p28_prove p28_forward_3 forbid Nat.add_choose : p28_imp% p28_ref_3 p28_cand_3 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_3 in p28_when p28_cand_3 in p28_prove p28_backward_3 forbid Nat.add_choose : p28_imp% p28_cand_3 p28_ref_3 := p28_link%
p28_when p28_ref_3 in p28_when p28_cand_3 in p28_export p28_cand_3 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_4 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_4 Nat.add_choose "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_prove p28_forward_4 forbid Nat.add_choose : p28_imp% p28_ref_4 p28_cand_4 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_prove p28_backward_4 forbid Nat.add_choose : p28_imp% p28_cand_4 p28_ref_4 := p28_link%
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_export p28_cand_4 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_5 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_5 Nat.add_choose "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_5 in p28_when p28_cand_5 in p28_prove p28_forward_5 forbid Nat.add_choose : p28_imp% p28_ref_5 p28_cand_5 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_5 in p28_when p28_cand_5 in p28_prove p28_backward_5 forbid Nat.add_choose : p28_imp% p28_cand_5 p28_ref_5 := p28_link%
p28_when p28_ref_5 in p28_when p28_cand_5 in p28_export p28_cand_5 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_6 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_6 Nat.add_choose "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_6 in p28_when p28_cand_6 in p28_prove p28_forward_6 forbid Nat.add_choose : p28_imp% p28_ref_6 p28_cand_6 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_6 in p28_when p28_cand_6 in p28_prove p28_backward_6 forbid Nat.add_choose : p28_imp% p28_cand_6 p28_ref_6 := p28_link%
p28_when p28_ref_6 in p28_when p28_cand_6 in p28_export p28_cand_6 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_7 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_7 Nat.add_choose "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_prove p28_forward_7 forbid Nat.add_choose : p28_imp% p28_ref_7 p28_cand_7 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_prove p28_backward_7 forbid Nat.add_choose : p28_imp% p28_cand_7 p28_ref_7 := p28_link%
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_export p28_cand_7 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_8 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_prop p28_cand_8 "p28_same% Nat.add_choose_mul_factorial_mul_factorial"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_8 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_8 p28_cand_8 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_8 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_8 p28_ref_8 := p28_link%
p28_when p28_ref_8 in p28_when p28_cand_8 in p28_export p28_cand_8 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_9 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_prop p28_cand_9 "p28_decl% Nat.add_choose"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_9 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_9 p28_cand_9 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_9 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_9 p28_ref_9 := p28_link%
p28_when p28_ref_9 in p28_when p28_cand_9 in p28_export p28_cand_9 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_10 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_10 Nat.add_choose_mul_factorial_mul_factorial "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_prove p28_forward_10 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_10 p28_cand_10 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_prove p28_backward_10 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_10 p28_ref_10 := p28_link%
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_export p28_cand_10 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_11 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_11 Nat.add_choose_mul_factorial_mul_factorial "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_11 in p28_when p28_cand_11 in p28_prove p28_forward_11 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_11 p28_cand_11 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_11 in p28_when p28_cand_11 in p28_prove p28_backward_11 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_11 p28_ref_11 := p28_link%
p28_when p28_ref_11 in p28_when p28_cand_11 in p28_export p28_cand_11 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_12 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_12 Nat.add_choose_mul_factorial_mul_factorial "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_12 in p28_when p28_cand_12 in p28_prove p28_forward_12 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_12 p28_cand_12 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_12 in p28_when p28_cand_12 in p28_prove p28_backward_12 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_12 p28_ref_12 := p28_link%
p28_when p28_ref_12 in p28_when p28_cand_12 in p28_export p28_cand_12 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_13 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_13 Nat.add_choose_mul_factorial_mul_factorial "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_prove p28_forward_13 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_13 p28_cand_13 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_prove p28_backward_13 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_13 p28_ref_13 := p28_link%
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_export p28_cand_13 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_14 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_14 Nat.add_choose_mul_factorial_mul_factorial "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_14 in p28_when p28_cand_14 in p28_prove p28_forward_14 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_14 p28_cand_14 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_14 in p28_when p28_cand_14 in p28_prove p28_backward_14 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_14 p28_ref_14 := p28_link%
p28_when p28_ref_14 in p28_when p28_cand_14 in p28_export p28_cand_14 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_15 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_15 Nat.add_choose_mul_factorial_mul_factorial "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_15 in p28_when p28_cand_15 in p28_prove p28_forward_15 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_15 p28_cand_15 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_15 in p28_when p28_cand_15 in p28_prove p28_backward_15 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_15 p28_ref_15 := p28_link%
p28_when p28_ref_15 in p28_when p28_cand_15 in p28_export p28_cand_15 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_16 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_prop p28_cand_16 "p28_same% Nat.add_div_eq_of_le_mod_add_mod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_16 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_16 p28_cand_16 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_16 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_16 p28_ref_16 := p28_link%
p28_when p28_ref_16 in p28_when p28_cand_16 in p28_export p28_cand_16 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_17 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_prop p28_cand_17 "p28_decl% Nat.add_div_of_dvd_left"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_17 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_17 p28_cand_17 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_17 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_17 p28_ref_17 := p28_link%
p28_when p28_ref_17 in p28_when p28_cand_17 in p28_export p28_cand_17 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_18 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_18 Nat.add_div_eq_of_le_mod_add_mod "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_18 in p28_when p28_cand_18 in p28_prove p28_forward_18 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_18 p28_cand_18 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_18 in p28_when p28_cand_18 in p28_prove p28_backward_18 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_18 p28_ref_18 := p28_link%
p28_when p28_ref_18 in p28_when p28_cand_18 in p28_export p28_cand_18 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_19 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_19 Nat.add_div_eq_of_le_mod_add_mod "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_19 in p28_when p28_cand_19 in p28_prove p28_forward_19 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_19 p28_cand_19 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_19 in p28_when p28_cand_19 in p28_prove p28_backward_19 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_19 p28_ref_19 := p28_link%
p28_when p28_ref_19 in p28_when p28_cand_19 in p28_export p28_cand_19 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_20 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_20 Nat.add_div_eq_of_le_mod_add_mod "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_20 in p28_when p28_cand_20 in p28_prove p28_forward_20 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_20 p28_cand_20 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_20 in p28_when p28_cand_20 in p28_prove p28_backward_20 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_20 p28_ref_20 := p28_link%
p28_when p28_ref_20 in p28_when p28_cand_20 in p28_export p28_cand_20 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_21 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_21 Nat.add_div_eq_of_le_mod_add_mod "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_21 in p28_when p28_cand_21 in p28_prove p28_forward_21 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_21 p28_cand_21 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_21 in p28_when p28_cand_21 in p28_prove p28_backward_21 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_21 p28_ref_21 := p28_link%
p28_when p28_ref_21 in p28_when p28_cand_21 in p28_export p28_cand_21 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_22 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_22 Nat.add_div_eq_of_le_mod_add_mod "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_22 in p28_when p28_cand_22 in p28_prove p28_forward_22 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_22 p28_cand_22 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_22 in p28_when p28_cand_22 in p28_prove p28_backward_22 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_22 p28_ref_22 := p28_link%
p28_when p28_ref_22 in p28_when p28_cand_22 in p28_export p28_cand_22 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_23 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_23 Nat.add_div_eq_of_le_mod_add_mod "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_23 in p28_when p28_cand_23 in p28_prove p28_forward_23 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_23 p28_cand_23 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_23 in p28_when p28_cand_23 in p28_prove p28_backward_23 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_23 p28_ref_23 := p28_link%
p28_when p28_ref_23 in p28_when p28_cand_23 in p28_export p28_cand_23 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_24 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_prop p28_cand_24 "p28_same% Nat.add_div_of_dvd_left"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_24 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_24 p28_cand_24 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_24 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_24 p28_ref_24 := p28_link%
p28_when p28_ref_24 in p28_when p28_cand_24 in p28_export p28_cand_24 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_25 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_prop p28_cand_25 "p28_decl% Nat.add_div_eq_of_le_mod_add_mod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_25 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_25 p28_cand_25 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_25 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_25 p28_ref_25 := p28_link%
p28_when p28_ref_25 in p28_when p28_cand_25 in p28_export p28_cand_25 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_26 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_26 Nat.add_div_of_dvd_left "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_26 in p28_when p28_cand_26 in p28_prove p28_forward_26 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_26 p28_cand_26 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_26 in p28_when p28_cand_26 in p28_prove p28_backward_26 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_26 p28_ref_26 := p28_link%
p28_when p28_ref_26 in p28_when p28_cand_26 in p28_export p28_cand_26 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_27 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_27 Nat.add_div_of_dvd_left "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_27 in p28_when p28_cand_27 in p28_prove p28_forward_27 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_27 p28_cand_27 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_27 in p28_when p28_cand_27 in p28_prove p28_backward_27 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_27 p28_ref_27 := p28_link%
p28_when p28_ref_27 in p28_when p28_cand_27 in p28_export p28_cand_27 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_28 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_28 Nat.add_div_of_dvd_left "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_28 in p28_when p28_cand_28 in p28_prove p28_forward_28 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_28 p28_cand_28 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_28 in p28_when p28_cand_28 in p28_prove p28_backward_28 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_28 p28_ref_28 := p28_link%
p28_when p28_ref_28 in p28_when p28_cand_28 in p28_export p28_cand_28 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_29 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_29 Nat.add_div_of_dvd_left "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_29 in p28_when p28_cand_29 in p28_prove p28_forward_29 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_29 p28_cand_29 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_29 in p28_when p28_cand_29 in p28_prove p28_backward_29 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_29 p28_ref_29 := p28_link%
p28_when p28_ref_29 in p28_when p28_cand_29 in p28_export p28_cand_29 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_30 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_30 Nat.add_div_of_dvd_left "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_30 in p28_when p28_cand_30 in p28_prove p28_forward_30 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_30 p28_cand_30 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_30 in p28_when p28_cand_30 in p28_prove p28_backward_30 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_30 p28_ref_30 := p28_link%
p28_when p28_ref_30 in p28_when p28_cand_30 in p28_export p28_cand_30 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_31 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_31 Nat.add_div_of_dvd_left "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_31 in p28_when p28_cand_31 in p28_prove p28_forward_31 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_31 p28_cand_31 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_31 in p28_when p28_cand_31 in p28_prove p28_backward_31 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_31 p28_ref_31 := p28_link%
p28_when p28_ref_31 in p28_when p28_cand_31 in p28_export p28_cand_31 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_32 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_prop p28_cand_32 "p28_same% Nat.add_factorial_le_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_32 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_32 p28_cand_32 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_32 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_32 p28_ref_32 := p28_link%
p28_when p28_ref_32 in p28_when p28_cand_32 in p28_export p28_cand_32 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_33 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_prop p28_cand_33 "p28_decl% Nat.add_factorial_lt_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_33 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_33 p28_cand_33 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_33 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_33 p28_ref_33 := p28_link%
p28_when p28_ref_33 in p28_when p28_cand_33 in p28_export p28_cand_33 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_34 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_34 Nat.add_factorial_le_factorial_add "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_34 in p28_when p28_cand_34 in p28_prove p28_forward_34 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_34 p28_cand_34 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_34 in p28_when p28_cand_34 in p28_prove p28_backward_34 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_34 p28_ref_34 := p28_link%
p28_when p28_ref_34 in p28_when p28_cand_34 in p28_export p28_cand_34 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_35 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_35 Nat.add_factorial_le_factorial_add "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_35 in p28_when p28_cand_35 in p28_prove p28_forward_35 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_35 p28_cand_35 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_35 in p28_when p28_cand_35 in p28_prove p28_backward_35 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_35 p28_ref_35 := p28_link%
p28_when p28_ref_35 in p28_when p28_cand_35 in p28_export p28_cand_35 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_36 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_36 Nat.add_factorial_le_factorial_add "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_36 in p28_when p28_cand_36 in p28_prove p28_forward_36 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_36 p28_cand_36 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_36 in p28_when p28_cand_36 in p28_prove p28_backward_36 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_36 p28_ref_36 := p28_link%
p28_when p28_ref_36 in p28_when p28_cand_36 in p28_export p28_cand_36 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_37 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_37 Nat.add_factorial_le_factorial_add "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_37 in p28_when p28_cand_37 in p28_prove p28_forward_37 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_37 p28_cand_37 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_37 in p28_when p28_cand_37 in p28_prove p28_backward_37 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_37 p28_ref_37 := p28_link%
p28_when p28_ref_37 in p28_when p28_cand_37 in p28_export p28_cand_37 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_38 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_38 Nat.add_factorial_le_factorial_add "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_38 in p28_when p28_cand_38 in p28_prove p28_forward_38 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_38 p28_cand_38 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_38 in p28_when p28_cand_38 in p28_prove p28_backward_38 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_38 p28_ref_38 := p28_link%
p28_when p28_ref_38 in p28_when p28_cand_38 in p28_export p28_cand_38 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_39 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_39 Nat.add_factorial_le_factorial_add "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_39 in p28_when p28_cand_39 in p28_prove p28_forward_39 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_39 p28_cand_39 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_39 in p28_when p28_cand_39 in p28_prove p28_backward_39 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_39 p28_ref_39 := p28_link%
p28_when p28_ref_39 in p28_when p28_cand_39 in p28_export p28_cand_39 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_40 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_prop p28_cand_40 "p28_same% Nat.add_factorial_lt_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_40 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_40 p28_cand_40 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_40 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_40 p28_ref_40 := p28_link%
p28_when p28_ref_40 in p28_when p28_cand_40 in p28_export p28_cand_40 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_41 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_prop p28_cand_41 "p28_decl% Nat.add_factorial_le_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_41 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_41 p28_cand_41 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_41 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_41 p28_ref_41 := p28_link%
p28_when p28_ref_41 in p28_when p28_cand_41 in p28_export p28_cand_41 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_42 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_42 Nat.add_factorial_lt_factorial_add "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_42 in p28_when p28_cand_42 in p28_prove p28_forward_42 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_42 p28_cand_42 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_42 in p28_when p28_cand_42 in p28_prove p28_backward_42 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_42 p28_ref_42 := p28_link%
p28_when p28_ref_42 in p28_when p28_cand_42 in p28_export p28_cand_42 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_43 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_43 Nat.add_factorial_lt_factorial_add "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_43 in p28_when p28_cand_43 in p28_prove p28_forward_43 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_43 p28_cand_43 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_43 in p28_when p28_cand_43 in p28_prove p28_backward_43 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_43 p28_ref_43 := p28_link%
p28_when p28_ref_43 in p28_when p28_cand_43 in p28_export p28_cand_43 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_44 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_44 Nat.add_factorial_lt_factorial_add "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_44 in p28_when p28_cand_44 in p28_prove p28_forward_44 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_44 p28_cand_44 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_44 in p28_when p28_cand_44 in p28_prove p28_backward_44 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_44 p28_ref_44 := p28_link%
p28_when p28_ref_44 in p28_when p28_cand_44 in p28_export p28_cand_44 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_45 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_45 Nat.add_factorial_lt_factorial_add "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_45 in p28_when p28_cand_45 in p28_prove p28_forward_45 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_45 p28_cand_45 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_45 in p28_when p28_cand_45 in p28_prove p28_backward_45 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_45 p28_ref_45 := p28_link%
p28_when p28_ref_45 in p28_when p28_cand_45 in p28_export p28_cand_45 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_46 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_46 Nat.add_factorial_lt_factorial_add "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_46 in p28_when p28_cand_46 in p28_prove p28_forward_46 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_46 p28_cand_46 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_46 in p28_when p28_cand_46 in p28_prove p28_backward_46 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_46 p28_ref_46 := p28_link%
p28_when p28_ref_46 in p28_when p28_cand_46 in p28_export p28_cand_46 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_47 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_47 Nat.add_factorial_lt_factorial_add "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_47 in p28_when p28_cand_47 in p28_prove p28_forward_47 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_47 p28_cand_47 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_47 in p28_when p28_cand_47 in p28_prove p28_backward_47 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_47 p28_ref_47 := p28_link%
p28_when p28_ref_47 in p28_when p28_cand_47 in p28_export p28_cand_47 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_48 : Prop := p28_decl% Nat.bit_lt_bit
p28_prop p28_cand_48 "p28_same% Nat.bit_lt_bit"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_48 forbid Nat.bit_lt_bit : p28_imp% p28_ref_48 p28_cand_48 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_48 forbid Nat.bit_lt_bit : p28_imp% p28_cand_48 p28_ref_48 := p28_link%
p28_when p28_ref_48 in p28_when p28_cand_48 in p28_export p28_cand_48 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_49 : Prop := p28_decl% Nat.bit_lt_bit
p28_prop p28_cand_49 "p28_decl% Nat.append_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_49 forbid Nat.bit_lt_bit : p28_imp% p28_ref_49 p28_cand_49 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_49 forbid Nat.bit_lt_bit : p28_imp% p28_cand_49 p28_ref_49 := p28_link%
p28_when p28_ref_49 in p28_when p28_cand_49 in p28_export p28_cand_49 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_50 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_50 Nat.bit_lt_bit "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_50 in p28_when p28_cand_50 in p28_prove p28_forward_50 forbid Nat.bit_lt_bit : p28_imp% p28_ref_50 p28_cand_50 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_50 in p28_when p28_cand_50 in p28_prove p28_backward_50 forbid Nat.bit_lt_bit : p28_imp% p28_cand_50 p28_ref_50 := p28_link%
p28_when p28_ref_50 in p28_when p28_cand_50 in p28_export p28_cand_50 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_51 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_51 Nat.bit_lt_bit "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_51 in p28_when p28_cand_51 in p28_prove p28_forward_51 forbid Nat.bit_lt_bit : p28_imp% p28_ref_51 p28_cand_51 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_51 in p28_when p28_cand_51 in p28_prove p28_backward_51 forbid Nat.bit_lt_bit : p28_imp% p28_cand_51 p28_ref_51 := p28_link%
p28_when p28_ref_51 in p28_when p28_cand_51 in p28_export p28_cand_51 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_52 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_52 Nat.bit_lt_bit "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_52 in p28_when p28_cand_52 in p28_prove p28_forward_52 forbid Nat.bit_lt_bit : p28_imp% p28_ref_52 p28_cand_52 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_52 in p28_when p28_cand_52 in p28_prove p28_backward_52 forbid Nat.bit_lt_bit : p28_imp% p28_cand_52 p28_ref_52 := p28_link%
p28_when p28_ref_52 in p28_when p28_cand_52 in p28_export p28_cand_52 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_53 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_53 Nat.bit_lt_bit "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_53 in p28_when p28_cand_53 in p28_prove p28_forward_53 forbid Nat.bit_lt_bit : p28_imp% p28_ref_53 p28_cand_53 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_53 in p28_when p28_cand_53 in p28_prove p28_backward_53 forbid Nat.bit_lt_bit : p28_imp% p28_cand_53 p28_ref_53 := p28_link%
p28_when p28_ref_53 in p28_when p28_cand_53 in p28_export p28_cand_53 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_54 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_54 Nat.bit_lt_bit "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_54 in p28_when p28_cand_54 in p28_prove p28_forward_54 forbid Nat.bit_lt_bit : p28_imp% p28_ref_54 p28_cand_54 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_54 in p28_when p28_cand_54 in p28_prove p28_backward_54 forbid Nat.bit_lt_bit : p28_imp% p28_cand_54 p28_ref_54 := p28_link%
p28_when p28_ref_54 in p28_when p28_cand_54 in p28_export p28_cand_54 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_55 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_55 Nat.bit_lt_bit "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_55 in p28_when p28_cand_55 in p28_prove p28_forward_55 forbid Nat.bit_lt_bit : p28_imp% p28_ref_55 p28_cand_55 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_55 in p28_when p28_cand_55 in p28_prove p28_backward_55 forbid Nat.bit_lt_bit : p28_imp% p28_cand_55 p28_ref_55 := p28_link%
p28_when p28_ref_55 in p28_when p28_cand_55 in p28_export p28_cand_55 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_56 : Prop := p28_decl% Nat.append_lt
p28_prop p28_cand_56 "p28_same% Nat.append_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_56 forbid Nat.append_lt : p28_imp% p28_ref_56 p28_cand_56 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_56 forbid Nat.append_lt : p28_imp% p28_cand_56 p28_ref_56 := p28_link%
p28_when p28_ref_56 in p28_when p28_cand_56 in p28_export p28_cand_56 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_57 : Prop := p28_decl% Nat.append_lt
p28_prop p28_cand_57 "p28_decl% Nat.bit_lt_bit"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_57 forbid Nat.append_lt : p28_imp% p28_ref_57 p28_cand_57 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_57 forbid Nat.append_lt : p28_imp% p28_cand_57 p28_ref_57 := p28_link%
p28_when p28_ref_57 in p28_when p28_cand_57 in p28_export p28_cand_57 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_58 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_58 Nat.append_lt "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_58 in p28_when p28_cand_58 in p28_prove p28_forward_58 forbid Nat.append_lt : p28_imp% p28_ref_58 p28_cand_58 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_58 in p28_when p28_cand_58 in p28_prove p28_backward_58 forbid Nat.append_lt : p28_imp% p28_cand_58 p28_ref_58 := p28_link%
p28_when p28_ref_58 in p28_when p28_cand_58 in p28_export p28_cand_58 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_59 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_59 Nat.append_lt "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_59 in p28_when p28_cand_59 in p28_prove p28_forward_59 forbid Nat.append_lt : p28_imp% p28_ref_59 p28_cand_59 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_59 in p28_when p28_cand_59 in p28_prove p28_backward_59 forbid Nat.append_lt : p28_imp% p28_cand_59 p28_ref_59 := p28_link%
p28_when p28_ref_59 in p28_when p28_cand_59 in p28_export p28_cand_59 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_60 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_60 Nat.append_lt "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_60 in p28_when p28_cand_60 in p28_prove p28_forward_60 forbid Nat.append_lt : p28_imp% p28_ref_60 p28_cand_60 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_60 in p28_when p28_cand_60 in p28_prove p28_backward_60 forbid Nat.append_lt : p28_imp% p28_cand_60 p28_ref_60 := p28_link%
p28_when p28_ref_60 in p28_when p28_cand_60 in p28_export p28_cand_60 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_61 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_61 Nat.append_lt "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_61 in p28_when p28_cand_61 in p28_prove p28_forward_61 forbid Nat.append_lt : p28_imp% p28_ref_61 p28_cand_61 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_61 in p28_when p28_cand_61 in p28_prove p28_backward_61 forbid Nat.append_lt : p28_imp% p28_cand_61 p28_ref_61 := p28_link%
p28_when p28_ref_61 in p28_when p28_cand_61 in p28_export p28_cand_61 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_62 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_62 Nat.append_lt "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_62 in p28_when p28_cand_62 in p28_prove p28_forward_62 forbid Nat.append_lt : p28_imp% p28_ref_62 p28_cand_62 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_62 in p28_when p28_cand_62 in p28_prove p28_backward_62 forbid Nat.append_lt : p28_imp% p28_cand_62 p28_ref_62 := p28_link%
p28_when p28_ref_62 in p28_when p28_cand_62 in p28_export p28_cand_62 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_63 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_63 Nat.append_lt "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_63 in p28_when p28_cand_63 in p28_prove p28_forward_63 forbid Nat.append_lt : p28_imp% p28_ref_63 p28_cand_63 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_63 in p28_when p28_cand_63 in p28_prove p28_backward_63 forbid Nat.append_lt : p28_imp% p28_cand_63 p28_ref_63 := p28_link%
p28_when p28_ref_63 in p28_when p28_cand_63 in p28_export p28_cand_63 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_64 : Prop := p28_decl% Nat.bitIndices_nodup
p28_prop p28_cand_64 "p28_same% Nat.bitIndices_nodup"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_64 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_64 p28_cand_64 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_64 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_64 p28_ref_64 := p28_link%
p28_when p28_ref_64 in p28_when p28_cand_64 in p28_export p28_cand_64 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_65 : Prop := p28_decl% Nat.bitIndices_nodup
p28_prop p28_cand_65 "p28_decl% Nat.bitIndices_sorted"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_65 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_65 p28_cand_65 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_65 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_65 p28_ref_65 := p28_link%
p28_when p28_ref_65 in p28_when p28_cand_65 in p28_export p28_cand_65 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_66 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_66 Nat.bitIndices_nodup "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_66 in p28_when p28_cand_66 in p28_prove p28_forward_66 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_66 p28_cand_66 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_66 in p28_when p28_cand_66 in p28_prove p28_backward_66 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_66 p28_ref_66 := p28_link%
p28_when p28_ref_66 in p28_when p28_cand_66 in p28_export p28_cand_66 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_67 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_67 Nat.bitIndices_nodup "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_67 in p28_when p28_cand_67 in p28_prove p28_forward_67 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_67 p28_cand_67 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_67 in p28_when p28_cand_67 in p28_prove p28_backward_67 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_67 p28_ref_67 := p28_link%
p28_when p28_ref_67 in p28_when p28_cand_67 in p28_export p28_cand_67 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_68 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_68 Nat.bitIndices_nodup "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_68 in p28_when p28_cand_68 in p28_prove p28_forward_68 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_68 p28_cand_68 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_68 in p28_when p28_cand_68 in p28_prove p28_backward_68 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_68 p28_ref_68 := p28_link%
p28_when p28_ref_68 in p28_when p28_cand_68 in p28_export p28_cand_68 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_69 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_69 Nat.bitIndices_nodup "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_69 in p28_when p28_cand_69 in p28_prove p28_forward_69 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_69 p28_cand_69 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_69 in p28_when p28_cand_69 in p28_prove p28_backward_69 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_69 p28_ref_69 := p28_link%
p28_when p28_ref_69 in p28_when p28_cand_69 in p28_export p28_cand_69 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_70 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_70 Nat.bitIndices_nodup "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_70 in p28_when p28_cand_70 in p28_prove p28_forward_70 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_70 p28_cand_70 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_70 in p28_when p28_cand_70 in p28_prove p28_backward_70 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_70 p28_ref_70 := p28_link%
p28_when p28_ref_70 in p28_when p28_cand_70 in p28_export p28_cand_70 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_71 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_71 Nat.bitIndices_nodup "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_71 in p28_when p28_cand_71 in p28_prove p28_forward_71 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_71 p28_cand_71 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_71 in p28_when p28_cand_71 in p28_prove p28_backward_71 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_71 p28_ref_71 := p28_link%
p28_when p28_ref_71 in p28_when p28_cand_71 in p28_export p28_cand_71 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_72 : Prop := p28_decl% Nat.bitIndices_sorted
p28_prop p28_cand_72 "p28_same% Nat.bitIndices_sorted"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_72 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_72 p28_cand_72 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_72 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_72 p28_ref_72 := p28_link%
p28_when p28_ref_72 in p28_when p28_cand_72 in p28_export p28_cand_72 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_73 : Prop := p28_decl% Nat.bitIndices_sorted
p28_prop p28_cand_73 "p28_decl% Nat.bitIndices_nodup"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_73 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_73 p28_cand_73 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_73 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_73 p28_ref_73 := p28_link%
p28_when p28_ref_73 in p28_when p28_cand_73 in p28_export p28_cand_73 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_74 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_74 Nat.bitIndices_sorted "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_74 in p28_when p28_cand_74 in p28_prove p28_forward_74 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_74 p28_cand_74 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_74 in p28_when p28_cand_74 in p28_prove p28_backward_74 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_74 p28_ref_74 := p28_link%
p28_when p28_ref_74 in p28_when p28_cand_74 in p28_export p28_cand_74 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_75 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_75 Nat.bitIndices_sorted "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_75 in p28_when p28_cand_75 in p28_prove p28_forward_75 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_75 p28_cand_75 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_75 in p28_when p28_cand_75 in p28_prove p28_backward_75 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_75 p28_ref_75 := p28_link%
p28_when p28_ref_75 in p28_when p28_cand_75 in p28_export p28_cand_75 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_76 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_76 Nat.bitIndices_sorted "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_76 in p28_when p28_cand_76 in p28_prove p28_forward_76 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_76 p28_cand_76 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_76 in p28_when p28_cand_76 in p28_prove p28_backward_76 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_76 p28_ref_76 := p28_link%
p28_when p28_ref_76 in p28_when p28_cand_76 in p28_export p28_cand_76 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_77 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_77 Nat.bitIndices_sorted "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_77 in p28_when p28_cand_77 in p28_prove p28_forward_77 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_77 p28_cand_77 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_77 in p28_when p28_cand_77 in p28_prove p28_backward_77 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_77 p28_ref_77 := p28_link%
p28_when p28_ref_77 in p28_when p28_cand_77 in p28_export p28_cand_77 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_78 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_78 Nat.bitIndices_sorted "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_78 in p28_when p28_cand_78 in p28_prove p28_forward_78 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_78 p28_cand_78 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_78 in p28_when p28_cand_78 in p28_prove p28_backward_78 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_78 p28_ref_78 := p28_link%
p28_when p28_ref_78 in p28_when p28_cand_78 in p28_export p28_cand_78 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_79 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_79 Nat.bitIndices_sorted "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_79 in p28_when p28_cand_79 in p28_prove p28_forward_79 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_79 p28_cand_79 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_79 in p28_when p28_cand_79 in p28_prove p28_backward_79 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_79 p28_ref_79 := p28_link%
p28_when p28_ref_79 in p28_when p28_cand_79 in p28_export p28_cand_79 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace List
abbrev p28_ref_80 : Prop := p28_decl% List.append_left_injective
p28_prop p28_cand_80 "p28_same% List.append_left_injective"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_80 forbid List.append_left_injective : p28_imp% p28_ref_80 p28_cand_80 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_80 forbid List.append_left_injective : p28_imp% p28_cand_80 p28_ref_80 := p28_link%
p28_when p28_ref_80 in p28_when p28_cand_80 in p28_export p28_cand_80 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-same\", \"label\": \"same\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_81 : Prop := p28_decl% List.append_left_injective
p28_prop p28_cand_81 "p28_decl% List.append_subset_of_subset_of_subset"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_81 forbid List.append_left_injective : p28_imp% p28_ref_81 p28_cand_81 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_81 forbid List.append_left_injective : p28_imp% p28_cand_81 p28_ref_81 := p28_link%
p28_when p28_ref_81 in p28_when p28_cand_81 in p28_export p28_cand_81 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-other_true\", \"label\": \"other_true\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_82 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_82 List.append_left_injective "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_82 in p28_when p28_cand_82 in p28_prove p28_forward_82 forbid List.append_left_injective : p28_imp% p28_ref_82 p28_cand_82 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_82 in p28_when p28_cand_82 in p28_prove p28_backward_82 forbid List.append_left_injective : p28_imp% p28_cand_82 p28_ref_82 := p28_link%
p28_when p28_ref_82 in p28_when p28_cand_82 in p28_export p28_cand_82 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_83 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_83 List.append_left_injective "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_83 in p28_when p28_cand_83 in p28_prove p28_forward_83 forbid List.append_left_injective : p28_imp% p28_ref_83 p28_cand_83 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_83 in p28_when p28_cand_83 in p28_prove p28_backward_83 forbid List.append_left_injective : p28_imp% p28_cand_83 p28_ref_83 := p28_link%
p28_when p28_ref_83 in p28_when p28_cand_83 in p28_export p28_cand_83 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_84 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_84 List.append_left_injective "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_84 in p28_when p28_cand_84 in p28_prove p28_forward_84 forbid List.append_left_injective : p28_imp% p28_ref_84 p28_cand_84 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_84 in p28_when p28_cand_84 in p28_prove p28_backward_84 forbid List.append_left_injective : p28_imp% p28_cand_84 p28_ref_84 := p28_link%
p28_when p28_ref_84 in p28_when p28_cand_84 in p28_export p28_cand_84 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_85 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_85 List.append_left_injective "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_85 in p28_when p28_cand_85 in p28_prove p28_forward_85 forbid List.append_left_injective : p28_imp% p28_ref_85 p28_cand_85 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_85 in p28_when p28_cand_85 in p28_prove p28_backward_85 forbid List.append_left_injective : p28_imp% p28_cand_85 p28_ref_85 := p28_link%
p28_when p28_ref_85 in p28_when p28_cand_85 in p28_export p28_cand_85 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_86 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_86 List.append_left_injective "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_86 in p28_when p28_cand_86 in p28_prove p28_forward_86 forbid List.append_left_injective : p28_imp% p28_ref_86 p28_cand_86 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_86 in p28_when p28_cand_86 in p28_prove p28_backward_86 forbid List.append_left_injective : p28_imp% p28_cand_86 p28_ref_86 := p28_link%
p28_when p28_ref_86 in p28_when p28_cand_86 in p28_export p28_cand_86 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_87 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_87 List.append_left_injective "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_87 in p28_when p28_cand_87 in p28_prove p28_forward_87 forbid List.append_left_injective : p28_imp% p28_ref_87 p28_cand_87 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_87 in p28_when p28_cand_87 in p28_prove p28_backward_87 forbid List.append_left_injective : p28_imp% p28_cand_87 p28_ref_87 := p28_link%
p28_when p28_ref_87 in p28_when p28_cand_87 in p28_export p28_cand_87 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_88 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_prop p28_cand_88 "p28_same% List.append_subset_of_subset_of_subset"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_88 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_88 p28_cand_88 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_88 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_88 p28_ref_88 := p28_link%
p28_when p28_ref_88 in p28_when p28_cand_88 in p28_export p28_cand_88 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-same\", \"label\": \"same\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_89 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_prop p28_cand_89 "p28_decl% List.append_left_injective"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_89 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_89 p28_cand_89 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_89 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_89 p28_ref_89 := p28_link%
p28_when p28_ref_89 in p28_when p28_cand_89 in p28_export p28_cand_89 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-other_true\", \"label\": \"other_true\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_90 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_90 List.append_subset_of_subset_of_subset "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_90 in p28_when p28_cand_90 in p28_prove p28_forward_90 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_90 p28_cand_90 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_90 in p28_when p28_cand_90 in p28_prove p28_backward_90 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_90 p28_ref_90 := p28_link%
p28_when p28_ref_90 in p28_when p28_cand_90 in p28_export p28_cand_90 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_91 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_91 List.append_subset_of_subset_of_subset "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_91 in p28_when p28_cand_91 in p28_prove p28_forward_91 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_91 p28_cand_91 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_91 in p28_when p28_cand_91 in p28_prove p28_backward_91 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_91 p28_ref_91 := p28_link%
p28_when p28_ref_91 in p28_when p28_cand_91 in p28_export p28_cand_91 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_92 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_92 List.append_subset_of_subset_of_subset "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_92 in p28_when p28_cand_92 in p28_prove p28_forward_92 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_92 p28_cand_92 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_92 in p28_when p28_cand_92 in p28_prove p28_backward_92 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_92 p28_ref_92 := p28_link%
p28_when p28_ref_92 in p28_when p28_cand_92 in p28_export p28_cand_92 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_93 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_93 List.append_subset_of_subset_of_subset "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_93 in p28_when p28_cand_93 in p28_prove p28_forward_93 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_93 p28_cand_93 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_93 in p28_when p28_cand_93 in p28_prove p28_backward_93 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_93 p28_ref_93 := p28_link%
p28_when p28_ref_93 in p28_when p28_cand_93 in p28_export p28_cand_93 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_94 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_94 List.append_subset_of_subset_of_subset "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_94 in p28_when p28_cand_94 in p28_prove p28_forward_94 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_94 p28_cand_94 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_94 in p28_when p28_cand_94 in p28_prove p28_backward_94 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_94 p28_ref_94 := p28_link%
p28_when p28_ref_94 in p28_when p28_cand_94 in p28_export p28_cand_94 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_95 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_95 List.append_subset_of_subset_of_subset "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_95 in p28_when p28_cand_95 in p28_prove p28_forward_95 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_95 p28_cand_95 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_95 in p28_when p28_cand_95 in p28_prove p28_backward_95 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_95 p28_ref_95 := p28_link%
p28_when p28_ref_95 in p28_when p28_cand_95 in p28_export p28_cand_95 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end List
end
noncomputable section
namespace Nat
abbrev p28_ref_96 : Prop := p28_decl% Nat.factorial_lt
p28_prop p28_cand_96 "p28_same% Nat.factorial_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_96 forbid Nat.factorial_lt : p28_imp% p28_ref_96 p28_cand_96 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_96 forbid Nat.factorial_lt : p28_imp% p28_cand_96 p28_ref_96 := p28_link%
p28_when p28_ref_96 in p28_when p28_cand_96 in p28_export p28_cand_96 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_97 : Prop := p28_decl% Nat.factorial_lt
p28_prop p28_cand_97 "p28_decl% Nat.factorial_eq_one"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_97 forbid Nat.factorial_lt : p28_imp% p28_ref_97 p28_cand_97 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_97 forbid Nat.factorial_lt : p28_imp% p28_cand_97 p28_ref_97 := p28_link%
p28_when p28_ref_97 in p28_when p28_cand_97 in p28_export p28_cand_97 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_98 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_98 Nat.factorial_lt "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_98 in p28_when p28_cand_98 in p28_prove p28_forward_98 forbid Nat.factorial_lt : p28_imp% p28_ref_98 p28_cand_98 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_98 in p28_when p28_cand_98 in p28_prove p28_backward_98 forbid Nat.factorial_lt : p28_imp% p28_cand_98 p28_ref_98 := p28_link%
p28_when p28_ref_98 in p28_when p28_cand_98 in p28_export p28_cand_98 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_99 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_99 Nat.factorial_lt "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_99 in p28_when p28_cand_99 in p28_prove p28_forward_99 forbid Nat.factorial_lt : p28_imp% p28_ref_99 p28_cand_99 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_99 in p28_when p28_cand_99 in p28_prove p28_backward_99 forbid Nat.factorial_lt : p28_imp% p28_cand_99 p28_ref_99 := p28_link%
p28_when p28_ref_99 in p28_when p28_cand_99 in p28_export p28_cand_99 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_100 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_100 Nat.factorial_lt "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_100 in p28_when p28_cand_100 in p28_prove p28_forward_100 forbid Nat.factorial_lt : p28_imp% p28_ref_100 p28_cand_100 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_100 in p28_when p28_cand_100 in p28_prove p28_backward_100 forbid Nat.factorial_lt : p28_imp% p28_cand_100 p28_ref_100 := p28_link%
p28_when p28_ref_100 in p28_when p28_cand_100 in p28_export p28_cand_100 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_101 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_101 Nat.factorial_lt "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_101 in p28_when p28_cand_101 in p28_prove p28_forward_101 forbid Nat.factorial_lt : p28_imp% p28_ref_101 p28_cand_101 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_101 in p28_when p28_cand_101 in p28_prove p28_backward_101 forbid Nat.factorial_lt : p28_imp% p28_cand_101 p28_ref_101 := p28_link%
p28_when p28_ref_101 in p28_when p28_cand_101 in p28_export p28_cand_101 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_102 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_102 Nat.factorial_lt "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_102 in p28_when p28_cand_102 in p28_prove p28_forward_102 forbid Nat.factorial_lt : p28_imp% p28_ref_102 p28_cand_102 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_102 in p28_when p28_cand_102 in p28_prove p28_backward_102 forbid Nat.factorial_lt : p28_imp% p28_cand_102 p28_ref_102 := p28_link%
p28_when p28_ref_102 in p28_when p28_cand_102 in p28_export p28_cand_102 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_103 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_103 Nat.factorial_lt "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_103 in p28_when p28_cand_103 in p28_prove p28_forward_103 forbid Nat.factorial_lt : p28_imp% p28_ref_103 p28_cand_103 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_103 in p28_when p28_cand_103 in p28_prove p28_backward_103 forbid Nat.factorial_lt : p28_imp% p28_cand_103 p28_ref_103 := p28_link%
p28_when p28_ref_103 in p28_when p28_cand_103 in p28_export p28_cand_103 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_104 : Prop := p28_decl% Nat.factorial_eq_one
p28_prop p28_cand_104 "p28_same% Nat.factorial_eq_one"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_104 forbid Nat.factorial_eq_one : p28_imp% p28_ref_104 p28_cand_104 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_104 forbid Nat.factorial_eq_one : p28_imp% p28_cand_104 p28_ref_104 := p28_link%
p28_when p28_ref_104 in p28_when p28_cand_104 in p28_export p28_cand_104 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_105 : Prop := p28_decl% Nat.factorial_eq_one
p28_prop p28_cand_105 "p28_decl% Nat.factorial_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_105 forbid Nat.factorial_eq_one : p28_imp% p28_ref_105 p28_cand_105 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_105 forbid Nat.factorial_eq_one : p28_imp% p28_cand_105 p28_ref_105 := p28_link%
p28_when p28_ref_105 in p28_when p28_cand_105 in p28_export p28_cand_105 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_106 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_106 Nat.factorial_eq_one "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_106 in p28_when p28_cand_106 in p28_prove p28_forward_106 forbid Nat.factorial_eq_one : p28_imp% p28_ref_106 p28_cand_106 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_106 in p28_when p28_cand_106 in p28_prove p28_backward_106 forbid Nat.factorial_eq_one : p28_imp% p28_cand_106 p28_ref_106 := p28_link%
p28_when p28_ref_106 in p28_when p28_cand_106 in p28_export p28_cand_106 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_107 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_107 Nat.factorial_eq_one "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_107 in p28_when p28_cand_107 in p28_prove p28_forward_107 forbid Nat.factorial_eq_one : p28_imp% p28_ref_107 p28_cand_107 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_107 in p28_when p28_cand_107 in p28_prove p28_backward_107 forbid Nat.factorial_eq_one : p28_imp% p28_cand_107 p28_ref_107 := p28_link%
p28_when p28_ref_107 in p28_when p28_cand_107 in p28_export p28_cand_107 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_108 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_108 Nat.factorial_eq_one "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_108 in p28_when p28_cand_108 in p28_prove p28_forward_108 forbid Nat.factorial_eq_one : p28_imp% p28_ref_108 p28_cand_108 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_108 in p28_when p28_cand_108 in p28_prove p28_backward_108 forbid Nat.factorial_eq_one : p28_imp% p28_cand_108 p28_ref_108 := p28_link%
p28_when p28_ref_108 in p28_when p28_cand_108 in p28_export p28_cand_108 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_109 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_109 Nat.factorial_eq_one "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_109 in p28_when p28_cand_109 in p28_prove p28_forward_109 forbid Nat.factorial_eq_one : p28_imp% p28_ref_109 p28_cand_109 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_109 in p28_when p28_cand_109 in p28_prove p28_backward_109 forbid Nat.factorial_eq_one : p28_imp% p28_cand_109 p28_ref_109 := p28_link%
p28_when p28_ref_109 in p28_when p28_cand_109 in p28_export p28_cand_109 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_110 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_110 Nat.factorial_eq_one "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_110 in p28_when p28_cand_110 in p28_prove p28_forward_110 forbid Nat.factorial_eq_one : p28_imp% p28_ref_110 p28_cand_110 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_110 in p28_when p28_cand_110 in p28_prove p28_backward_110 forbid Nat.factorial_eq_one : p28_imp% p28_cand_110 p28_ref_110 := p28_link%
p28_when p28_ref_110 in p28_when p28_cand_110 in p28_export p28_cand_110 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_111 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_111 Nat.factorial_eq_one "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_111 in p28_when p28_cand_111 in p28_prove p28_forward_111 forbid Nat.factorial_eq_one : p28_imp% p28_ref_111 p28_cand_111 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_111 in p28_when p28_cand_111 in p28_prove p28_backward_111 forbid Nat.factorial_eq_one : p28_imp% p28_cand_111 p28_ref_111 := p28_link%
p28_when p28_ref_111 in p28_when p28_cand_111 in p28_export p28_cand_111 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
run_cmd Lean.logInfo "P28_BATCH_COMPLETE"
