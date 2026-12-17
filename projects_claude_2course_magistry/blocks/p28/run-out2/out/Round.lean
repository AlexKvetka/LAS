import Physlib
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

-- Parsed strings have offsets in their own input. Report them at the owning command.
private def p28At (parsed ref : Syntax) : Syntax :=
  let start := ref.getPos?.getD 0
  let stop := ref.getTailPos?.getD start
  parsed.rewriteBottomUp fun stx => stx.setInfo (.synthetic start stop true)

elab "p28_prop " id:ident input:str : command => do
  match Parser.runParserCategory (← getEnv) `term input.getString with
  | .error msg => throwErrorAt input msg
  | .ok parsed =>
    let prop : TSyntax `term := ⟨p28At parsed input.raw⟩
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
    let stx := p28At stx (← getRef)
    let roundtrip ← Term.withLevelNames info.levelParams do
      Term.withoutErrToSorry do
        let e ← Term.elabTermEnsuringType stx (some (mkSort .zero))
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
    if (← MonadLog.hasErrors) || roundtrip.hasExprMVar || roundtrip.hasSorry then
      return .error "printed_elaboration_error"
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
abbrev p28_ref_0 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_0 "p28_same% leviCivitaSymbol_eq_zero_of_eq"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_0 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_0 p28_cand_0 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_0 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_0 p28_ref_0 := p28_link%
p28_when p28_ref_0 in p28_when p28_cand_0 in p28_export p28_cand_0 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-same\", \"label\": \"same\"}"
end
noncomputable section
abbrev p28_ref_1 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_1 "p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_1 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_1 p28_cand_1 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_1 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_1 p28_ref_1 := p28_link%
p28_when p28_ref_1 in p28_when p28_cand_1 in p28_export p28_cand_1 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-other_true\", \"label\": \"other_true\"}"
end
noncomputable section
abbrev p28_ref_2 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_variant p28_cand_2 leviCivitaSymbol_eq_zero_of_eq "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_2 in p28_when p28_cand_2 in p28_prove p28_forward_2 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_2 p28_cand_2 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_2 in p28_when p28_cand_2 in p28_prove p28_backward_2 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_2 p28_ref_2 := p28_link%
p28_when p28_ref_2 in p28_when p28_cand_2 in p28_export p28_cand_2 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end
noncomputable section
abbrev p28_ref_3 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_variant p28_cand_3 leviCivitaSymbol_eq_zero_of_eq "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_3 in p28_when p28_cand_3 in p28_prove p28_forward_3 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_3 p28_cand_3 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_3 in p28_when p28_cand_3 in p28_prove p28_backward_3 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_3 p28_ref_3 := p28_link%
p28_when p28_ref_3 in p28_when p28_cand_3 in p28_export p28_cand_3 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end
noncomputable section
abbrev p28_ref_4 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_variant p28_cand_4 leviCivitaSymbol_eq_zero_of_eq "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_prove p28_forward_4 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_4 p28_cand_4 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_prove p28_backward_4 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_4 p28_ref_4 := p28_link%
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_export p28_cand_4 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end
noncomputable section
abbrev p28_ref_5 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_variant p28_cand_5 leviCivitaSymbol_eq_zero_of_eq "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_5 in p28_when p28_cand_5 in p28_prove p28_forward_5 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_5 p28_cand_5 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_5 in p28_when p28_cand_5 in p28_prove p28_backward_5 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_5 p28_ref_5 := p28_link%
p28_when p28_ref_5 in p28_when p28_cand_5 in p28_export p28_cand_5 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end
noncomputable section
abbrev p28_ref_6 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_variant p28_cand_6 leviCivitaSymbol_eq_zero_of_eq "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_6 in p28_when p28_cand_6 in p28_prove p28_forward_6 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_6 p28_cand_6 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_6 in p28_when p28_cand_6 in p28_prove p28_backward_6 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_6 p28_ref_6 := p28_link%
p28_when p28_ref_6 in p28_when p28_cand_6 in p28_export p28_cand_6 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end
noncomputable section
abbrev p28_ref_7 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_variant p28_cand_7 leviCivitaSymbol_eq_zero_of_eq "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_prove p28_forward_7 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_7 p28_cand_7 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_prove p28_backward_7 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_7 p28_ref_7 := p28_link%
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_export p28_cand_7 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end
noncomputable section
abbrev p28_ref_8 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_8 "p28_same% leviCivitaSymbol_eq_prod_prod_Ioi"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_8 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_8 p28_cand_8 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_8 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_8 p28_ref_8 := p28_link%
p28_when p28_ref_8 in p28_when p28_cand_8 in p28_export p28_cand_8 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-same\", \"label\": \"same\"}"
end
noncomputable section
abbrev p28_ref_9 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_9 "p28_decl% leviCivitaSymbol_eq_zero_of_eq"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_9 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_9 p28_cand_9 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_9 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_9 p28_ref_9 := p28_link%
p28_when p28_ref_9 in p28_when p28_cand_9 in p28_export p28_cand_9 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-other_true\", \"label\": \"other_true\"}"
end
noncomputable section
abbrev p28_ref_10 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_variant p28_cand_10 leviCivitaSymbol_eq_prod_prod_Ioi "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_prove p28_forward_10 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_10 p28_cand_10 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_prove p28_backward_10 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_10 p28_ref_10 := p28_link%
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_export p28_cand_10 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end
noncomputable section
abbrev p28_ref_11 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_variant p28_cand_11 leviCivitaSymbol_eq_prod_prod_Ioi "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_11 in p28_when p28_cand_11 in p28_prove p28_forward_11 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_11 p28_cand_11 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_11 in p28_when p28_cand_11 in p28_prove p28_backward_11 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_11 p28_ref_11 := p28_link%
p28_when p28_ref_11 in p28_when p28_cand_11 in p28_export p28_cand_11 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end
noncomputable section
abbrev p28_ref_12 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_variant p28_cand_12 leviCivitaSymbol_eq_prod_prod_Ioi "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_12 in p28_when p28_cand_12 in p28_prove p28_forward_12 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_12 p28_cand_12 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_12 in p28_when p28_cand_12 in p28_prove p28_backward_12 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_12 p28_ref_12 := p28_link%
p28_when p28_ref_12 in p28_when p28_cand_12 in p28_export p28_cand_12 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end
noncomputable section
abbrev p28_ref_13 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_variant p28_cand_13 leviCivitaSymbol_eq_prod_prod_Ioi "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_prove p28_forward_13 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_13 p28_cand_13 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_prove p28_backward_13 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_13 p28_ref_13 := p28_link%
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_export p28_cand_13 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end
noncomputable section
abbrev p28_ref_14 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_variant p28_cand_14 leviCivitaSymbol_eq_prod_prod_Ioi "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_14 in p28_when p28_cand_14 in p28_prove p28_forward_14 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_14 p28_cand_14 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_14 in p28_when p28_cand_14 in p28_prove p28_backward_14 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_14 p28_ref_14 := p28_link%
p28_when p28_ref_14 in p28_when p28_cand_14 in p28_export p28_cand_14 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end
noncomputable section
abbrev p28_ref_15 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_variant p28_cand_15 leviCivitaSymbol_eq_prod_prod_Ioi "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_15 in p28_when p28_cand_15 in p28_prove p28_forward_15 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_15 p28_cand_15 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_15 in p28_when p28_cand_15 in p28_prove p28_backward_15 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_15 p28_ref_15 := p28_link%
p28_when p28_ref_15 in p28_when p28_cand_15 in p28_export p28_cand_15 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end
noncomputable section
namespace StandardModel.HiggsVec
abbrev p28_ref_16 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_16 "p28_same% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_16 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_16 p28_cand_16 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_16 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_16 p28_ref_16 := p28_link%
p28_when p28_ref_16 in p28_when p28_cand_16 in p28_export p28_cand_16 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "{\"docstring\": \"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = ∞` (smooth) and `n = ω` (analytic).\", \"name\": \"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2\", \"namespace\": \"StandardModel.HiggsVec\", \"file\": \"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean\", \"id\": \"control-03-same\", \"label\": \"same\"}"
end StandardModel.HiggsVec
end
noncomputable section
namespace StandardModel.HiggsVec
abbrev p28_ref_17 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_17 "p28_decl% SM.toSpecies_sum_invariant"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_17 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_17 p28_cand_17 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_17 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_17 p28_ref_17 := p28_link%
p28_when p28_ref_17 in p28_when p28_cand_17 in p28_export p28_cand_17 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "{\"docstring\": \"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = ∞` (smooth) and `n = ω` (analytic).\", \"name\": \"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2\", \"namespace\": \"StandardModel.HiggsVec\", \"file\": \"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean\", \"id\": \"control-03-other_true\", \"label\": \"other_true\"}"
end StandardModel.HiggsVec
end
noncomputable section
namespace StandardModel.HiggsVec
abbrev p28_ref_18 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_variant p28_cand_18 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_18 in p28_when p28_cand_18 in p28_prove p28_forward_18 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_18 p28_cand_18 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_18 in p28_when p28_cand_18 in p28_prove p28_backward_18 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_18 p28_ref_18 := p28_link%
p28_when p28_ref_18 in p28_when p28_cand_18 in p28_export p28_cand_18 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "{\"docstring\": \"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = ∞` (smooth) and `n = ω` (analytic).\", \"name\": \"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2\", \"namespace\": \"StandardModel.HiggsVec\", \"file\": \"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean\", \"id\": \"control-03-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end StandardModel.HiggsVec
end
noncomputable section
namespace StandardModel.HiggsVec
abbrev p28_ref_19 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_variant p28_cand_19 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_19 in p28_when p28_cand_19 in p28_prove p28_forward_19 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_19 p28_cand_19 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_19 in p28_when p28_cand_19 in p28_prove p28_backward_19 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_19 p28_ref_19 := p28_link%
p28_when p28_ref_19 in p28_when p28_cand_19 in p28_export p28_cand_19 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "{\"docstring\": \"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = ∞` (smooth) and `n = ω` (analytic).\", \"name\": \"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2\", \"namespace\": \"StandardModel.HiggsVec\", \"file\": \"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean\", \"id\": \"control-03-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end StandardModel.HiggsVec
end
noncomputable section
namespace StandardModel.HiggsVec
abbrev p28_ref_20 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_variant p28_cand_20 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_20 in p28_when p28_cand_20 in p28_prove p28_forward_20 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_20 p28_cand_20 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_20 in p28_when p28_cand_20 in p28_prove p28_backward_20 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_20 p28_ref_20 := p28_link%
p28_when p28_ref_20 in p28_when p28_cand_20 in p28_export p28_cand_20 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "{\"docstring\": \"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = ∞` (smooth) and `n = ω` (analytic).\", \"name\": \"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2\", \"namespace\": \"StandardModel.HiggsVec\", \"file\": \"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean\", \"id\": \"control-03-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end StandardModel.HiggsVec
end
noncomputable section
namespace StandardModel.HiggsVec
abbrev p28_ref_21 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_variant p28_cand_21 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_21 in p28_when p28_cand_21 in p28_prove p28_forward_21 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_21 p28_cand_21 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_21 in p28_when p28_cand_21 in p28_prove p28_backward_21 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_21 p28_ref_21 := p28_link%
p28_when p28_ref_21 in p28_when p28_cand_21 in p28_export p28_cand_21 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "{\"docstring\": \"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = ∞` (smooth) and `n = ω` (analytic).\", \"name\": \"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2\", \"namespace\": \"StandardModel.HiggsVec\", \"file\": \"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean\", \"id\": \"control-03-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end StandardModel.HiggsVec
end
noncomputable section
namespace StandardModel.HiggsVec
abbrev p28_ref_22 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_variant p28_cand_22 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_22 in p28_when p28_cand_22 in p28_prove p28_forward_22 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_22 p28_cand_22 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_22 in p28_when p28_cand_22 in p28_prove p28_backward_22 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_22 p28_ref_22 := p28_link%
p28_when p28_ref_22 in p28_when p28_cand_22 in p28_export p28_cand_22 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "{\"docstring\": \"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = ∞` (smooth) and `n = ω` (analytic).\", \"name\": \"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2\", \"namespace\": \"StandardModel.HiggsVec\", \"file\": \"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean\", \"id\": \"control-03-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end StandardModel.HiggsVec
end
noncomputable section
namespace StandardModel.HiggsVec
abbrev p28_ref_23 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_variant p28_cand_23 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_23 in p28_when p28_cand_23 in p28_prove p28_forward_23 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_23 p28_cand_23 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_23 in p28_when p28_cand_23 in p28_prove p28_backward_23 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_23 p28_ref_23 := p28_link%
p28_when p28_ref_23 in p28_when p28_cand_23 in p28_export p28_cand_23 StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 "{\"docstring\": \"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = ∞` (smooth) and `n = ω` (analytic).\", \"name\": \"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2\", \"namespace\": \"StandardModel.HiggsVec\", \"file\": \"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean\", \"id\": \"control-03-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end StandardModel.HiggsVec
end
noncomputable section
namespace SM
abbrev p28_ref_24 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_24 "p28_same% SM.toSpecies_sum_invariant"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_24 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_24 p28_cand_24 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_24 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_24 p28_ref_24 := p28_link%
p28_when p28_ref_24 in p28_when p28_cand_24 in p28_export p28_cand_24 SM.toSpecies_sum_invariant "{\"docstring\": \"The sum over every charge in any species to some power `m` is invariant under the group\\naction.\", \"name\": \"SM.toSpecies_sum_invariant\", \"namespace\": \"SM\", \"file\": \"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean\", \"id\": \"control-04-same\", \"label\": \"same\"}"
end SM
end
noncomputable section
namespace SM
abbrev p28_ref_25 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_25 "p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_25 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_25 p28_cand_25 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_25 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_25 p28_ref_25 := p28_link%
p28_when p28_ref_25 in p28_when p28_cand_25 in p28_export p28_cand_25 SM.toSpecies_sum_invariant "{\"docstring\": \"The sum over every charge in any species to some power `m` is invariant under the group\\naction.\", \"name\": \"SM.toSpecies_sum_invariant\", \"namespace\": \"SM\", \"file\": \"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean\", \"id\": \"control-04-other_true\", \"label\": \"other_true\"}"
end SM
end
noncomputable section
namespace SM
abbrev p28_ref_26 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_variant p28_cand_26 SM.toSpecies_sum_invariant "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_26 in p28_when p28_cand_26 in p28_prove p28_forward_26 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_26 p28_cand_26 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_26 in p28_when p28_cand_26 in p28_prove p28_backward_26 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_26 p28_ref_26 := p28_link%
p28_when p28_ref_26 in p28_when p28_cand_26 in p28_export p28_cand_26 SM.toSpecies_sum_invariant "{\"docstring\": \"The sum over every charge in any species to some power `m` is invariant under the group\\naction.\", \"name\": \"SM.toSpecies_sum_invariant\", \"namespace\": \"SM\", \"file\": \"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean\", \"id\": \"control-04-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end SM
end
noncomputable section
namespace SM
abbrev p28_ref_27 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_variant p28_cand_27 SM.toSpecies_sum_invariant "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_27 in p28_when p28_cand_27 in p28_prove p28_forward_27 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_27 p28_cand_27 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_27 in p28_when p28_cand_27 in p28_prove p28_backward_27 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_27 p28_ref_27 := p28_link%
p28_when p28_ref_27 in p28_when p28_cand_27 in p28_export p28_cand_27 SM.toSpecies_sum_invariant "{\"docstring\": \"The sum over every charge in any species to some power `m` is invariant under the group\\naction.\", \"name\": \"SM.toSpecies_sum_invariant\", \"namespace\": \"SM\", \"file\": \"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean\", \"id\": \"control-04-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end SM
end
noncomputable section
namespace SM
abbrev p28_ref_28 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_variant p28_cand_28 SM.toSpecies_sum_invariant "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_28 in p28_when p28_cand_28 in p28_prove p28_forward_28 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_28 p28_cand_28 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_28 in p28_when p28_cand_28 in p28_prove p28_backward_28 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_28 p28_ref_28 := p28_link%
p28_when p28_ref_28 in p28_when p28_cand_28 in p28_export p28_cand_28 SM.toSpecies_sum_invariant "{\"docstring\": \"The sum over every charge in any species to some power `m` is invariant under the group\\naction.\", \"name\": \"SM.toSpecies_sum_invariant\", \"namespace\": \"SM\", \"file\": \"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean\", \"id\": \"control-04-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end SM
end
noncomputable section
namespace SM
abbrev p28_ref_29 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_variant p28_cand_29 SM.toSpecies_sum_invariant "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_29 in p28_when p28_cand_29 in p28_prove p28_forward_29 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_29 p28_cand_29 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_29 in p28_when p28_cand_29 in p28_prove p28_backward_29 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_29 p28_ref_29 := p28_link%
p28_when p28_ref_29 in p28_when p28_cand_29 in p28_export p28_cand_29 SM.toSpecies_sum_invariant "{\"docstring\": \"The sum over every charge in any species to some power `m` is invariant under the group\\naction.\", \"name\": \"SM.toSpecies_sum_invariant\", \"namespace\": \"SM\", \"file\": \"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean\", \"id\": \"control-04-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end SM
end
noncomputable section
namespace SM
abbrev p28_ref_30 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_variant p28_cand_30 SM.toSpecies_sum_invariant "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_30 in p28_when p28_cand_30 in p28_prove p28_forward_30 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_30 p28_cand_30 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_30 in p28_when p28_cand_30 in p28_prove p28_backward_30 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_30 p28_ref_30 := p28_link%
p28_when p28_ref_30 in p28_when p28_cand_30 in p28_export p28_cand_30 SM.toSpecies_sum_invariant "{\"docstring\": \"The sum over every charge in any species to some power `m` is invariant under the group\\naction.\", \"name\": \"SM.toSpecies_sum_invariant\", \"namespace\": \"SM\", \"file\": \"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean\", \"id\": \"control-04-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end SM
end
noncomputable section
namespace SM
abbrev p28_ref_31 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_variant p28_cand_31 SM.toSpecies_sum_invariant "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_31 in p28_when p28_cand_31 in p28_prove p28_forward_31 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_31 p28_cand_31 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_31 in p28_when p28_cand_31 in p28_prove p28_backward_31 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_31 p28_ref_31 := p28_link%
p28_when p28_ref_31 in p28_when p28_cand_31 in p28_export p28_cand_31 SM.toSpecies_sum_invariant "{\"docstring\": \"The sum over every charge in any species to some power `m` is invariant under the group\\naction.\", \"name\": \"SM.toSpecies_sum_invariant\", \"namespace\": \"SM\", \"file\": \"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean\", \"id\": \"control-04-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end SM
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_32 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_32 "p28_same% ClassicalMechanics.poissonBracket_const_mul_right"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_32 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_32 p28_cand_32 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_32 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_32 p28_ref_32 := p28_link%
p28_when p28_ref_32 in p28_when p28_cand_32 in p28_export p28_cand_32 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-same\", \"label\": \"same\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_33 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_33 "p28_decl% Space.deriv_dual"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_33 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_33 p28_cand_33 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_33 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_33 p28_ref_33 := p28_link%
p28_when p28_ref_33 in p28_when p28_cand_33 in p28_export p28_cand_33 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-other_true\", \"label\": \"other_true\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_34 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_variant p28_cand_34 ClassicalMechanics.poissonBracket_const_mul_right "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_34 in p28_when p28_cand_34 in p28_prove p28_forward_34 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_34 p28_cand_34 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_34 in p28_when p28_cand_34 in p28_prove p28_backward_34 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_34 p28_ref_34 := p28_link%
p28_when p28_ref_34 in p28_when p28_cand_34 in p28_export p28_cand_34 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_35 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_variant p28_cand_35 ClassicalMechanics.poissonBracket_const_mul_right "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_35 in p28_when p28_cand_35 in p28_prove p28_forward_35 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_35 p28_cand_35 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_35 in p28_when p28_cand_35 in p28_prove p28_backward_35 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_35 p28_ref_35 := p28_link%
p28_when p28_ref_35 in p28_when p28_cand_35 in p28_export p28_cand_35 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_36 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_variant p28_cand_36 ClassicalMechanics.poissonBracket_const_mul_right "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_36 in p28_when p28_cand_36 in p28_prove p28_forward_36 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_36 p28_cand_36 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_36 in p28_when p28_cand_36 in p28_prove p28_backward_36 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_36 p28_ref_36 := p28_link%
p28_when p28_ref_36 in p28_when p28_cand_36 in p28_export p28_cand_36 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_37 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_variant p28_cand_37 ClassicalMechanics.poissonBracket_const_mul_right "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_37 in p28_when p28_cand_37 in p28_prove p28_forward_37 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_37 p28_cand_37 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_37 in p28_when p28_cand_37 in p28_prove p28_backward_37 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_37 p28_ref_37 := p28_link%
p28_when p28_ref_37 in p28_when p28_cand_37 in p28_export p28_cand_37 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_38 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_variant p28_cand_38 ClassicalMechanics.poissonBracket_const_mul_right "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_38 in p28_when p28_cand_38 in p28_prove p28_forward_38 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_38 p28_cand_38 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_38 in p28_when p28_cand_38 in p28_prove p28_backward_38 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_38 p28_ref_38 := p28_link%
p28_when p28_ref_38 in p28_when p28_cand_38 in p28_export p28_cand_38 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_39 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_variant p28_cand_39 ClassicalMechanics.poissonBracket_const_mul_right "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_39 in p28_when p28_cand_39 in p28_prove p28_forward_39 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_39 p28_cand_39 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_39 in p28_when p28_cand_39 in p28_prove p28_backward_39 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_39 p28_ref_39 := p28_link%
p28_when p28_ref_39 in p28_when p28_cand_39 in p28_export p28_cand_39 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end ClassicalMechanics
end
noncomputable section
namespace Space
abbrev p28_ref_40 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_40 "p28_same% Space.deriv_dual"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_40 forbid Space.deriv_dual : p28_imp% p28_ref_40 p28_cand_40 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_40 forbid Space.deriv_dual : p28_imp% p28_cand_40 p28_ref_40 := p28_link%
p28_when p28_ref_40 in p28_when p28_cand_40 in p28_export p28_cand_40 Space.deriv_dual "{\"docstring\": \"The derivative of the functional `k ↦ k ⬝ᵥ x` with respect to `kᵢ` is `xⁱ`.\", \"name\": \"Space.deriv_dual\", \"namespace\": \"Space\", \"file\": \"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean\", \"id\": \"control-06-same\", \"label\": \"same\"}"
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_41 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_41 "p28_decl% ClassicalMechanics.poissonBracket_const_mul_right"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_41 forbid Space.deriv_dual : p28_imp% p28_ref_41 p28_cand_41 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_41 forbid Space.deriv_dual : p28_imp% p28_cand_41 p28_ref_41 := p28_link%
p28_when p28_ref_41 in p28_when p28_cand_41 in p28_export p28_cand_41 Space.deriv_dual "{\"docstring\": \"The derivative of the functional `k ↦ k ⬝ᵥ x` with respect to `kᵢ` is `xⁱ`.\", \"name\": \"Space.deriv_dual\", \"namespace\": \"Space\", \"file\": \"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean\", \"id\": \"control-06-other_true\", \"label\": \"other_true\"}"
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_42 : Prop := p28_decl% Space.deriv_dual
p28_variant p28_cand_42 Space.deriv_dual "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_42 in p28_when p28_cand_42 in p28_prove p28_forward_42 forbid Space.deriv_dual : p28_imp% p28_ref_42 p28_cand_42 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_42 in p28_when p28_cand_42 in p28_prove p28_backward_42 forbid Space.deriv_dual : p28_imp% p28_cand_42 p28_ref_42 := p28_link%
p28_when p28_ref_42 in p28_when p28_cand_42 in p28_export p28_cand_42 Space.deriv_dual "{\"docstring\": \"The derivative of the functional `k ↦ k ⬝ᵥ x` with respect to `kᵢ` is `xⁱ`.\", \"name\": \"Space.deriv_dual\", \"namespace\": \"Space\", \"file\": \"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean\", \"id\": \"control-06-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_43 : Prop := p28_decl% Space.deriv_dual
p28_variant p28_cand_43 Space.deriv_dual "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_43 in p28_when p28_cand_43 in p28_prove p28_forward_43 forbid Space.deriv_dual : p28_imp% p28_ref_43 p28_cand_43 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_43 in p28_when p28_cand_43 in p28_prove p28_backward_43 forbid Space.deriv_dual : p28_imp% p28_cand_43 p28_ref_43 := p28_link%
p28_when p28_ref_43 in p28_when p28_cand_43 in p28_export p28_cand_43 Space.deriv_dual "{\"docstring\": \"The derivative of the functional `k ↦ k ⬝ᵥ x` with respect to `kᵢ` is `xⁱ`.\", \"name\": \"Space.deriv_dual\", \"namespace\": \"Space\", \"file\": \"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean\", \"id\": \"control-06-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_44 : Prop := p28_decl% Space.deriv_dual
p28_variant p28_cand_44 Space.deriv_dual "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_44 in p28_when p28_cand_44 in p28_prove p28_forward_44 forbid Space.deriv_dual : p28_imp% p28_ref_44 p28_cand_44 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_44 in p28_when p28_cand_44 in p28_prove p28_backward_44 forbid Space.deriv_dual : p28_imp% p28_cand_44 p28_ref_44 := p28_link%
p28_when p28_ref_44 in p28_when p28_cand_44 in p28_export p28_cand_44 Space.deriv_dual "{\"docstring\": \"The derivative of the functional `k ↦ k ⬝ᵥ x` with respect to `kᵢ` is `xⁱ`.\", \"name\": \"Space.deriv_dual\", \"namespace\": \"Space\", \"file\": \"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean\", \"id\": \"control-06-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_45 : Prop := p28_decl% Space.deriv_dual
p28_variant p28_cand_45 Space.deriv_dual "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_45 in p28_when p28_cand_45 in p28_prove p28_forward_45 forbid Space.deriv_dual : p28_imp% p28_ref_45 p28_cand_45 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_45 in p28_when p28_cand_45 in p28_prove p28_backward_45 forbid Space.deriv_dual : p28_imp% p28_cand_45 p28_ref_45 := p28_link%
p28_when p28_ref_45 in p28_when p28_cand_45 in p28_export p28_cand_45 Space.deriv_dual "{\"docstring\": \"The derivative of the functional `k ↦ k ⬝ᵥ x` with respect to `kᵢ` is `xⁱ`.\", \"name\": \"Space.deriv_dual\", \"namespace\": \"Space\", \"file\": \"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean\", \"id\": \"control-06-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_46 : Prop := p28_decl% Space.deriv_dual
p28_variant p28_cand_46 Space.deriv_dual "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_46 in p28_when p28_cand_46 in p28_prove p28_forward_46 forbid Space.deriv_dual : p28_imp% p28_ref_46 p28_cand_46 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_46 in p28_when p28_cand_46 in p28_prove p28_backward_46 forbid Space.deriv_dual : p28_imp% p28_cand_46 p28_ref_46 := p28_link%
p28_when p28_ref_46 in p28_when p28_cand_46 in p28_export p28_cand_46 Space.deriv_dual "{\"docstring\": \"The derivative of the functional `k ↦ k ⬝ᵥ x` with respect to `kᵢ` is `xⁱ`.\", \"name\": \"Space.deriv_dual\", \"namespace\": \"Space\", \"file\": \"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean\", \"id\": \"control-06-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_47 : Prop := p28_decl% Space.deriv_dual
p28_variant p28_cand_47 Space.deriv_dual "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_47 in p28_when p28_cand_47 in p28_prove p28_forward_47 forbid Space.deriv_dual : p28_imp% p28_ref_47 p28_cand_47 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_47 in p28_when p28_cand_47 in p28_prove p28_backward_47 forbid Space.deriv_dual : p28_imp% p28_cand_47 p28_ref_47 := p28_link%
p28_when p28_ref_47 in p28_when p28_cand_47 in p28_export p28_cand_47 Space.deriv_dual "{\"docstring\": \"The derivative of the functional `k ↦ k ⬝ᵥ x` with respect to `kᵢ` is `xⁱ`.\", \"name\": \"Space.deriv_dual\", \"namespace\": \"Space\", \"file\": \"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean\", \"id\": \"control-06-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Space
end
noncomputable section
namespace PositiveRealUnitCore
abbrev p28_ref_48 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_48 "p28_same% PositiveRealUnitCore.scale_div"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_48 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_48 p28_cand_48 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_48 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_48 p28_ref_48 := p28_link%
p28_when p28_ref_48 in p28_when p28_cand_48 in p28_export p28_cand_48 PositiveRealUnitCore.scale_div "{\"docstring\": \"Rescaling a unit by the ratio to a target unit produces that target.\", \"name\": \"PositiveRealUnitCore.scale_div\", \"namespace\": \"PositiveRealUnitCore\", \"file\": \"Physlib/Units/PositiveRealUnit.lean\", \"id\": \"control-07-same\", \"label\": \"same\"}"
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
abbrev p28_ref_49 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_49 "p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_49 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_49 p28_cand_49 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_49 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_49 p28_ref_49 := p28_link%
p28_when p28_ref_49 in p28_when p28_cand_49 in p28_export p28_cand_49 PositiveRealUnitCore.scale_div "{\"docstring\": \"Rescaling a unit by the ratio to a target unit produces that target.\", \"name\": \"PositiveRealUnitCore.scale_div\", \"namespace\": \"PositiveRealUnitCore\", \"file\": \"Physlib/Units/PositiveRealUnit.lean\", \"id\": \"control-07-other_true\", \"label\": \"other_true\"}"
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
abbrev p28_ref_50 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_variant p28_cand_50 PositiveRealUnitCore.scale_div "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_50 in p28_when p28_cand_50 in p28_prove p28_forward_50 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_50 p28_cand_50 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_50 in p28_when p28_cand_50 in p28_prove p28_backward_50 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_50 p28_ref_50 := p28_link%
p28_when p28_ref_50 in p28_when p28_cand_50 in p28_export p28_cand_50 PositiveRealUnitCore.scale_div "{\"docstring\": \"Rescaling a unit by the ratio to a target unit produces that target.\", \"name\": \"PositiveRealUnitCore.scale_div\", \"namespace\": \"PositiveRealUnitCore\", \"file\": \"Physlib/Units/PositiveRealUnit.lean\", \"id\": \"control-07-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
abbrev p28_ref_51 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_variant p28_cand_51 PositiveRealUnitCore.scale_div "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_51 in p28_when p28_cand_51 in p28_prove p28_forward_51 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_51 p28_cand_51 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_51 in p28_when p28_cand_51 in p28_prove p28_backward_51 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_51 p28_ref_51 := p28_link%
p28_when p28_ref_51 in p28_when p28_cand_51 in p28_export p28_cand_51 PositiveRealUnitCore.scale_div "{\"docstring\": \"Rescaling a unit by the ratio to a target unit produces that target.\", \"name\": \"PositiveRealUnitCore.scale_div\", \"namespace\": \"PositiveRealUnitCore\", \"file\": \"Physlib/Units/PositiveRealUnit.lean\", \"id\": \"control-07-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
abbrev p28_ref_52 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_variant p28_cand_52 PositiveRealUnitCore.scale_div "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_52 in p28_when p28_cand_52 in p28_prove p28_forward_52 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_52 p28_cand_52 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_52 in p28_when p28_cand_52 in p28_prove p28_backward_52 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_52 p28_ref_52 := p28_link%
p28_when p28_ref_52 in p28_when p28_cand_52 in p28_export p28_cand_52 PositiveRealUnitCore.scale_div "{\"docstring\": \"Rescaling a unit by the ratio to a target unit produces that target.\", \"name\": \"PositiveRealUnitCore.scale_div\", \"namespace\": \"PositiveRealUnitCore\", \"file\": \"Physlib/Units/PositiveRealUnit.lean\", \"id\": \"control-07-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
abbrev p28_ref_53 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_variant p28_cand_53 PositiveRealUnitCore.scale_div "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_53 in p28_when p28_cand_53 in p28_prove p28_forward_53 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_53 p28_cand_53 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_53 in p28_when p28_cand_53 in p28_prove p28_backward_53 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_53 p28_ref_53 := p28_link%
p28_when p28_ref_53 in p28_when p28_cand_53 in p28_export p28_cand_53 PositiveRealUnitCore.scale_div "{\"docstring\": \"Rescaling a unit by the ratio to a target unit produces that target.\", \"name\": \"PositiveRealUnitCore.scale_div\", \"namespace\": \"PositiveRealUnitCore\", \"file\": \"Physlib/Units/PositiveRealUnit.lean\", \"id\": \"control-07-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
abbrev p28_ref_54 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_variant p28_cand_54 PositiveRealUnitCore.scale_div "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_54 in p28_when p28_cand_54 in p28_prove p28_forward_54 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_54 p28_cand_54 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_54 in p28_when p28_cand_54 in p28_prove p28_backward_54 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_54 p28_ref_54 := p28_link%
p28_when p28_ref_54 in p28_when p28_cand_54 in p28_export p28_cand_54 PositiveRealUnitCore.scale_div "{\"docstring\": \"Rescaling a unit by the ratio to a target unit produces that target.\", \"name\": \"PositiveRealUnitCore.scale_div\", \"namespace\": \"PositiveRealUnitCore\", \"file\": \"Physlib/Units/PositiveRealUnit.lean\", \"id\": \"control-07-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
abbrev p28_ref_55 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_variant p28_cand_55 PositiveRealUnitCore.scale_div "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_55 in p28_when p28_cand_55 in p28_prove p28_forward_55 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_55 p28_cand_55 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_55 in p28_when p28_cand_55 in p28_prove p28_backward_55 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_55 p28_ref_55 := p28_link%
p28_when p28_ref_55 in p28_when p28_cand_55 in p28_export p28_cand_55 PositiveRealUnitCore.scale_div "{\"docstring\": \"Rescaling a unit by the ratio to a target unit produces that target.\", \"name\": \"PositiveRealUnitCore.scale_div\", \"namespace\": \"PositiveRealUnitCore\", \"file\": \"Physlib/Units/PositiveRealUnit.lean\", \"id\": \"control-07-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end PositiveRealUnitCore
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_56 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_56 "p28_same% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_56 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_56 p28_cand_56 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_56 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_56 p28_ref_56 := p28_link%
p28_when p28_ref_56 in p28_when p28_cand_56 in p28_export p28_cand_56 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "{\"docstring\": \"In an orthonormal frame, the inner product is the sum of component products.\", \"name\": \"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal\", \"namespace\": \"ClassicalMechanics.ReferenceFrame.Vector\", \"file\": \"Physlib/SpaceAndTime/ReferenceFrame.lean\", \"id\": \"control-08-same\", \"label\": \"same\"}"
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_57 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_57 "p28_decl% PositiveRealUnitCore.scale_div"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_57 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_57 p28_cand_57 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_57 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_57 p28_ref_57 := p28_link%
p28_when p28_ref_57 in p28_when p28_cand_57 in p28_export p28_cand_57 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "{\"docstring\": \"In an orthonormal frame, the inner product is the sum of component products.\", \"name\": \"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal\", \"namespace\": \"ClassicalMechanics.ReferenceFrame.Vector\", \"file\": \"Physlib/SpaceAndTime/ReferenceFrame.lean\", \"id\": \"control-08-other_true\", \"label\": \"other_true\"}"
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_58 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_variant p28_cand_58 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_58 in p28_when p28_cand_58 in p28_prove p28_forward_58 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_58 p28_cand_58 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_58 in p28_when p28_cand_58 in p28_prove p28_backward_58 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_58 p28_ref_58 := p28_link%
p28_when p28_ref_58 in p28_when p28_cand_58 in p28_export p28_cand_58 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "{\"docstring\": \"In an orthonormal frame, the inner product is the sum of component products.\", \"name\": \"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal\", \"namespace\": \"ClassicalMechanics.ReferenceFrame.Vector\", \"file\": \"Physlib/SpaceAndTime/ReferenceFrame.lean\", \"id\": \"control-08-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_59 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_variant p28_cand_59 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_59 in p28_when p28_cand_59 in p28_prove p28_forward_59 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_59 p28_cand_59 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_59 in p28_when p28_cand_59 in p28_prove p28_backward_59 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_59 p28_ref_59 := p28_link%
p28_when p28_ref_59 in p28_when p28_cand_59 in p28_export p28_cand_59 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "{\"docstring\": \"In an orthonormal frame, the inner product is the sum of component products.\", \"name\": \"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal\", \"namespace\": \"ClassicalMechanics.ReferenceFrame.Vector\", \"file\": \"Physlib/SpaceAndTime/ReferenceFrame.lean\", \"id\": \"control-08-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_60 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_variant p28_cand_60 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_60 in p28_when p28_cand_60 in p28_prove p28_forward_60 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_60 p28_cand_60 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_60 in p28_when p28_cand_60 in p28_prove p28_backward_60 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_60 p28_ref_60 := p28_link%
p28_when p28_ref_60 in p28_when p28_cand_60 in p28_export p28_cand_60 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "{\"docstring\": \"In an orthonormal frame, the inner product is the sum of component products.\", \"name\": \"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal\", \"namespace\": \"ClassicalMechanics.ReferenceFrame.Vector\", \"file\": \"Physlib/SpaceAndTime/ReferenceFrame.lean\", \"id\": \"control-08-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_61 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_variant p28_cand_61 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_61 in p28_when p28_cand_61 in p28_prove p28_forward_61 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_61 p28_cand_61 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_61 in p28_when p28_cand_61 in p28_prove p28_backward_61 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_61 p28_ref_61 := p28_link%
p28_when p28_ref_61 in p28_when p28_cand_61 in p28_export p28_cand_61 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "{\"docstring\": \"In an orthonormal frame, the inner product is the sum of component products.\", \"name\": \"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal\", \"namespace\": \"ClassicalMechanics.ReferenceFrame.Vector\", \"file\": \"Physlib/SpaceAndTime/ReferenceFrame.lean\", \"id\": \"control-08-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_62 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_variant p28_cand_62 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_62 in p28_when p28_cand_62 in p28_prove p28_forward_62 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_62 p28_cand_62 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_62 in p28_when p28_cand_62 in p28_prove p28_backward_62 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_62 p28_ref_62 := p28_link%
p28_when p28_ref_62 in p28_when p28_cand_62 in p28_export p28_cand_62 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "{\"docstring\": \"In an orthonormal frame, the inner product is the sum of component products.\", \"name\": \"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal\", \"namespace\": \"ClassicalMechanics.ReferenceFrame.Vector\", \"file\": \"Physlib/SpaceAndTime/ReferenceFrame.lean\", \"id\": \"control-08-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_63 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_variant p28_cand_63 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_63 in p28_when p28_cand_63 in p28_prove p28_forward_63 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_63 p28_cand_63 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_63 in p28_when p28_cand_63 in p28_prove p28_backward_63 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_63 p28_ref_63 := p28_link%
p28_when p28_ref_63 in p28_when p28_cand_63 in p28_export p28_cand_63 ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal "{\"docstring\": \"In an orthonormal frame, the inner product is the sum of component products.\", \"name\": \"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal\", \"namespace\": \"ClassicalMechanics.ReferenceFrame.Vector\", \"file\": \"Physlib/SpaceAndTime/ReferenceFrame.lean\", \"id\": \"control-08-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_64 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_64 "p28_same% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_64 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_64 p28_cand_64 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_64 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_64 p28_ref_64 := p28_link%
p28_when p28_ref_64 in p28_when p28_cand_64 in p28_export p28_cand_64 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "{\"docstring\": \"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries.\", \"name\": \"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-09-same\", \"label\": \"same\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_65 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_65 "p28_decl% SULieAlgebra.isIrreducible_adjointℂ"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_65 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_65 p28_cand_65 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_65 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_65 p28_ref_65 := p28_link%
p28_when p28_ref_65 in p28_when p28_cand_65 in p28_export p28_cand_65 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "{\"docstring\": \"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries.\", \"name\": \"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-09-other_true\", \"label\": \"other_true\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_66 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_variant p28_cand_66 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_66 in p28_when p28_cand_66 in p28_prove p28_forward_66 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_66 p28_cand_66 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_66 in p28_when p28_cand_66 in p28_prove p28_backward_66 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_66 p28_ref_66 := p28_link%
p28_when p28_ref_66 in p28_when p28_cand_66 in p28_export p28_cand_66 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "{\"docstring\": \"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries.\", \"name\": \"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-09-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_67 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_variant p28_cand_67 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_67 in p28_when p28_cand_67 in p28_prove p28_forward_67 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_67 p28_cand_67 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_67 in p28_when p28_cand_67 in p28_prove p28_backward_67 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_67 p28_ref_67 := p28_link%
p28_when p28_ref_67 in p28_when p28_cand_67 in p28_export p28_cand_67 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "{\"docstring\": \"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries.\", \"name\": \"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-09-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_68 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_variant p28_cand_68 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_68 in p28_when p28_cand_68 in p28_prove p28_forward_68 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_68 p28_cand_68 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_68 in p28_when p28_cand_68 in p28_prove p28_backward_68 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_68 p28_ref_68 := p28_link%
p28_when p28_ref_68 in p28_when p28_cand_68 in p28_export p28_cand_68 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "{\"docstring\": \"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries.\", \"name\": \"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-09-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_69 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_variant p28_cand_69 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_69 in p28_when p28_cand_69 in p28_prove p28_forward_69 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_69 p28_cand_69 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_69 in p28_when p28_cand_69 in p28_prove p28_backward_69 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_69 p28_ref_69 := p28_link%
p28_when p28_ref_69 in p28_when p28_cand_69 in p28_export p28_cand_69 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "{\"docstring\": \"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries.\", \"name\": \"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-09-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_70 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_variant p28_cand_70 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_70 in p28_when p28_cand_70 in p28_prove p28_forward_70 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_70 p28_cand_70 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_70 in p28_when p28_cand_70 in p28_prove p28_backward_70 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_70 p28_ref_70 := p28_link%
p28_when p28_ref_70 in p28_when p28_cand_70 in p28_export p28_cand_70 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "{\"docstring\": \"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries.\", \"name\": \"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-09-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_71 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_variant p28_cand_71 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_71 in p28_when p28_cand_71 in p28_prove p28_forward_71 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_71 p28_cand_71 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_71 in p28_when p28_cand_71 in p28_prove p28_backward_71 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_71 p28_ref_71 := p28_link%
p28_when p28_ref_71 in p28_when p28_cand_71 in p28_export p28_cand_71 SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ "{\"docstring\": \"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries.\", \"name\": \"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-09-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_72 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_72 "p28_same% SULieAlgebra.isIrreducible_adjointℂ"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_72 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_72 p28_cand_72 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_72 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_72 p28_ref_72 := p28_link%
p28_when p28_ref_72 in p28_when p28_cand_72 in p28_export p28_cand_72 SULieAlgebra.isIrreducible_adjointℂ "{\"docstring\": \"The complex adjoint representation of `SU(n)` is irreducible for `2 ≤ n`.\", \"name\": \"SULieAlgebra.isIrreducible_adjointℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-10-same\", \"label\": \"same\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_73 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_73 "p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_73 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_73 p28_cand_73 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_73 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_73 p28_ref_73 := p28_link%
p28_when p28_ref_73 in p28_when p28_cand_73 in p28_export p28_cand_73 SULieAlgebra.isIrreducible_adjointℂ "{\"docstring\": \"The complex adjoint representation of `SU(n)` is irreducible for `2 ≤ n`.\", \"name\": \"SULieAlgebra.isIrreducible_adjointℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-10-other_true\", \"label\": \"other_true\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_74 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_variant p28_cand_74 SULieAlgebra.isIrreducible_adjointℂ "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_74 in p28_when p28_cand_74 in p28_prove p28_forward_74 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_74 p28_cand_74 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_74 in p28_when p28_cand_74 in p28_prove p28_backward_74 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_74 p28_ref_74 := p28_link%
p28_when p28_ref_74 in p28_when p28_cand_74 in p28_export p28_cand_74 SULieAlgebra.isIrreducible_adjointℂ "{\"docstring\": \"The complex adjoint representation of `SU(n)` is irreducible for `2 ≤ n`.\", \"name\": \"SULieAlgebra.isIrreducible_adjointℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-10-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_75 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_variant p28_cand_75 SULieAlgebra.isIrreducible_adjointℂ "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_75 in p28_when p28_cand_75 in p28_prove p28_forward_75 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_75 p28_cand_75 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_75 in p28_when p28_cand_75 in p28_prove p28_backward_75 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_75 p28_ref_75 := p28_link%
p28_when p28_ref_75 in p28_when p28_cand_75 in p28_export p28_cand_75 SULieAlgebra.isIrreducible_adjointℂ "{\"docstring\": \"The complex adjoint representation of `SU(n)` is irreducible for `2 ≤ n`.\", \"name\": \"SULieAlgebra.isIrreducible_adjointℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-10-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_76 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_variant p28_cand_76 SULieAlgebra.isIrreducible_adjointℂ "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_76 in p28_when p28_cand_76 in p28_prove p28_forward_76 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_76 p28_cand_76 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_76 in p28_when p28_cand_76 in p28_prove p28_backward_76 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_76 p28_ref_76 := p28_link%
p28_when p28_ref_76 in p28_when p28_cand_76 in p28_export p28_cand_76 SULieAlgebra.isIrreducible_adjointℂ "{\"docstring\": \"The complex adjoint representation of `SU(n)` is irreducible for `2 ≤ n`.\", \"name\": \"SULieAlgebra.isIrreducible_adjointℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-10-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_77 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_variant p28_cand_77 SULieAlgebra.isIrreducible_adjointℂ "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_77 in p28_when p28_cand_77 in p28_prove p28_forward_77 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_77 p28_cand_77 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_77 in p28_when p28_cand_77 in p28_prove p28_backward_77 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_77 p28_ref_77 := p28_link%
p28_when p28_ref_77 in p28_when p28_cand_77 in p28_export p28_cand_77 SULieAlgebra.isIrreducible_adjointℂ "{\"docstring\": \"The complex adjoint representation of `SU(n)` is irreducible for `2 ≤ n`.\", \"name\": \"SULieAlgebra.isIrreducible_adjointℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-10-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_78 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_variant p28_cand_78 SULieAlgebra.isIrreducible_adjointℂ "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_78 in p28_when p28_cand_78 in p28_prove p28_forward_78 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_78 p28_cand_78 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_78 in p28_when p28_cand_78 in p28_prove p28_backward_78 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_78 p28_ref_78 := p28_link%
p28_when p28_ref_78 in p28_when p28_cand_78 in p28_export p28_cand_78 SULieAlgebra.isIrreducible_adjointℂ "{\"docstring\": \"The complex adjoint representation of `SU(n)` is irreducible for `2 ≤ n`.\", \"name\": \"SULieAlgebra.isIrreducible_adjointℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-10-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
abbrev p28_ref_79 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_variant p28_cand_79 SULieAlgebra.isIrreducible_adjointℂ "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_79 in p28_when p28_cand_79 in p28_prove p28_forward_79 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_79 p28_cand_79 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_79 in p28_when p28_cand_79 in p28_prove p28_backward_79 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_79 p28_ref_79 := p28_link%
p28_when p28_ref_79 in p28_when p28_cand_79 in p28_export p28_cand_79 SULieAlgebra.isIrreducible_adjointℂ "{\"docstring\": \"The complex adjoint representation of `SU(n)` is irreducible for `2 ≤ n`.\", \"name\": \"SULieAlgebra.isIrreducible_adjointℂ\", \"namespace\": \"SULieAlgebra\", \"file\": \"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean\", \"id\": \"control-10-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end SULieAlgebra
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_80 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_80 "p28_same% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_80 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_80 p28_cand_80 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_80 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_80 p28_ref_80 := p28_link%
p28_when p28_ref_80 in p28_when p28_cand_80 in p28_export p28_cand_80 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-same\", \"label\": \"same\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_81 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_81 "p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_81 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_81 p28_cand_81 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_81 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_81 p28_ref_81 := p28_link%
p28_when p28_ref_81 in p28_when p28_cand_81 in p28_export p28_cand_81 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-other_true\", \"label\": \"other_true\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_82 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_variant p28_cand_82 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_82 in p28_when p28_cand_82 in p28_prove p28_forward_82 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_82 p28_cand_82 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_82 in p28_when p28_cand_82 in p28_prove p28_backward_82 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_82 p28_ref_82 := p28_link%
p28_when p28_ref_82 in p28_when p28_cand_82 in p28_export p28_cand_82 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_83 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_variant p28_cand_83 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_83 in p28_when p28_cand_83 in p28_prove p28_forward_83 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_83 p28_cand_83 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_83 in p28_when p28_cand_83 in p28_prove p28_backward_83 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_83 p28_ref_83 := p28_link%
p28_when p28_ref_83 in p28_when p28_cand_83 in p28_export p28_cand_83 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_84 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_variant p28_cand_84 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_84 in p28_when p28_cand_84 in p28_prove p28_forward_84 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_84 p28_cand_84 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_84 in p28_when p28_cand_84 in p28_prove p28_backward_84 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_84 p28_ref_84 := p28_link%
p28_when p28_ref_84 in p28_when p28_cand_84 in p28_export p28_cand_84 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_85 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_variant p28_cand_85 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_85 in p28_when p28_cand_85 in p28_prove p28_forward_85 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_85 p28_cand_85 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_85 in p28_when p28_cand_85 in p28_prove p28_backward_85 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_85 p28_ref_85 := p28_link%
p28_when p28_ref_85 in p28_when p28_cand_85 in p28_export p28_cand_85 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_86 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_variant p28_cand_86 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_86 in p28_when p28_cand_86 in p28_prove p28_forward_86 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_86 p28_cand_86 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_86 in p28_when p28_cand_86 in p28_prove p28_backward_86 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_86 p28_ref_86 := p28_link%
p28_when p28_ref_86 in p28_when p28_cand_86 in p28_export p28_cand_86 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_87 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_variant p28_cand_87 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_87 in p28_when p28_cand_87 in p28_prove p28_forward_87 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_87 p28_cand_87 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_87 in p28_when p28_cand_87 in p28_prove p28_backward_87 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_87 p28_ref_87 := p28_link%
p28_when p28_ref_87 in p28_when p28_cand_87 in p28_export p28_cand_87 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_88 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_88 "p28_same% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_88 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_88 p28_cand_88 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_88 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_88 p28_ref_88 := p28_link%
p28_when p28_ref_88 in p28_when p28_cand_88 in p28_export p28_cand_88 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-same\", \"label\": \"same\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_89 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_89 "p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_89 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_89 p28_cand_89 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_89 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_89 p28_ref_89 := p28_link%
p28_when p28_ref_89 in p28_when p28_cand_89 in p28_export p28_cand_89 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-other_true\", \"label\": \"other_true\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_90 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_variant p28_cand_90 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_90 in p28_when p28_cand_90 in p28_prove p28_forward_90 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_90 p28_cand_90 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_90 in p28_when p28_cand_90 in p28_prove p28_backward_90 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_90 p28_ref_90 := p28_link%
p28_when p28_ref_90 in p28_when p28_cand_90 in p28_export p28_cand_90 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_91 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_variant p28_cand_91 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_91 in p28_when p28_cand_91 in p28_prove p28_forward_91 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_91 p28_cand_91 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_91 in p28_when p28_cand_91 in p28_prove p28_backward_91 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_91 p28_ref_91 := p28_link%
p28_when p28_ref_91 in p28_when p28_cand_91 in p28_export p28_cand_91 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_92 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_variant p28_cand_92 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_92 in p28_when p28_cand_92 in p28_prove p28_forward_92 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_92 p28_cand_92 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_92 in p28_when p28_cand_92 in p28_prove p28_backward_92 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_92 p28_ref_92 := p28_link%
p28_when p28_ref_92 in p28_when p28_cand_92 in p28_export p28_cand_92 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_93 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_variant p28_cand_93 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_93 in p28_when p28_cand_93 in p28_prove p28_forward_93 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_93 p28_cand_93 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_93 in p28_when p28_cand_93 in p28_prove p28_backward_93 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_93 p28_ref_93 := p28_link%
p28_when p28_ref_93 in p28_when p28_cand_93 in p28_export p28_cand_93 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_94 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_variant p28_cand_94 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_94 in p28_when p28_cand_94 in p28_prove p28_forward_94 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_94 p28_cand_94 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_94 in p28_when p28_cand_94 in p28_prove p28_backward_94 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_94 p28_ref_94 := p28_link%
p28_when p28_ref_94 in p28_when p28_cand_94 in p28_export p28_cand_94 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_95 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_variant p28_cand_95 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_95 in p28_when p28_cand_95 in p28_prove p28_forward_95 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_95 p28_cand_95 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_95 in p28_when p28_cand_95 in p28_prove p28_backward_95 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_95 p28_ref_95 := p28_link%
p28_when p28_ref_95 in p28_when p28_cand_95 in p28_export p28_cand_95 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
abbrev p28_ref_96 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_96 "p28_same% PureU1.VectorLikeOddPlane.Shifted.swap_as_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_96 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_96 p28_cand_96 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_96 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_96 p28_ref_96 := p28_link%
p28_when p28_ref_96 in p28_when p28_cand_96 in p28_export p28_cand_96 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "{\"docstring\": \"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j.\", \"name\": \"PureU1.VectorLikeOddPlane.Shifted.swap_as_add\", \"namespace\": \"PureU1.VectorLikeOddPlane.Shifted\", \"file\": \"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean\", \"id\": \"control-13-same\", \"label\": \"same\"}"
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
abbrev p28_ref_97 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_97 "p28_decl% realLorentzTensor.isContrDualMatching_refl"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_97 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_97 p28_cand_97 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_97 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_97 p28_ref_97 := p28_link%
p28_when p28_ref_97 in p28_when p28_cand_97 in p28_export p28_cand_97 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "{\"docstring\": \"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j.\", \"name\": \"PureU1.VectorLikeOddPlane.Shifted.swap_as_add\", \"namespace\": \"PureU1.VectorLikeOddPlane.Shifted\", \"file\": \"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean\", \"id\": \"control-13-other_true\", \"label\": \"other_true\"}"
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
abbrev p28_ref_98 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_variant p28_cand_98 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_98 in p28_when p28_cand_98 in p28_prove p28_forward_98 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_98 p28_cand_98 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_98 in p28_when p28_cand_98 in p28_prove p28_backward_98 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_98 p28_ref_98 := p28_link%
p28_when p28_ref_98 in p28_when p28_cand_98 in p28_export p28_cand_98 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "{\"docstring\": \"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j.\", \"name\": \"PureU1.VectorLikeOddPlane.Shifted.swap_as_add\", \"namespace\": \"PureU1.VectorLikeOddPlane.Shifted\", \"file\": \"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean\", \"id\": \"control-13-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
abbrev p28_ref_99 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_variant p28_cand_99 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_99 in p28_when p28_cand_99 in p28_prove p28_forward_99 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_99 p28_cand_99 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_99 in p28_when p28_cand_99 in p28_prove p28_backward_99 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_99 p28_ref_99 := p28_link%
p28_when p28_ref_99 in p28_when p28_cand_99 in p28_export p28_cand_99 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "{\"docstring\": \"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j.\", \"name\": \"PureU1.VectorLikeOddPlane.Shifted.swap_as_add\", \"namespace\": \"PureU1.VectorLikeOddPlane.Shifted\", \"file\": \"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean\", \"id\": \"control-13-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
abbrev p28_ref_100 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_variant p28_cand_100 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_100 in p28_when p28_cand_100 in p28_prove p28_forward_100 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_100 p28_cand_100 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_100 in p28_when p28_cand_100 in p28_prove p28_backward_100 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_100 p28_ref_100 := p28_link%
p28_when p28_ref_100 in p28_when p28_cand_100 in p28_export p28_cand_100 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "{\"docstring\": \"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j.\", \"name\": \"PureU1.VectorLikeOddPlane.Shifted.swap_as_add\", \"namespace\": \"PureU1.VectorLikeOddPlane.Shifted\", \"file\": \"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean\", \"id\": \"control-13-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
abbrev p28_ref_101 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_variant p28_cand_101 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_101 in p28_when p28_cand_101 in p28_prove p28_forward_101 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_101 p28_cand_101 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_101 in p28_when p28_cand_101 in p28_prove p28_backward_101 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_101 p28_ref_101 := p28_link%
p28_when p28_ref_101 in p28_when p28_cand_101 in p28_export p28_cand_101 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "{\"docstring\": \"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j.\", \"name\": \"PureU1.VectorLikeOddPlane.Shifted.swap_as_add\", \"namespace\": \"PureU1.VectorLikeOddPlane.Shifted\", \"file\": \"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean\", \"id\": \"control-13-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
abbrev p28_ref_102 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_variant p28_cand_102 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_102 in p28_when p28_cand_102 in p28_prove p28_forward_102 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_102 p28_cand_102 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_102 in p28_when p28_cand_102 in p28_prove p28_backward_102 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_102 p28_ref_102 := p28_link%
p28_when p28_ref_102 in p28_when p28_cand_102 in p28_export p28_cand_102 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "{\"docstring\": \"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j.\", \"name\": \"PureU1.VectorLikeOddPlane.Shifted.swap_as_add\", \"namespace\": \"PureU1.VectorLikeOddPlane.Shifted\", \"file\": \"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean\", \"id\": \"control-13-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
abbrev p28_ref_103 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_variant p28_cand_103 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_103 in p28_when p28_cand_103 in p28_prove p28_forward_103 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_103 p28_cand_103 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_103 in p28_when p28_cand_103 in p28_prove p28_backward_103 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_103 p28_ref_103 := p28_link%
p28_when p28_ref_103 in p28_when p28_cand_103 in p28_export p28_cand_103 PureU1.VectorLikeOddPlane.Shifted.swap_as_add "{\"docstring\": \"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j.\", \"name\": \"PureU1.VectorLikeOddPlane.Shifted.swap_as_add\", \"namespace\": \"PureU1.VectorLikeOddPlane.Shifted\", \"file\": \"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean\", \"id\": \"control-13-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace realLorentzTensor
abbrev p28_ref_104 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_104 "p28_same% realLorentzTensor.isContrDualMatching_refl"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_104 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_104 p28_cand_104 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_104 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_104 p28_ref_104 := p28_link%
p28_when p28_ref_104 in p28_when p28_cand_104 in p28_export p28_cand_104 realLorentzTensor.isContrDualMatching_refl "{\"docstring\": \"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity.\", \"name\": \"realLorentzTensor.isContrDualMatching_refl\", \"namespace\": \"realLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/RealTensor/Basic.lean\", \"id\": \"control-14-same\", \"label\": \"same\"}"
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
abbrev p28_ref_105 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_105 "p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_105 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_105 p28_cand_105 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_105 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_105 p28_ref_105 := p28_link%
p28_when p28_ref_105 in p28_when p28_cand_105 in p28_export p28_cand_105 realLorentzTensor.isContrDualMatching_refl "{\"docstring\": \"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity.\", \"name\": \"realLorentzTensor.isContrDualMatching_refl\", \"namespace\": \"realLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/RealTensor/Basic.lean\", \"id\": \"control-14-other_true\", \"label\": \"other_true\"}"
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
abbrev p28_ref_106 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_variant p28_cand_106 realLorentzTensor.isContrDualMatching_refl "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_106 in p28_when p28_cand_106 in p28_prove p28_forward_106 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_106 p28_cand_106 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_106 in p28_when p28_cand_106 in p28_prove p28_backward_106 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_106 p28_ref_106 := p28_link%
p28_when p28_ref_106 in p28_when p28_cand_106 in p28_export p28_cand_106 realLorentzTensor.isContrDualMatching_refl "{\"docstring\": \"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity.\", \"name\": \"realLorentzTensor.isContrDualMatching_refl\", \"namespace\": \"realLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/RealTensor/Basic.lean\", \"id\": \"control-14-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
abbrev p28_ref_107 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_variant p28_cand_107 realLorentzTensor.isContrDualMatching_refl "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_107 in p28_when p28_cand_107 in p28_prove p28_forward_107 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_107 p28_cand_107 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_107 in p28_when p28_cand_107 in p28_prove p28_backward_107 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_107 p28_ref_107 := p28_link%
p28_when p28_ref_107 in p28_when p28_cand_107 in p28_export p28_cand_107 realLorentzTensor.isContrDualMatching_refl "{\"docstring\": \"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity.\", \"name\": \"realLorentzTensor.isContrDualMatching_refl\", \"namespace\": \"realLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/RealTensor/Basic.lean\", \"id\": \"control-14-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
abbrev p28_ref_108 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_variant p28_cand_108 realLorentzTensor.isContrDualMatching_refl "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_108 in p28_when p28_cand_108 in p28_prove p28_forward_108 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_108 p28_cand_108 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_108 in p28_when p28_cand_108 in p28_prove p28_backward_108 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_108 p28_ref_108 := p28_link%
p28_when p28_ref_108 in p28_when p28_cand_108 in p28_export p28_cand_108 realLorentzTensor.isContrDualMatching_refl "{\"docstring\": \"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity.\", \"name\": \"realLorentzTensor.isContrDualMatching_refl\", \"namespace\": \"realLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/RealTensor/Basic.lean\", \"id\": \"control-14-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
abbrev p28_ref_109 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_variant p28_cand_109 realLorentzTensor.isContrDualMatching_refl "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_109 in p28_when p28_cand_109 in p28_prove p28_forward_109 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_109 p28_cand_109 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_109 in p28_when p28_cand_109 in p28_prove p28_backward_109 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_109 p28_ref_109 := p28_link%
p28_when p28_ref_109 in p28_when p28_cand_109 in p28_export p28_cand_109 realLorentzTensor.isContrDualMatching_refl "{\"docstring\": \"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity.\", \"name\": \"realLorentzTensor.isContrDualMatching_refl\", \"namespace\": \"realLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/RealTensor/Basic.lean\", \"id\": \"control-14-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
abbrev p28_ref_110 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_variant p28_cand_110 realLorentzTensor.isContrDualMatching_refl "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_110 in p28_when p28_cand_110 in p28_prove p28_forward_110 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_110 p28_cand_110 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_110 in p28_when p28_cand_110 in p28_prove p28_backward_110 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_110 p28_ref_110 := p28_link%
p28_when p28_ref_110 in p28_when p28_cand_110 in p28_export p28_cand_110 realLorentzTensor.isContrDualMatching_refl "{\"docstring\": \"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity.\", \"name\": \"realLorentzTensor.isContrDualMatching_refl\", \"namespace\": \"realLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/RealTensor/Basic.lean\", \"id\": \"control-14-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
abbrev p28_ref_111 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_variant p28_cand_111 realLorentzTensor.isContrDualMatching_refl "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_111 in p28_when p28_cand_111 in p28_prove p28_forward_111 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_111 p28_cand_111 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_111 in p28_when p28_cand_111 in p28_prove p28_backward_111 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_111 p28_ref_111 := p28_link%
p28_when p28_ref_111 in p28_when p28_cand_111 in p28_export p28_cand_111 realLorentzTensor.isContrDualMatching_refl "{\"docstring\": \"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity.\", \"name\": \"realLorentzTensor.isContrDualMatching_refl\", \"namespace\": \"realLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/RealTensor/Basic.lean\", \"id\": \"control-14-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end realLorentzTensor
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_112 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_112 "p28_same% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_112 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_112 p28_cand_112 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_112 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_112 p28_ref_112 := p28_link%
p28_when p28_ref_112 in p28_when p28_cand_112 in p28_export p28_cand_112 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "{\"docstring\": \"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component.\", \"name\": \"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-15-same\", \"label\": \"same\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_113 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_113 "p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_113 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_113 p28_cand_113 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_113 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_113 p28_ref_113 := p28_link%
p28_when p28_ref_113 in p28_when p28_cand_113 in p28_export p28_cand_113 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "{\"docstring\": \"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component.\", \"name\": \"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-15-other_true\", \"label\": \"other_true\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_114 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_variant p28_cand_114 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_114 in p28_when p28_cand_114 in p28_prove p28_forward_114 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_114 p28_cand_114 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_114 in p28_when p28_cand_114 in p28_prove p28_backward_114 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_114 p28_ref_114 := p28_link%
p28_when p28_ref_114 in p28_when p28_cand_114 in p28_export p28_cand_114 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "{\"docstring\": \"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component.\", \"name\": \"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-15-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_115 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_variant p28_cand_115 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_115 in p28_when p28_cand_115 in p28_prove p28_forward_115 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_115 p28_cand_115 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_115 in p28_when p28_cand_115 in p28_prove p28_backward_115 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_115 p28_ref_115 := p28_link%
p28_when p28_ref_115 in p28_when p28_cand_115 in p28_export p28_cand_115 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "{\"docstring\": \"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component.\", \"name\": \"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-15-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_116 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_variant p28_cand_116 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_116 in p28_when p28_cand_116 in p28_prove p28_forward_116 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_116 p28_cand_116 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_116 in p28_when p28_cand_116 in p28_prove p28_backward_116 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_116 p28_ref_116 := p28_link%
p28_when p28_ref_116 in p28_when p28_cand_116 in p28_export p28_cand_116 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "{\"docstring\": \"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component.\", \"name\": \"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-15-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_117 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_variant p28_cand_117 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_117 in p28_when p28_cand_117 in p28_prove p28_forward_117 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_117 p28_cand_117 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_117 in p28_when p28_cand_117 in p28_prove p28_backward_117 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_117 p28_ref_117 := p28_link%
p28_when p28_ref_117 in p28_when p28_cand_117 in p28_export p28_cand_117 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "{\"docstring\": \"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component.\", \"name\": \"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-15-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_118 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_variant p28_cand_118 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_118 in p28_when p28_cand_118 in p28_prove p28_forward_118 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_118 p28_cand_118 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_118 in p28_when p28_cand_118 in p28_prove p28_backward_118 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_118 p28_ref_118 := p28_link%
p28_when p28_ref_118 in p28_when p28_cand_118 in p28_export p28_cand_118 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "{\"docstring\": \"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component.\", \"name\": \"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-15-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_119 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_variant p28_cand_119 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_119 in p28_when p28_cand_119 in p28_prove p28_forward_119 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_119 p28_cand_119 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_119 in p28_when p28_cand_119 in p28_prove p28_backward_119 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_119 p28_ref_119 := p28_link%
p28_when p28_ref_119 in p28_when p28_cand_119 in p28_export p28_cand_119 Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows "{\"docstring\": \"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component.\", \"name\": \"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-15-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_120 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_120 "p28_same% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_120 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_120 p28_cand_120 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_120 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_120 p28_ref_120 := p28_link%
p28_when p28_ref_120 in p28_when p28_cand_120 in p28_export p28_cand_120 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "{\"docstring\": \"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality.\", \"name\": \"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-16-same\", \"label\": \"same\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_121 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_121 "p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_121 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_121 p28_cand_121 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_121 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_121 p28_ref_121 := p28_link%
p28_when p28_ref_121 in p28_when p28_cand_121 in p28_export p28_cand_121 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "{\"docstring\": \"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality.\", \"name\": \"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-16-other_true\", \"label\": \"other_true\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_122 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_variant p28_cand_122 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_122 in p28_when p28_cand_122 in p28_prove p28_forward_122 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_122 p28_cand_122 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_122 in p28_when p28_cand_122 in p28_prove p28_backward_122 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_122 p28_ref_122 := p28_link%
p28_when p28_ref_122 in p28_when p28_cand_122 in p28_export p28_cand_122 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "{\"docstring\": \"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality.\", \"name\": \"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-16-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_123 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_variant p28_cand_123 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_123 in p28_when p28_cand_123 in p28_prove p28_forward_123 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_123 p28_cand_123 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_123 in p28_when p28_cand_123 in p28_prove p28_backward_123 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_123 p28_ref_123 := p28_link%
p28_when p28_ref_123 in p28_when p28_cand_123 in p28_export p28_cand_123 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "{\"docstring\": \"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality.\", \"name\": \"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-16-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_124 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_variant p28_cand_124 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_124 in p28_when p28_cand_124 in p28_prove p28_forward_124 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_124 p28_cand_124 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_124 in p28_when p28_cand_124 in p28_prove p28_backward_124 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_124 p28_ref_124 := p28_link%
p28_when p28_ref_124 in p28_when p28_cand_124 in p28_export p28_cand_124 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "{\"docstring\": \"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality.\", \"name\": \"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-16-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_125 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_variant p28_cand_125 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_125 in p28_when p28_cand_125 in p28_prove p28_forward_125 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_125 p28_cand_125 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_125 in p28_when p28_cand_125 in p28_prove p28_backward_125 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_125 p28_ref_125 := p28_link%
p28_when p28_ref_125 in p28_when p28_cand_125 in p28_export p28_cand_125 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "{\"docstring\": \"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality.\", \"name\": \"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-16-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_126 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_variant p28_cand_126 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_126 in p28_when p28_cand_126 in p28_prove p28_forward_126 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_126 p28_cand_126 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_126 in p28_when p28_cand_126 in p28_prove p28_backward_126 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_126 p28_ref_126 := p28_link%
p28_when p28_ref_126 in p28_when p28_cand_126 in p28_export p28_cand_126 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "{\"docstring\": \"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality.\", \"name\": \"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-16-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
abbrev p28_ref_127 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_variant p28_cand_127 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_127 in p28_when p28_cand_127 in p28_prove p28_forward_127 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_127 p28_cand_127 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_127 in p28_when p28_cand_127 in p28_prove p28_backward_127 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_127 p28_ref_127 := p28_link%
p28_when p28_ref_127 in p28_when p28_cand_127 in p28_export p28_cand_127 Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows "{\"docstring\": \"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality.\", \"name\": \"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows\", \"namespace\": \"Lorentz.Vector\", \"file\": \"Physlib/Relativity/Causality/CausallyFollows.lean\", \"id\": \"control-16-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Lorentz.Vector
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
abbrev p28_ref_128 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_128 "p28_same% Fermion.DualRightHandedWeyl.eq_smul_contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_128 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_128 p28_cand_128 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_128 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_128 p28_ref_128 := p28_link%
p28_when p28_ref_128 in p28_when p28_cand_128 in p28_export p28_cand_128 Fermion.DualRightHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`.\", \"name\": \"Fermion.DualRightHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.DualRightHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-17-same\", \"label\": \"same\"}"
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
abbrev p28_ref_129 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_129 "p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_129 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_129 p28_cand_129 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_129 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_129 p28_ref_129 := p28_link%
p28_when p28_ref_129 in p28_when p28_cand_129 in p28_export p28_cand_129 Fermion.DualRightHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`.\", \"name\": \"Fermion.DualRightHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.DualRightHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-17-other_true\", \"label\": \"other_true\"}"
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
abbrev p28_ref_130 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_variant p28_cand_130 Fermion.DualRightHandedWeyl.eq_smul_contr "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_130 in p28_when p28_cand_130 in p28_prove p28_forward_130 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_130 p28_cand_130 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_130 in p28_when p28_cand_130 in p28_prove p28_backward_130 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_130 p28_ref_130 := p28_link%
p28_when p28_ref_130 in p28_when p28_cand_130 in p28_export p28_cand_130 Fermion.DualRightHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`.\", \"name\": \"Fermion.DualRightHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.DualRightHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-17-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
abbrev p28_ref_131 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_variant p28_cand_131 Fermion.DualRightHandedWeyl.eq_smul_contr "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_131 in p28_when p28_cand_131 in p28_prove p28_forward_131 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_131 p28_cand_131 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_131 in p28_when p28_cand_131 in p28_prove p28_backward_131 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_131 p28_ref_131 := p28_link%
p28_when p28_ref_131 in p28_when p28_cand_131 in p28_export p28_cand_131 Fermion.DualRightHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`.\", \"name\": \"Fermion.DualRightHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.DualRightHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-17-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
abbrev p28_ref_132 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_variant p28_cand_132 Fermion.DualRightHandedWeyl.eq_smul_contr "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_132 in p28_when p28_cand_132 in p28_prove p28_forward_132 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_132 p28_cand_132 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_132 in p28_when p28_cand_132 in p28_prove p28_backward_132 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_132 p28_ref_132 := p28_link%
p28_when p28_ref_132 in p28_when p28_cand_132 in p28_export p28_cand_132 Fermion.DualRightHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`.\", \"name\": \"Fermion.DualRightHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.DualRightHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-17-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
abbrev p28_ref_133 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_variant p28_cand_133 Fermion.DualRightHandedWeyl.eq_smul_contr "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_133 in p28_when p28_cand_133 in p28_prove p28_forward_133 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_133 p28_cand_133 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_133 in p28_when p28_cand_133 in p28_prove p28_backward_133 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_133 p28_ref_133 := p28_link%
p28_when p28_ref_133 in p28_when p28_cand_133 in p28_export p28_cand_133 Fermion.DualRightHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`.\", \"name\": \"Fermion.DualRightHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.DualRightHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-17-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
abbrev p28_ref_134 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_variant p28_cand_134 Fermion.DualRightHandedWeyl.eq_smul_contr "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_134 in p28_when p28_cand_134 in p28_prove p28_forward_134 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_134 p28_cand_134 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_134 in p28_when p28_cand_134 in p28_prove p28_backward_134 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_134 p28_ref_134 := p28_link%
p28_when p28_ref_134 in p28_when p28_cand_134 in p28_export p28_cand_134 Fermion.DualRightHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`.\", \"name\": \"Fermion.DualRightHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.DualRightHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-17-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
abbrev p28_ref_135 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_variant p28_cand_135 Fermion.DualRightHandedWeyl.eq_smul_contr "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_135 in p28_when p28_cand_135 in p28_prove p28_forward_135 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_135 p28_cand_135 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_135 in p28_when p28_cand_135 in p28_prove p28_backward_135 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_135 p28_ref_135 := p28_link%
p28_when p28_ref_135 in p28_when p28_cand_135 in p28_export p28_cand_135 Fermion.DualRightHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`.\", \"name\": \"Fermion.DualRightHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.DualRightHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-17-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
abbrev p28_ref_136 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_136 "p28_same% Fermion.LeftHandedWeyl.eq_smul_contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_136 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_136 p28_cand_136 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_136 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_136 p28_ref_136 := p28_link%
p28_when p28_ref_136 in p28_when p28_cand_136 in p28_export p28_cand_136 Fermion.LeftHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`.\", \"name\": \"Fermion.LeftHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.LeftHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-18-same\", \"label\": \"same\"}"
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
abbrev p28_ref_137 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_137 "p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_137 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_137 p28_cand_137 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_137 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_137 p28_ref_137 := p28_link%
p28_when p28_ref_137 in p28_when p28_cand_137 in p28_export p28_cand_137 Fermion.LeftHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`.\", \"name\": \"Fermion.LeftHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.LeftHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-18-other_true\", \"label\": \"other_true\"}"
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
abbrev p28_ref_138 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_variant p28_cand_138 Fermion.LeftHandedWeyl.eq_smul_contr "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_138 in p28_when p28_cand_138 in p28_prove p28_forward_138 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_138 p28_cand_138 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_138 in p28_when p28_cand_138 in p28_prove p28_backward_138 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_138 p28_ref_138 := p28_link%
p28_when p28_ref_138 in p28_when p28_cand_138 in p28_export p28_cand_138 Fermion.LeftHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`.\", \"name\": \"Fermion.LeftHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.LeftHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-18-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
abbrev p28_ref_139 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_variant p28_cand_139 Fermion.LeftHandedWeyl.eq_smul_contr "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_139 in p28_when p28_cand_139 in p28_prove p28_forward_139 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_139 p28_cand_139 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_139 in p28_when p28_cand_139 in p28_prove p28_backward_139 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_139 p28_ref_139 := p28_link%
p28_when p28_ref_139 in p28_when p28_cand_139 in p28_export p28_cand_139 Fermion.LeftHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`.\", \"name\": \"Fermion.LeftHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.LeftHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-18-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
abbrev p28_ref_140 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_variant p28_cand_140 Fermion.LeftHandedWeyl.eq_smul_contr "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_140 in p28_when p28_cand_140 in p28_prove p28_forward_140 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_140 p28_cand_140 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_140 in p28_when p28_cand_140 in p28_prove p28_backward_140 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_140 p28_ref_140 := p28_link%
p28_when p28_ref_140 in p28_when p28_cand_140 in p28_export p28_cand_140 Fermion.LeftHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`.\", \"name\": \"Fermion.LeftHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.LeftHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-18-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
abbrev p28_ref_141 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_variant p28_cand_141 Fermion.LeftHandedWeyl.eq_smul_contr "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_141 in p28_when p28_cand_141 in p28_prove p28_forward_141 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_141 p28_cand_141 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_141 in p28_when p28_cand_141 in p28_prove p28_backward_141 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_141 p28_ref_141 := p28_link%
p28_when p28_ref_141 in p28_when p28_cand_141 in p28_export p28_cand_141 Fermion.LeftHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`.\", \"name\": \"Fermion.LeftHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.LeftHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-18-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
abbrev p28_ref_142 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_variant p28_cand_142 Fermion.LeftHandedWeyl.eq_smul_contr "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_142 in p28_when p28_cand_142 in p28_prove p28_forward_142 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_142 p28_cand_142 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_142 in p28_when p28_cand_142 in p28_prove p28_backward_142 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_142 p28_ref_142 := p28_link%
p28_when p28_ref_142 in p28_when p28_cand_142 in p28_export p28_cand_142 Fermion.LeftHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`.\", \"name\": \"Fermion.LeftHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.LeftHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-18-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
abbrev p28_ref_143 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_variant p28_cand_143 Fermion.LeftHandedWeyl.eq_smul_contr "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_143 in p28_when p28_cand_143 in p28_prove p28_forward_143 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_143 p28_cand_143 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_143 in p28_when p28_cand_143 in p28_prove p28_backward_143 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_143 p28_ref_143 := p28_link%
p28_when p28_ref_143 in p28_when p28_cand_143 in p28_export p28_cand_143 Fermion.LeftHandedWeyl.eq_smul_contr "{\"docstring\": \"Every `SL(2,ℂ)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`.\", \"name\": \"Fermion.LeftHandedWeyl.eq_smul_contr\", \"namespace\": \"Fermion.LeftHandedWeyl\", \"file\": \"Physlib/Relativity/Fermions/Weyl/Contraction.lean\", \"id\": \"control-18-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace complexLorentzTensor
abbrev p28_ref_144 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_144 "p28_same% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_144 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_144 p28_cand_144 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_144 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_144 p28_ref_144 := p28_link%
p28_when p28_ref_144 in p28_when p28_cand_144 in p28_export p28_cand_144 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "{\"docstring\": \"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `leviCivitaSymbol_eq_prod_prod_Ioi`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`.\", \"name\": \"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod\", \"namespace\": \"complexLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/LeviCivita/Complex.lean\", \"id\": \"control-19-same\", \"label\": \"same\"}"
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
abbrev p28_ref_145 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_145 "p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_145 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_145 p28_cand_145 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_145 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_145 p28_ref_145 := p28_link%
p28_when p28_ref_145 in p28_when p28_cand_145 in p28_export p28_cand_145 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "{\"docstring\": \"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `leviCivitaSymbol_eq_prod_prod_Ioi`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`.\", \"name\": \"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod\", \"namespace\": \"complexLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/LeviCivita/Complex.lean\", \"id\": \"control-19-other_true\", \"label\": \"other_true\"}"
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
abbrev p28_ref_146 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_variant p28_cand_146 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_146 in p28_when p28_cand_146 in p28_prove p28_forward_146 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_146 p28_cand_146 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_146 in p28_when p28_cand_146 in p28_prove p28_backward_146 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_146 p28_ref_146 := p28_link%
p28_when p28_ref_146 in p28_when p28_cand_146 in p28_export p28_cand_146 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "{\"docstring\": \"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `leviCivitaSymbol_eq_prod_prod_Ioi`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`.\", \"name\": \"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod\", \"namespace\": \"complexLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/LeviCivita/Complex.lean\", \"id\": \"control-19-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
abbrev p28_ref_147 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_variant p28_cand_147 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_147 in p28_when p28_cand_147 in p28_prove p28_forward_147 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_147 p28_cand_147 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_147 in p28_when p28_cand_147 in p28_prove p28_backward_147 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_147 p28_ref_147 := p28_link%
p28_when p28_ref_147 in p28_when p28_cand_147 in p28_export p28_cand_147 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "{\"docstring\": \"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `leviCivitaSymbol_eq_prod_prod_Ioi`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`.\", \"name\": \"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod\", \"namespace\": \"complexLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/LeviCivita/Complex.lean\", \"id\": \"control-19-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
abbrev p28_ref_148 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_variant p28_cand_148 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_148 in p28_when p28_cand_148 in p28_prove p28_forward_148 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_148 p28_cand_148 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_148 in p28_when p28_cand_148 in p28_prove p28_backward_148 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_148 p28_ref_148 := p28_link%
p28_when p28_ref_148 in p28_when p28_cand_148 in p28_export p28_cand_148 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "{\"docstring\": \"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `leviCivitaSymbol_eq_prod_prod_Ioi`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`.\", \"name\": \"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod\", \"namespace\": \"complexLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/LeviCivita/Complex.lean\", \"id\": \"control-19-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
abbrev p28_ref_149 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_variant p28_cand_149 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_149 in p28_when p28_cand_149 in p28_prove p28_forward_149 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_149 p28_cand_149 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_149 in p28_when p28_cand_149 in p28_prove p28_backward_149 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_149 p28_ref_149 := p28_link%
p28_when p28_ref_149 in p28_when p28_cand_149 in p28_export p28_cand_149 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "{\"docstring\": \"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `leviCivitaSymbol_eq_prod_prod_Ioi`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`.\", \"name\": \"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod\", \"namespace\": \"complexLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/LeviCivita/Complex.lean\", \"id\": \"control-19-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
abbrev p28_ref_150 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_variant p28_cand_150 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_150 in p28_when p28_cand_150 in p28_prove p28_forward_150 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_150 p28_cand_150 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_150 in p28_when p28_cand_150 in p28_prove p28_backward_150 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_150 p28_ref_150 := p28_link%
p28_when p28_ref_150 in p28_when p28_cand_150 in p28_export p28_cand_150 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "{\"docstring\": \"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `leviCivitaSymbol_eq_prod_prod_Ioi`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`.\", \"name\": \"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod\", \"namespace\": \"complexLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/LeviCivita/Complex.lean\", \"id\": \"control-19-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
abbrev p28_ref_151 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_variant p28_cand_151 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_151 in p28_when p28_cand_151 in p28_prove p28_forward_151 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_151 p28_cand_151 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_151 in p28_when p28_cand_151 in p28_prove p28_backward_151 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_151 p28_ref_151 := p28_link%
p28_when p28_ref_151 in p28_when p28_cand_151 in p28_export p28_cand_151 complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod "{\"docstring\": \"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `leviCivitaSymbol_eq_prod_prod_Ioi`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`.\", \"name\": \"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod\", \"namespace\": \"complexLorentzTensor\", \"file\": \"Physlib/Relativity/Tensors/LeviCivita/Complex.lean\", \"id\": \"control-19-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end complexLorentzTensor
end
noncomputable section
namespace spaceTime.γ
abbrev p28_ref_152 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_152 "p28_same% spaceTime.γ.finrank_cliffordAlgebra_diracForm"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_152 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_152 p28_cand_152 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_152 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_152 p28_ref_152 := p28_link%
p28_when p28_ref_152 in p28_when p28_cand_152 in p28_export p28_cand_152 spaceTime.γ.finrank_cliffordAlgebra_diracForm "{\"docstring\": \"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `ℝ`, one dimension for each\\nsubset of its four generators.\", \"name\": \"spaceTime.γ.finrank_cliffordAlgebra_diracForm\", \"namespace\": \"spaceTime.γ\", \"file\": \"Physlib/Relativity/CliffordAlgebra.lean\", \"id\": \"control-20-same\", \"label\": \"same\"}"
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
abbrev p28_ref_153 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_153 "p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_153 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_153 p28_cand_153 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_153 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_153 p28_ref_153 := p28_link%
p28_when p28_ref_153 in p28_when p28_cand_153 in p28_export p28_cand_153 spaceTime.γ.finrank_cliffordAlgebra_diracForm "{\"docstring\": \"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `ℝ`, one dimension for each\\nsubset of its four generators.\", \"name\": \"spaceTime.γ.finrank_cliffordAlgebra_diracForm\", \"namespace\": \"spaceTime.γ\", \"file\": \"Physlib/Relativity/CliffordAlgebra.lean\", \"id\": \"control-20-other_true\", \"label\": \"other_true\"}"
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
abbrev p28_ref_154 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_variant p28_cand_154 spaceTime.γ.finrank_cliffordAlgebra_diracForm "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_154 in p28_when p28_cand_154 in p28_prove p28_forward_154 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_154 p28_cand_154 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_154 in p28_when p28_cand_154 in p28_prove p28_backward_154 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_154 p28_ref_154 := p28_link%
p28_when p28_ref_154 in p28_when p28_cand_154 in p28_export p28_cand_154 spaceTime.γ.finrank_cliffordAlgebra_diracForm "{\"docstring\": \"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `ℝ`, one dimension for each\\nsubset of its four generators.\", \"name\": \"spaceTime.γ.finrank_cliffordAlgebra_diracForm\", \"namespace\": \"spaceTime.γ\", \"file\": \"Physlib/Relativity/CliffordAlgebra.lean\", \"id\": \"control-20-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
abbrev p28_ref_155 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_variant p28_cand_155 spaceTime.γ.finrank_cliffordAlgebra_diracForm "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_155 in p28_when p28_cand_155 in p28_prove p28_forward_155 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_155 p28_cand_155 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_155 in p28_when p28_cand_155 in p28_prove p28_backward_155 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_155 p28_ref_155 := p28_link%
p28_when p28_ref_155 in p28_when p28_cand_155 in p28_export p28_cand_155 spaceTime.γ.finrank_cliffordAlgebra_diracForm "{\"docstring\": \"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `ℝ`, one dimension for each\\nsubset of its four generators.\", \"name\": \"spaceTime.γ.finrank_cliffordAlgebra_diracForm\", \"namespace\": \"spaceTime.γ\", \"file\": \"Physlib/Relativity/CliffordAlgebra.lean\", \"id\": \"control-20-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
abbrev p28_ref_156 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_variant p28_cand_156 spaceTime.γ.finrank_cliffordAlgebra_diracForm "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_156 in p28_when p28_cand_156 in p28_prove p28_forward_156 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_156 p28_cand_156 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_156 in p28_when p28_cand_156 in p28_prove p28_backward_156 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_156 p28_ref_156 := p28_link%
p28_when p28_ref_156 in p28_when p28_cand_156 in p28_export p28_cand_156 spaceTime.γ.finrank_cliffordAlgebra_diracForm "{\"docstring\": \"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `ℝ`, one dimension for each\\nsubset of its four generators.\", \"name\": \"spaceTime.γ.finrank_cliffordAlgebra_diracForm\", \"namespace\": \"spaceTime.γ\", \"file\": \"Physlib/Relativity/CliffordAlgebra.lean\", \"id\": \"control-20-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
abbrev p28_ref_157 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_variant p28_cand_157 spaceTime.γ.finrank_cliffordAlgebra_diracForm "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_157 in p28_when p28_cand_157 in p28_prove p28_forward_157 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_157 p28_cand_157 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_157 in p28_when p28_cand_157 in p28_prove p28_backward_157 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_157 p28_ref_157 := p28_link%
p28_when p28_ref_157 in p28_when p28_cand_157 in p28_export p28_cand_157 spaceTime.γ.finrank_cliffordAlgebra_diracForm "{\"docstring\": \"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `ℝ`, one dimension for each\\nsubset of its four generators.\", \"name\": \"spaceTime.γ.finrank_cliffordAlgebra_diracForm\", \"namespace\": \"spaceTime.γ\", \"file\": \"Physlib/Relativity/CliffordAlgebra.lean\", \"id\": \"control-20-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
abbrev p28_ref_158 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_variant p28_cand_158 spaceTime.γ.finrank_cliffordAlgebra_diracForm "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_158 in p28_when p28_cand_158 in p28_prove p28_forward_158 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_158 p28_cand_158 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_158 in p28_when p28_cand_158 in p28_prove p28_backward_158 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_158 p28_ref_158 := p28_link%
p28_when p28_ref_158 in p28_when p28_cand_158 in p28_export p28_cand_158 spaceTime.γ.finrank_cliffordAlgebra_diracForm "{\"docstring\": \"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `ℝ`, one dimension for each\\nsubset of its four generators.\", \"name\": \"spaceTime.γ.finrank_cliffordAlgebra_diracForm\", \"namespace\": \"spaceTime.γ\", \"file\": \"Physlib/Relativity/CliffordAlgebra.lean\", \"id\": \"control-20-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
abbrev p28_ref_159 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_variant p28_cand_159 spaceTime.γ.finrank_cliffordAlgebra_diracForm "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_159 in p28_when p28_cand_159 in p28_prove p28_forward_159 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_159 p28_cand_159 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_159 in p28_when p28_cand_159 in p28_prove p28_backward_159 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_159 p28_ref_159 := p28_link%
p28_when p28_ref_159 in p28_when p28_cand_159 in p28_export p28_cand_159 spaceTime.γ.finrank_cliffordAlgebra_diracForm "{\"docstring\": \"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `ℝ`, one dimension for each\\nsubset of its four generators.\", \"name\": \"spaceTime.γ.finrank_cliffordAlgebra_diracForm\", \"namespace\": \"spaceTime.γ\", \"file\": \"Physlib/Relativity/CliffordAlgebra.lean\", \"id\": \"control-20-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end spaceTime.γ
end
noncomputable section
namespace Nat
abbrev p28_ref_160 : Prop := p28_decl% Nat.add_choose
p28_prop p28_cand_160 "p28_same% Nat.add_choose"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_160 forbid Nat.add_choose : p28_imp% p28_ref_160 p28_cand_160 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_160 forbid Nat.add_choose : p28_imp% p28_cand_160 p28_ref_160 := p28_link%
p28_when p28_ref_160 in p28_when p28_cand_160 in p28_export p28_cand_160 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_161 : Prop := p28_decl% Nat.add_choose
p28_prop p28_cand_161 "p28_decl% Nat.add_choose_mul_factorial_mul_factorial"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_161 forbid Nat.add_choose : p28_imp% p28_ref_161 p28_cand_161 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_161 forbid Nat.add_choose : p28_imp% p28_cand_161 p28_ref_161 := p28_link%
p28_when p28_ref_161 in p28_when p28_cand_161 in p28_export p28_cand_161 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_162 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_162 Nat.add_choose "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_162 in p28_when p28_cand_162 in p28_prove p28_forward_162 forbid Nat.add_choose : p28_imp% p28_ref_162 p28_cand_162 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_162 in p28_when p28_cand_162 in p28_prove p28_backward_162 forbid Nat.add_choose : p28_imp% p28_cand_162 p28_ref_162 := p28_link%
p28_when p28_ref_162 in p28_when p28_cand_162 in p28_export p28_cand_162 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_163 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_163 Nat.add_choose "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_163 in p28_when p28_cand_163 in p28_prove p28_forward_163 forbid Nat.add_choose : p28_imp% p28_ref_163 p28_cand_163 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_163 in p28_when p28_cand_163 in p28_prove p28_backward_163 forbid Nat.add_choose : p28_imp% p28_cand_163 p28_ref_163 := p28_link%
p28_when p28_ref_163 in p28_when p28_cand_163 in p28_export p28_cand_163 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_164 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_164 Nat.add_choose "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_164 in p28_when p28_cand_164 in p28_prove p28_forward_164 forbid Nat.add_choose : p28_imp% p28_ref_164 p28_cand_164 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_164 in p28_when p28_cand_164 in p28_prove p28_backward_164 forbid Nat.add_choose : p28_imp% p28_cand_164 p28_ref_164 := p28_link%
p28_when p28_ref_164 in p28_when p28_cand_164 in p28_export p28_cand_164 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_165 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_165 Nat.add_choose "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_165 in p28_when p28_cand_165 in p28_prove p28_forward_165 forbid Nat.add_choose : p28_imp% p28_ref_165 p28_cand_165 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_165 in p28_when p28_cand_165 in p28_prove p28_backward_165 forbid Nat.add_choose : p28_imp% p28_cand_165 p28_ref_165 := p28_link%
p28_when p28_ref_165 in p28_when p28_cand_165 in p28_export p28_cand_165 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_166 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_166 Nat.add_choose "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_166 in p28_when p28_cand_166 in p28_prove p28_forward_166 forbid Nat.add_choose : p28_imp% p28_ref_166 p28_cand_166 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_166 in p28_when p28_cand_166 in p28_prove p28_backward_166 forbid Nat.add_choose : p28_imp% p28_cand_166 p28_ref_166 := p28_link%
p28_when p28_ref_166 in p28_when p28_cand_166 in p28_export p28_cand_166 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_167 : Prop := p28_decl% Nat.add_choose
p28_variant p28_cand_167 Nat.add_choose "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_167 in p28_when p28_cand_167 in p28_prove p28_forward_167 forbid Nat.add_choose : p28_imp% p28_ref_167 p28_cand_167 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_167 in p28_when p28_cand_167 in p28_prove p28_backward_167 forbid Nat.add_choose : p28_imp% p28_cand_167 p28_ref_167 := p28_link%
p28_when p28_ref_167 in p28_when p28_cand_167 in p28_export p28_cand_167 Nat.add_choose "{\"docstring\": \"The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).\", \"name\": \"Nat.add_choose\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-21-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_168 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_prop p28_cand_168 "p28_same% Nat.add_choose_mul_factorial_mul_factorial"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_168 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_168 p28_cand_168 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_168 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_168 p28_ref_168 := p28_link%
p28_when p28_ref_168 in p28_when p28_cand_168 in p28_export p28_cand_168 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_169 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_prop p28_cand_169 "p28_decl% Nat.add_choose"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_169 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_169 p28_cand_169 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_169 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_169 p28_ref_169 := p28_link%
p28_when p28_ref_169 in p28_when p28_cand_169 in p28_export p28_cand_169 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_170 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_170 Nat.add_choose_mul_factorial_mul_factorial "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_170 in p28_when p28_cand_170 in p28_prove p28_forward_170 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_170 p28_cand_170 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_170 in p28_when p28_cand_170 in p28_prove p28_backward_170 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_170 p28_ref_170 := p28_link%
p28_when p28_ref_170 in p28_when p28_cand_170 in p28_export p28_cand_170 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_171 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_171 Nat.add_choose_mul_factorial_mul_factorial "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_171 in p28_when p28_cand_171 in p28_prove p28_forward_171 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_171 p28_cand_171 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_171 in p28_when p28_cand_171 in p28_prove p28_backward_171 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_171 p28_ref_171 := p28_link%
p28_when p28_ref_171 in p28_when p28_cand_171 in p28_export p28_cand_171 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_172 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_172 Nat.add_choose_mul_factorial_mul_factorial "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_172 in p28_when p28_cand_172 in p28_prove p28_forward_172 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_172 p28_cand_172 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_172 in p28_when p28_cand_172 in p28_prove p28_backward_172 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_172 p28_ref_172 := p28_link%
p28_when p28_ref_172 in p28_when p28_cand_172 in p28_export p28_cand_172 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_173 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_173 Nat.add_choose_mul_factorial_mul_factorial "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_173 in p28_when p28_cand_173 in p28_prove p28_forward_173 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_173 p28_cand_173 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_173 in p28_when p28_cand_173 in p28_prove p28_backward_173 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_173 p28_ref_173 := p28_link%
p28_when p28_ref_173 in p28_when p28_cand_173 in p28_export p28_cand_173 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_174 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_174 Nat.add_choose_mul_factorial_mul_factorial "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_174 in p28_when p28_cand_174 in p28_prove p28_forward_174 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_174 p28_cand_174 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_174 in p28_when p28_cand_174 in p28_prove p28_backward_174 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_174 p28_ref_174 := p28_link%
p28_when p28_ref_174 in p28_when p28_cand_174 in p28_export p28_cand_174 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_175 : Prop := p28_decl% Nat.add_choose_mul_factorial_mul_factorial
p28_variant p28_cand_175 Nat.add_choose_mul_factorial_mul_factorial "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_175 in p28_when p28_cand_175 in p28_prove p28_forward_175 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_ref_175 p28_cand_175 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_175 in p28_when p28_cand_175 in p28_prove p28_backward_175 forbid Nat.add_choose_mul_factorial_mul_factorial : p28_imp% p28_cand_175 p28_ref_175 := p28_link%
p28_when p28_ref_175 in p28_when p28_cand_175 in p28_export p28_cand_175 Nat.add_choose_mul_factorial_mul_factorial "{\"docstring\": \"Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.\", \"name\": \"Nat.add_choose_mul_factorial_mul_factorial\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Choose/Basic.lean\", \"id\": \"control-22-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_176 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_prop p28_cand_176 "p28_same% Nat.add_div_eq_of_le_mod_add_mod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_176 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_176 p28_cand_176 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_176 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_176 p28_ref_176 := p28_link%
p28_when p28_ref_176 in p28_when p28_cand_176 in p28_export p28_cand_176 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_177 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_prop p28_cand_177 "p28_decl% Nat.add_div_of_dvd_left"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_177 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_177 p28_cand_177 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_177 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_177 p28_ref_177 := p28_link%
p28_when p28_ref_177 in p28_when p28_cand_177 in p28_export p28_cand_177 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_178 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_178 Nat.add_div_eq_of_le_mod_add_mod "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_178 in p28_when p28_cand_178 in p28_prove p28_forward_178 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_178 p28_cand_178 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_178 in p28_when p28_cand_178 in p28_prove p28_backward_178 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_178 p28_ref_178 := p28_link%
p28_when p28_ref_178 in p28_when p28_cand_178 in p28_export p28_cand_178 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_179 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_179 Nat.add_div_eq_of_le_mod_add_mod "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_179 in p28_when p28_cand_179 in p28_prove p28_forward_179 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_179 p28_cand_179 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_179 in p28_when p28_cand_179 in p28_prove p28_backward_179 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_179 p28_ref_179 := p28_link%
p28_when p28_ref_179 in p28_when p28_cand_179 in p28_export p28_cand_179 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_180 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_180 Nat.add_div_eq_of_le_mod_add_mod "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_180 in p28_when p28_cand_180 in p28_prove p28_forward_180 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_180 p28_cand_180 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_180 in p28_when p28_cand_180 in p28_prove p28_backward_180 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_180 p28_ref_180 := p28_link%
p28_when p28_ref_180 in p28_when p28_cand_180 in p28_export p28_cand_180 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_181 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_181 Nat.add_div_eq_of_le_mod_add_mod "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_181 in p28_when p28_cand_181 in p28_prove p28_forward_181 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_181 p28_cand_181 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_181 in p28_when p28_cand_181 in p28_prove p28_backward_181 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_181 p28_ref_181 := p28_link%
p28_when p28_ref_181 in p28_when p28_cand_181 in p28_export p28_cand_181 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_182 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_182 Nat.add_div_eq_of_le_mod_add_mod "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_182 in p28_when p28_cand_182 in p28_prove p28_forward_182 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_182 p28_cand_182 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_182 in p28_when p28_cand_182 in p28_prove p28_backward_182 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_182 p28_ref_182 := p28_link%
p28_when p28_ref_182 in p28_when p28_cand_182 in p28_export p28_cand_182 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_183 : Prop := p28_decl% Nat.add_div_eq_of_le_mod_add_mod
p28_variant p28_cand_183 Nat.add_div_eq_of_le_mod_add_mod "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_183 in p28_when p28_cand_183 in p28_prove p28_forward_183 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_ref_183 p28_cand_183 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_183 in p28_when p28_cand_183 in p28_prove p28_backward_183 forbid Nat.add_div_eq_of_le_mod_add_mod : p28_imp% p28_cand_183 p28_ref_183 := p28_link%
p28_when p28_ref_183 in p28_when p28_cand_183 in p28_export p28_cand_183 Nat.add_div_eq_of_le_mod_add_mod "{\"docstring\": \"For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.\", \"name\": \"Nat.add_div_eq_of_le_mod_add_mod\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-23-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_184 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_prop p28_cand_184 "p28_same% Nat.add_div_of_dvd_left"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_184 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_184 p28_cand_184 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_184 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_184 p28_ref_184 := p28_link%
p28_when p28_ref_184 in p28_when p28_cand_184 in p28_export p28_cand_184 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_185 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_prop p28_cand_185 "p28_decl% Nat.add_div_eq_of_le_mod_add_mod"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_185 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_185 p28_cand_185 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_185 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_185 p28_ref_185 := p28_link%
p28_when p28_ref_185 in p28_when p28_cand_185 in p28_export p28_cand_185 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_186 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_186 Nat.add_div_of_dvd_left "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_186 in p28_when p28_cand_186 in p28_prove p28_forward_186 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_186 p28_cand_186 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_186 in p28_when p28_cand_186 in p28_prove p28_backward_186 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_186 p28_ref_186 := p28_link%
p28_when p28_ref_186 in p28_when p28_cand_186 in p28_export p28_cand_186 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_187 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_187 Nat.add_div_of_dvd_left "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_187 in p28_when p28_cand_187 in p28_prove p28_forward_187 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_187 p28_cand_187 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_187 in p28_when p28_cand_187 in p28_prove p28_backward_187 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_187 p28_ref_187 := p28_link%
p28_when p28_ref_187 in p28_when p28_cand_187 in p28_export p28_cand_187 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_188 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_188 Nat.add_div_of_dvd_left "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_188 in p28_when p28_cand_188 in p28_prove p28_forward_188 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_188 p28_cand_188 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_188 in p28_when p28_cand_188 in p28_prove p28_backward_188 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_188 p28_ref_188 := p28_link%
p28_when p28_ref_188 in p28_when p28_cand_188 in p28_export p28_cand_188 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_189 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_189 Nat.add_div_of_dvd_left "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_189 in p28_when p28_cand_189 in p28_prove p28_forward_189 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_189 p28_cand_189 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_189 in p28_when p28_cand_189 in p28_prove p28_backward_189 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_189 p28_ref_189 := p28_link%
p28_when p28_ref_189 in p28_when p28_cand_189 in p28_export p28_cand_189 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_190 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_190 Nat.add_div_of_dvd_left "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_190 in p28_when p28_cand_190 in p28_prove p28_forward_190 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_190 p28_cand_190 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_190 in p28_when p28_cand_190 in p28_prove p28_backward_190 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_190 p28_ref_190 := p28_link%
p28_when p28_ref_190 in p28_when p28_cand_190 in p28_export p28_cand_190 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_191 : Prop := p28_decl% Nat.add_div_of_dvd_left
p28_variant p28_cand_191 Nat.add_div_of_dvd_left "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_191 in p28_when p28_cand_191 in p28_prove p28_forward_191 forbid Nat.add_div_of_dvd_left : p28_imp% p28_ref_191 p28_cand_191 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_191 in p28_when p28_cand_191 in p28_prove p28_backward_191 forbid Nat.add_div_of_dvd_left : p28_imp% p28_cand_191 p28_ref_191 := p28_link%
p28_when p28_ref_191 in p28_when p28_cand_191 in p28_export p28_cand_191 Nat.add_div_of_dvd_left "{\"docstring\": \"If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.\", \"name\": \"Nat.add_div_of_dvd_left\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/ModEq.lean\", \"id\": \"control-24-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_192 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_prop p28_cand_192 "p28_same% Nat.add_factorial_le_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_192 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_192 p28_cand_192 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_192 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_192 p28_ref_192 := p28_link%
p28_when p28_ref_192 in p28_when p28_cand_192 in p28_export p28_cand_192 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_193 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_prop p28_cand_193 "p28_decl% Nat.add_factorial_lt_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_193 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_193 p28_cand_193 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_193 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_193 p28_ref_193 := p28_link%
p28_when p28_ref_193 in p28_when p28_cand_193 in p28_export p28_cand_193 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_194 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_194 Nat.add_factorial_le_factorial_add "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_194 in p28_when p28_cand_194 in p28_prove p28_forward_194 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_194 p28_cand_194 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_194 in p28_when p28_cand_194 in p28_prove p28_backward_194 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_194 p28_ref_194 := p28_link%
p28_when p28_ref_194 in p28_when p28_cand_194 in p28_export p28_cand_194 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_195 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_195 Nat.add_factorial_le_factorial_add "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_195 in p28_when p28_cand_195 in p28_prove p28_forward_195 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_195 p28_cand_195 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_195 in p28_when p28_cand_195 in p28_prove p28_backward_195 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_195 p28_ref_195 := p28_link%
p28_when p28_ref_195 in p28_when p28_cand_195 in p28_export p28_cand_195 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_196 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_196 Nat.add_factorial_le_factorial_add "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_196 in p28_when p28_cand_196 in p28_prove p28_forward_196 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_196 p28_cand_196 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_196 in p28_when p28_cand_196 in p28_prove p28_backward_196 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_196 p28_ref_196 := p28_link%
p28_when p28_ref_196 in p28_when p28_cand_196 in p28_export p28_cand_196 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_197 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_197 Nat.add_factorial_le_factorial_add "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_197 in p28_when p28_cand_197 in p28_prove p28_forward_197 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_197 p28_cand_197 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_197 in p28_when p28_cand_197 in p28_prove p28_backward_197 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_197 p28_ref_197 := p28_link%
p28_when p28_ref_197 in p28_when p28_cand_197 in p28_export p28_cand_197 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_198 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_198 Nat.add_factorial_le_factorial_add "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_198 in p28_when p28_cand_198 in p28_prove p28_forward_198 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_198 p28_cand_198 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_198 in p28_when p28_cand_198 in p28_prove p28_backward_198 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_198 p28_ref_198 := p28_link%
p28_when p28_ref_198 in p28_when p28_cand_198 in p28_export p28_cand_198 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_199 : Prop := p28_decl% Nat.add_factorial_le_factorial_add
p28_variant p28_cand_199 Nat.add_factorial_le_factorial_add "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_199 in p28_when p28_cand_199 in p28_prove p28_forward_199 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_ref_199 p28_cand_199 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_199 in p28_when p28_cand_199 in p28_prove p28_backward_199 forbid Nat.add_factorial_le_factorial_add : p28_imp% p28_cand_199 p28_ref_199 := p28_link%
p28_when p28_ref_199 in p28_when p28_cand_199 in p28_export p28_cand_199 Nat.add_factorial_le_factorial_add "{\"docstring\": \"If n is at least one, then i + n! is at most (i + n)!.\", \"name\": \"Nat.add_factorial_le_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-25-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_200 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_prop p28_cand_200 "p28_same% Nat.add_factorial_lt_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_200 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_200 p28_cand_200 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_200 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_200 p28_ref_200 := p28_link%
p28_when p28_ref_200 in p28_when p28_cand_200 in p28_export p28_cand_200 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_201 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_prop p28_cand_201 "p28_decl% Nat.add_factorial_le_factorial_add"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_201 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_201 p28_cand_201 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_201 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_201 p28_ref_201 := p28_link%
p28_when p28_ref_201 in p28_when p28_cand_201 in p28_export p28_cand_201 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_202 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_202 Nat.add_factorial_lt_factorial_add "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_202 in p28_when p28_cand_202 in p28_prove p28_forward_202 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_202 p28_cand_202 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_202 in p28_when p28_cand_202 in p28_prove p28_backward_202 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_202 p28_ref_202 := p28_link%
p28_when p28_ref_202 in p28_when p28_cand_202 in p28_export p28_cand_202 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_203 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_203 Nat.add_factorial_lt_factorial_add "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_203 in p28_when p28_cand_203 in p28_prove p28_forward_203 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_203 p28_cand_203 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_203 in p28_when p28_cand_203 in p28_prove p28_backward_203 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_203 p28_ref_203 := p28_link%
p28_when p28_ref_203 in p28_when p28_cand_203 in p28_export p28_cand_203 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_204 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_204 Nat.add_factorial_lt_factorial_add "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_204 in p28_when p28_cand_204 in p28_prove p28_forward_204 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_204 p28_cand_204 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_204 in p28_when p28_cand_204 in p28_prove p28_backward_204 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_204 p28_ref_204 := p28_link%
p28_when p28_ref_204 in p28_when p28_cand_204 in p28_export p28_cand_204 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_205 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_205 Nat.add_factorial_lt_factorial_add "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_205 in p28_when p28_cand_205 in p28_prove p28_forward_205 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_205 p28_cand_205 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_205 in p28_when p28_cand_205 in p28_prove p28_backward_205 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_205 p28_ref_205 := p28_link%
p28_when p28_ref_205 in p28_when p28_cand_205 in p28_export p28_cand_205 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_206 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_206 Nat.add_factorial_lt_factorial_add "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_206 in p28_when p28_cand_206 in p28_prove p28_forward_206 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_206 p28_cand_206 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_206 in p28_when p28_cand_206 in p28_prove p28_backward_206 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_206 p28_ref_206 := p28_link%
p28_when p28_ref_206 in p28_when p28_cand_206 in p28_export p28_cand_206 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_207 : Prop := p28_decl% Nat.add_factorial_lt_factorial_add
p28_variant p28_cand_207 Nat.add_factorial_lt_factorial_add "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_207 in p28_when p28_cand_207 in p28_prove p28_forward_207 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_ref_207 p28_cand_207 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_207 in p28_when p28_cand_207 in p28_prove p28_backward_207 forbid Nat.add_factorial_lt_factorial_add : p28_imp% p28_cand_207 p28_ref_207 := p28_link%
p28_when p28_ref_207 in p28_when p28_cand_207 in p28_export p28_cand_207 Nat.add_factorial_lt_factorial_add "{\"docstring\": \"If i is at least two and n is at least one, then i + n! is less than (i + n)!.\", \"name\": \"Nat.add_factorial_lt_factorial_add\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-26-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_208 : Prop := p28_decl% Nat.bit_lt_bit
p28_prop p28_cand_208 "p28_same% Nat.bit_lt_bit"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_208 forbid Nat.bit_lt_bit : p28_imp% p28_ref_208 p28_cand_208 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_208 forbid Nat.bit_lt_bit : p28_imp% p28_cand_208 p28_ref_208 := p28_link%
p28_when p28_ref_208 in p28_when p28_cand_208 in p28_export p28_cand_208 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_209 : Prop := p28_decl% Nat.bit_lt_bit
p28_prop p28_cand_209 "p28_decl% Nat.append_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_209 forbid Nat.bit_lt_bit : p28_imp% p28_ref_209 p28_cand_209 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_209 forbid Nat.bit_lt_bit : p28_imp% p28_cand_209 p28_ref_209 := p28_link%
p28_when p28_ref_209 in p28_when p28_cand_209 in p28_export p28_cand_209 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_210 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_210 Nat.bit_lt_bit "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_210 in p28_when p28_cand_210 in p28_prove p28_forward_210 forbid Nat.bit_lt_bit : p28_imp% p28_ref_210 p28_cand_210 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_210 in p28_when p28_cand_210 in p28_prove p28_backward_210 forbid Nat.bit_lt_bit : p28_imp% p28_cand_210 p28_ref_210 := p28_link%
p28_when p28_ref_210 in p28_when p28_cand_210 in p28_export p28_cand_210 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_211 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_211 Nat.bit_lt_bit "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_211 in p28_when p28_cand_211 in p28_prove p28_forward_211 forbid Nat.bit_lt_bit : p28_imp% p28_ref_211 p28_cand_211 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_211 in p28_when p28_cand_211 in p28_prove p28_backward_211 forbid Nat.bit_lt_bit : p28_imp% p28_cand_211 p28_ref_211 := p28_link%
p28_when p28_ref_211 in p28_when p28_cand_211 in p28_export p28_cand_211 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_212 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_212 Nat.bit_lt_bit "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_212 in p28_when p28_cand_212 in p28_prove p28_forward_212 forbid Nat.bit_lt_bit : p28_imp% p28_ref_212 p28_cand_212 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_212 in p28_when p28_cand_212 in p28_prove p28_backward_212 forbid Nat.bit_lt_bit : p28_imp% p28_cand_212 p28_ref_212 := p28_link%
p28_when p28_ref_212 in p28_when p28_cand_212 in p28_export p28_cand_212 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_213 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_213 Nat.bit_lt_bit "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_213 in p28_when p28_cand_213 in p28_prove p28_forward_213 forbid Nat.bit_lt_bit : p28_imp% p28_ref_213 p28_cand_213 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_213 in p28_when p28_cand_213 in p28_prove p28_backward_213 forbid Nat.bit_lt_bit : p28_imp% p28_cand_213 p28_ref_213 := p28_link%
p28_when p28_ref_213 in p28_when p28_cand_213 in p28_export p28_cand_213 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_214 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_214 Nat.bit_lt_bit "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_214 in p28_when p28_cand_214 in p28_prove p28_forward_214 forbid Nat.bit_lt_bit : p28_imp% p28_ref_214 p28_cand_214 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_214 in p28_when p28_cand_214 in p28_prove p28_backward_214 forbid Nat.bit_lt_bit : p28_imp% p28_cand_214 p28_ref_214 := p28_link%
p28_when p28_ref_214 in p28_when p28_cand_214 in p28_export p28_cand_214 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_215 : Prop := p28_decl% Nat.bit_lt_bit
p28_variant p28_cand_215 Nat.bit_lt_bit "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_215 in p28_when p28_cand_215 in p28_prove p28_forward_215 forbid Nat.bit_lt_bit : p28_imp% p28_ref_215 p28_cand_215 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_215 in p28_when p28_cand_215 in p28_prove p28_backward_215 forbid Nat.bit_lt_bit : p28_imp% p28_cand_215 p28_ref_215 := p28_link%
p28_when p28_ref_215 in p28_when p28_cand_215 in p28_export p28_cand_215 Nat.bit_lt_bit "{\"docstring\": \"If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.\", \"name\": \"Nat.bit_lt_bit\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bits.lean\", \"id\": \"control-27-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_216 : Prop := p28_decl% Nat.append_lt
p28_prop p28_cand_216 "p28_same% Nat.append_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_216 forbid Nat.append_lt : p28_imp% p28_ref_216 p28_cand_216 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_216 forbid Nat.append_lt : p28_imp% p28_cand_216 p28_ref_216 := p28_link%
p28_when p28_ref_216 in p28_when p28_cand_216 in p28_export p28_cand_216 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_217 : Prop := p28_decl% Nat.append_lt
p28_prop p28_cand_217 "p28_decl% Nat.bit_lt_bit"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_217 forbid Nat.append_lt : p28_imp% p28_ref_217 p28_cand_217 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_217 forbid Nat.append_lt : p28_imp% p28_cand_217 p28_ref_217 := p28_link%
p28_when p28_ref_217 in p28_when p28_cand_217 in p28_export p28_cand_217 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_218 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_218 Nat.append_lt "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_218 in p28_when p28_cand_218 in p28_prove p28_forward_218 forbid Nat.append_lt : p28_imp% p28_ref_218 p28_cand_218 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_218 in p28_when p28_cand_218 in p28_prove p28_backward_218 forbid Nat.append_lt : p28_imp% p28_cand_218 p28_ref_218 := p28_link%
p28_when p28_ref_218 in p28_when p28_cand_218 in p28_export p28_cand_218 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_219 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_219 Nat.append_lt "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_219 in p28_when p28_cand_219 in p28_prove p28_forward_219 forbid Nat.append_lt : p28_imp% p28_ref_219 p28_cand_219 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_219 in p28_when p28_cand_219 in p28_prove p28_backward_219 forbid Nat.append_lt : p28_imp% p28_cand_219 p28_ref_219 := p28_link%
p28_when p28_ref_219 in p28_when p28_cand_219 in p28_export p28_cand_219 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_220 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_220 Nat.append_lt "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_220 in p28_when p28_cand_220 in p28_prove p28_forward_220 forbid Nat.append_lt : p28_imp% p28_ref_220 p28_cand_220 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_220 in p28_when p28_cand_220 in p28_prove p28_backward_220 forbid Nat.append_lt : p28_imp% p28_cand_220 p28_ref_220 := p28_link%
p28_when p28_ref_220 in p28_when p28_cand_220 in p28_export p28_cand_220 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_221 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_221 Nat.append_lt "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_221 in p28_when p28_cand_221 in p28_prove p28_forward_221 forbid Nat.append_lt : p28_imp% p28_ref_221 p28_cand_221 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_221 in p28_when p28_cand_221 in p28_prove p28_backward_221 forbid Nat.append_lt : p28_imp% p28_cand_221 p28_ref_221 := p28_link%
p28_when p28_ref_221 in p28_when p28_cand_221 in p28_export p28_cand_221 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_222 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_222 Nat.append_lt "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_222 in p28_when p28_cand_222 in p28_prove p28_forward_222 forbid Nat.append_lt : p28_imp% p28_ref_222 p28_cand_222 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_222 in p28_when p28_cand_222 in p28_prove p28_backward_222 forbid Nat.append_lt : p28_imp% p28_cand_222 p28_ref_222 := p28_link%
p28_when p28_ref_222 in p28_when p28_cand_222 in p28_export p28_cand_222 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_223 : Prop := p28_decl% Nat.append_lt
p28_variant p28_cand_223 Nat.append_lt "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_223 in p28_when p28_cand_223 in p28_prove p28_forward_223 forbid Nat.append_lt : p28_imp% p28_ref_223 p28_cand_223 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_223 in p28_when p28_cand_223 in p28_prove p28_backward_223 forbid Nat.append_lt : p28_imp% p28_cand_223 p28_ref_223 := p28_link%
p28_when p28_ref_223 in p28_when p28_cand_223 in p28_export p28_cand_223 Nat.append_lt "{\"docstring\": \"Note that the LHS is the expression used within `Std.BitVec.append`, hence the name. \", \"name\": \"Nat.append_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Bitwise.lean\", \"id\": \"control-28-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_224 : Prop := p28_decl% Nat.bitIndices_nodup
p28_prop p28_cand_224 "p28_same% Nat.bitIndices_nodup"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_224 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_224 p28_cand_224 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_224 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_224 p28_ref_224 := p28_link%
p28_when p28_ref_224 in p28_when p28_cand_224 in p28_export p28_cand_224 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_225 : Prop := p28_decl% Nat.bitIndices_nodup
p28_prop p28_cand_225 "p28_decl% Nat.bitIndices_sorted"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_225 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_225 p28_cand_225 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_225 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_225 p28_ref_225 := p28_link%
p28_when p28_ref_225 in p28_when p28_cand_225 in p28_export p28_cand_225 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_226 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_226 Nat.bitIndices_nodup "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_226 in p28_when p28_cand_226 in p28_prove p28_forward_226 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_226 p28_cand_226 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_226 in p28_when p28_cand_226 in p28_prove p28_backward_226 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_226 p28_ref_226 := p28_link%
p28_when p28_ref_226 in p28_when p28_cand_226 in p28_export p28_cand_226 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_227 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_227 Nat.bitIndices_nodup "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_227 in p28_when p28_cand_227 in p28_prove p28_forward_227 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_227 p28_cand_227 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_227 in p28_when p28_cand_227 in p28_prove p28_backward_227 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_227 p28_ref_227 := p28_link%
p28_when p28_ref_227 in p28_when p28_cand_227 in p28_export p28_cand_227 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_228 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_228 Nat.bitIndices_nodup "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_228 in p28_when p28_cand_228 in p28_prove p28_forward_228 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_228 p28_cand_228 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_228 in p28_when p28_cand_228 in p28_prove p28_backward_228 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_228 p28_ref_228 := p28_link%
p28_when p28_ref_228 in p28_when p28_cand_228 in p28_export p28_cand_228 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_229 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_229 Nat.bitIndices_nodup "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_229 in p28_when p28_cand_229 in p28_prove p28_forward_229 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_229 p28_cand_229 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_229 in p28_when p28_cand_229 in p28_prove p28_backward_229 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_229 p28_ref_229 := p28_link%
p28_when p28_ref_229 in p28_when p28_cand_229 in p28_export p28_cand_229 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_230 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_230 Nat.bitIndices_nodup "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_230 in p28_when p28_cand_230 in p28_prove p28_forward_230 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_230 p28_cand_230 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_230 in p28_when p28_cand_230 in p28_prove p28_backward_230 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_230 p28_ref_230 := p28_link%
p28_when p28_ref_230 in p28_when p28_cand_230 in p28_export p28_cand_230 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_231 : Prop := p28_decl% Nat.bitIndices_nodup
p28_variant p28_cand_231 Nat.bitIndices_nodup "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_231 in p28_when p28_cand_231 in p28_prove p28_forward_231 forbid Nat.bitIndices_nodup : p28_imp% p28_ref_231 p28_cand_231 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_231 in p28_when p28_cand_231 in p28_prove p28_backward_231 forbid Nat.bitIndices_nodup : p28_imp% p28_cand_231 p28_ref_231 := p28_link%
p28_when p28_ref_231 in p28_when p28_cand_231 in p28_export p28_cand_231 Nat.bitIndices_nodup "{\"docstring\": \"The list of bit positions set in a natural number contains no repetitions.\", \"name\": \"Nat.bitIndices_nodup\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-29-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_232 : Prop := p28_decl% Nat.bitIndices_sorted
p28_prop p28_cand_232 "p28_same% Nat.bitIndices_sorted"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_232 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_232 p28_cand_232 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_232 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_232 p28_ref_232 := p28_link%
p28_when p28_ref_232 in p28_when p28_cand_232 in p28_export p28_cand_232 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_233 : Prop := p28_decl% Nat.bitIndices_sorted
p28_prop p28_cand_233 "p28_decl% Nat.bitIndices_nodup"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_233 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_233 p28_cand_233 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_233 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_233 p28_ref_233 := p28_link%
p28_when p28_ref_233 in p28_when p28_cand_233 in p28_export p28_cand_233 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_234 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_234 Nat.bitIndices_sorted "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_234 in p28_when p28_cand_234 in p28_prove p28_forward_234 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_234 p28_cand_234 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_234 in p28_when p28_cand_234 in p28_prove p28_backward_234 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_234 p28_ref_234 := p28_link%
p28_when p28_ref_234 in p28_when p28_cand_234 in p28_export p28_cand_234 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_235 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_235 Nat.bitIndices_sorted "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_235 in p28_when p28_cand_235 in p28_prove p28_forward_235 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_235 p28_cand_235 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_235 in p28_when p28_cand_235 in p28_prove p28_backward_235 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_235 p28_ref_235 := p28_link%
p28_when p28_ref_235 in p28_when p28_cand_235 in p28_export p28_cand_235 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_236 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_236 Nat.bitIndices_sorted "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_236 in p28_when p28_cand_236 in p28_prove p28_forward_236 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_236 p28_cand_236 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_236 in p28_when p28_cand_236 in p28_prove p28_backward_236 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_236 p28_ref_236 := p28_link%
p28_when p28_ref_236 in p28_when p28_cand_236 in p28_export p28_cand_236 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_237 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_237 Nat.bitIndices_sorted "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_237 in p28_when p28_cand_237 in p28_prove p28_forward_237 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_237 p28_cand_237 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_237 in p28_when p28_cand_237 in p28_prove p28_backward_237 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_237 p28_ref_237 := p28_link%
p28_when p28_ref_237 in p28_when p28_cand_237 in p28_export p28_cand_237 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_238 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_238 Nat.bitIndices_sorted "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_238 in p28_when p28_cand_238 in p28_prove p28_forward_238 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_238 p28_cand_238 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_238 in p28_when p28_cand_238 in p28_prove p28_backward_238 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_238 p28_ref_238 := p28_link%
p28_when p28_ref_238 in p28_when p28_cand_238 in p28_export p28_cand_238 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_239 : Prop := p28_decl% Nat.bitIndices_sorted
p28_variant p28_cand_239 Nat.bitIndices_sorted "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_239 in p28_when p28_cand_239 in p28_prove p28_forward_239 forbid Nat.bitIndices_sorted : p28_imp% p28_ref_239 p28_cand_239 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_239 in p28_when p28_cand_239 in p28_prove p28_backward_239 forbid Nat.bitIndices_sorted : p28_imp% p28_cand_239 p28_ref_239 := p28_link%
p28_when p28_ref_239 in p28_when p28_cand_239 in p28_export p28_cand_239 Nat.bitIndices_sorted "{\"docstring\": \"The list of bit positions set in a natural number is strictly increasing.\", \"name\": \"Nat.bitIndices_sorted\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/BitIndices.lean\", \"id\": \"control-30-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace List
abbrev p28_ref_240 : Prop := p28_decl% List.append_left_injective
p28_prop p28_cand_240 "p28_same% List.append_left_injective"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_240 forbid List.append_left_injective : p28_imp% p28_ref_240 p28_cand_240 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_240 forbid List.append_left_injective : p28_imp% p28_cand_240 p28_ref_240 := p28_link%
p28_when p28_ref_240 in p28_when p28_cand_240 in p28_export p28_cand_240 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-same\", \"label\": \"same\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_241 : Prop := p28_decl% List.append_left_injective
p28_prop p28_cand_241 "p28_decl% List.append_subset_of_subset_of_subset"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_241 forbid List.append_left_injective : p28_imp% p28_ref_241 p28_cand_241 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_241 forbid List.append_left_injective : p28_imp% p28_cand_241 p28_ref_241 := p28_link%
p28_when p28_ref_241 in p28_when p28_cand_241 in p28_export p28_cand_241 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-other_true\", \"label\": \"other_true\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_242 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_242 List.append_left_injective "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_242 in p28_when p28_cand_242 in p28_prove p28_forward_242 forbid List.append_left_injective : p28_imp% p28_ref_242 p28_cand_242 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_242 in p28_when p28_cand_242 in p28_prove p28_backward_242 forbid List.append_left_injective : p28_imp% p28_cand_242 p28_ref_242 := p28_link%
p28_when p28_ref_242 in p28_when p28_cand_242 in p28_export p28_cand_242 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_243 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_243 List.append_left_injective "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_243 in p28_when p28_cand_243 in p28_prove p28_forward_243 forbid List.append_left_injective : p28_imp% p28_ref_243 p28_cand_243 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_243 in p28_when p28_cand_243 in p28_prove p28_backward_243 forbid List.append_left_injective : p28_imp% p28_cand_243 p28_ref_243 := p28_link%
p28_when p28_ref_243 in p28_when p28_cand_243 in p28_export p28_cand_243 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_244 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_244 List.append_left_injective "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_244 in p28_when p28_cand_244 in p28_prove p28_forward_244 forbid List.append_left_injective : p28_imp% p28_ref_244 p28_cand_244 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_244 in p28_when p28_cand_244 in p28_prove p28_backward_244 forbid List.append_left_injective : p28_imp% p28_cand_244 p28_ref_244 := p28_link%
p28_when p28_ref_244 in p28_when p28_cand_244 in p28_export p28_cand_244 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_245 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_245 List.append_left_injective "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_245 in p28_when p28_cand_245 in p28_prove p28_forward_245 forbid List.append_left_injective : p28_imp% p28_ref_245 p28_cand_245 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_245 in p28_when p28_cand_245 in p28_prove p28_backward_245 forbid List.append_left_injective : p28_imp% p28_cand_245 p28_ref_245 := p28_link%
p28_when p28_ref_245 in p28_when p28_cand_245 in p28_export p28_cand_245 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_246 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_246 List.append_left_injective "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_246 in p28_when p28_cand_246 in p28_prove p28_forward_246 forbid List.append_left_injective : p28_imp% p28_ref_246 p28_cand_246 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_246 in p28_when p28_cand_246 in p28_prove p28_backward_246 forbid List.append_left_injective : p28_imp% p28_cand_246 p28_ref_246 := p28_link%
p28_when p28_ref_246 in p28_when p28_cand_246 in p28_export p28_cand_246 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_247 : Prop := p28_decl% List.append_left_injective
p28_variant p28_cand_247 List.append_left_injective "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_247 in p28_when p28_cand_247 in p28_prove p28_forward_247 forbid List.append_left_injective : p28_imp% p28_ref_247 p28_cand_247 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_247 in p28_when p28_cand_247 in p28_prove p28_backward_247 forbid List.append_left_injective : p28_imp% p28_cand_247 p28_ref_247 := p28_link%
p28_when p28_ref_247 in p28_when p28_cand_247 in p28_export p28_cand_247 List.append_left_injective "{\"docstring\": \"Appending the same fixed list to the front of a list is an injective operation.\", \"name\": \"List.append_left_injective\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-31-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_248 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_prop p28_cand_248 "p28_same% List.append_subset_of_subset_of_subset"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_248 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_248 p28_cand_248 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_248 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_248 p28_ref_248 := p28_link%
p28_when p28_ref_248 in p28_when p28_cand_248 in p28_export p28_cand_248 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-same\", \"label\": \"same\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_249 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_prop p28_cand_249 "p28_decl% List.append_left_injective"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_249 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_249 p28_cand_249 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_249 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_249 p28_ref_249 := p28_link%
p28_when p28_ref_249 in p28_when p28_cand_249 in p28_export p28_cand_249 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-other_true\", \"label\": \"other_true\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_250 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_250 List.append_subset_of_subset_of_subset "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_250 in p28_when p28_cand_250 in p28_prove p28_forward_250 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_250 p28_cand_250 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_250 in p28_when p28_cand_250 in p28_prove p28_backward_250 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_250 p28_ref_250 := p28_link%
p28_when p28_ref_250 in p28_when p28_cand_250 in p28_export p28_cand_250 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_251 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_251 List.append_subset_of_subset_of_subset "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_251 in p28_when p28_cand_251 in p28_prove p28_forward_251 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_251 p28_cand_251 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_251 in p28_when p28_cand_251 in p28_prove p28_backward_251 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_251 p28_ref_251 := p28_link%
p28_when p28_ref_251 in p28_when p28_cand_251 in p28_export p28_cand_251 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_252 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_252 List.append_subset_of_subset_of_subset "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_252 in p28_when p28_cand_252 in p28_prove p28_forward_252 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_252 p28_cand_252 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_252 in p28_when p28_cand_252 in p28_prove p28_backward_252 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_252 p28_ref_252 := p28_link%
p28_when p28_ref_252 in p28_when p28_cand_252 in p28_export p28_cand_252 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_253 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_253 List.append_subset_of_subset_of_subset "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_253 in p28_when p28_cand_253 in p28_prove p28_forward_253 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_253 p28_cand_253 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_253 in p28_when p28_cand_253 in p28_prove p28_backward_253 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_253 p28_ref_253 := p28_link%
p28_when p28_ref_253 in p28_when p28_cand_253 in p28_export p28_cand_253 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_254 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_254 List.append_subset_of_subset_of_subset "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_254 in p28_when p28_cand_254 in p28_prove p28_forward_254 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_254 p28_cand_254 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_254 in p28_when p28_cand_254 in p28_prove p28_backward_254 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_254 p28_ref_254 := p28_link%
p28_when p28_ref_254 in p28_when p28_cand_254 in p28_export p28_cand_254 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end List
end
noncomputable section
namespace List
abbrev p28_ref_255 : Prop := p28_decl% List.append_subset_of_subset_of_subset
p28_variant p28_cand_255 List.append_subset_of_subset_of_subset "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_255 in p28_when p28_cand_255 in p28_prove p28_forward_255 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_ref_255 p28_cand_255 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_255 in p28_when p28_cand_255 in p28_prove p28_backward_255 forbid List.append_subset_of_subset_of_subset : p28_imp% p28_cand_255 p28_ref_255 := p28_link%
p28_when p28_ref_255 in p28_when p28_cand_255 in p28_export p28_cand_255 List.append_subset_of_subset_of_subset "{\"docstring\": \"If each of two lists is contained in a third list, their concatenation is also contained in that list.\", \"name\": \"List.append_subset_of_subset_of_subset\", \"namespace\": \"List\", \"file\": \"Mathlib/Data/List/Basic.lean\", \"id\": \"control-32-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end List
end
noncomputable section
namespace Nat
abbrev p28_ref_256 : Prop := p28_decl% Nat.factorial_lt
p28_prop p28_cand_256 "p28_same% Nat.factorial_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_256 forbid Nat.factorial_lt : p28_imp% p28_ref_256 p28_cand_256 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_256 forbid Nat.factorial_lt : p28_imp% p28_cand_256 p28_ref_256 := p28_link%
p28_when p28_ref_256 in p28_when p28_cand_256 in p28_export p28_cand_256 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_257 : Prop := p28_decl% Nat.factorial_lt
p28_prop p28_cand_257 "p28_decl% Nat.factorial_eq_one"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_257 forbid Nat.factorial_lt : p28_imp% p28_ref_257 p28_cand_257 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_257 forbid Nat.factorial_lt : p28_imp% p28_cand_257 p28_ref_257 := p28_link%
p28_when p28_ref_257 in p28_when p28_cand_257 in p28_export p28_cand_257 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_258 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_258 Nat.factorial_lt "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_258 in p28_when p28_cand_258 in p28_prove p28_forward_258 forbid Nat.factorial_lt : p28_imp% p28_ref_258 p28_cand_258 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_258 in p28_when p28_cand_258 in p28_prove p28_backward_258 forbid Nat.factorial_lt : p28_imp% p28_cand_258 p28_ref_258 := p28_link%
p28_when p28_ref_258 in p28_when p28_cand_258 in p28_export p28_cand_258 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_259 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_259 Nat.factorial_lt "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_259 in p28_when p28_cand_259 in p28_prove p28_forward_259 forbid Nat.factorial_lt : p28_imp% p28_ref_259 p28_cand_259 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_259 in p28_when p28_cand_259 in p28_prove p28_backward_259 forbid Nat.factorial_lt : p28_imp% p28_cand_259 p28_ref_259 := p28_link%
p28_when p28_ref_259 in p28_when p28_cand_259 in p28_export p28_cand_259 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_260 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_260 Nat.factorial_lt "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_260 in p28_when p28_cand_260 in p28_prove p28_forward_260 forbid Nat.factorial_lt : p28_imp% p28_ref_260 p28_cand_260 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_260 in p28_when p28_cand_260 in p28_prove p28_backward_260 forbid Nat.factorial_lt : p28_imp% p28_cand_260 p28_ref_260 := p28_link%
p28_when p28_ref_260 in p28_when p28_cand_260 in p28_export p28_cand_260 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_261 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_261 Nat.factorial_lt "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_261 in p28_when p28_cand_261 in p28_prove p28_forward_261 forbid Nat.factorial_lt : p28_imp% p28_ref_261 p28_cand_261 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_261 in p28_when p28_cand_261 in p28_prove p28_backward_261 forbid Nat.factorial_lt : p28_imp% p28_cand_261 p28_ref_261 := p28_link%
p28_when p28_ref_261 in p28_when p28_cand_261 in p28_export p28_cand_261 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_262 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_262 Nat.factorial_lt "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_262 in p28_when p28_cand_262 in p28_prove p28_forward_262 forbid Nat.factorial_lt : p28_imp% p28_ref_262 p28_cand_262 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_262 in p28_when p28_cand_262 in p28_prove p28_backward_262 forbid Nat.factorial_lt : p28_imp% p28_cand_262 p28_ref_262 := p28_link%
p28_when p28_ref_262 in p28_when p28_cand_262 in p28_export p28_cand_262 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_263 : Prop := p28_decl% Nat.factorial_lt
p28_variant p28_cand_263 Nat.factorial_lt "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_263 in p28_when p28_cand_263 in p28_prove p28_forward_263 forbid Nat.factorial_lt : p28_imp% p28_ref_263 p28_cand_263 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_263 in p28_when p28_cand_263 in p28_prove p28_backward_263 forbid Nat.factorial_lt : p28_imp% p28_cand_263 p28_ref_263 := p28_link%
p28_when p28_ref_263 in p28_when p28_cand_263 in p28_export p28_cand_263 Nat.factorial_lt "{\"docstring\": \"For positive n, n! is less than m! exactly when n is less than m.\", \"name\": \"Nat.factorial_lt\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-33-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_264 : Prop := p28_decl% Nat.factorial_eq_one
p28_prop p28_cand_264 "p28_same% Nat.factorial_eq_one"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_264 forbid Nat.factorial_eq_one : p28_imp% p28_ref_264 p28_cand_264 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_264 forbid Nat.factorial_eq_one : p28_imp% p28_cand_264 p28_ref_264 := p28_link%
p28_when p28_ref_264 in p28_when p28_cand_264 in p28_export p28_cand_264 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-same\", \"label\": \"same\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_265 : Prop := p28_decl% Nat.factorial_eq_one
p28_prop p28_cand_265 "p28_decl% Nat.factorial_lt"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_265 forbid Nat.factorial_eq_one : p28_imp% p28_ref_265 p28_cand_265 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_265 forbid Nat.factorial_eq_one : p28_imp% p28_cand_265 p28_ref_265 := p28_link%
p28_when p28_ref_265 in p28_when p28_cand_265 in p28_export p28_cand_265 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-other_true\", \"label\": \"other_true\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_266 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_266 Nat.factorial_eq_one "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_266 in p28_when p28_cand_266 in p28_prove p28_forward_266 forbid Nat.factorial_eq_one : p28_imp% p28_ref_266 p28_cand_266 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_266 in p28_when p28_cand_266 in p28_prove p28_backward_266 forbid Nat.factorial_eq_one : p28_imp% p28_cand_266 p28_ref_266 := p28_link%
p28_when p28_ref_266 in p28_when p28_cand_266 in p28_export p28_cand_266 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_267 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_267 Nat.factorial_eq_one "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_267 in p28_when p28_cand_267 in p28_prove p28_forward_267 forbid Nat.factorial_eq_one : p28_imp% p28_ref_267 p28_cand_267 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_267 in p28_when p28_cand_267 in p28_prove p28_backward_267 forbid Nat.factorial_eq_one : p28_imp% p28_cand_267 p28_ref_267 := p28_link%
p28_when p28_ref_267 in p28_when p28_cand_267 in p28_export p28_cand_267 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_268 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_268 Nat.factorial_eq_one "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_268 in p28_when p28_cand_268 in p28_prove p28_forward_268 forbid Nat.factorial_eq_one : p28_imp% p28_ref_268 p28_cand_268 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_268 in p28_when p28_cand_268 in p28_prove p28_backward_268 forbid Nat.factorial_eq_one : p28_imp% p28_cand_268 p28_ref_268 := p28_link%
p28_when p28_ref_268 in p28_when p28_cand_268 in p28_export p28_cand_268 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_269 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_269 Nat.factorial_eq_one "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_269 in p28_when p28_cand_269 in p28_prove p28_forward_269 forbid Nat.factorial_eq_one : p28_imp% p28_ref_269 p28_cand_269 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_269 in p28_when p28_cand_269 in p28_prove p28_backward_269 forbid Nat.factorial_eq_one : p28_imp% p28_cand_269 p28_ref_269 := p28_link%
p28_when p28_ref_269 in p28_when p28_cand_269 in p28_export p28_cand_269 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_270 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_270 Nat.factorial_eq_one "iff_to_imp"
set_option maxHeartbeats 80000 in
p28_when p28_ref_270 in p28_when p28_cand_270 in p28_prove p28_forward_270 forbid Nat.factorial_eq_one : p28_imp% p28_ref_270 p28_cand_270 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_270 in p28_when p28_cand_270 in p28_prove p28_backward_270 forbid Nat.factorial_eq_one : p28_imp% p28_cand_270 p28_ref_270 := p28_link%
p28_when p28_ref_270 in p28_when p28_cand_270 in p28_export p28_cand_270 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-iff_to_imp\", \"label\": \"corrupt\", \"kind\": \"iff_to_imp\"}"
end Nat
end
noncomputable section
namespace Nat
abbrev p28_ref_271 : Prop := p28_decl% Nat.factorial_eq_one
p28_variant p28_cand_271 Nat.factorial_eq_one "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_271 in p28_when p28_cand_271 in p28_prove p28_forward_271 forbid Nat.factorial_eq_one : p28_imp% p28_ref_271 p28_cand_271 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_271 in p28_when p28_cand_271 in p28_prove p28_backward_271 forbid Nat.factorial_eq_one : p28_imp% p28_cand_271 p28_ref_271 := p28_link%
p28_when p28_ref_271 in p28_when p28_cand_271 in p28_export p28_cand_271 Nat.factorial_eq_one "{\"docstring\": \"A natural number has factorial one exactly when it is at most one.\", \"name\": \"Nat.factorial_eq_one\", \"namespace\": \"Nat\", \"file\": \"Mathlib/Data/Nat/Factorial/Basic.lean\", \"id\": \"control-34-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end Nat
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_272 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_272 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_272 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_272 p28_cand_272 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_272 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_272 p28_ref_272 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_273 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_273 "∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up])\n    (i j : Fin 4) (hij : i ≠ j) (hb : b i = b j), ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_273 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_273 p28_cand_273 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_273 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_273 p28_ref_273 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_274 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_274 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_274 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_274 p28_cand_274 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_274 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_274 p28_ref_274 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_275 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_275 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_275 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_275 p28_cand_275 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_275 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_275 p28_ref_275 := p28_link%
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
abbrev p28_ref_276 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_276 "∀ (v : StandardModel.HiggsVec), v ≠ 0 ↔\n      (let M := !![v.ofLp 1 / ↑‖v‖, -v.ofLp 0 / ↑‖v‖; (starRingEnd ((fun x => ℂ) 0)) (v.ofLp 0) / ↑‖v‖, (starRingEnd ((fun x => ℂ) 1)) (v.ofLp 1) / ↑‖v‖];\n      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_276 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_276 p28_cand_276 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_276 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_276 p28_ref_276 := p28_link%
end StandardModel.HiggsVec
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_277 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_277 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_277 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_277 p28_cand_277 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_277 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_277 p28_ref_277 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_278 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_278 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_278 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_278 p28_cand_278 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_278 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_278 p28_ref_278 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_279 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_279 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_279 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_279 p28_cand_279 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_279 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_279 p28_ref_279 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_280 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_280 "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\n    (hoddshift : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep (Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) (PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S'), S'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_280 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_280 p28_cand_280 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_280 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_280 p28_ref_280 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace Space
abbrev p28_ref_281 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_281 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_281 forbid Space.deriv_dual : p28_imp% p28_ref_281 p28_cand_281 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_281 forbid Space.deriv_dual : p28_imp% p28_cand_281 p28_ref_281 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_282 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_282 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_282 forbid Space.deriv_dual : p28_imp% p28_ref_282 p28_cand_282 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_282 forbid Space.deriv_dual : p28_imp% p28_cand_282 p28_ref_282 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_283 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_283 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_283 forbid Space.deriv_dual : p28_imp% p28_ref_283 p28_cand_283 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_283 forbid Space.deriv_dual : p28_imp% p28_cand_283 p28_ref_283 := p28_link%
end Space
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_284 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_284 "∀ {u : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u), ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_284 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_284 p28_cand_284 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_284 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_284 p28_ref_284 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_285 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_285 "Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_285 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_285 p28_cand_285 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_285 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_285 p28_ref_285 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_286 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_286 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 2 ^ 4"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_286 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_286 p28_cand_286 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_286 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_286 p28_ref_286 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_287 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_287 "∀ {d : ℕ} {u v : Lorentz.Vector d}\n    (hd : d > 0) (hu : Lorentz.Vector.causallyFollows 0 u)\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_287 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_287 p28_cand_287 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_287 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_287 p28_ref_287 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_288 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_288 "∀ {u v : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u)\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_288 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_288 p28_cand_288 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_288 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_288 p28_ref_288 := p28_link%
end Lorentz.Vector
end
run_cmd Lean.logInfo "P28_BATCH_COMPLETE"
