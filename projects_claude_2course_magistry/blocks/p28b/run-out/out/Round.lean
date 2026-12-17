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
p28_variant p28_cand_1 leviCivitaSymbol_eq_zero_of_eq "drop_premise"
set_option maxHeartbeats 80000 in
p28_when p28_ref_1 in p28_when p28_cand_1 in p28_prove p28_forward_1 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_1 p28_cand_1 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_1 in p28_when p28_cand_1 in p28_prove p28_backward_1 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_1 p28_ref_1 := p28_link%
p28_when p28_ref_1 in p28_when p28_cand_1 in p28_export p28_cand_1 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-corrupt-drop_premise\", \"label\": \"corrupt\", \"kind\": \"drop_premise\"}"
end
noncomputable section
abbrev p28_ref_2 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_2 "p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_2 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_2 p28_cand_2 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_2 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_2 p28_ref_2 := p28_link%
p28_when p28_ref_2 in p28_when p28_cand_2 in p28_export p28_cand_2 leviCivitaSymbol_eq_zero_of_eq "{\"docstring\": \"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.\", \"name\": \"leviCivitaSymbol_eq_zero_of_eq\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-01-other_true\", \"label\": \"other_true\"}"
end
noncomputable section
abbrev p28_ref_3 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_3 "p28_same% leviCivitaSymbol_eq_prod_prod_Ioi"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_3 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_3 p28_cand_3 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_3 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_3 p28_ref_3 := p28_link%
p28_when p28_ref_3 in p28_when p28_cand_3 in p28_export p28_cand_3 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-same\", \"label\": \"same\"}"
end
noncomputable section
abbrev p28_ref_4 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_variant p28_cand_4 leviCivitaSymbol_eq_prod_prod_Ioi "change_numeral"
set_option maxHeartbeats 80000 in
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_prove p28_forward_4 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_4 p28_cand_4 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_prove p28_backward_4 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_4 p28_ref_4 := p28_link%
p28_when p28_ref_4 in p28_when p28_cand_4 in p28_export p28_cand_4 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-corrupt-change_numeral\", \"label\": \"corrupt\", \"kind\": \"change_numeral\"}"
end
noncomputable section
abbrev p28_ref_5 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_5 "p28_decl% leviCivitaSymbol_eq_zero_of_eq"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_5 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_5 p28_cand_5 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_5 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_5 p28_ref_5 := p28_link%
p28_when p28_ref_5 in p28_when p28_cand_5 in p28_export p28_cand_5 leviCivitaSymbol_eq_prod_prod_Ioi "{\"docstring\": \"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.\", \"name\": \"leviCivitaSymbol_eq_prod_prod_Ioi\", \"namespace\": \"\", \"file\": \"Physlib/Mathematics/LeviCivita/Basic.lean\", \"id\": \"control-02-other_true\", \"label\": \"other_true\"}"
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_6 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_6 "p28_same% ClassicalMechanics.poissonBracket_const_mul_right"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_6 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_6 p28_cand_6 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_6 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_6 p28_ref_6 := p28_link%
p28_when p28_ref_6 in p28_when p28_cand_6 in p28_export p28_cand_6 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-same\", \"label\": \"same\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_7 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_variant p28_cand_7 ClassicalMechanics.poissonBracket_const_mul_right "negate_conclusion"
set_option maxHeartbeats 80000 in
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_prove p28_forward_7 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_7 p28_cand_7 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_prove p28_backward_7 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_7 p28_ref_7 := p28_link%
p28_when p28_ref_7 in p28_when p28_cand_7 in p28_export p28_cand_7 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-corrupt-negate_conclusion\", \"label\": \"corrupt\", \"kind\": \"negate_conclusion\"}"
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
abbrev p28_ref_8 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_8 "p28_decl% Space.deriv_dual"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_8 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_8 p28_cand_8 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_8 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_8 p28_ref_8 := p28_link%
p28_when p28_ref_8 in p28_when p28_cand_8 in p28_export p28_cand_8 ClassicalMechanics.poissonBracket_const_mul_right "{\"docstring\": \"The Poisson bracket is homogeneous of degree one in its second argument.\", \"name\": \"ClassicalMechanics.poissonBracket_const_mul_right\", \"namespace\": \"ClassicalMechanics\", \"file\": \"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean\", \"id\": \"control-05-other_true\", \"label\": \"other_true\"}"
end ClassicalMechanics
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_9 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_9 "p28_same% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_9 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_9 p28_cand_9 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_9 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_9 p28_ref_9 := p28_link%
p28_when p28_ref_9 in p28_when p28_cand_9 in p28_export p28_cand_9 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-same\", \"label\": \"same\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_10 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_variant p28_cand_10 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "strictness"
set_option maxHeartbeats 80000 in
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_prove p28_forward_10 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_10 p28_cand_10 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_prove p28_backward_10 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_10 p28_ref_10 := p28_link%
p28_when p28_ref_10 in p28_when p28_cand_10 in p28_export p28_cand_10 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-corrupt-strictness\", \"label\": \"corrupt\", \"kind\": \"strictness\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_11 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_11 "p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_11 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_11 p28_cand_11 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_11 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_11 p28_ref_11 := p28_link%
p28_when p28_ref_11 in p28_when p28_cand_11 in p28_export p28_cand_11 FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics "{\"docstring\": \"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.\", \"name\": \"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics\", \"namespace\": \"FTheory.SU5.FluxesTen\", \"file\": \"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean\", \"id\": \"control-11-other_true\", \"label\": \"other_true\"}"
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_12 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_12 "p28_same% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_12 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_12 p28_cand_12 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_12 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_12 p28_ref_12 := p28_link%
p28_when p28_ref_12 in p28_when p28_cand_12 in p28_export p28_cand_12 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-same\", \"label\": \"same\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_13 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_variant p28_cand_13 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "swap_inequality"
set_option maxHeartbeats 80000 in
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_prove p28_forward_13 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_13 p28_cand_13 := p28_link%
set_option maxHeartbeats 80000 in
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_prove p28_backward_13 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_13 p28_ref_13 := p28_link%
p28_when p28_ref_13 in p28_when p28_cand_13 in p28_export p28_cand_13 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-corrupt-swap_inequality\", \"label\": \"corrupt\", \"kind\": \"swap_inequality\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
abbrev p28_ref_14 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_14 "p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_14 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_14 p28_cand_14 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_14 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_14 p28_ref_14 := p28_link%
p28_when p28_ref_14 in p28_when p28_cand_14 in p28_export p28_cand_14 QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth "{\"docstring\": \"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.\", \"name\": \"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth\", \"namespace\": \"QuantumMechanics.SpaceDHilbertSpace\", \"file\": \"Physlib/QuantumMechanics/Operators/Multiplication.lean\", \"id\": \"control-12-other_true\", \"label\": \"other_true\"}"
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_15 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_15 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_15 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_15 p28_cand_15 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_15 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_15 p28_ref_15 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_16 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_16 "∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up])\n    (i j : Fin 4) (hij : i ≠ j) (hb : b i = b j), ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_16 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_16 p28_cand_16 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_16 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_16 p28_ref_16 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_17 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_17 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_17 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_17 p28_cand_17 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_17 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_17 p28_ref_17 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_18 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_18 "∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_18 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_18 p28_cand_18 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_18 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_18 p28_ref_18 := p28_link%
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
abbrev p28_ref_19 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_19 "∀ (v : StandardModel.HiggsVec), v ≠ 0 ↔\n      (let M := !![v.ofLp 1 / ↑‖v‖, -v.ofLp 0 / ↑‖v‖; (starRingEnd ((fun x => ℂ) 0)) (v.ofLp 0) / ↑‖v‖, (starRingEnd ((fun x => ℂ) 1)) (v.ofLp 1) / ↑‖v‖];\n      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_19 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_19 p28_cand_19 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_19 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_19 p28_ref_19 := p28_link%
end StandardModel.HiggsVec
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_20 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_20 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_20 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_20 p28_cand_20 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_20 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_20 p28_ref_20 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_21 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_21 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_21 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_21 p28_cand_21 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_21 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_21 p28_ref_21 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_22 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_22 "∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' q) p)\n    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n    c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_22 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_22 p28_cand_22 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_22 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_22 p28_ref_22 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_23 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_23 "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\n    (hoddshift : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep (Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) (PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S'), S'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_23 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_23 p28_cand_23 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_23 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_23 p28_ref_23 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace Space
abbrev p28_ref_24 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_24 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_24 forbid Space.deriv_dual : p28_imp% p28_ref_24 p28_cand_24 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_24 forbid Space.deriv_dual : p28_imp% p28_cand_24 p28_ref_24 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_25 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_25 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_25 forbid Space.deriv_dual : p28_imp% p28_ref_25 p28_cand_25 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_25 forbid Space.deriv_dual : p28_imp% p28_cand_25 p28_ref_25 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_26 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_26 "∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_26 forbid Space.deriv_dual : p28_imp% p28_ref_26 p28_cand_26 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_26 forbid Space.deriv_dual : p28_imp% p28_cand_26 p28_ref_26 := p28_link%
end Space
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_27 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_27 "∀ {u : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u), ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_27 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_27 p28_cand_27 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_27 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_27 p28_ref_27 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_28 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_28 "Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_28 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_28 p28_cand_28 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_28 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_28 p28_ref_28 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_29 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_29 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 2 ^ 4"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_29 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_29 p28_cand_29 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_29 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_29 p28_ref_29 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_30 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_30 "∀ {d : ℕ} {u v : Lorentz.Vector d}\n    (hd : d > 0) (hu : Lorentz.Vector.causallyFollows 0 u)\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_30 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_30 p28_cand_30 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_30 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_30 p28_ref_30 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_31 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_31 "∀ {u v : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u)\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_31 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_31 p28_cand_31 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_31 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_31 p28_ref_31 := p28_link%
end Lorentz.Vector
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_32 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_32 "∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = Matrix.det fun i j => ↑δ[g i,j]"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_32 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_32 p28_cand_32 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_32 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_32 p28_ref_32 := p28_link%
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_33 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_33 "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\n    (h : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep (Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) (PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S'), S'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_33 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_33 p28_cand_33 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_33 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_33 p28_ref_33 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_34 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_34 "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols}\n    (j : Fin n) (hS : S.val = S'.val) (hS' : S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\n      S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j) = S'.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\n      S'.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)), S'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\n      S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n      (PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_34 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_34 p28_cand_34 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_34 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_34 p28_ref_34 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_35 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_35 "Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = ((2 : ℝ) ^ 4)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_35 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_35 p28_cand_35 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_35 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_35 p28_ref_35 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_36 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_36 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = ((2 : ℝ) ^ 4)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_36 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_36 p28_cand_36 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_36 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_36 p28_ref_36 := p28_link%
end spaceTime.γ
end
run_cmd Lean.logInfo "P28_BATCH_COMPLETE"
