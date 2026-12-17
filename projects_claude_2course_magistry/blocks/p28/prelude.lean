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
