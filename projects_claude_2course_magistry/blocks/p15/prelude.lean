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
