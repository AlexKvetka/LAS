import Lean

open Lean Meta Elab Command

elab "#p50_binders " id:ident : command => liftTermElabM do
  let info ← getConstInfo id.getId
  forallTelescope info.type fun args body => do
    let decls ← args.mapM fun arg => arg.fvarId!.getDecl
    let props ← decls.mapM fun decl => isProp decl.type
    let forbidden := ((decls.zip props).filterMap fun (d, prop) =>
      if prop then some d.type else none).push body
    let mut blocked : Array FVarId := #[]
    let mut declarations : Array String := #[]
    let mut omitted := 0
    for (decl, prop) in decls.zip props do
      let type := decl.type
      let leaks := (type.find? fun e => forbidden.contains e ||
        e.isConstOf id.getId || (e.isFVar && blocked.contains e.fvarId!)).isSome
      if prop || leaks then
        blocked := blocked.push decl.fvarId
        if !prop then omitted := omitted + 1
      else
        let (left, right) := match decl.binderInfo with
          | .default => ("(", ")")
          | .implicit => ("{", "}")
          | .strictImplicit => ("⦃", "⦄")
          | .instImplicit => ("[", "]")
        let n := decl.userName.eraseMacroScopes
        let name := if n.isAnonymous then "_" else n.toString
        declarations := declarations.push s!"{left}{name} : {← ppExpr type}{right}"
    let withheld ← forbidden.mapM fun type => return (← ppExpr type).pretty
    let payload := Json.mkObj [
      ("name", toJson id.getId.toString), ("vars", toJson declarations),
      ("withheld", toJson withheld), ("premises", toJson (props.count true)),
      ("omitted", toJson omitted)]
    logInfo m!"P50_BINDERS {payload.compress}"
