import Lean

open Lean Meta Elab Command

private def declarationModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => Name.anonymous

/-- Only traverse Physlib expressions from permitted modules. Imported mathlib
    constants precede Physlib. Any other Physlib module is an unknown boundary. -/
private partial def inspectDeps (env : Environment) (allowed targets : NameSet)
    (todo : List Name) (seen : NameSet := {}) : String := Id.run do
  match todo with
  | [] => return "ok"
  | n :: rest =>
    if seen.contains n then return inspectDeps env allowed targets rest seen
    if targets.contains n then return "reference_dependency"
    let seen := seen.insert n
    let m := declarationModule env n
    if m.getRoot != `Physlib then return inspectDeps env allowed targets rest seen
    if !allowed.contains m then return "unresolved_physlib_boundary"
    let some ci := env.find? n | return "unresolved_constant"
    return inspectDeps env allowed targets (ci.getUsedConstantsAsSet.toList ++ rest) seen

elab "#e1audit " modules:str " targets " ts:str " objects " objs:str : command => liftTermElabM do
  let env ← getEnv
  let names := fun (s : String) => (s.splitOn " ").map String.toName
  let targets := names ts.getString
  let allowed := NameSet.ofList (names modules.getString)
  for n in targets do
    if let some ci := env.find? n then
      logInfo m!"E1_TARGET {(Json.arr #[toJson n.toString, toJson (declarationModule env n).toString, toJson (ci.type.getUsedConstants.map Name.toString)]).compress}"
    let aliases := getRevAliases env n
    logInfo m!"E1_ALIAS {(toJson (n.toString, aliases.map Name.toString)).compress}"
  for n in names objs.getString do
    let ci ← getConstInfo n
    let mut reason := inspectDeps env allowed (NameSet.ofList targets) [n]
    if ← isInstance n then reason := "instance"
    if ← isProp ci.type then reason := "proof_type"
    if reason == "ok" then
      forallTelescope ci.type fun xs body => do
        if body.isProp then
          let c := mkConst n (ci.levelParams.map Level.param)
          let claim ← mkForallFVars xs (mkAppN c xs)
          for target in targets do
            if let some ref := env.find? target then
              if ← withNewMCtxDepth <| withTransparency .all <| isDefEq claim ref.type then
                throwError "Predicate reproduces reference: {n} = {target}"
    let predicate ← forallTelescope ci.type fun _ body => pure body.isProp
    if predicate && targets.any (fun t => (env.find? t).isNone) then
      reason := "predicate_needs_all_references"
    logInfo m!"E1_OBJECT {(Json.arr #[toJson n.toString, toJson reason, toJson (declarationModule env n).toString, toJson ((← ppExpr ci.type).pretty 200)]).compress}"
