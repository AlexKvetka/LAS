import Lean
import Mathlib
import Physlib
open Lean Meta Elab

def okPrefix (m : Name) : Bool := m.getRoot == `Mathlib || m.getRoot == `Physlib

def skipName (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n
  || (match n with
      | .str _ s => s == "injEq" || s == "sizeOf_spec" || s == "eq_def" || s == "inj" || s == "noConfusionType"
                    || s == "rec" || s == "recOn" || s == "casesOn" || s == "brecOn" || s == "below" || s == "ibelow"
                    || s == "binductionOn" || s == "ndrec" || s == "ndrecOn" || s == "sizeOf_eq"
                    || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
                    || (s.startsWith "match_" ) || (s.startsWith "proof_")
      | _ => false)

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM String := do
  match ci with
  | .thmInfo _ => return "theorem"
  | .defnInfo _ => return (if (← isInstance n) then "instance" else "def")
  | .axiomInfo _ => return "axiom"
  | .opaqueInfo _ => return "opaque"
  | .inductInfo _ => return (if isStructure env n then "structure" else "inductive")
  | .ctorInfo _ => return "constructor"
  | .quotInfo _ => return "quot"
  | .recInfo _ => return "recursor"

def namesJson (e : Expr) : Json := Json.arr (e.getUsedConstants.map (fun n => Json.str n.toString))

set_option maxHeartbeats 0 in
#eval show MetaM Unit from do
  let env ← getEnv
  let outPath := (← IO.getEnv "DUMP_OUT").getD "/kaggle/working/out/decls.jsonl"
  let limit := ((← IO.getEnv "DUMP_LIMIT").bind String.toNat?).getD 0
  let h ← IO.FS.Handle.mk outPath .write
  let mut cnt := 0
  let mut errs := 0
  let mods := env.header.moduleNames
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    unless okPrefix m do continue
    if skipName env n then continue
    if limit > 0 && cnt ≥ limit then break
    try
      let kind ← kindOf env n ci
      let ty ← ppExpr ci.type
      let pos ← try findDeclarationRanges? n catch _ => pure none
      let line := pos.map (fun r => r.range.pos.line)
      let doc ← try findDocString? env n catch _ => pure none
      let val := ci.value? (allowOpaque := true)
      let j := Json.mkObj [
        ("name", n.toString), ("kind", kind), ("module", m.toString),
        ("file", (m.toString.replace "." "/") ++ ".lean"),
        ("line", match line with | some l => toJson l | none => Json.null),
        ("type", (ty.pretty 200)),
        ("docstring", match doc with | some d => Json.str d | none => Json.null),
        ("type_deps", namesJson ci.type),
        ("value_deps", match val with | some v => namesJson v | none => Json.arr #[]),
        ("is_theorem", Json.bool (match ci with | .thmInfo _ => true | _ => false))]
      h.putStrLn j.compress
      cnt := cnt + 1
      if cnt % 20000 == 0 then IO.eprintln s!"dumped {cnt}"
    catch _ => errs := errs + 1
  h.flush
  IO.eprintln s!"DONE dumped={cnt} errors={errs}"
