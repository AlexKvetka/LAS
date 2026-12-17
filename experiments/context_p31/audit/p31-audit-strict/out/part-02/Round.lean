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
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_0 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_0 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_0 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_0 p28_cand_0 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_0 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_0 p28_ref_0 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace Space
abbrev p28_ref_1 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_1 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_1 forbid Space.deriv_dual : p28_imp% p28_ref_1 p28_cand_1 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_1 forbid Space.deriv_dual : p28_imp% p28_cand_1 p28_ref_1 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_2 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_2 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_2 forbid Space.deriv_dual : p28_imp% p28_ref_2 p28_cand_2 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_2 forbid Space.deriv_dual : p28_imp% p28_cand_2 p28_ref_2 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_3 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_3 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_3 forbid Space.deriv_dual : p28_imp% p28_ref_3 p28_cand_3 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_3 forbid Space.deriv_dual : p28_imp% p28_cand_3 p28_ref_3 := p28_link%
end Space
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
abbrev p28_ref_4 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_4 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_4 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_4 p28_cand_4 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_4 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_4 p28_ref_4 := p28_link%
end StandardModel.HiggsVec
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
abbrev p28_ref_5 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_5 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_5 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_5 p28_cand_5 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_5 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_5 p28_ref_5 := p28_link%
end StandardModel.HiggsVec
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
abbrev p28_ref_6 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_6 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_6 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_6 p28_cand_6 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_6 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_6 p28_ref_6 := p28_link%
end StandardModel.HiggsVec
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_7 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_7 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_7 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_7 p28_cand_7 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_7 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_7 p28_ref_7 := p28_link%
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_8 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_8 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_8 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_8 p28_cand_8 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_8 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_8 p28_ref_8 := p28_link%
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_9 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_9 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_9 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_9 p28_cand_9 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_9 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_9 p28_ref_9 := p28_link%
end SM
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_10 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_10 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_10 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_10 p28_cand_10 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_10 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_10 p28_ref_10 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_11 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_11 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_11 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_11 p28_cand_11 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_11 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_11 p28_ref_11 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_12 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_12 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_12 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_12 p28_cand_12 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_12 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_12 p28_ref_12 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_13 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_13 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_13 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_13 p28_cand_13 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_13 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_13 p28_ref_13 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_14 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_14 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_14 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_14 p28_cand_14 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_14 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_14 p28_ref_14 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_15 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_15 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_15 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_15 p28_cand_15 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_15 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_15 p28_ref_15 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_16 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_16 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_16 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_16 p28_cand_16 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_16 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_16 p28_ref_16 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_17 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_17 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_17 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_17 p28_cand_17 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_17 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_17 p28_ref_17 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_18 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_18 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_18 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_18 p28_cand_18 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_18 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_18 p28_ref_18 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_19 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_19 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_19 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_19 p28_cand_19 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_19 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_19 p28_ref_19 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_20 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_20 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_20 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_20 p28_cand_20 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_20 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_20 p28_ref_20 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_21 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_21 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_21 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_21 p28_cand_21 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_21 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_21 p28_ref_21 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_22 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_22 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_22 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_22 p28_cand_22 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_22 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_22 p28_ref_22 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_23 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_23 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_23 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_23 p28_cand_23 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_23 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_23 p28_ref_23 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_24 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_24 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_24 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_24 p28_cand_24 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_24 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_24 p28_ref_24 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_25 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_25 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_25 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_25 p28_cand_25 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_25 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_25 p28_ref_25 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_26 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_26 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_26 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_26 p28_cand_26 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_26 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_26 p28_ref_26 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_27 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_27 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_27 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_27 p28_cand_27 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_27 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_27 p28_ref_27 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_28 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_28 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_28 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_28 p28_cand_28 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_28 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_28 p28_ref_28 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_29 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_29 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_29 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_29 p28_cand_29 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_29 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_29 p28_ref_29 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_30 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_30 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_30 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_30 p28_cand_30 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_30 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_30 p28_ref_30 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_31 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_31 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_31 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_31 p28_cand_31 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_31 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_31 p28_ref_31 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_32 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_32 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_32 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_32 p28_cand_32 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_32 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_32 p28_ref_32 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_33 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_33 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_33 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_33 p28_cand_33 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_33 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_33 p28_ref_33 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_34 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_34 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_34 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_34 p28_cand_34 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_34 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_34 p28_ref_34 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_35 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_35 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_35 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_35 p28_cand_35 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_35 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_35 p28_ref_35 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_36 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_36 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_36 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_36 p28_cand_36 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_36 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_36 p28_ref_36 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_37 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_37 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_37 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_37 p28_cand_37 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_37 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_37 p28_ref_37 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_38 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_38 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_38 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_38 p28_cand_38 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_38 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_38 p28_ref_38 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_39 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_39 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_39 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_39 p28_cand_39 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_39 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_39 p28_ref_39 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_40 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_40 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_40 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_40 p28_cand_40 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_40 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_40 p28_ref_40 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_41 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_41 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_41 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_41 p28_cand_41 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_41 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_41 p28_ref_41 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_42 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_42 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_42 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_42 p28_cand_42 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_42 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_42 p28_ref_42 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_43 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_43 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_43 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_43 p28_cand_43 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_43 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_43 p28_ref_43 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_44 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_44 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_44 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_44 p28_cand_44 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_44 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_44 p28_ref_44 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_45 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_45 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_45 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_45 p28_cand_45 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_45 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_45 p28_ref_45 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_46 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_46 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_46 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_46 p28_cand_46 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_46 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_46 p28_ref_46 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_47 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_47 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_47 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_47 p28_cand_47 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_47 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_47 p28_ref_47 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_48 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_48 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_48 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_48 p28_cand_48 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_48 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_48 p28_ref_48 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_49 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_49 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_49 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_49 p28_cand_49 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_49 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_49 p28_ref_49 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_50 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_50 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_50 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_50 p28_cand_50 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_50 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_50 p28_ref_50 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_51 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_51 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_51 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_51 p28_cand_51 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_51 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_51 p28_ref_51 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_52 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_52 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_52 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_52 p28_cand_52 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_52 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_52 p28_ref_52 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_53 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_53 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_53 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_53 p28_cand_53 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_53 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_53 p28_ref_53 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_54 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_54 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_54 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_54 p28_cand_54 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_54 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_54 p28_ref_54 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_55 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_55 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_55 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_55 p28_cand_55 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_55 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_55 p28_ref_55 := p28_link%
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_56 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_56 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_56 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_56 p28_cand_56 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_56 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_56 p28_ref_56 := p28_link%
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_57 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_57 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_57 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_57 p28_cand_57 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_57 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_57 p28_ref_57 := p28_link%
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_58 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_58 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_58 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_58 p28_cand_58 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_58 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_58 p28_ref_58 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_59 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_59 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_59 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_59 p28_cand_59 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_59 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_59 p28_ref_59 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_60 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_60 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_60 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_60 p28_cand_60 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_60 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_60 p28_ref_60 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_61 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_61 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_61 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_61 p28_cand_61 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_61 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_61 p28_ref_61 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_62 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_62 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_62 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_62 p28_cand_62 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_62 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_62 p28_ref_62 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_63 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_63 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_63 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_63 p28_cand_63 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_63 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_63 p28_ref_63 := p28_link%
end Lorentz.Vector
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_64 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_64 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_64 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_64 p28_cand_64 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_64 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_64 p28_ref_64 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_65 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_65 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_65 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_65 p28_cand_65 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_65 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_65 p28_ref_65 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_66 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_66 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_66 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_66 p28_cand_66 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_66 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_66 p28_ref_66 := p28_link%
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_67 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_67 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_67 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_67 p28_cand_67 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_67 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_67 p28_ref_67 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_68 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_68 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_68 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_68 p28_cand_68 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_68 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_68 p28_ref_68 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_69 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_69 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_69 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_69 p28_cand_69 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_69 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_69 p28_ref_69 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_70 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_70 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_70 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_70 p28_cand_70 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_70 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_70 p28_ref_70 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_71 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_71 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_71 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_71 p28_cand_71 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_71 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_71 p28_ref_71 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_72 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_72 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_72 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_72 p28_cand_72 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_72 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_72 p28_ref_72 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_73 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_73 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_73 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_73 p28_cand_73 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_73 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_73 p28_ref_73 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_74 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_74 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_74 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_74 p28_cand_74 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_74 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_74 p28_ref_74 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_75 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_75 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_75 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_75 p28_cand_75 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_75 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_75 p28_ref_75 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_76 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_76 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_76 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_76 p28_cand_76 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_76 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_76 p28_ref_76 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_77 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_77 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_77 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_77 p28_cand_77 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_77 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_77 p28_ref_77 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_78 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_78 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_78 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_78 p28_cand_78 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_78 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_78 p28_ref_78 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace Space
abbrev p28_ref_79 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_79 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_79 forbid Space.deriv_dual : p28_imp% p28_ref_79 p28_cand_79 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_79 forbid Space.deriv_dual : p28_imp% p28_cand_79 p28_ref_79 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_80 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_80 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_80 forbid Space.deriv_dual : p28_imp% p28_ref_80 p28_cand_80 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_80 forbid Space.deriv_dual : p28_imp% p28_cand_80 p28_ref_80 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_81 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_81 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_81 forbid Space.deriv_dual : p28_imp% p28_ref_81 p28_cand_81 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_81 forbid Space.deriv_dual : p28_imp% p28_cand_81 p28_ref_81 := p28_link%
end Space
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
abbrev p28_ref_82 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_82 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_82 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_82 p28_cand_82 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_82 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_82 p28_ref_82 := p28_link%
end StandardModel.HiggsVec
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
abbrev p28_ref_83 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_83 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_83 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_83 p28_cand_83 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_83 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_83 p28_ref_83 := p28_link%
end StandardModel.HiggsVec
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
abbrev p28_ref_84 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_84 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_84 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_84 p28_cand_84 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_84 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_84 p28_ref_84 := p28_link%
end StandardModel.HiggsVec
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_85 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_85 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_85 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_85 p28_cand_85 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_85 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_85 p28_ref_85 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_86 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_86 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_86 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_86 p28_cand_86 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_86 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_86 p28_ref_86 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_87 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_87 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_87 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_87 p28_cand_87 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_87 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_87 p28_ref_87 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_88 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_88 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_88 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_88 p28_cand_88 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_88 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_88 p28_ref_88 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_89 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_89 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_89 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_89 p28_cand_89 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_89 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_89 p28_ref_89 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_90 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_90 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_90 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_90 p28_cand_90 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_90 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_90 p28_ref_90 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_91 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_91 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_91 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_91 p28_cand_91 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_91 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_91 p28_ref_91 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_92 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_92 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_92 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_92 p28_cand_92 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_92 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_92 p28_ref_92 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_93 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_93 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_93 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_93 p28_cand_93 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_93 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_93 p28_ref_93 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_94 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_94 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_94 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_94 p28_cand_94 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_94 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_94 p28_ref_94 := p28_link%
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_95 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_95 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_95 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_95 p28_cand_95 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_95 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_95 p28_ref_95 := p28_link%
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_96 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_96 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_96 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_96 p28_cand_96 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_96 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_96 p28_ref_96 := p28_link%
end SM
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_97 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_97 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_97 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_97 p28_cand_97 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_97 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_97 p28_ref_97 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_98 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_98 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_98 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_98 p28_cand_98 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_98 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_98 p28_ref_98 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_99 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_99 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_99 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_99 p28_cand_99 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_99 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_99 p28_ref_99 := p28_link%
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_100 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_100 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_100 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_100 p28_cand_100 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_100 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_100 p28_ref_100 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_101 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_101 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_101 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_101 p28_cand_101 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_101 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_101 p28_ref_101 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_102 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_102 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_102 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_102 p28_cand_102 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_102 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_102 p28_ref_102 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace Space
abbrev p28_ref_103 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_103 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_103 forbid Space.deriv_dual : p28_imp% p28_ref_103 p28_cand_103 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_103 forbid Space.deriv_dual : p28_imp% p28_cand_103 p28_ref_103 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_104 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_104 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_104 forbid Space.deriv_dual : p28_imp% p28_ref_104 p28_cand_104 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_104 forbid Space.deriv_dual : p28_imp% p28_cand_104 p28_ref_104 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_105 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_105 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_105 forbid Space.deriv_dual : p28_imp% p28_ref_105 p28_cand_105 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_105 forbid Space.deriv_dual : p28_imp% p28_cand_105 p28_ref_105 := p28_link%
end Space
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_106 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_106 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_106 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_106 p28_cand_106 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_106 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_106 p28_ref_106 := p28_link%
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_107 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_107 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_107 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_107 p28_cand_107 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_107 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_107 p28_ref_107 := p28_link%
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_108 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_108 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_108 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_108 p28_cand_108 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_108 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_108 p28_ref_108 := p28_link%
end FTheory.SU5.FluxesTen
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
abbrev p28_ref_109 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_109 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_109 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_109 p28_cand_109 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_109 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_109 p28_ref_109 := p28_link%
end StandardModel.HiggsVec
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
abbrev p28_ref_110 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_110 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_110 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_110 p28_cand_110 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_110 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_110 p28_ref_110 := p28_link%
end StandardModel.HiggsVec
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
abbrev p28_ref_111 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_111 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_111 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_111 p28_cand_111 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_111 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_111 p28_ref_111 := p28_link%
end StandardModel.HiggsVec
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_112 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_112 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_112 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_112 p28_cand_112 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_112 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_112 p28_ref_112 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_113 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_113 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_113 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_113 p28_cand_113 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_113 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_113 p28_ref_113 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_114 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_114 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_114 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_114 p28_cand_114 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_114 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_114 p28_ref_114 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_115 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_115 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_115 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_115 p28_cand_115 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_115 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_115 p28_ref_115 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_116 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_116 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_116 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_116 p28_cand_116 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_116 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_116 p28_ref_116 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_117 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_117 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_117 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_117 p28_cand_117 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_117 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_117 p28_ref_117 := p28_link%
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_118 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_118 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_118 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_118 p28_cand_118 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_118 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_118 p28_ref_118 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_119 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_119 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_119 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_119 p28_cand_119 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_119 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_119 p28_ref_119 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_120 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_120 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_120 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_120 p28_cand_120 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_120 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_120 p28_ref_120 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_121 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_121 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_121 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_121 p28_cand_121 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_121 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_121 p28_ref_121 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_122 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_122 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_122 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_122 p28_cand_122 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_122 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_122 p28_ref_122 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_123 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_123 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_123 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_123 p28_cand_123 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_123 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_123 p28_ref_123 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_124 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_124 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_124 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_124 p28_cand_124 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_124 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_124 p28_ref_124 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_125 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_125 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_125 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_125 p28_cand_125 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_125 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_125 p28_ref_125 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_126 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_126 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_126 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_126 p28_cand_126 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_126 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_126 p28_ref_126 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_127 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_127 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_127 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_127 p28_cand_127 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_127 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_127 p28_ref_127 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_128 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_128 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_128 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_128 p28_cand_128 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_128 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_128 p28_ref_128 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_129 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_129 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_129 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_129 p28_cand_129 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_129 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_129 p28_ref_129 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_130 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_130 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_130 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_130 p28_cand_130 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_130 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_130 p28_ref_130 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_131 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_131 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_131 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_131 p28_cand_131 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_131 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_131 p28_ref_131 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_132 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_132 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_132 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_132 p28_cand_132 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_132 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_132 p28_ref_132 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_133 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_133 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_133 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_133 p28_cand_133 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_133 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_133 p28_ref_133 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_134 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_134 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_134 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_134 p28_cand_134 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_134 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_134 p28_ref_134 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_135 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_135 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_135 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_135 p28_cand_135 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_135 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_135 p28_ref_135 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_136 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_136 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_136 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_136 p28_cand_136 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_136 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_136 p28_ref_136 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_137 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_137 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_137 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_137 p28_cand_137 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_137 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_137 p28_ref_137 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_138 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_138 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_138 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_138 p28_cand_138 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_138 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_138 p28_ref_138 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_139 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_139 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_139 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_139 p28_cand_139 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_139 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_139 p28_ref_139 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_140 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_140 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_140 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_140 p28_cand_140 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_140 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_140 p28_ref_140 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_141 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_141 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_141 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_141 p28_cand_141 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_141 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_141 p28_ref_141 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_142 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_142 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_142 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_142 p28_cand_142 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_142 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_142 p28_ref_142 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_143 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_143 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_143 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_143 p28_cand_143 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_143 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_143 p28_ref_143 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_144 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_144 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_144 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_144 p28_cand_144 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_144 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_144 p28_ref_144 := p28_link%
end realLorentzTensor
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_145 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_145 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_145 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_145 p28_cand_145 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_145 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_145 p28_ref_145 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_146 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_146 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_146 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_146 p28_cand_146 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_146 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_146 p28_ref_146 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_147 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_147 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_147 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_147 p28_cand_147 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_147 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_147 p28_ref_147 := p28_link%
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_148 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_148 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_148 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_148 p28_cand_148 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_148 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_148 p28_ref_148 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_149 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_149 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_149 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_149 p28_cand_149 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_149 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_149 p28_ref_149 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_150 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_150 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_150 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_150 p28_cand_150 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_150 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_150 p28_ref_150 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_151 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_151 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_151 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_151 p28_cand_151 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_151 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_151 p28_ref_151 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_152 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_152 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_152 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_152 p28_cand_152 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_152 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_152 p28_ref_152 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_153 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_153 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_153 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_153 p28_cand_153 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_153 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_153 p28_ref_153 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_154 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_154 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_154 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_154 p28_cand_154 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_154 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_154 p28_ref_154 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_155 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_155 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_155 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_155 p28_cand_155 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_155 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_155 p28_ref_155 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_156 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_156 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_156 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_156 p28_cand_156 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_156 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_156 p28_ref_156 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_157 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_157 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_157 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_157 p28_cand_157 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_157 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_157 p28_ref_157 := p28_link%
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_158 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_158 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_158 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_158 p28_cand_158 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_158 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_158 p28_ref_158 := p28_link%
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_159 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_159 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_159 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_159 p28_cand_159 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_159 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_159 p28_ref_159 := p28_link%
end SM
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_160 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_160 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_160 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_160 p28_cand_160 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_160 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_160 p28_ref_160 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_161 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_161 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_161 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_161 p28_cand_161 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_161 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_161 p28_ref_161 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_162 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_162 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_162 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_162 p28_cand_162 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_162 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_162 p28_ref_162 := p28_link%
end ClassicalMechanics
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_163 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_163 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_163 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_163 p28_cand_163 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_163 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_163 p28_ref_163 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_164 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_164 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_164 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_164 p28_cand_164 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_164 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_164 p28_ref_164 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_165 : Prop := p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi
p28_prop p28_cand_165 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_165 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_ref_165 p28_cand_165 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_165 forbid leviCivitaSymbol_eq_prod_prod_Ioi : p28_imp% p28_cand_165 p28_ref_165 := p28_link%
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_166 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_166 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_166 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_166 p28_cand_166 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_166 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_166 p28_ref_166 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_167 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_167 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_167 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_167 p28_cand_167 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_167 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_167 p28_ref_167 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_168 : Prop := p28_decl% Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows
p28_prop p28_cand_168 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_168 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_ref_168 p28_cand_168 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_168 forbid Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows : p28_imp% p28_cand_168 p28_ref_168 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_169 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_169 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_169 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_169 p28_cand_169 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_169 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_169 p28_ref_169 := p28_link%
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_170 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_170 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_170 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_170 p28_cand_170 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_170 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_170 p28_ref_170 := p28_link%
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace FTheory.SU5.FluxesTen
abbrev p28_ref_171 : Prop := p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics
p28_prop p28_cand_171 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_171 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_ref_171 p28_cand_171 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_171 forbid FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics : p28_imp% p28_cand_171 p28_ref_171 := p28_link%
end FTheory.SU5.FluxesTen
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_172 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_172 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_172 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_172 p28_cand_172 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_172 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_172 p28_ref_172 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_173 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_173 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_173 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_173 p28_cand_173 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_173 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_173 p28_ref_173 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Fermion.DualRightHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_174 : Prop := p28_decl% Fermion.DualRightHandedWeyl.eq_smul_contr
p28_prop p28_cand_174 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_174 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_ref_174 p28_cand_174 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_174 forbid Fermion.DualRightHandedWeyl.eq_smul_contr : p28_imp% p28_cand_174 p28_ref_174 := p28_link%
end Fermion.DualRightHandedWeyl
end
noncomputable section
namespace Space
abbrev p28_ref_175 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_175 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_175 forbid Space.deriv_dual : p28_imp% p28_ref_175 p28_cand_175 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_175 forbid Space.deriv_dual : p28_imp% p28_cand_175 p28_ref_175 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_176 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_176 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_176 forbid Space.deriv_dual : p28_imp% p28_ref_176 p28_cand_176 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_176 forbid Space.deriv_dual : p28_imp% p28_cand_176 p28_ref_176 := p28_link%
end Space
end
noncomputable section
namespace Space
abbrev p28_ref_177 : Prop := p28_decl% Space.deriv_dual
p28_prop p28_cand_177 "∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_177 forbid Space.deriv_dual : p28_imp% p28_ref_177 p28_cand_177 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_177 forbid Space.deriv_dual : p28_imp% p28_cand_177 p28_ref_177 := p28_link%
end Space
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_178 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_178 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_178 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_178 p28_cand_178 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_178 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_178 p28_ref_178 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_179 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_179 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_179 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_179 p28_cand_179 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_179 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_179 p28_ref_179 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace ClassicalMechanics
open InnerProductSpace KroneckerDelta Time
abbrev p28_ref_180 : Prop := p28_decl% ClassicalMechanics.poissonBracket_const_mul_right
p28_prop p28_cand_180 "∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_180 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_ref_180 p28_cand_180 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_180 forbid ClassicalMechanics.poissonBracket_const_mul_right : p28_imp% p28_cand_180 p28_ref_180 := p28_link%
end ClassicalMechanics
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_181 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_181 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_181 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_181 p28_cand_181 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_181 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_181 p28_ref_181 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_182 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_182 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_182 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_182 p28_cand_182 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_182 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_182 p28_ref_182 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_183 : Prop := p28_decl% SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ
p28_prop p28_cand_183 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_183 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_ref_183 p28_cand_183 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_183 forbid SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ : p28_imp% p28_cand_183 p28_ref_183 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_184 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_184 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_184 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_184 p28_cand_184 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_184 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_184 p28_ref_184 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_185 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_185 "∀ {d : ℕ} {f : Space d → ℂ},\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_185 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_185 p28_cand_185 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_185 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_185 p28_ref_185 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace QuantumMechanics.SpaceDHilbertSpace
open LinearPMap
open MeasureTheory
open Filter
open ComplexConjugate
abbrev p28_ref_186 : Prop := p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth
p28_prop p28_cand_186 "∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_186 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_ref_186 p28_cand_186 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_186 forbid QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth : p28_imp% p28_cand_186 p28_ref_186 := p28_link%
end QuantumMechanics.SpaceDHilbertSpace
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_187 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_187 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_187 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_187 p28_cand_187 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_187 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_187 p28_ref_187 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_188 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_188 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_188 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_188 p28_cand_188 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_188 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_188 p28_ref_188 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace realLorentzTensor
open Matrix
open MatrixGroups
open TensorProduct
open TensorSpecies Tensor
abbrev p28_ref_189 : Prop := p28_decl% realLorentzTensor.isContrDualMatching_refl
p28_prop p28_cand_189 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_189 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_ref_189 p28_cand_189 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_189 forbid realLorentzTensor.isContrDualMatching_refl : p28_imp% p28_cand_189 p28_ref_189 := p28_link%
end realLorentzTensor
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_190 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_190 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_190 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_190 p28_cand_190 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_190 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_190 p28_ref_190 := p28_link%
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_191 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_191 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_191 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_191 p28_cand_191 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_191 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_191 p28_ref_191 := p28_link%
end SM
end
noncomputable section
namespace SM
open Nat
open Finset
open SMCharges
open SMACCs
open BigOperators
abbrev p28_ref_192 : Prop := p28_decl% SM.toSpecies_sum_invariant
p28_prop p28_cand_192 "∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_192 forbid SM.toSpecies_sum_invariant : p28_imp% p28_ref_192 p28_cand_192 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_192 forbid SM.toSpecies_sum_invariant : p28_imp% p28_cand_192 p28_ref_192 := p28_link%
end SM
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_193 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_193 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_193 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_193 p28_cand_193 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_193 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_193 p28_ref_193 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_194 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_194 "∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_194 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_194 p28_cand_194 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_194 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_194 p28_ref_194 := p28_link%
end PositiveRealUnitCore
end
noncomputable section
namespace PositiveRealUnitCore
open NNReal
abbrev p28_ref_195 : Prop := p28_decl% PositiveRealUnitCore.scale_div
p28_prop p28_cand_195 "∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_195 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_ref_195 p28_cand_195 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_195 forbid PositiveRealUnitCore.scale_div : p28_imp% p28_cand_195 p28_ref_195 := p28_link%
end PositiveRealUnitCore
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
abbrev p28_ref_196 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_196 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_196 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_196 p28_cand_196 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_196 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_196 p28_ref_196 := p28_link%
end StandardModel.HiggsVec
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
abbrev p28_ref_197 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_197 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_197 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_197 p28_cand_197 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_197 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_197 p28_ref_197 := p28_link%
end StandardModel.HiggsVec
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
abbrev p28_ref_198 : Prop := p28_decl% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2
p28_prop p28_cand_198 "∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') p q = c * ClassicalMechanics.poissonBracket f g p q"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_198 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_ref_198 p28_cand_198 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_198 forbid StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2 : p28_imp% p28_cand_198 p28_ref_198 := p28_link%
end StandardModel.HiggsVec
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_199 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_199 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_199 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_199 p28_cand_199 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_199 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_199 p28_ref_199 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_200 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_200 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_200 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_200 p28_cand_200 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_200 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_200 p28_ref_200 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace Fermion.LeftHandedWeyl
open Matrix
open MatrixGroups
open Complex
open TensorProduct
abbrev p28_ref_201 : Prop := p28_decl% Fermion.LeftHandedWeyl.eq_smul_contr
p28_prop p28_cand_201 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_201 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_ref_201 p28_cand_201 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_201 forbid Fermion.LeftHandedWeyl.eq_smul_contr : p28_imp% p28_cand_201 p28_ref_201 := p28_link%
end Fermion.LeftHandedWeyl
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_202 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_202 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_202 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_202 p28_cand_202 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_202 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_202 p28_ref_202 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_203 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_203 "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_203 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_203 p28_cand_203 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_203 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_203 p28_ref_203 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace PureU1.VectorLikeOddPlane.Shifted
open Module Nat Finset BigOperators
abbrev p28_ref_204 : Prop := p28_decl% PureU1.VectorLikeOddPlane.Shifted.swap_as_add
p28_prop p28_cand_204 "∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_204 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_ref_204 p28_cand_204 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_204 forbid PureU1.VectorLikeOddPlane.Shifted.swap_as_add : p28_imp% p28_cand_204 p28_ref_204 := p28_link%
end PureU1.VectorLikeOddPlane.Shifted
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_205 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_205 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_205 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_205 p28_cand_205 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_205 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_205 p28_ref_205 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_206 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_206 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_206 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_206 p28_cand_206 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_206 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_206 p28_ref_206 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace Lorentz.Vector
open InnerProductSpace
abbrev p28_ref_207 : Prop := p28_decl% Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows
p28_prop p28_cand_207 "∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_207 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_ref_207 p28_cand_207 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_207 forbid Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows : p28_imp% p28_cand_207 p28_ref_207 := p28_link%
end Lorentz.Vector
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_208 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_208 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_208 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_208 p28_cand_208 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_208 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_208 p28_ref_208 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_209 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_209 "Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_209 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_209 p28_cand_209 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_209 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_209 p28_ref_209 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace spaceTime.γ
open Complex Fermion.Dirac
open spaceTime
abbrev p28_ref_210 : Prop := p28_decl% spaceTime.γ.finrank_cliffordAlgebra_diracForm
p28_prop p28_cand_210 "∀ {d : ℕ} {u v : Lorentz.Vector d},\n  Lorentz.Vector.causallyFollows 0 u →\n    Lorentz.Vector.causallyFollows 0 v →\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_210 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_ref_210 p28_cand_210 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_210 forbid spaceTime.γ.finrank_cliffordAlgebra_diracForm : p28_imp% p28_cand_210 p28_ref_210 := p28_link%
end spaceTime.γ
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_211 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_211 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_211 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_211 p28_cand_211 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_211 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_211 p28_ref_211 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_212 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_212 "∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_212 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_212 p28_cand_212 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_212 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_212 p28_ref_212 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace ClassicalMechanics.ReferenceFrame.Vector
abbrev p28_ref_213 : Prop := p28_decl% ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal
p28_prop p28_cand_213 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_213 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_ref_213 p28_cand_213 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_213 forbid ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal : p28_imp% p28_cand_213 p28_ref_213 := p28_link%
end ClassicalMechanics.ReferenceFrame.Vector
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_214 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_214 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_214 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_214 p28_cand_214 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_214 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_214 p28_ref_214 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_215 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_215 "complexLorentzTensor.leviCivita =\n  complexLorentzTensor.ofGaussianInt fun b =>\n    ↑(∏ i,\n        ∏ j > i,\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_215 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_215 p28_cand_215 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_215 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_215 p28_ref_215 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace complexLorentzTensor
open Physlib
open KroneckerDelta
open TensorSpecies
open Tensor
abbrev p28_ref_216 : Prop := p28_decl% complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod
p28_prop p28_cand_216 "∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_216 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_ref_216 p28_cand_216 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_216 forbid complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod : p28_imp% p28_cand_216 p28_ref_216 := p28_link%
end complexLorentzTensor
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_217 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_217 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_217 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_217 p28_cand_217 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_217 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_217 p28_ref_217 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_218 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_218 "∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_218 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_218 p28_cand_218 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_218 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_218 p28_ref_218 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct
abbrev p28_ref_219 : Prop := p28_decl% SULieAlgebra.isIrreducible_adjointℂ
p28_prop p28_cand_219 "∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_219 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_ref_219 p28_cand_219 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_219 forbid SULieAlgebra.isIrreducible_adjointℂ : p28_imp% p28_cand_219 p28_ref_219 := p28_link%
end SULieAlgebra
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_220 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_220 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_220 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_220 p28_cand_220 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_220 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_220 p28_ref_220 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_221 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_221 "∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_221 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_221 p28_cand_221 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_221 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_221 p28_ref_221 := p28_link%
end
noncomputable section
open KroneckerDelta
abbrev p28_ref_222 : Prop := p28_decl% leviCivitaSymbol_eq_zero_of_eq
p28_prop p28_cand_222 "∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_222 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_ref_222 p28_cand_222 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_222 forbid leviCivitaSymbol_eq_zero_of_eq : p28_imp% p28_cand_222 p28_ref_222 := p28_link%
end
run_cmd Lean.logInfo "P28_BATCH_COMPLETE"
