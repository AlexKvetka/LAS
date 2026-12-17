import P50Imports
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
namespace Lorentz.SL2C
open Matrix MatrixGroups Complex PauliMatrix
abbrev p28_ref_0 : Prop := p28_decl% Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations
p28_prop p28_cand_0 "∀ (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1), Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.cayleyKlein a b h) ∈ LorentzGroup.Rotations 3"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_0 forbid Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations : p28_imp% p28_ref_0 p28_cand_0 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_0 forbid Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations : p28_imp% p28_cand_0 p28_ref_0 := p28_link%
end Lorentz.SL2C
end
noncomputable section
namespace Lorentz.SL2C
open Matrix MatrixGroups Complex PauliMatrix
abbrev p28_ref_1 : Prop := p28_decl% Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations
p28_prop p28_cand_1 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_1 forbid Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations : p28_imp% p28_ref_1 p28_cand_1 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_1 forbid Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations : p28_imp% p28_cand_1 p28_ref_1 := p28_link%
end Lorentz.SL2C
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
abbrev p28_ref_2 : Prop := p28_decl% Space.eq_grad_integral_of_curl_zero
p28_prop p28_cand_2 "∀ (f : Space → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 f → Space.curl f = 0 → f = Space.grad fun x => ∫ (t : ℝ) in 0..1, inner ℝ (f (t • x)) (Space.basis.repr x)"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_2 forbid Space.eq_grad_integral_of_curl_zero : p28_imp% p28_ref_2 p28_cand_2 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_2 forbid Space.eq_grad_integral_of_curl_zero : p28_imp% p28_cand_2 p28_ref_2 := p28_link%
end Space
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
abbrev p28_ref_3 : Prop := p28_decl% Space.eq_grad_integral_of_curl_zero
p28_prop p28_cand_3 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_3 forbid Space.eq_grad_integral_of_curl_zero : p28_imp% p28_ref_3 p28_cand_3 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_3 forbid Space.eq_grad_integral_of_curl_zero : p28_imp% p28_cand_3 p28_ref_3 := p28_link%
end Space
end
noncomputable section
namespace Module.Basis
open TensorProduct
abbrev p28_ref_4 : Prop := p28_decl% Module.Basis.isPerfPair_coordPairing
p28_prop p28_cand_4 "∀ {R : Type u_1} {ι : Type u_2} {M : Type u_3} {N : Type u_4} [inst : CommSemiring R] [Fintype ι] [inst_2 : DecidableEq ι] [inst_3 : AddCommMonoid M] [inst_4 : _root_.Module R M]\n  [inst_5 : AddCommMonoid N] [inst_6 : _root_.Module R N] (b : Module.Basis ι R M) (b' : Module.Basis ι R N), (TensorProduct.curry (b.coordPairing b')).IsPerfPair"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_4 forbid Module.Basis.isPerfPair_coordPairing : p28_imp% p28_ref_4 p28_cand_4 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_4 forbid Module.Basis.isPerfPair_coordPairing : p28_imp% p28_cand_4 p28_ref_4 := p28_link%
end Module.Basis
end
noncomputable section
namespace Module.Basis
open TensorProduct
abbrev p28_ref_5 : Prop := p28_decl% Module.Basis.isPerfPair_coordPairing
p28_prop p28_cand_5 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_5 forbid Module.Basis.isPerfPair_coordPairing : p28_imp% p28_ref_5 p28_cand_5 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_5 forbid Module.Basis.isPerfPair_coordPairing : p28_imp% p28_cand_5 p28_ref_5 := p28_link%
end Module.Basis
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
abbrev p28_ref_6 : Prop := p28_decl% LinearPMap.spectrum_eq_univ
p28_prop p28_cand_6 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.spectrum = Set.univ"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_6 forbid LinearPMap.spectrum_eq_univ : p28_imp% p28_ref_6 p28_cand_6 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_6 forbid LinearPMap.spectrum_eq_univ : p28_imp% p28_cand_6 p28_ref_6 := p28_link%
end LinearPMap
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
abbrev p28_ref_7 : Prop := p28_decl% LinearPMap.spectrum_eq_univ
p28_prop p28_cand_7 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_7 forbid LinearPMap.spectrum_eq_univ : p28_imp% p28_ref_7 p28_cand_7 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_7 forbid LinearPMap.spectrum_eq_univ : p28_imp% p28_cand_7 p28_ref_7 := p28_link%
end LinearPMap
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_8 : Prop := p28_decl% CKMMatrix.cRow_uRow_orthog
p28_prop p28_cand_8 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.uRow = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_8 forbid CKMMatrix.cRow_uRow_orthog : p28_imp% p28_ref_8 p28_cand_8 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_8 forbid CKMMatrix.cRow_uRow_orthog : p28_imp% p28_cand_8 p28_ref_8 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_9 : Prop := p28_decl% CKMMatrix.cRow_uRow_orthog
p28_prop p28_cand_9 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_9 forbid CKMMatrix.cRow_uRow_orthog : p28_imp% p28_ref_9 p28_cand_9 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_9 forbid CKMMatrix.cRow_uRow_orthog : p28_imp% p28_cand_9 p28_ref_9 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_10 : Prop := p28_decl% CKMMatrix.cRow_tRow_orthog
p28_prop p28_cand_10 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.tRow = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_10 forbid CKMMatrix.cRow_tRow_orthog : p28_imp% p28_ref_10 p28_cand_10 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_10 forbid CKMMatrix.cRow_tRow_orthog : p28_imp% p28_cand_10 p28_ref_10 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_11 : Prop := p28_decl% CKMMatrix.cRow_tRow_orthog
p28_prop p28_cand_11 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_11 forbid CKMMatrix.cRow_tRow_orthog : p28_imp% p28_ref_11 p28_cand_11 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_11 forbid CKMMatrix.cRow_tRow_orthog : p28_imp% p28_cand_11 p28_ref_11 := p28_link%
end CKMMatrix
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
abbrev p28_ref_12 : Prop := p28_decl% Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann
p28_prop p28_cand_12 "∀ {a₀ σ Λ G : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) (fun x => 0) 0 Λ G c t"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_12 forbid Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann : p28_imp% p28_ref_12 p28_cand_12 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_12 forbid Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann : p28_imp% p28_cand_12 p28_ref_12 := p28_link%
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
abbrev p28_ref_13 : Prop := p28_decl% Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann
p28_prop p28_cand_13 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_13 forbid Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann : p28_imp% p28_ref_13 p28_cand_13 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_13 forbid Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann : p28_imp% p28_cand_13 p28_ref_13 := p28_link%
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
abbrev p28_ref_14 : Prop := p28_decl% Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective
p28_prop p28_cand_14 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {v : Fin d → E},\n  LinearIndependent ℝ v → Function.Injective (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_14 forbid Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective : p28_imp% p28_ref_14 p28_cand_14 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_14 forbid Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective : p28_imp% p28_cand_14 p28_ref_14 := p28_link%
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
abbrev p28_ref_15 : Prop := p28_decl% Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective
p28_prop p28_cand_15 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_15 forbid Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective : p28_imp% p28_ref_15 p28_cand_15 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_15 forbid Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective : p28_imp% p28_cand_15 p28_ref_15 := p28_link%
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
abbrev p28_ref_16 : Prop := p28_decl% Space.distCurl_distGrad_eq_zero
p28_prop p28_cand_16 "∀ (f : Space→d[ℝ] ℝ), Space.distCurl (Space.distGrad f) = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_16 forbid Space.distCurl_distGrad_eq_zero : p28_imp% p28_ref_16 p28_cand_16 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_16 forbid Space.distCurl_distGrad_eq_zero : p28_imp% p28_cand_16 p28_ref_16 := p28_link%
end Space
end
noncomputable section
namespace Space
open Physlib
open Matrix MeasureTheory
open InnerProductSpace
open MeasureTheory SchwartzMap InnerProductSpace Distribution
abbrev p28_ref_17 : Prop := p28_decl% Space.distCurl_distGrad_eq_zero
p28_prop p28_cand_17 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_17 forbid Space.distCurl_distGrad_eq_zero : p28_imp% p28_ref_17 p28_cand_17 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_17 forbid Space.distCurl_distGrad_eq_zero : p28_imp% p28_cand_17 p28_ref_17 := p28_link%
end Space
end
noncomputable section
namespace ACCSystemLinear.LinSols
abbrev p28_ref_18 : Prop := p28_decl% ACCSystemLinear.LinSols.linearSol
p28_prop p28_cand_18 "∀ {χ : ACCSystemLinear} (self : χ.LinSols) (i : Fin χ.numberLinear), (χ.linearACCs i) self.val = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_18 forbid ACCSystemLinear.LinSols.linearSol : p28_imp% p28_ref_18 p28_cand_18 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_18 forbid ACCSystemLinear.LinSols.linearSol : p28_imp% p28_cand_18 p28_ref_18 := p28_link%
end ACCSystemLinear.LinSols
end
noncomputable section
namespace ACCSystemLinear.LinSols
abbrev p28_ref_19 : Prop := p28_decl% ACCSystemLinear.LinSols.linearSol
p28_prop p28_cand_19 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_19 forbid ACCSystemLinear.LinSols.linearSol : p28_imp% p28_ref_19 p28_cand_19 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_19 forbid ACCSystemLinear.LinSols.linearSol : p28_imp% p28_cand_19 p28_ref_19 := p28_link%
end ACCSystemLinear.LinSols
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_20 : Prop := p28_decl% CKMMatrix.cRow_normalized
p28_prop p28_cand_20 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.cRow ⬝ᵥ V.cRow = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_20 forbid CKMMatrix.cRow_normalized : p28_imp% p28_ref_20 p28_cand_20 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_20 forbid CKMMatrix.cRow_normalized : p28_imp% p28_cand_20 p28_ref_20 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_21 : Prop := p28_decl% CKMMatrix.cRow_normalized
p28_prop p28_cand_21 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_21 forbid CKMMatrix.cRow_normalized : p28_imp% p28_ref_21 p28_cand_21 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_21 forbid CKMMatrix.cRow_normalized : p28_imp% p28_cand_21 p28_ref_21 := p28_link%
end CKMMatrix
end
noncomputable section
namespace Cosmology.FLRW
open Real Time
abbrev p28_ref_22 : Prop := p28_decl% Cosmology.FLRW.friedmannSolution_deSitter
p28_prop p28_cand_22 "∀ {a₀ σ Λ : ℝ} (G : ℝ) (c : SpeedOfLight), 0 < Λ → ∀ (ha₀ : 0 < a₀), σ = 1 ∨ σ = -1 → (Cosmology.FLRW.deSitter a₀ σ Λ c ha₀).FriedmannSolution Cosmology.CosmicFluid.empty Λ G c"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_22 forbid Cosmology.FLRW.friedmannSolution_deSitter : p28_imp% p28_ref_22 p28_cand_22 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_22 forbid Cosmology.FLRW.friedmannSolution_deSitter : p28_imp% p28_cand_22 p28_ref_22 := p28_link%
end Cosmology.FLRW
end
noncomputable section
namespace Cosmology.FLRW
open Real Time
abbrev p28_ref_23 : Prop := p28_decl% Cosmology.FLRW.friedmannSolution_deSitter
p28_prop p28_cand_23 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_23 forbid Cosmology.FLRW.friedmannSolution_deSitter : p28_imp% p28_ref_23 p28_cand_23 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_23 forbid Cosmology.FLRW.friedmannSolution_deSitter : p28_imp% p28_cand_23 p28_ref_23 := p28_link%
end Cosmology.FLRW
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
abbrev p28_ref_24 : Prop := p28_decl% Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor
p28_prop p28_cand_24 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight}, a₀ ≠ 0 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.hubbleConstant (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = σ * √(Λ / 3) * c.val"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_24 forbid Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor : p28_imp% p28_ref_24 p28_cand_24 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_24 forbid Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor : p28_imp% p28_cand_24 p28_ref_24 := p28_link%
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
abbrev p28_ref_25 : Prop := p28_decl% Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor
p28_prop p28_cand_25 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_25 forbid Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor : p28_imp% p28_ref_25 p28_cand_25 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_25 forbid Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor : p28_imp% p28_cand_25 p28_ref_25 := p28_link%
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
abbrev p28_ref_26 : Prop := p28_decl% RigidBodyMotion.massDistribution_mass
p28_prop p28_cand_26 "∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), (M.massDistribution t).mass = M.mass"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_26 forbid RigidBodyMotion.massDistribution_mass : p28_imp% p28_ref_26 p28_cand_26 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_26 forbid RigidBodyMotion.massDistribution_mass : p28_imp% p28_cand_26 p28_ref_26 := p28_link%
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
abbrev p28_ref_27 : Prop := p28_decl% RigidBodyMotion.massDistribution_mass
p28_prop p28_cand_27 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_27 forbid RigidBodyMotion.massDistribution_mass : p28_imp% p28_ref_27 p28_cand_27 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_27 forbid RigidBodyMotion.massDistribution_mass : p28_imp% p28_cand_27 p28_ref_27 := p28_link%
end RigidBodyMotion
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_28 : Prop := p28_decl% CKMMatrix.uRow_cRow_orthog
p28_prop p28_cand_28 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.cRow = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_28 forbid CKMMatrix.uRow_cRow_orthog : p28_imp% p28_ref_28 p28_cand_28 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_28 forbid CKMMatrix.uRow_cRow_orthog : p28_imp% p28_cand_28 p28_ref_28 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_29 : Prop := p28_decl% CKMMatrix.uRow_cRow_orthog
p28_prop p28_cand_29 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_29 forbid CKMMatrix.uRow_cRow_orthog : p28_imp% p28_ref_29 p28_cand_29 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_29 forbid CKMMatrix.uRow_cRow_orthog : p28_imp% p28_cand_29 p28_ref_29 := p28_link%
end CKMMatrix
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
abbrev p28_ref_30 : Prop := p28_decl% RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const
p28_prop p28_cand_30 "∀ {d : ℕ} (M : RigidBodyMotion d) (c : Space d), (M.comTrajectory = fun x => c) → M.centerOfMassVelocity = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_30 forbid RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const : p28_imp% p28_ref_30 p28_cand_30 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_30 forbid RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const : p28_imp% p28_cand_30 p28_ref_30 := p28_link%
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
abbrev p28_ref_31 : Prop := p28_decl% RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const
p28_prop p28_cand_31 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_31 forbid RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const : p28_imp% p28_ref_31 p28_cand_31 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_31 forbid RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const : p28_imp% p28_cand_31 p28_ref_31 := p28_link%
end RigidBodyMotion
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_32 : Prop := p28_decl% CKMMatrix.uRow_normalized
p28_prop p28_cand_32 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.uRow = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_32 forbid CKMMatrix.uRow_normalized : p28_imp% p28_ref_32 p28_cand_32 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_32 forbid CKMMatrix.uRow_normalized : p28_imp% p28_cand_32 p28_ref_32 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_33 : Prop := p28_decl% CKMMatrix.uRow_normalized
p28_prop p28_cand_33 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_33 forbid CKMMatrix.uRow_normalized : p28_imp% p28_ref_33 p28_cand_33 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_33 forbid CKMMatrix.uRow_normalized : p28_imp% p28_cand_33 p28_ref_33 := p28_link%
end CKMMatrix
end
noncomputable section
open InnerProductSpace
abbrev p28_ref_34 : Prop := p28_decl% hasGradientAt_coord
p28_prop p28_cand_34 "∀ {ι : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι), HasGradientAt (fun y => y.ofLp i) (EuclideanSpace.single i 1) x"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_34 forbid hasGradientAt_coord : p28_imp% p28_ref_34 p28_cand_34 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_34 forbid hasGradientAt_coord : p28_imp% p28_cand_34 p28_ref_34 := p28_link%
end
noncomputable section
open InnerProductSpace
abbrev p28_ref_35 : Prop := p28_decl% hasGradientAt_coord
p28_prop p28_cand_35 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_35 forbid hasGradientAt_coord : p28_imp% p28_ref_35 p28_cand_35 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_35 forbid hasGradientAt_coord : p28_imp% p28_cand_35 p28_ref_35 := p28_link%
end
noncomputable section
namespace Space
open SchwartzMap NNReal Physlib
open MeasureTheory
open Distribution
abbrev p28_ref_36 : Prop := p28_decl% Space.oddNormIteratedLaplacianCoeff_ne_zero
p28_prop p28_cand_36 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_36 forbid Space.oddNormIteratedLaplacianCoeff_ne_zero : p28_imp% p28_ref_36 p28_cand_36 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_36 forbid Space.oddNormIteratedLaplacianCoeff_ne_zero : p28_imp% p28_cand_36 p28_ref_36 := p28_link%
end Space
end
noncomputable section
namespace Space
open SchwartzMap NNReal Physlib
open MeasureTheory
open Distribution
abbrev p28_ref_37 : Prop := p28_decl% Space.oddNormIteratedLaplacianCoeff_ne_zero
p28_prop p28_cand_37 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_37 forbid Space.oddNormIteratedLaplacianCoeff_ne_zero : p28_imp% p28_ref_37 p28_cand_37 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_37 forbid Space.oddNormIteratedLaplacianCoeff_ne_zero : p28_imp% p28_cand_37 p28_ref_37 := p28_link%
end Space
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_38 : Prop := p28_decl% CKMMatrix.uRow_tRow_orthog
p28_prop p28_cand_38 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.uRow ⬝ᵥ V.tRow = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_38 forbid CKMMatrix.uRow_tRow_orthog : p28_imp% p28_ref_38 p28_cand_38 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_38 forbid CKMMatrix.uRow_tRow_orthog : p28_imp% p28_cand_38 p28_ref_38 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_39 : Prop := p28_decl% CKMMatrix.uRow_tRow_orthog
p28_prop p28_cand_39 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_39 forbid CKMMatrix.uRow_tRow_orthog : p28_imp% p28_ref_39 p28_cand_39 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_39 forbid CKMMatrix.uRow_tRow_orthog : p28_imp% p28_cand_39 p28_ref_39 := p28_link%
end CKMMatrix
end
noncomputable section
namespace ClassicalMechanics.VisViva
abbrev p28_ref_40 : Prop := p28_decl% ClassicalMechanics.VisViva.speedCircular_sq
p28_prop p28_cand_40 "∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg ^ 2 = sys.G * sys.M / cfg.r"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_40 forbid ClassicalMechanics.VisViva.speedCircular_sq : p28_imp% p28_ref_40 p28_cand_40 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_40 forbid ClassicalMechanics.VisViva.speedCircular_sq : p28_imp% p28_cand_40 p28_ref_40 := p28_link%
end ClassicalMechanics.VisViva
end
noncomputable section
namespace ClassicalMechanics.VisViva
abbrev p28_ref_41 : Prop := p28_decl% ClassicalMechanics.VisViva.speedCircular_sq
p28_prop p28_cand_41 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_41 forbid ClassicalMechanics.VisViva.speedCircular_sq : p28_imp% p28_ref_41 p28_cand_41 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_41 forbid ClassicalMechanics.VisViva.speedCircular_sq : p28_imp% p28_cand_41 p28_ref_41 := p28_link%
end ClassicalMechanics.VisViva
end
noncomputable section
namespace ACCSystem.Sols
abbrev p28_ref_42 : Prop := p28_decl% ACCSystem.Sols.ext
p28_prop p28_cand_42 "∀ {χ : ACCSystem} {S T : χ.Sols}, S.val = T.val → S = T"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_42 forbid ACCSystem.Sols.ext : p28_imp% p28_ref_42 p28_cand_42 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_42 forbid ACCSystem.Sols.ext : p28_imp% p28_cand_42 p28_ref_42 := p28_link%
end ACCSystem.Sols
end
noncomputable section
namespace ACCSystem.Sols
abbrev p28_ref_43 : Prop := p28_decl% ACCSystem.Sols.ext
p28_prop p28_cand_43 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_43 forbid ACCSystem.Sols.ext : p28_imp% p28_ref_43 p28_cand_43 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_43 forbid ACCSystem.Sols.ext : p28_imp% p28_cand_43 p28_ref_43 := p28_link%
end ACCSystem.Sols
end
noncomputable section
namespace Space
open MeasureTheory Function
abbrev p28_ref_44 : Prop := p28_decl% Space.normRegularizedPow_pos
p28_prop p28_cand_44 "∀ (d : ℕ) (ε : ℝˣ) (s : ℝ) (x : Space d), 0 < Space.normRegularizedPow d (↑ε) s x"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_44 forbid Space.normRegularizedPow_pos : p28_imp% p28_ref_44 p28_cand_44 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_44 forbid Space.normRegularizedPow_pos : p28_imp% p28_cand_44 p28_ref_44 := p28_link%
end Space
end
noncomputable section
namespace Space
open MeasureTheory Function
abbrev p28_ref_45 : Prop := p28_decl% Space.normRegularizedPow_pos
p28_prop p28_cand_45 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_45 forbid Space.normRegularizedPow_pos : p28_imp% p28_ref_45 p28_cand_45 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_45 forbid Space.normRegularizedPow_pos : p28_imp% p28_cand_45 p28_ref_45 := p28_link%
end Space
end
noncomputable section
namespace ACCSystemQuad.QuadSols
abbrev p28_ref_46 : Prop := p28_decl% ACCSystemQuad.QuadSols.quadSol
p28_prop p28_cand_46 "∀ {χ : ACCSystemQuad} (self : χ.QuadSols) (i : Fin χ.numberQuadratic), (χ.quadraticACCs i) self.val = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_46 forbid ACCSystemQuad.QuadSols.quadSol : p28_imp% p28_ref_46 p28_cand_46 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_46 forbid ACCSystemQuad.QuadSols.quadSol : p28_imp% p28_cand_46 p28_ref_46 := p28_link%
end ACCSystemQuad.QuadSols
end
noncomputable section
namespace ACCSystemQuad.QuadSols
abbrev p28_ref_47 : Prop := p28_decl% ACCSystemQuad.QuadSols.quadSol
p28_prop p28_cand_47 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_47 forbid ACCSystemQuad.QuadSols.quadSol : p28_imp% p28_ref_47 p28_cand_47 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_47 forbid ACCSystemQuad.QuadSols.quadSol : p28_imp% p28_cand_47 p28_ref_47 := p28_link%
end ACCSystemQuad.QuadSols
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
abbrev p28_ref_48 : Prop := p28_decl% Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors
p28_prop p28_cand_48 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] (v : Fin d → E) (x : (Physlib.CondensedMatter.Crystal.bravais d).Site),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).position x = ∑ j, x.cell j • v j"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_48 forbid Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors : p28_imp% p28_ref_48 p28_cand_48 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_48 forbid Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors : p28_imp% p28_cand_48 p28_ref_48 := p28_link%
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
abbrev p28_ref_49 : Prop := p28_decl% Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors
p28_prop p28_cand_49 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_49 forbid Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors : p28_imp% p28_ref_49 p28_cand_49 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_49 forbid Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors : p28_imp% p28_cand_49 p28_ref_49 := p28_link%
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
abbrev p28_ref_50 : Prop := p28_decl% Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor
p28_prop p28_cand_50 "∀ {a₀ σ Λ : ℝ} {c : SpeedOfLight},\n  0 < Λ → a₀ ≠ 0 → σ = 1 ∨ σ = -1 → ∀ (t : Time), Cosmology.FLRW.FriedmannEquation.decelerationParameter (Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor a₀ σ Λ c) t = -1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_50 forbid Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor : p28_imp% p28_ref_50 p28_cand_50 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_50 forbid Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor : p28_imp% p28_cand_50 p28_ref_50 := p28_link%
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace Cosmology.FLRW.FriedmannEquation
open Real Time
abbrev p28_ref_51 : Prop := p28_decl% Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor
p28_prop p28_cand_51 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_51 forbid Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor : p28_imp% p28_ref_51 p28_cand_51 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_51 forbid Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor : p28_imp% p28_cand_51 p28_ref_51 := p28_link%
end Cosmology.FLRW.FriedmannEquation
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_52 : Prop := p28_decl% CKMMatrix.tRow_normalized
p28_prop p28_cand_52 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.tRow = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_52 forbid CKMMatrix.tRow_normalized : p28_imp% p28_ref_52 p28_cand_52 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_52 forbid CKMMatrix.tRow_normalized : p28_imp% p28_cand_52 p28_ref_52 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_53 : Prop := p28_decl% CKMMatrix.tRow_normalized
p28_prop p28_cand_53 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_53 forbid CKMMatrix.tRow_normalized : p28_imp% p28_ref_53 p28_cand_53 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_53 forbid CKMMatrix.tRow_normalized : p28_imp% p28_cand_53 p28_ref_53 := p28_link%
end CKMMatrix
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
abbrev p28_ref_54 : Prop := p28_decl% Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff
p28_prop p28_cand_54 "∀ {d : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : Fin d → E),\n  (Physlib.CondensedMatter.Crystal.Embedding.ofVectors v).IsSpaceFilling ↔ Submodule.span ℝ (Set.range v) = ⊤"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_54 forbid Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff : p28_imp% p28_ref_54 p28_cand_54 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_54 forbid Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff : p28_imp% p28_cand_54 p28_ref_54 := p28_link%
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace Physlib.CondensedMatter.Crystal.Embedding
abbrev p28_ref_55 : Prop := p28_decl% Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff
p28_prop p28_cand_55 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_55 forbid Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff : p28_imp% p28_ref_55 p28_cand_55 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_55 forbid Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff : p28_imp% p28_cand_55 p28_ref_55 := p28_link%
end Physlib.CondensedMatter.Crystal.Embedding
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
abbrev p28_ref_56 : Prop := p28_decl% LinearPMap.resolventSet_eq_empty
p28_prop p28_cand_56 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, ¬T.IsClosed → T.resolventSet = ∅"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_56 forbid LinearPMap.resolventSet_eq_empty : p28_imp% p28_ref_56 p28_cand_56 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_56 forbid LinearPMap.resolventSet_eq_empty : p28_imp% p28_cand_56 p28_ref_56 := p28_link%
end LinearPMap
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
abbrev p28_ref_57 : Prop := p28_decl% LinearPMap.resolventSet_eq_empty
p28_prop p28_cand_57 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_57 forbid LinearPMap.resolventSet_eq_empty : p28_imp% p28_ref_57 p28_cand_57 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_57 forbid LinearPMap.resolventSet_eq_empty : p28_imp% p28_cand_57 p28_ref_57 := p28_link%
end LinearPMap
end
noncomputable section
namespace ACCSystem.Hom
abbrev p28_ref_58 : Prop := p28_decl% ACCSystem.Hom.commute
p28_prop p28_cand_58 "∀ {χ η : ACCSystem} (self : χ.Hom η), ⇑self.charges ∘ ⇑χ.solsIncl = ⇑η.solsIncl ∘ self.anomalyFree"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_58 forbid ACCSystem.Hom.commute : p28_imp% p28_ref_58 p28_cand_58 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_58 forbid ACCSystem.Hom.commute : p28_imp% p28_cand_58 p28_ref_58 := p28_link%
end ACCSystem.Hom
end
noncomputable section
namespace ACCSystem.Hom
abbrev p28_ref_59 : Prop := p28_decl% ACCSystem.Hom.commute
p28_prop p28_cand_59 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_59 forbid ACCSystem.Hom.commute : p28_imp% p28_ref_59 p28_cand_59 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_59 forbid ACCSystem.Hom.commute : p28_imp% p28_cand_59 p28_ref_59 := p28_link%
end ACCSystem.Hom
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
abbrev p28_ref_60 : Prop := p28_decl% RigidBodyMotion.velocity_of_orientation_const
p28_prop p28_cand_60 "∀ {d : ℕ} (M : RigidBodyMotion d) (y : Space d) (R : ↥(Matrix.specialOrthogonalGroup (Fin d) ℝ)), (M.orientation = fun x => R) → M.velocity y = M.centerOfMassVelocity"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_60 forbid RigidBodyMotion.velocity_of_orientation_const : p28_imp% p28_ref_60 p28_cand_60 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_60 forbid RigidBodyMotion.velocity_of_orientation_const : p28_imp% p28_cand_60 p28_ref_60 := p28_link%
end RigidBodyMotion
end
noncomputable section
namespace RigidBodyMotion
open Time Manifold Matrix RigidBody InnerProductSpace
abbrev p28_ref_61 : Prop := p28_decl% RigidBodyMotion.velocity_of_orientation_const
p28_prop p28_cand_61 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_61 forbid RigidBodyMotion.velocity_of_orientation_const : p28_imp% p28_ref_61 p28_cand_61 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_61 forbid RigidBodyMotion.velocity_of_orientation_const : p28_imp% p28_cand_61 p28_ref_61 := p28_link%
end RigidBodyMotion
end
noncomputable section
open Matrix Complex
abbrev p28_ref_62 : Prop := p28_decl% diagPhase_zero
p28_prop p28_cand_62 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_62 forbid diagPhase_zero : p28_imp% p28_ref_62 p28_cand_62 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_62 forbid diagPhase_zero : p28_imp% p28_cand_62 p28_ref_62 := p28_link%
end
noncomputable section
open Matrix Complex
abbrev p28_ref_63 : Prop := p28_decl% diagPhase_zero
p28_prop p28_cand_63 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_63 forbid diagPhase_zero : p28_imp% p28_ref_63 p28_cand_63 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_63 forbid diagPhase_zero : p28_imp% p28_cand_63 p28_ref_63 := p28_link%
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_64 : Prop := p28_decl% CKMMatrix.tRow_cRow_orthog
p28_prop p28_cand_64 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.cRow = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_64 forbid CKMMatrix.tRow_cRow_orthog : p28_imp% p28_ref_64 p28_cand_64 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_64 forbid CKMMatrix.tRow_cRow_orthog : p28_imp% p28_cand_64 p28_ref_64 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_65 : Prop := p28_decl% CKMMatrix.tRow_cRow_orthog
p28_prop p28_cand_65 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_65 forbid CKMMatrix.tRow_cRow_orthog : p28_imp% p28_ref_65 p28_cand_65 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_65 forbid CKMMatrix.tRow_cRow_orthog : p28_imp% p28_cand_65 p28_ref_65 := p28_link%
end CKMMatrix
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
abbrev p28_ref_66 : Prop := p28_decl% SULieAlgebra.trace_toMatrixℂ
p28_prop p28_cand_66 "∀ {n : ℕ} (A : SULieAlgebra.Complexification n), (SULieAlgebra.toMatrixℂ A).trace = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_66 forbid SULieAlgebra.trace_toMatrixℂ : p28_imp% p28_ref_66 p28_cand_66 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_66 forbid SULieAlgebra.trace_toMatrixℂ : p28_imp% p28_cand_66 p28_ref_66 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
abbrev p28_ref_67 : Prop := p28_decl% SULieAlgebra.trace_toMatrixℂ
p28_prop p28_cand_67 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_67 forbid SULieAlgebra.trace_toMatrixℂ : p28_imp% p28_ref_67 p28_cand_67 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_67 forbid SULieAlgebra.trace_toMatrixℂ : p28_imp% p28_cand_67 p28_ref_67 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace FluidDynamics.FluidFlow
open Space
open Time
abbrev p28_ref_68 : Prop := p28_decl% FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation
p28_prop p28_cand_68 "∀ (d : ℕ) (fluid : FluidDynamics.FluidFlow d), FluidDynamics.FluidFlow.SmoothContinuityEquation d fluid → FluidDynamics.FluidFlow.ClassicalContinuityEquation d fluid"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_68 forbid FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation : p28_imp% p28_ref_68 p28_cand_68 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_68 forbid FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation : p28_imp% p28_cand_68 p28_ref_68 := p28_link%
end FluidDynamics.FluidFlow
end
noncomputable section
namespace FluidDynamics.FluidFlow
open Space
open Time
abbrev p28_ref_69 : Prop := p28_decl% FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation
p28_prop p28_cand_69 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_69 forbid FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation : p28_imp% p28_ref_69 p28_cand_69 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_69 forbid FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation : p28_imp% p28_cand_69 p28_ref_69 := p28_link%
end FluidDynamics.FluidFlow
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
abbrev p28_ref_70 : Prop := p28_decl% SULieAlgebra.commute_of_forall_commute_val
p28_prop p28_cand_70 "∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}, (∀ (x : SULieAlgebra n ℂ), Commute M ↑x) → ∀ (N : Matrix (Fin n) (Fin n) ℂ), Commute M N"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_70 forbid SULieAlgebra.commute_of_forall_commute_val : p28_imp% p28_ref_70 p28_cand_70 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_70 forbid SULieAlgebra.commute_of_forall_commute_val : p28_imp% p28_cand_70 p28_ref_70 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace SULieAlgebra
open Matrix TensorProduct ComplexStarModule
abbrev p28_ref_71 : Prop := p28_decl% SULieAlgebra.commute_of_forall_commute_val
p28_prop p28_cand_71 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_71 forbid SULieAlgebra.commute_of_forall_commute_val : p28_imp% p28_ref_71 p28_cand_71 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_71 forbid SULieAlgebra.commute_of_forall_commute_val : p28_imp% p28_cand_71 p28_ref_71 := p28_link%
end SULieAlgebra
end
noncomputable section
namespace LinearPMap.IsClosed
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
abbrev p28_ref_72 : Prop := p28_decl% LinearPMap.IsClosed.resolventSet_eq'
p28_prop p28_cand_72 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}, T.IsClosed → T.resolventSet = T.regularityDomain ∩ T.defectNumber ⁻¹' {0}"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_72 forbid LinearPMap.IsClosed.resolventSet_eq' : p28_imp% p28_ref_72 p28_cand_72 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_72 forbid LinearPMap.IsClosed.resolventSet_eq' : p28_imp% p28_cand_72 p28_ref_72 := p28_link%
end LinearPMap.IsClosed
end
noncomputable section
namespace LinearPMap.IsClosed
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
abbrev p28_ref_73 : Prop := p28_decl% LinearPMap.IsClosed.resolventSet_eq'
p28_prop p28_cand_73 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_73 forbid LinearPMap.IsClosed.resolventSet_eq' : p28_imp% p28_ref_73 p28_cand_73 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_73 forbid LinearPMap.IsClosed.resolventSet_eq' : p28_imp% p28_cand_73 p28_ref_73 := p28_link%
end LinearPMap.IsClosed
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_74 : Prop := p28_decl% CKMMatrix.tRow_uRow_orthog
p28_prop p28_cand_74 "∀ (V : CKMMatrix), (starRingEnd (Fin 3 → ℂ)) V.tRow ⬝ᵥ V.uRow = 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_74 forbid CKMMatrix.tRow_uRow_orthog : p28_imp% p28_ref_74 p28_cand_74 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_74 forbid CKMMatrix.tRow_uRow_orthog : p28_imp% p28_cand_74 p28_ref_74 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_75 : Prop := p28_decl% CKMMatrix.tRow_uRow_orthog
p28_prop p28_cand_75 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_75 forbid CKMMatrix.tRow_uRow_orthog : p28_imp% p28_ref_75 p28_cand_75 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_75 forbid CKMMatrix.tRow_uRow_orthog : p28_imp% p28_cand_75 p28_ref_75 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_76 : Prop := p28_decl% CKMMatrix.rows_linearly_independent
p28_prop p28_cand_76 "∀ (V : CKMMatrix), LinearIndependent ℂ V.rows"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_76 forbid CKMMatrix.rows_linearly_independent : p28_imp% p28_ref_76 p28_cand_76 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_76 forbid CKMMatrix.rows_linearly_independent : p28_imp% p28_cand_76 p28_ref_76 := p28_link%
end CKMMatrix
end
noncomputable section
namespace CKMMatrix
open Matrix Complex ComplexConjugate Module
open CKMMatrix
abbrev p28_ref_77 : Prop := p28_decl% CKMMatrix.rows_linearly_independent
p28_prop p28_cand_77 "∀ (m : ℕ), Space.oddNormIteratedLaplacianCoeff m ≠ 0"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_77 forbid CKMMatrix.rows_linearly_independent : p28_imp% p28_ref_77 p28_cand_77 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_77 forbid CKMMatrix.rows_linearly_independent : p28_imp% p28_cand_77 p28_ref_77 := p28_link%
end CKMMatrix
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
abbrev p28_ref_78 : Prop := p28_decl% LinearPMap.ball_subset_regularityDomain
p28_prop p28_cand_78 "∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {z : ℂ} {c : ℝ}, T.IsLowerBound z c → Metric.ball z c ⊆ T.regularityDomain"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_78 forbid LinearPMap.ball_subset_regularityDomain : p28_imp% p28_ref_78 p28_cand_78 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_78 forbid LinearPMap.ball_subset_regularityDomain : p28_imp% p28_cand_78 p28_ref_78 := p28_link%
end LinearPMap
end
noncomputable section
namespace LinearPMap
open Submodule
open Metric
open InnerProductSpace
open Complex
open ComplexConjugate
open Set
open Pointwise
abbrev p28_ref_79 : Prop := p28_decl% LinearPMap.ball_subset_regularityDomain
p28_prop p28_cand_79 "(diagPhase fun x => 0) = 1"
set_option maxHeartbeats 80000 in
p28_prove p28_forward_79 forbid LinearPMap.ball_subset_regularityDomain : p28_imp% p28_ref_79 p28_cand_79 := p28_link%
set_option maxHeartbeats 80000 in
p28_prove p28_backward_79 forbid LinearPMap.ball_subset_regularityDomain : p28_imp% p28_cand_79 p28_ref_79 := p28_link%
end LinearPMap
end
run_cmd Lean.logInfo "P28_BATCH_COMPLETE"
