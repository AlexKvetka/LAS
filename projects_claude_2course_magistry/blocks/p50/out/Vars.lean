import P50Imports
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

#p50_binders Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations
#p50_binders Space.eq_grad_integral_of_curl_zero
#p50_binders Module.Basis.isPerfPair_coordPairing
#p50_binders LinearPMap.spectrum_eq_univ
#p50_binders CKMMatrix.cRow_uRow_orthog
#p50_binders CKMMatrix.cRow_tRow_orthog
#p50_binders Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann
#p50_binders Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective
#p50_binders Space.distCurl_distGrad_eq_zero
#p50_binders ACCSystemLinear.LinSols.linearSol
#p50_binders CKMMatrix.cRow_normalized
#p50_binders Cosmology.FLRW.friedmannSolution_deSitter
#p50_binders Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor
#p50_binders RigidBodyMotion.massDistribution_mass
#p50_binders CKMMatrix.uRow_cRow_orthog
#p50_binders RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const
#p50_binders CKMMatrix.uRow_normalized
#p50_binders hasGradientAt_coord
#p50_binders Space.oddNormIteratedLaplacianCoeff_ne_zero
#p50_binders CKMMatrix.uRow_tRow_orthog
#p50_binders ClassicalMechanics.VisViva.speedCircular_sq
#p50_binders ACCSystem.Sols.ext
#p50_binders Space.normRegularizedPow_pos
#p50_binders ACCSystemQuad.QuadSols.quadSol
#p50_binders Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors
#p50_binders Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor
#p50_binders CKMMatrix.tRow_normalized
#p50_binders Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff
#p50_binders LinearPMap.resolventSet_eq_empty
#p50_binders ACCSystem.Hom.commute
#p50_binders RigidBodyMotion.velocity_of_orientation_const
#p50_binders diagPhase_zero
#p50_binders CKMMatrix.tRow_cRow_orthog
#p50_binders SULieAlgebra.trace_toMatrixℂ
#p50_binders FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation
#p50_binders SULieAlgebra.commute_of_forall_commute_val
#p50_binders LinearPMap.IsClosed.resolventSet_eq'
#p50_binders CKMMatrix.tRow_uRow_orthog
#p50_binders CKMMatrix.rows_linearly_independent
#p50_binders LinearPMap.ball_subset_regularityDomain
