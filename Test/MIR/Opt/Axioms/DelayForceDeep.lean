import Moist.Verified.DelayForceDeepSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyDelayForceDeep e) :=
  @Moist.Verified.DelayForceDeep.simplifyDelayForceDeep_refines

run_cmd do
  let checked := [
    ``Moist.Verified.DelayForceDeep.simplifyDelayForceDeep_refines,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.delayForce_ite_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.delayForce_chooseList_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.delayForce_chooseUnit_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.delayForce_forceChooseUnit_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.delayForce_forceCaseUnit_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.iteDelayRewrite_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.chooseListDelayRewrite_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.chooseUnitImpureRewrite_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.delayForceAppRewrite_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.delayForceRewrite_factRel,
    ``Moist.Verified.ShapeFacts.DelayForceDeep.delayForceDeepWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
