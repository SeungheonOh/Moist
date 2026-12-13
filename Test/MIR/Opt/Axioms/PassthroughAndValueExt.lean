import Moist.Verified.PassthroughAndValueExtSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyPassthroughValueExt e) :=
  @Moist.Verified.PassthroughAndValueExt.simplifyPassthroughValueExt_refines

run_cmd do
  let checked := [
    ``Moist.Verified.PassthroughAndValueExt.simplifyPassthroughValueExt_refines,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.unionValue_self_eq_scaleValue_two,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.eval_unionValue_self_eq_scaleValue_two,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.unionSelf_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.chooseList_unforced_equal_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.chooseData_unforced_equal_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.force_trace_delay_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.unionSelfRewrite_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.chooseListUnforcedRewrite_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.chooseDataUnforcedRewrite_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.passthroughAppRewrite_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.passthroughForceRewrite_factRel,
    ``Moist.Verified.ShapeFacts.PassthroughAndValueExt.passthroughValueWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
