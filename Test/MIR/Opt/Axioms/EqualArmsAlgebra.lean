import Moist.Verified.EqualArmsAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyEqualArms e) :=
  @Moist.Verified.EqualArmsAlgebra.simplifyEqualArms_refines

run_cmd do
  let checked := [
    ``Moist.Verified.EqualArmsAlgebra.simplifyEqualArms_refines,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.knownUnit_sound,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.resolveNullaryConstr_sound,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.resolveNonNegIntLit_sound,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.case_all_error_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.case_equal_arms_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.caseEqualArmsRewrite_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.ite_delay_equal_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.ite_pure_equal_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.chooseList_delay_equal_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.chooseData_delay_equal_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.builtinEqualArmsRewrite_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.eval_countSetBits_nonneg_bounded,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.dropList_dropList_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.dropList_empty_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.lessThan_lengthOf_zero_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.lessThanEquals_zero_lengthOf_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.lessThan_countSetBits_zero_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.lessThanEquals_zero_countSetBits_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.listCmpAlgebraRewrite_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.equalArmsRewrite_factRel,
    ``Moist.Verified.ShapeFacts.EqualArmsAlgebra.equalArmsWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
