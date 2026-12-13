import Moist.Verified.ControlChoiceAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyControlChoice e) :=
  @Moist.Verified.ControlChoiceAlgebra.simplifyControlChoice_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ControlChoiceAlgebra.simplifyControlChoice_refines,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.knownWellFormedValueLocal_sound,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseList_lit_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseList_mkCons_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseList_mkNil_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseList_known_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseListRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseData_lit_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseData_valueData_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseDataRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.chooseUnitRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.caseChoiceRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.controlChoiceAppRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ControlChoiceAlgebra.controlChoiceWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
