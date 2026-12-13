import Moist.Verified.ListConstructAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyListConstruct e) :=
  @Moist.Verified.ListConstructAlgebra.simplifyListConstruct_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ListConstructAlgebra.simplifyListConstruct_refines,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.dropList_one_mkCons_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.dropList_succ_mkCons_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.dropList_mkNil_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.case_mkCons_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.case_mkPairData_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.case_mkNil_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.consFact_mkCons_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.case_var_consFact_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.appRewrite_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.caseRewrite_lcaRel,
    ``Moist.Verified.ShapeFacts.ListConstructAlgebra.walk_lcaRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
