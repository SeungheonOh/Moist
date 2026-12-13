import Moist.Verified.SumCaseFactsSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifySumCaseFacts e) :=
  @Moist.Verified.SumCaseFacts.simplifySumCaseFacts_refines

run_cmd do
  let checked := [
    ``Moist.Verified.SumCaseFacts.simplifySumCaseFacts_refines,
    ``Moist.Verified.ShapeFacts.SumCaseFacts.sumCaseWalk_sumRel,
    ``Moist.Verified.ShapeFacts.SumCaseFacts.sumCaseBindings_sumRel,
    ``Moist.Verified.ShapeFacts.SumCaseFacts.outer_sum_sumRel,
    ``Moist.Verified.ShapeFacts.SumCaseFacts.dispatch_sum_alternatives,
    ``Moist.Verified.ShapeFacts.SumCaseFacts.case_var_sumFact_some_sumRel,
    ``Moist.Verified.ShapeFacts.SumCaseFacts.case_var_sumFact_none_sumRel,
    ``Moist.Verified.ShapeFacts.SumCaseFacts.sumCaseWalk_fresh]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
