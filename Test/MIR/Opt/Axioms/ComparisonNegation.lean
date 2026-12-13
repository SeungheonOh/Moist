import Moist.Verified.ComparisonNegationSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyComparisonNegation e) :=
  @Moist.Verified.ComparisonNegation.simplifyComparisonNegation_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ComparisonNegation.simplifyComparisonNegation_refines,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.eval_negatedCmp_swap,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.negatedCmp_factRel,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.negatedCmpRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.ite_true_false_factRel,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.ite_false_true_factRel,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.iteBoolRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.intOffsetCmpRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.comparisonNegationRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ComparisonNegation.comparisonNegationWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
