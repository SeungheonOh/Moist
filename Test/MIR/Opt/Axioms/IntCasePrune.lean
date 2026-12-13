import Moist.Verified.IntCasePruneSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.pruneIntCases e) :=
  @Moist.Verified.IntCasePrune.pruneIntCases_refines

run_cmd do
  let checked := [
    ``Moist.Verified.IntCasePrune.pruneIntCases_refines,
    ``Moist.Verified.ShapeFacts.IntCasePrune.CPRel.to_factRel,
    ``Moist.Verified.ShapeFacts.IntCasePrune.walk_cprel,
    ``Moist.Verified.ShapeFacts.IntCasePrune.case_var_int_out_of_range_cprel,
    ``Moist.Verified.ShapeFacts.IntCasePrune.case_var_int_exact_cprel,
    ``Moist.Verified.ShapeFacts.IntCasePrune.case_var_int_alts_cprel,
    ``Moist.Verified.ShapeFacts.IntCasePrune.case_branch1_cprel,
    ``Moist.Verified.ShapeFacts.IntCasePrune.case_branch2_cprel,
    ``Moist.Verified.ShapeFacts.IntCasePrune.boundsImpliesOutOfRange_sound,
    ``Moist.Verified.ShapeFacts.IntCasePrune.boundsExactTag?_sound,
    ``Moist.Verified.ShapeFacts.IntCasePrune.boundsImpliesNeq_sound]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
