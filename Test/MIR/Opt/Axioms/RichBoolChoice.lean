import Moist.Verified.RichBoolChoiceSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.lowerRichBoolChoices e) :=
  @Moist.Verified.RichBoolChoice.lowerRichBoolChoices_refines

run_cmd do
  let checked := [
    ``Moist.Verified.RichBoolChoice.lowerRichBoolChoices_refines,
    ``Moist.Verified.RichBoolChoice.lowerRichBoolChoicesWalk_factRel,
    ``Moist.Verified.RichBoolChoice.richBoolRewrite_factRel,
    ``Moist.Verified.RichBoolChoice.richBool_ite_factRel,
    ``Moist.Verified.RichBoolChoice.richBool_idCase_factRel,
    ``Moist.Verified.RichBoolChoice.richBool_constCase_factRel,
    ``Moist.Verified.RichBoolChoice.knownBoolRich_sound]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
