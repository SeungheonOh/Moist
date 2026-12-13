import Moist.Verified.IntegerMulDivSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyIntMulDiv e) :=
  @Moist.Verified.IntegerMulDiv.simplifyIntMulDiv_refines

run_cmd do
  let checked := [
    ``Moist.Verified.IntegerMulDiv.simplifyIntMulDiv_refines,
    ``Moist.Verified.ShapeFacts.IntegerMulDiv.boundedIntVal_sound,
    ``Moist.Verified.ShapeFacts.IntegerMulDiv.intMulDivRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerMulDiv.intMulDivWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
