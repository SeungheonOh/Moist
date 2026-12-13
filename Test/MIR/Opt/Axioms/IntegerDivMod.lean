import Moist.Verified.IntegerDivModSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyIntDivMod e) :=
  @Moist.Verified.IntegerDivMod.simplifyIntDivMod_refines

run_cmd do
  let checked := [
    ``Moist.Verified.IntegerDivMod.simplifyIntDivMod_refines,
    ``Moist.Verified.ShapeFacts.IntegerDivMod.knownNonZeroBoundedInt_sound,
    ``Moist.Verified.ShapeFacts.IntegerDivMod.intDivModRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerDivMod.intDivModWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
