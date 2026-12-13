import Moist.Verified.IntSwitchCaseSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e
      (Moist.MIR.Advanced.IntSwitchCase.intSwitchCase e) :=
  @Moist.Verified.IntSwitchCase.intSwitchCase_refines

run_cmd do
  let checked := [
    ``Moist.Verified.IntSwitchCase.guarded_intSwitch_refines,
    ``Moist.Verified.IntSwitchCase.intSwitchCaseRoot_refines,
    ``Moist.Verified.IntSwitchCase.intSwitchCase_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
