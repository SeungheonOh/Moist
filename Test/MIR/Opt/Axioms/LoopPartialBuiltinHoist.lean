import Moist.Verified.LoopPartialBuiltinHoistSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e
      (Moist.MIR.Advanced.LoopPartialBuiltinHoist.hoistLoopPartialBuiltins e) :=
  @Moist.Verified.LoopPartialBuiltinHoist.hoistLoopPartialBuiltins_refines

run_cmd do
  let checked := [
    ``Moist.Verified.LoopPartialBuiltinHoist.canonArithRoot_refines,
    ``Moist.Verified.LoopPartialBuiltinHoist.canonicalizeLoopArith_refines,
    ``Moist.Verified.LoopPartialBuiltinHoist.hoistOnePartial_refines,
    ``Moist.Verified.LoopPartialBuiltinHoist.hoistFixPartialBuiltins_refines,
    ``Moist.Verified.LoopPartialBuiltinHoist.hoistLoopPartialBuiltins_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
