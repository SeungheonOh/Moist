import Moist.Verified.UnboxFixTupleSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.UnboxFixTuple.unboxFixTuple e) :=
  @Moist.Verified.MIR.unboxFixTuple_refines

run_cmd do
  let checked := [
    ``Moist.Verified.UnboxFixTuple.openRefines_unbox2,
    ``Moist.Verified.UnboxFixTuple.openRefines_unbox3,
    ``Moist.Verified.MIR.unboxFixTupleRoot_refines,
    ``Moist.Verified.MIR.unboxFixTupleCore_refines,
    ``Moist.Verified.MIR.unboxFixTuple_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
