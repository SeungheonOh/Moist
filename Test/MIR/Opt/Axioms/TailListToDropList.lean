import Moist.Verified.TailListToDropListSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyTailListToDropList e) :=
  @Moist.Verified.TailListToDropList.simplifyTailListToDropList_refines

run_cmd do
  let checked := [
    ``Moist.Verified.TailListToDropList.evalBuiltin_headList_cons,
    ``Moist.Verified.TailListToDropList.evalBuiltin_headList_nil,
    ``Moist.Verified.TailListToDropList.evalBuiltin_tailList_cons,
    ``Moist.Verified.TailListToDropList.evalBuiltin_tailList_nil,
    ``Moist.Verified.TailListToDropList.evalBuiltin_dropList_nonneg,
    ``Moist.Verified.TailListToDropList.evalBuiltin_tailList_nonlist,
    ``Moist.Verified.TailListToDropList.evalBuiltin_dropList_nonlist,
    ``Moist.Verified.TailListToDropList.op_applyTailList_refines,
    ``Moist.Verified.TailListToDropList.op_tailList_dropList_refines,
    ``Moist.Verified.TailListToDropList.op_dropList_tailList_refines,
    ``Moist.Verified.TailListToDropList.tailDropRootStep_refines,
    ``Moist.Verified.TailListToDropList.tailDropRoot_refines,
    ``Moist.Verified.TailListToDropList.simplifyTailListToDropList_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
