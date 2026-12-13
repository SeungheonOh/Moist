import Moist.Verified.PartialBuiltinSplitSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.PartialBuiltinSplit.splitPartialBuiltins_refines,
    ``Moist.Verified.PartialBuiltinSplit.splitWalk_refines,
    ``Moist.Verified.PartialBuiltinSplit.mirCtxRefines_splitPartialBuiltin,
    ``Moist.Verified.PartialBuiltinSplit.openRefines_split_partial_builtin]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
