import Moist.Verified.ConstantFoldingSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.MIR.constantFold_refines,
    ``Moist.Verified.MIR.foldDataConstructors_refines,
    ``Moist.Verified.MIR.constantFoldingSegment_refines,
    ``Moist.Verified.MIR.foldConstant_refines,
    ``Moist.Verified.MIR.foldedDataConstructor_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
