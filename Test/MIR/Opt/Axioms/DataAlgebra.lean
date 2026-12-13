import Moist.Verified.DataAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.MIR.dataAlgebra_refines,
    ``Moist.Verified.ShapeFacts.DataAlgebra.knownByteString_sound,
    ``Moist.Verified.ShapeFacts.knownUnit_sound,
    ``Moist.Verified.ShapeFacts.knownDataPair_sound,
    ``Moist.Verified.ShapeFacts.knownData_sound,
    ``Moist.Verified.ShapeFacts.dataAlgebraWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
