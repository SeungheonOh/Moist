import Moist.Verified.TextAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.MIR.textAlgebra_refines,
    ``Moist.Verified.ShapeFacts.knownString_sound,
    ``Moist.Verified.ShapeFacts.knownByteString_sound,
    ``Moist.Verified.ShapeFacts.boundedString_sound,
    ``Moist.Verified.ShapeFacts.boundedByteString_sound]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
