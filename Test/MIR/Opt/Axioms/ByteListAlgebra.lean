import Moist.Verified.ByteListAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.MIR.byteListAlgebra_refines,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.knownByteString_sound,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.boundedString_sound,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.boundedByteString_sound,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.knownData_sound,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.knownDataPair_sound,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.knownDataList_sound,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.knownPairDataList_sound,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.knownList_sound,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.byteListAlgebraRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ByteListAlgebra.byteListAlgebraWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
