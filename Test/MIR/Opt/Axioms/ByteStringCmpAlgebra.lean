import Moist.Verified.ByteStringCmpAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.ByteStringCmpAlgebra.simplifyByteCmp_refines,
    ``Moist.Verified.ShapeFacts.ByteStringCmpAlgebra.maxByteStringSize_sound,
    ``Moist.Verified.ShapeFacts.ByteStringCmpAlgebra.strictlyBoundedByteString_sound,
    ``Moist.Verified.ShapeFacts.ByteStringCmpAlgebra.boundedByteString_sound,
    ``Moist.Verified.ShapeFacts.ByteStringCmpAlgebra.knownWord8_sound,
    ``Moist.Verified.ShapeFacts.ByteStringCmpAlgebra.lessThanStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringCmpAlgebra.equalsByteStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringCmpAlgebra.byteCmpRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringCmpAlgebra.byteCmpWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
