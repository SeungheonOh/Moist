import Moist.Verified.ByteStringDeepAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.ByteStringDeepAlgebra.simplifyByteDeep_refines,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.andPadStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.eqAppendCancelStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.eqAppendLitStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.consConsCmpStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.consLitMatchStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.readBitComplementStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.shiftReplicateStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.byteDeepLoop_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.readBitComplementRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.byteDeepRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringDeepAlgebra.byteDeepWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
