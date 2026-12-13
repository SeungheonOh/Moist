import Moist.Verified.BitwiseByteAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyBitwiseByte e) :=
  @Moist.Verified.BitwiseByteAlgebra.simplifyBitwiseByte_refines

run_cmd do
  let checked := [
    ``Moist.Verified.BitwiseByteAlgebra.simplifyBitwiseByte_refines,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.universalBoundedByteString_sound,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.nonNegBoundedInt64_sound,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.boundedSizeByteString_sound,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.smallSizeByteString_sound,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.bitwise_self_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.bitwise_false_empty_left_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.bitwise_false_empty_right_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.orXor_true_empty_left_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.orXor_true_empty_right_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.xor_complement_complement_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.complement_replicateByte_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.lengthOf_shiftRotate_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.rotate_rotate_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.shift_shift_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.countOrFind_replicate_zero_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.writeBits_empty_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.byteStringToInteger_integerToByteString_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.bitwiseByteRewrite_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseByteAlgebra.bitwiseByteWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
