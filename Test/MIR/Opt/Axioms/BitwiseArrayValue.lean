import Moist.Verified.BitwiseArrayValueSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyBitwiseArrayValue e) :=
  @Moist.Verified.BitwiseArrayValue.simplifyBitwiseArrayValue_refines

run_cmd do
  let checked := [
    ``Moist.Verified.BitwiseArrayValue.simplifyBitwiseArrayValue_refines,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.constantValue_evaluates,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.foldConstant_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.boundedString_sound,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.boundedByteString_sound,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.complementBS_involutive,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.appendByteString_left_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.appendByteString_right_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.complementByteString_involutive_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.lengthOf_complementByteString_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.chooseUnit_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.sliceByteString_full_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.bitwiseArrayValueRewrite_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseArrayValue.bitwiseArrayValueWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
