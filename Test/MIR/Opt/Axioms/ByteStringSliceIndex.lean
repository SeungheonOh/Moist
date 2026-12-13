import Moist.Verified.ByteStringSliceIndexSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyByteSliceIndex e) :=
  @Moist.Verified.ByteStringSliceIndex.simplifyByteSliceIndex_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ByteStringSliceIndex.simplifyByteSliceIndex_refines,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.maxByteStringSize_le_bound,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.maxByteStringSize_sound,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.strictlyBoundedByteString_sound,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.boundedByteString_sound,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.knownWord8_sound,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.indexCons_zero_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.indexCons_succ_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.indexReplicate_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.sliceSlice_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.sliceCons_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.sliceAppend_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.byteSliceIndexRewriteStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.byteSliceIndexRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ByteStringSliceIndex.byteSliceIndexWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
