import Moist.Verified.StringByteCoalesceSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyStringByteCoalesce e) :=
  @Moist.Verified.StringByteCoalesce.simplifyStringByteCoalesce_refines

run_cmd do
  let checked := [
    ``Moist.Verified.StringByteCoalesce.simplifyStringByteCoalesce_refines,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.maxByteStringSize_sound,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.boundedByteString_sound,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.appendByteString_assoc_left_factRel,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.appendByteString_assoc_right_factRel,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.appendString_assoc_left_factRel,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.appendString_assoc_right_factRel,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.cons_appendByteString_factRel,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.appendByteString_encodeUtf8_factRel,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.stringByteCoalesceStep_factRel,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.stringByteCoalesceRewrite_factRel,
    ``Moist.Verified.ShapeFacts.StringByteCoalesce.stringByteCoalesceWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
