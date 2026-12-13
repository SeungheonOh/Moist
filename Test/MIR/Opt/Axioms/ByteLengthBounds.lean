import Moist.Verified.ByteLengthBoundsSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyByteLengthBounds e) :=
  @Moist.Verified.ByteLengthBounds.simplifyByteLengthBounds_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ByteLengthBounds.simplifyByteLengthBounds_refines,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.eval_findFirstSetBit_bounded,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.eval_lengthOf_bounded_lb,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.eval_countSetBits_bounded_lb,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.left_lit_cmp_factRel,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.right_lit_cmp_factRel,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.byteLengthCmpResult_sound,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.byteLengthBoundStep_factRel,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.byteLengthBoundsRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ByteLengthBounds.byteLengthWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
