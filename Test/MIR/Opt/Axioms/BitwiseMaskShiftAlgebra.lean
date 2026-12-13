import Moist.Verified.BitwiseMaskShiftAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Axiom Verification for `simplifyBitwiseMaskShift_refines` (W2-M40)

Verifies that `Moist.Verified.BitwiseMaskShiftAlgebra.simplifyBitwiseMaskShift_refines`
and its key supporting soundness lemmas depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and contain zero `sorryAx` or
custom axioms.
-/

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyBitwiseMaskShift e) :=
  @Moist.Verified.BitwiseMaskShiftAlgebra.simplifyBitwiseMaskShift_refines

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name := [
    ``Moist.Verified.BitwiseMaskShiftAlgebra.simplifyBitwiseMaskShift_refines,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.boundedByteString_sound,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.eval_integerToByteString_width8_word64,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.eval_andByteString_absorb,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.eval_orByteString_absorb,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.eval_slice_replicate,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.btiItbNonZero_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.lenItb_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.bitwiseAbsorb_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.sliceReplicate_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.bitwiseMaskShiftRewriteStep_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.bitwiseMaskShiftRewrite_factRel,
    ``Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra.bitwiseMaskShiftWalk_factRel
  ]
  for thm in targets do
    let axioms ← Lean.collectAxioms thm
    let bad := axioms.filter fun ax => !allowed.contains ax
    if !bad.isEmpty then
      throwError "unexpected axioms for {thm}: {bad.toList}"
