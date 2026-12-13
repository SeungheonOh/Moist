import Moist.Verified.ValueDeepAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyValueDeep e) :=
  @Moist.Verified.ValueDeepAlgebra.simplifyValueDeep_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ValueDeepAlgebra.simplifyValueDeep_refines,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.insertCoin_nonNeg,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.scaleValue_nonNeg,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.unionValue_nonNeg,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.insertCoin_totalSize_le,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.scaleValue_totalSize_le,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.unionValue_totalSize_le,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.scaleValue_empty,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.valueContains_empty_right,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.valueContains_empty_left,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.lookupCoin_insertCoin_nonzero,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.insertCoin_insertCoin_overwrite,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.unValueData_valueData,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.knownNonNegValue_sound,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.knownShortKey_sound,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.maxValueSize_sound,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.scaleValue_empty_factRel,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.valueContains_empty_right_factRel,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.valueContains_empty_left_factRel,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.lookupCoin_insertCoin_nonzero_factRel,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.insertCoin_insertCoin_factRel,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.unValueData_valueData_factRel,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.valueDeepRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ValueDeepAlgebra.valueDeepWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
