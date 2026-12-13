import Moist.Verified.ArrayDeepAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyArrayDeep e) :=
  @Moist.Verified.ArrayDeepAlgebra.simplifyArrayDeep_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ArrayDeepAlgebra.simplifyArrayDeep_refines,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.eval_dropList_nonneg,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.eval_indexArray_neg,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.eval_lessThan_neg_nonneg,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.eval_lessThanEquals_nonneg_neg,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.eval_equals_nonneg_neg,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.eval_equals_neg_nonneg,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.lengthOfArray_listToArray_constList_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.indexArray_listToArray_constList_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.indexArray_listToArray_dropList_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.indexArray_neg_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.lessThan_neg_lengthOfArray_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.lessThanEquals_lengthOfArray_neg_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.equals_lengthOfArray_neg_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.equals_neg_lengthOfArray_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.arrayDeepDecreasingStep_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.arrayDeepLoop_factRel,
    ``Moist.Verified.ShapeFacts.ArrayDeepAlgebra.arrayDeepWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
