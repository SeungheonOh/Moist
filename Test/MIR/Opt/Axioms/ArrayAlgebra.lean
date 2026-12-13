import Moist.Verified.ArrayAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyArrayAlgebra e) :=
  @Moist.Verified.ArrayAlgebra.simplifyArrayAlgebra_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ArrayAlgebra.simplifyArrayAlgebra_refines,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.knownUnit_sound,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.knownArray_sound,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.knownBoundedList_sound,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.knownBoundedArray_sound,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.lengthOfArray_constArray_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.indexArray_constArray_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.lengthOfArray_listToArray_mkCons_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.lengthOfArray_listToArray_mkNil_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.indexArray_listToArray_mkCons_zero_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.indexArray_listToArray_mkCons_succ_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.lessThan_lengthOfArray_zero_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.lessThanEquals_zero_lengthOfArray_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.arrayAlgebraRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ArrayAlgebra.arrayAlgebraWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
