import Moist.Verified.IntegerSignParityAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyIntSignParity e) :=
  @Moist.Verified.IntegerSignParityAlgebra.simplifyIntSignParity_refines

run_cmd do
  let checked := [
    ``Moist.Verified.IntegerSignParityAlgebra.simplifyIntSignParity_refines,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.cIntegerOk_of_natAbs_lt_130,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.cIntegerOk_add_mul_of_bounded,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.eval_mod_mul_add_ok,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.eval_div_mul_add_ok,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.reassoc_left_c2_factRel,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.reassoc_sub_left_c2_factRel,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.mul_neg_absorb_factRel,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.cmp_sub_left_factRel,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.mod_mul_add_factRel,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.div_mul_add_factRel,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.intSignParityRewrite_fresh,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.intSignParityWalk_fresh,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.intSignParityRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.intSignParityBindings_factRel,
    ``Moist.Verified.ShapeFacts.IntegerSignParityAlgebra.intSignParityWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
