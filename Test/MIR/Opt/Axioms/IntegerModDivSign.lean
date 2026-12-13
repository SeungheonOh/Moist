import Moist.Verified.IntegerModDivSignSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyIntModDivSign e) :=
  @Moist.Verified.IntegerModDivSign.simplifyIntModDivSign_refines

run_cmd do
  let checked := [
    ``Moist.Verified.IntegerModDivSign.simplifyIntModDivSign_refines,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.eval_mod_add_ok,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.eval_mod_sub_ok,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.eval_mod_mul_zero_ok,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.eval_rem_mul_zero_ok,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.eval_div_mul_cancel_ok,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.eval_quot_mul_cancel_ok,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.eval_mod_pos_bounds_ok,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.sub_sub_var_cancel_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.add_neg_var_zero_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.dist_mul_common_var_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.mod_add_shift_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.mod_sub_shift_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.mod_rem_mul_zero_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.div_quot_mul_cancel_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.mod_lt_const_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.const_le_mod_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.intModDivSignRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerModDivSign.intModDivSignWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
