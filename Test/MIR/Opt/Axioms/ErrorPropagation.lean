import Moist.Verified.ErrorPropagationSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.propagateErrors e) :=
  @Moist.Verified.ErrorPropagation.propagateErrors_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ErrorPropagation.force_error_refines,
    ``Moist.Verified.ErrorPropagation.app_error_left_refines,
    ``Moist.Verified.ErrorPropagation.app_pure_error_right_refines,
    ``Moist.Verified.ErrorPropagation.constr_error_prefix_refines,
    ``Moist.Verified.ErrorPropagation.let_pure_prefix_error_refines,
    ``Moist.Verified.ErrorPropagation.let_all_pure_body_error_refines,
    ``Moist.Verified.ErrorPropagation.errorPropRoot_refines,
    ``Moist.Verified.ErrorPropagation.propagateErrors_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
