import Moist.Verified.StrictLetHoistSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.hoistStrictLets e) :=
  @Moist.Verified.StrictLetHoist.hoistStrictLets_refines

run_cmd do
  let checked := [
    ``Moist.Verified.StrictLetHoist.ctxRefines_hoist_appArg_pure,
    ``Moist.Verified.StrictLetHoist.ctxRefines_hoist_constr_pure,
    ``Moist.Verified.StrictLetHoist.mirCtxRefines_hoist_pure,
    ``Moist.Verified.StrictLetHoist.mirCtxRefines_hoist_wrapLet_pure,
    ``Moist.Verified.StrictLetHoist.hoistApp_refines,
    ``Moist.Verified.StrictLetHoist.hoistConstr_refines,
    ``Moist.Verified.StrictLetHoist.hoistStrictLetsRoot_refines,
    ``Moist.Verified.StrictLetHoist.hoistStrictLetsCore_refines,
    ``Moist.Verified.StrictLetHoist.hoistStrictLets_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
