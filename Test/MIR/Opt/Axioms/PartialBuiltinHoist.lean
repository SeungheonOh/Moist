import Moist.Verified.PartialBuiltinHoistSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.hoistPartialBuiltinLets e) :=
  @Moist.Verified.PartialBuiltinHoist.hoistPartialBuiltinLets_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.isTotalPartialBuiltin_halts,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.openRefines_hoist_appArg_halts,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.hoistAppInner_factRefines,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.wellScoped_allBindersDistinct,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.partialBuiltinWalk_perm,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.hoistAppInner_fresh,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.partialBuiltinWalk_fresh,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.hoistPartialBuiltinApp_factRel,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.partialBuiltinBindings_factRel,
    ``Moist.Verified.ShapeFacts.PartialBuiltinHoist.partialBuiltinWalk_factRel,
    ``Moist.Verified.PartialBuiltinHoist.hoistPartialBuiltinLets_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
