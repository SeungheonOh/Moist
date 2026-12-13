import Moist.Verified.StaticArgsThirdSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.StaticArgsThird.Rel.closedAt,
    ``Moist.Verified.StaticArgsThird.rel_eval,
    ``Moist.Verified.StaticArgsThird.body_rel,
    ``Moist.Verified.StaticArgsThird.openRefines_static_third,
    ``Moist.Verified.StaticArgsThird.lower_var,
    ``Moist.Verified.StaticArgsThird.lower_call_vars,
    ``Moist.Verified.StaticArgsThird.lower_rel,
    ``Moist.Verified.StaticArgsThird.staticArgumentThird_local,
    ``Moist.Verified.StaticArgsThird.staticArgumentsThirdRoot_refines,
    ``Moist.Verified.StaticArgsThird.staticArgumentsThirdCore_refines,
    ``Moist.Verified.StaticArgsThird.staticArgumentsThird_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
