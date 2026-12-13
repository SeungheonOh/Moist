import Moist.Verified.StaticArgsExtSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.StaticArgsExt.Rel.closedAt,
    ``Moist.Verified.StaticArgsExt.rel_eval,
    ``Moist.Verified.StaticArgsExt.body_rel,
    ``Moist.Verified.StaticArgsExt.openRefines_static_second,
    ``Moist.Verified.MIR.StaticArgsExt.lower_var,
    ``Moist.Verified.MIR.StaticArgsExt.lower_call_vars,
    ``Moist.Verified.MIR.StaticArgsExt.lower_rel,
    ``Moist.Verified.MIR.staticArgumentSecond_local,
    ``Moist.Verified.MIR.staticArgumentsSecondRoot_refines,
    ``Moist.Verified.MIR.staticArgumentsSecondCore_refines,
    ``Moist.Verified.MIR.staticArgumentsSecond_refines,
    ``Moist.Verified.MIR.staticArgumentsExt_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
