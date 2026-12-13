import Moist.Verified.StaticArgsFourthSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.StaticArgsFourth.Rel.closedAt,
    ``Moist.Verified.StaticArgsFourth.rel_eval,
    ``Moist.Verified.StaticArgsFourth.body_rel,
    ``Moist.Verified.StaticArgsFourth.openRefines_static_fourth,
    ``Moist.Verified.StaticArgsFourth.lower_var,
    ``Moist.Verified.StaticArgsFourth.lower_call_vars,
    ``Moist.Verified.StaticArgsFourth.lower_rel,
    ``Moist.Verified.StaticArgsFourth.staticArgumentFourth_local,
    ``Moist.Verified.StaticArgsFourth.staticArgumentsFourthRoot_refines,
    ``Moist.Verified.StaticArgsFourth.staticArgumentsFourthCore_refines,
    ``Moist.Verified.StaticArgsFourth.staticArgumentsFourth_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
