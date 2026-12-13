import Moist.Verified.DataRoundTripSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.DataRoundTrip.simplifyDataRoundTrip_refines,
    ``Moist.Verified.ShapeFacts.DataRoundTrip.evalBuiltin_unwrap_sound,
    ``Moist.Verified.ShapeFacts.DataRoundTrip.evalBuiltin_rewrap_sound,
    ``Moist.Verified.ShapeFacts.DataRoundTrip.evalBuiltin_unwrap_inv,
    ``Moist.Verified.ShapeFacts.DataRoundTrip.extendUnwrapFacts_hold,
    ``Moist.Verified.ShapeFacts.DataRoundTrip.DRRel.let_single,
    ``Moist.Verified.ShapeFacts.DataRoundTrip.unaryRoundTripRewrite_factRefines,
    ``Moist.Verified.ShapeFacts.DataRoundTrip.chooseDataRoundTripRewrite_factRefines,
    ``Moist.Verified.ShapeFacts.DataRoundTrip.dataRoundTripWalk_drRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
