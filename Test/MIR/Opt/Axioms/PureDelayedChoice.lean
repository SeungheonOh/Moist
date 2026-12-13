import Moist.Verified.PureDelayedChoiceSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.MIR.lowerPureDelayedChoices_refines,
    ``Moist.Verified.ShapeFacts.lowerPureDelayedChoicesWalk_factRel,
    ``Moist.Verified.ShapeFacts.pureDelayedRewrite_factRel,
    ``Moist.Verified.ShapeFacts.pureDelayed_chooseList_factRel,
    ``Moist.Verified.ShapeFacts.pureDelayed_ite_factRel,
    ``Moist.Verified.ShapeFacts.pureDelayed_forceCase_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
