import Moist.Verified.GeneralListFusionSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.ShapeFacts.swapped_fusion_factRel,
    ``Moist.Verified.ShapeFacts.commute_b2_middle_factRel,
    ``Moist.Verified.ShapeFacts.general_fusion_factRel,
    ``Moist.Verified.ShapeFacts.generalListWalk_factRel,
    ``Moist.Verified.MIR.generalListFusion_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
