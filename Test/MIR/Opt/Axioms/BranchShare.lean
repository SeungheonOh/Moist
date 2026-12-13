import Moist.Verified.BranchShareSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.BranchShare.shareable_steps,
    ``Moist.Verified.BranchShare.case_share_one_ctxRefines,
    ``Moist.Verified.BranchShare.shareOne_refines,
    ``Moist.Verified.BranchShare.shareAltsGo_refines,
    ``Moist.Verified.BranchShare.shareCaseBranchesWalk_refines,
    ``Moist.Verified.BranchShare.shareCaseBranchesWalkList_refines,
    ``Moist.Verified.BranchShare.shareCaseBranchesWalkBinds_refines,
    ``Moist.Verified.BranchShare.shareCaseBranches_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
