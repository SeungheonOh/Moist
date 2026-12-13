import Moist.Verified.ThunkBranchShareSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.ThunkBranchShare.case_thunk_share_one_ctxRefines,
    ``Moist.Verified.ThunkBranchShare.shareThunkOne_refines,
    ``Moist.Verified.ThunkBranchShare.applyThunkShares_refines,
    ``Moist.Verified.ThunkBranchShare.shareThunkBranchesWalk_refines,
    ``Moist.Verified.ThunkBranchShare.shareThunkBranchesWalkList_refines,
    ``Moist.Verified.ThunkBranchShare.shareThunkBranchesWalkBinds_refines,
    ``Moist.Verified.ThunkBranchShare.shareThunkBranches_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
