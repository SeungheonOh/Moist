import Moist.Verified.ConstrPairReuseSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.ConstrPairReuse.reuseConstrPairs_refines,
    ``Moist.Verified.ConstrPairReuse.walk_cprRel,
    ``Moist.Verified.ConstrPairReuse.chooseData_delayed_cprRel,
    ``Moist.Verified.ConstrPairReuse.chooseData_pure_cprRel,
    ``Moist.Verified.ConstrPairReuse.pairProj_cprRel,
    ``Moist.Verified.ConstrPairReuse.nullList_unListOrMap_cprRel,
    ``Moist.Verified.ConstrPairReuse.unListOrMap_empty_cprRel,
    ``Moist.Verified.ConstrPairReuse.case_constr_elim_cprRel,
    ``Moist.Verified.ConstrPairReuse.case_constr_outer_cprRel,
    ``Moist.Verified.ConstrPairReuse.case_dataList_outer1_cprRel,
    ``Moist.Verified.ConstrPairReuse.case_dataList_outer2_cprRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
