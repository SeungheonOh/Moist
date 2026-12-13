import Moist.Verified.DataEqualityAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.DataEqualityAlgebra.simplifyDataEquality_refines,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.resolveConstrArg_sound,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.resolveConstrArg_scoped,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.equalsData_iData_lit_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.equalsData_lit_iData_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.equalsData_bData_lit_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.equalsData_lit_bData_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.equalsData_listData_nil_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.equalsData_nil_listData_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.equalsData_mapData_nil_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.equalsData_nil_mapData_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.fstPair_unConstr_direct_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.fstPair_unConstr_var_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.sndPair_unConstr_direct_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.sndPair_unConstr_var_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.mkPairData_fst_snd_factRel,
    ``Moist.Verified.ShapeFacts.DataEqualityAlgebra.dataEqualityWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
