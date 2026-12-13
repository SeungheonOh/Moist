import Moist.Verified.DataStructuralAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.DataStructuralAlgebra.simplifyDataStructural_refines,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.universalBoundedByteString_sound,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.nonNegBoundedInt64_sound,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.constrConstr_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.constrLit_left_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.constrLit_right_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.constrEmpty_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.listConsNil_left_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.listConsNil_right_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.mapConsNil_left_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.mapConsNil_right_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.listNil_left_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.listNil_right_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.mapNil_left_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.mapNil_right_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.unDataMismatch_factRel,
    ``Moist.Verified.ShapeFacts.DataStructuralAlgebra.dataStructuralWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
