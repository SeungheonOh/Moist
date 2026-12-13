import Moist.Verified.DataIdentitySoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.DataIdentity.simplifyDataIdentity_refines,
    ``Moist.Verified.ShapeFacts.DataIdentity.boundedByteString_sound,
    ``Moist.Verified.ShapeFacts.DataIdentity.pureDataKind_sound,
    ``Moist.Verified.ShapeFacts.DataIdentity.resolveConstrArg_sound,
    ``Moist.Verified.ShapeFacts.DataIdentity.equalsData_bData_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.equalsData_disjoint_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.self_data_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.self_bytestring_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.self_string_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.unConstrCase_direct_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.unConstrCase_var_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.mkNilData_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.mkNilPairData_factRel,
    ``Moist.Verified.ShapeFacts.DataIdentity.dataIdentityWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
