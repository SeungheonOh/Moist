import Moist.Verified.StructuralCleanSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.StructuralClean.structuralClean_refines,
    ``Moist.Verified.StructuralClean.cleanWalk_refines,
    ``Moist.Verified.StructuralClean.cleanList_refines,
    ``Moist.Verified.StructuralClean.cleanBinds_refines,
    ``Moist.Verified.StructuralClean.subst_atom_app_refines,
    ``Moist.Verified.StructuralClean.subst_atom_let_refines
  ]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
