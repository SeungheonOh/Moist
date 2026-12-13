import Moist.Verified.RecursiveShapeCaseOfCaseSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.RecursiveShapeCaseOfCase.simplifyRecursiveShapeCase_refines,
    ``Moist.Verified.ShapeFacts.RecursiveShapeCaseOfCase.knownCtorArities_sound,
    ``Moist.Verified.ShapeFacts.RecursiveShapeCaseOfCase.knownCtorArities_sound_empty,
    ``Moist.Verified.ShapeFacts.RecursiveShapeCaseOfCase.recCase_step_factRel,
    ``Moist.Verified.ShapeFacts.RecursiveShapeCaseOfCase.pushRecOuterCase_factRel,
    ``Moist.Verified.ShapeFacts.RecursiveShapeCaseOfCase.recCaseWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
