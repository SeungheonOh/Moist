import Moist.Verified.IntegerAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.MIR.integerAlgebra_refines,
    ``Moist.Verified.ShapeFacts.boundedIntAlg_sound,
    ``Moist.Verified.ShapeFacts.integerAlgebraRewrite_factRel,
    ``Moist.Verified.ShapeFacts.integerAlgebraWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
