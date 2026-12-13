import Moist.Verified.LetNormalizeSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  let checked := [
    ``Moist.Verified.MIR.flattenReadyBindsStep_refines,
    ``Moist.Verified.MIR.flattenReadyBinds_refines,
    ``Moist.Verified.MIR.normalizeLetNode_refines,
    ``Moist.Verified.MIR.letNormAppAtom_refines,
    ``Moist.Verified.MIR.letNormApp_refines,
    ``Moist.Verified.MIR.letNormRoot_refines,
    ``Moist.Verified.MIR.normalizeLetsCore_refines,
    ``Moist.Verified.MIR.normalizeLets_refines]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
