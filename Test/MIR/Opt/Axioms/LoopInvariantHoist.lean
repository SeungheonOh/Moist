import Moist.Verified.LoopInvariantHoistSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Test.MIR.Opt.Axioms.LoopInvariantHoist

run_cmd do
  let checked :=
    [ ``Moist.Verified.LoopInvariantHoist.hoistLoopInvariants_refines
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.hoistLoopInvariantsWalk_factRel
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.partitionLoopFrom_lam_factRel
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.partitionLoopFrom_fix_factRel
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.floatLam_factRel
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.floatFix_factRel
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.letSwap_factRel
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.bubble_one_factRel
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.factRefines_floatLam
    , ``Moist.Verified.ShapeFacts.LoopInvariantHoist.factRefines_floatFix
    ]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."

end Test.MIR.Opt.Axioms.LoopInvariantHoist
