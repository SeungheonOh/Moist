import Lean
import Moist.Verified.EtaAritySoundness

namespace Test.MIR.Opt.Axioms.EtaArity

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show MetaM Unit from do
  let targets : List Name := [
    ``Moist.Verified.EtaArity.etaReduceArity_refines,
    ``Moist.Verified.ShapeFacts.EtaArity.eta_factRefines,
    ``Moist.Verified.ShapeFacts.EtaArity.lamChainArity_returns,
    ``Moist.Verified.ShapeFacts.EtaArity.callableArity_returns,
    ``Moist.Verified.ShapeFacts.EtaArity.etaRule_etaArityRel,
    ``Moist.Verified.ShapeFacts.EtaArity.etaArityWalk_fresh,
    ``Moist.Verified.ShapeFacts.EtaArity.etaArityBindings_etaArityRel,
    ``Moist.Verified.ShapeFacts.EtaArity.etaArityWalk_etaArityRel
  ]
  for decl in targets do
    let axioms ← collectAxioms decl
    for ax in axioms do
      if ax ∉ allowedAxioms then
        throwError "Declaration {decl} depends on disallowed axiom {ax}"
  Lean.logInfo m!"Checked {targets.length} declarations against standard Lean axioms."

end Test.MIR.Opt.Axioms.EtaArity
