import Lean
import Moist.Verified.CaseAppSinkSoundness

namespace Test.MIR.Opt.Axioms.CaseAppSink

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show MetaM Unit from do
  let targets : List Name := [
    ``Moist.Verified.CaseAppSink.sinkCaseApps_refines,
    ``Moist.Verified.ShapeFacts.CaseAppSink.caseAppSinkWalk_factRel,
    ``Moist.Verified.ShapeFacts.CaseAppSink.appCaseRewrite_factRel,
    ``Moist.Verified.ShapeFacts.CaseAppSink.forceCaseRewrite_factRel
  ]
  for decl in targets do
    let axioms ← collectAxioms decl
    for ax in axioms do
      if ax ∉ allowedAxioms then
        throwError "Declaration {decl} depends on disallowed axiom {ax}"

end Test.MIR.Opt.Axioms.CaseAppSink
