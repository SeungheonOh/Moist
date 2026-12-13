import Lean
import Moist.Verified.CaseWrapperFactorSoundness

namespace Test.MIR.Opt.Axioms.CaseWrapperFactor

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show MetaM Unit from do
  let targets : List Name := [
    ``Moist.Verified.CaseWrapperFactor.factorCaseWrappers_refines,
    ``Moist.Verified.ShapeFacts.CaseWrapperFactor.caseWrapperFactorWalk_factRel,
    ``Moist.Verified.ShapeFacts.CaseWrapperFactor.caseWrapperRewrite_factRel,
    ``Moist.Verified.ShapeFacts.CaseWrapperFactor.factorCaseLoop_factRel,
    ``Moist.Verified.ShapeFacts.CaseWrapperFactor.caseWrapperFactorWalk_fresh,
    ``Moist.Verified.ShapeFacts.CaseWrapperFactor.caseWrapperRewrite_fresh
  ]
  for decl in targets do
    let axioms ← collectAxioms decl
    for ax in axioms do
      if ax ∉ allowedAxioms then
        throwError "Declaration {decl} depends on disallowed axiom {ax}"

end Test.MIR.Opt.Axioms.CaseWrapperFactor
