import Lean
import Moist.Verified.BuiltinIntoCaseSoundness

namespace Test.MIR.Opt.Axioms.BuiltinIntoCase

open Lean

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.pushBuiltinIntoCase e) :=
  @Moist.Verified.BuiltinIntoCase.pushBuiltinIntoCase_refines

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show MetaM Unit from do
  let targets : List Name := [
    ``Moist.Verified.BuiltinIntoCase.pushBuiltinIntoCase_refines,
    ``Moist.Verified.ShapeFacts.BuiltinIntoCase.builtinIntoCaseWalk_factRel,
    ``Moist.Verified.ShapeFacts.BuiltinIntoCase.builtinIntoCaseRewrite_factRel,
    ``Moist.Verified.ShapeFacts.BuiltinIntoCase.builtinIntoCaseWalk_fresh,
    ``Moist.Verified.ShapeFacts.BuiltinIntoCase.builtinIntoCaseRewrite_fresh
  ]
  for decl in targets do
    let axioms ← collectAxioms decl
    for ax in axioms do
      if ax ∉ allowedAxioms then
        throwError "Declaration {decl} depends on disallowed axiom {ax}"
  Lean.logInfo m!"Checked {targets.length} declarations against the standard Lean axiom allowlist."

end Test.MIR.Opt.Axioms.BuiltinIntoCase
