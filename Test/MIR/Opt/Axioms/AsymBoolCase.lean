import Moist.Verified.AsymBoolCaseSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyAsymBoolCase e) :=
  @Moist.Verified.AsymBoolCase.simplifyAsymBoolCase_refines

run_cmd do
  let checked := [
    ``Moist.Verified.AsymBoolCase.simplifyAsymBoolCase_refines,
    ``Moist.Verified.ShapeFacts.AsymBoolCase.asymBoolRewriteCase_factRel,
    ``Moist.Verified.ShapeFacts.AsymBoolCase.asymBoolRewrite_factRel,
    ``Moist.Verified.ShapeFacts.AsymBoolCase.asymBoolList_factRel,
    ``Moist.Verified.ShapeFacts.AsymBoolCase.asymBoolBindings_factRel,
    ``Moist.Verified.ShapeFacts.AsymBoolCase.asymBoolWalk_factRel,
    ``Moist.Verified.ShapeFacts.AsymBoolCase.asymBoolRewriteCase_fresh,
    ``Moist.Verified.ShapeFacts.AsymBoolCase.asymBoolRewrite_fresh,
    ``Moist.Verified.ShapeFacts.AsymBoolCase.asymBoolWalk_fresh]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
