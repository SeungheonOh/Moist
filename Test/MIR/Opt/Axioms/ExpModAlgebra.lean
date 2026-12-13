import Moist.Verified.ExpModAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyExpMod e) :=
  @Moist.Verified.ExpModAlgebra.simplifyExpMod_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ExpModAlgebra.simplifyExpMod_refines,
    ``Moist.Verified.ShapeFacts.ExpModAlgebra.universalBoundedInt64_sound,
    ``Moist.Verified.ShapeFacts.ExpModAlgebra.knownPosBoundedInt_sound,
    ``Moist.Verified.ShapeFacts.ExpModAlgebra.expModBasicRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ExpModAlgebra.expModRule6Rewrite_factRel,
    ``Moist.Verified.ShapeFacts.ExpModAlgebra.expModRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ExpModAlgebra.expModWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
