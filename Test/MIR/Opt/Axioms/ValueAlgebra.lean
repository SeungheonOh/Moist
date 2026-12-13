import Moist.Verified.ValueAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyValueAlgebra e) :=
  @Moist.Verified.ValueAlgebra.simplifyValueAlgebra_refines

run_cmd do
  let checked := [
    ``Moist.Verified.ValueAlgebra.simplifyValueAlgebra_refines,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.unValueData_wellFormed,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.scaleValue_wellFormed,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.unionValue_wellFormed,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.insertCoin_wellFormed,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.lookupCoin_insertCoin_zero,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.valueContains_self,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.knownValue_sound,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.knownWellFormedValue_sound,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.knownNonNegValue_sound,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.scaleValue_zero_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.scaleValue_one_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.unionValue_right_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.unionValue_left_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.lookupCoin_empty_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.insertCoin_zero_empty_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.lookupCoin_insertCoin_zero_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.valueContains_self_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.valueAlgebraRewrite_factRel,
    ``Moist.Verified.ShapeFacts.ValueAlgebra.valueAlgebraWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
