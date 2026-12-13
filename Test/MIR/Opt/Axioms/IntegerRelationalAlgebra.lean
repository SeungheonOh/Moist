import Moist.Verified.IntegerRelationalAlgebraSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyIntRelational e) :=
  @Moist.Verified.IntegerRelationalAlgebra.simplifyIntRelational_refines

run_cmd do
  let checked := [
    ``Moist.Verified.IntegerRelationalAlgebra.simplifyIntRelational_refines,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.isVarOrIntLit_boundedVal_halts,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.atomOrTotal_boundedVal_halts,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.reflexiveCmp_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.reflexiveCmpRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.negCmp_both_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.negCmp_lit_right_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.negCmp_lit_left_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.negCmpRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.mulZeroEq_left_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.mulZeroEq_right_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.mulZeroEqRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.negSub_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.negSubRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.intRelationalRewrite_factRel,
    ``Moist.Verified.ShapeFacts.IntegerRelationalAlgebra.intRelationalWalk_factRel]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
