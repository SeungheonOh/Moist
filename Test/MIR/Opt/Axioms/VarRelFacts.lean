import Moist.Verified.VarRelFactsSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Axiom and signature audit for `Moist.Verified.VarRelFacts.simplifyVarRelFacts_refines`
and its supporting lemmas in `Moist.Verified.ShapeFacts.VarRelFacts`.
-/

namespace Test.MIR.Opt.Axioms.VarRelFacts

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyVarRelFacts e) :=
  @Moist.Verified.VarRelFacts.simplifyVarRelFacts_refines

run_cmd do
  let checked := [
    ``Moist.Verified.VarRelFacts.simplifyVarRelFacts_refines,
    ``Moist.Verified.ShapeFacts.VarRelFacts.VRFRel.to_factRel,
    ``Moist.Verified.ShapeFacts.VarRelFacts.walk_vrfrel,
    ``Moist.Verified.ShapeFacts.VarRelFacts.walkList_vrfrel,
    ``Moist.Verified.ShapeFacts.VarRelFacts.walkBindings_vrfrel,
    ``Moist.Verified.ShapeFacts.VarRelFacts.walk_fresh,
    ``Moist.Verified.ShapeFacts.VarRelFacts.rewriteApp_vrfrel,
    ``Moist.Verified.ShapeFacts.VarRelFacts.simplifyVarCmp_vrfrel,
    ``Moist.Verified.ShapeFacts.VarRelFacts.case_branch1_vrfrel,
    ``Moist.Verified.ShapeFacts.VarRelFacts.case_branch2_vrfrel,
    ``Moist.Verified.ShapeFacts.VarRelFacts.matchCaseScrutinee_sound,
    ``Moist.Verified.ShapeFacts.VarRelFacts.matchCaseScrutinee_returns_bool,
    ``Moist.Verified.ShapeFacts.VarRelFacts.evalBuiltinConst_ltBS_self,
    ``Moist.Verified.ShapeFacts.VarRelFacts.evalBuiltinConst_leBS_self,
    ``Moist.Verified.ShapeFacts.VarRelFacts.evalBuiltinConst_ltBS_implies_leBS,
    ``Moist.Verified.ShapeFacts.VarRelFacts.evalBuiltinConst_ltBS_eq_not_leBS,
    ``Moist.Verified.ShapeFacts.VarRelFacts.evalBuiltinConst_ltBS_ne,
    ``Moist.Verified.ShapeFacts.VarRelFacts.evalBuiltinConst_ltBS_flip_false]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."

end Test.MIR.Opt.Axioms.VarRelFacts
