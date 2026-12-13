import Moist.Verified.BranchBoundsSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

example : ∀ [Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyBranchBounds e) :=
  @Moist.Verified.BranchBounds.simplifyBranchBounds_refines

run_cmd do
  let checked := [
    ``Moist.Verified.BranchBounds.simplifyBranchBounds_refines,
    ``Moist.Verified.ShapeFacts.BranchBounds.BBRel.to_factRel,
    ``Moist.Verified.ShapeFacts.BranchBounds.walk_bbrel,
    ``Moist.Verified.ShapeFacts.BranchBounds.rewriteApp_bbrel,
    ``Moist.Verified.ShapeFacts.BranchBounds.case_branch1_bbrel,
    ``Moist.Verified.ShapeFacts.BranchBounds.case_branch2_bbrel,
    ``Moist.Verified.ShapeFacts.BranchBounds.seedIntBounds_sound,
    ``Moist.Verified.ShapeFacts.BranchBounds.boundedIntVal_sound,
    ``Moist.Verified.ShapeFacts.BranchBounds.universalBoundedByteString_sound]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."
