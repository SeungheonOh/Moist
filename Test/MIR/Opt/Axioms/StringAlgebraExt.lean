import Moist.Verified.StringAlgebraExtSoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Axiom and signature audit for `Moist.Verified.StringAlgebraExt.simplifyStringAlgebra_refines`
and its supporting lemmas in `Moist.Verified.ShapeFacts.StringAlgebraExt`.
-/

namespace Test.MIR.Opt.Axioms.StringAlgebraExt

private def allowedAxioms : List Lean.Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let targets :=
    [ ``Moist.Verified.StringAlgebraExt.simplifyStringAlgebra_refines
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.toUTF8_fromUTF8
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.commonPrefixCancel_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.commonSuffixCancel_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.litPrefix_match_left_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.litPrefix_match_right_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.litPrefix_mismatch_left_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.litPrefix_mismatch_right_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.litSuffix_match_left_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.litSuffix_match_right_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.litSuffix_mismatch_left_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.litSuffix_mismatch_right_factRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.utf8Witness_stringRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.stringAlgebraStep_stringRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.stringAlgebraRewrite_stringRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.stringAlgebraWalk_stringRel
    , ``Moist.Verified.ShapeFacts.StringAlgebraExt.stringAlgebraWalk_fresh
    ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.filter fun ax => !allowedAxioms.contains ax
    if !unexpected.isEmpty then
      throwError "Unexpected axioms in {decl}: {unexpected.toList}"

example [sv : Moist.CEK.SemVariant] (e : Moist.MIR.Expr) :
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyStringAlgebra e) :=
  Moist.Verified.StringAlgebraExt.simplifyStringAlgebra_refines e

end Test.MIR.Opt.Axioms.StringAlgebraExt
