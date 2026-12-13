import Moist.Verified.RichTotalDCESoundness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Test.MIR.Opt.Axioms.RichTotalDCE

run_cmd do
  let checked :=
    [ ``Moist.Verified.RichTotalDCE.eliminateRichDeadLets_refines
    , ``Moist.Verified.RichTotalDCE.richTotal_halts
    , ``Moist.Verified.RichTotalDCE.richTotal_sound
    , ``Moist.Verified.ShapeFacts.RichTotalDCE.richTotalDCEWalk_factRel
    , ``Moist.Verified.ShapeFacts.RichTotalDCE.dead_let_rich_factRel
    , ``Moist.Verified.ShapeFacts.RichTotalDCE.dead_app_lam_rich_factRel
    ]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    for axiomName in ← Lean.collectAxioms declaration do
      unless permitted.contains axiomName do
        throwError "{declaration} depends on nonstandard axiom {axiomName}"
  Lean.logInfo m!"Checked {checked.length} declarations against the standard Lean axiom allowlist."

end Test.MIR.Opt.Axioms.RichTotalDCE
