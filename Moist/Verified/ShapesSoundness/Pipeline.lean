import Moist.MIR.Optimize.Advanced
import Moist.Verified.ConstantFoldingSoundness
import Moist.Verified.ShapesSoundness.Simplify
import Moist.Verified.TagChainsSoundness
import Moist.Verified.DataShapesSoundness
import Moist.Verified.KeyGuardsSoundness
import Moist.Verified.LetNormalizeSoundness
import Moist.Verified.GeneralListFusionSoundness
import Moist.Verified.BitwiseArrayValueSoundness
import Moist.Verified.ControlFlowSoundness
import Moist.Verified.DataAlgebraSoundness
import Moist.Verified.DataIdentitySoundness
import Moist.Verified.IntegerAlgebraSoundness
import Moist.Verified.IntegerMulDivSoundness
import Moist.Verified.TextAlgebraSoundness
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.EqualArmsAlgebraSoundness
import Moist.Verified.BranchFactsSoundness
import Moist.Verified.SameScrutineeCaseSoundness
import Moist.Verified.PartialBuiltinSplitSoundness
import Moist.Verified.IntegerComparisonsSoundness
import Moist.Verified.RichBoolChoiceSoundness
import Moist.Verified.PureDelayedChoiceSoundness
import Moist.Verified.ConstCaseReduceSoundness
import Moist.Verified.ConstrPairReuseSoundness
import Moist.Verified.DataRoundTripSoundness
import Moist.Verified.CaseFieldUnwrapSoundness
import Moist.Verified.ComparisonNegationSoundness
import Moist.Verified.ValueAlgebraSoundness
import Moist.Verified.ValueDeepAlgebraSoundness
import Moist.Verified.ArrayAlgebraSoundness
import Moist.Verified.ArrayDeepAlgebraSoundness
import Moist.Verified.IntegerDivModSoundness
import Moist.Verified.IntegerModDivSignSoundness
import Moist.Verified.ExpModAlgebraSoundness
import Moist.Verified.BitwiseByteAlgebraSoundness
import Moist.Verified.ByteStringSliceIndexSoundness
import Moist.Verified.ByteStringCmpAlgebraSoundness
import Moist.Verified.ByteStringDeepAlgebraSoundness
import Moist.Verified.StringByteCoalesceSoundness
import Moist.Verified.StringAlgebraExtSoundness
import Moist.Verified.DataEqualityAlgebraSoundness
import Moist.Verified.DataStructuralAlgebraSoundness
import Moist.Verified.ListConstructAlgebraSoundness
import Moist.Verified.ControlChoiceAlgebraSoundness
import Moist.Verified.ErrorPropagationSoundness
import Moist.Verified.StrictLetHoistSoundness
import Moist.Verified.PartialBuiltinHoistSoundness
import Moist.Verified.CaseAppSinkSoundness
import Moist.Verified.CaseWrapperFactorSoundness
import Moist.Verified.BuiltinIntoCaseSoundness
import Moist.Verified.RichTotalDCESoundness
import Moist.Verified.BranchBoundsSoundness
import Moist.Verified.IntCasePruneSoundness
import Moist.Verified.VarRelFactsSoundness
import Moist.Verified.SumCaseFactsSoundness
import Moist.Verified.EtaAritySoundness
import Moist.Verified.DelayForceDeepSoundness
import Moist.Verified.IntegerRelationalAlgebraSoundness
import Moist.Verified.AsymBoolCaseSoundness
import Moist.Verified.IntegerSignParityAlgebraSoundness
import Moist.Verified.BitwiseMaskShiftAlgebraSoundness
import Moist.Verified.ByteLengthBoundsSoundness
import Moist.Verified.PassthroughAndValueExtSoundness
import Moist.Verified.IntSwitchCaseSoundness
import Moist.Verified.TailListToDropListSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # The advanced simplification step

`Advanced.simplify` fuses list destructors, normalizes lets, folds constants,
data constructors, and bitwise/array/value identities, simplifies local control
flow and algebraic identities, specializes Data kind guards, binds the guards
of compared keys, removes shape-checked dead code, propagates branch facts,
eliminates redundant same-scrutinee cases, splits partial builtins, compiles
constructor-tag test chains to integer cases, normalizes integer comparison
thresholds, lowers rich/pure-delayed choices, and reduces constant-scrutinee
cases. Each stage refines its input, so the composition does.
-/

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced

theorem simplify_refines (e : Expr) : MIRCtxRefines e (Advanced.simplify e) := by
  unfold Advanced.simplify
  exact mirCtxRefines_trans (fuseListDestructors_refines e)
    (mirCtxRefines_trans (normalizeLets_refines _)
      (mirCtxRefines_trans (Moist.Verified.StrictLetHoist.hoistStrictLets_refines _)
        (mirCtxRefines_trans (Moist.Verified.PartialBuiltinHoist.hoistPartialBuiltinLets_refines _)
          (mirCtxRefines_trans (generalListFusion_refines _)
            (mirCtxRefines_trans (constantFold_refines _)
              (mirCtxRefines_trans (foldDataConstructors_refines _)
                (mirCtxRefines_trans (Moist.Verified.BitwiseArrayValue.simplifyBitwiseArrayValue_refines _)
                  (mirCtxRefines_trans (Moist.Verified.ValueAlgebra.simplifyValueAlgebra_refines _)
                    (mirCtxRefines_trans (Moist.Verified.ValueDeepAlgebra.simplifyValueDeep_refines _)
                      (mirCtxRefines_trans (Moist.Verified.ArrayAlgebra.simplifyArrayAlgebra_refines _)
                        (mirCtxRefines_trans (Moist.Verified.ArrayDeepAlgebra.simplifyArrayDeep_refines _)
                          (mirCtxRefines_trans (simplifyControl_refines _)
                            (mirCtxRefines_trans (Moist.Verified.ControlChoiceAlgebra.simplifyControlChoice_refines _)
                              (mirCtxRefines_trans (dataAlgebra_refines _)
                                (mirCtxRefines_trans (Moist.Verified.DataIdentity.simplifyDataIdentity_refines _)
                                  (mirCtxRefines_trans (Moist.Verified.DataEqualityAlgebra.simplifyDataEquality_refines _)
                                    (mirCtxRefines_trans (Moist.Verified.DataStructuralAlgebra.simplifyDataStructural_refines _)
                                      (mirCtxRefines_trans (integerAlgebra_refines _)
                                        (mirCtxRefines_trans (Moist.Verified.IntegerMulDiv.simplifyIntMulDiv_refines _)
                                          (mirCtxRefines_trans (Moist.Verified.IntegerDivMod.simplifyIntDivMod_refines _)
                                            (mirCtxRefines_trans (Moist.Verified.IntegerModDivSign.simplifyIntModDivSign_refines _)
                                              (mirCtxRefines_trans (Moist.Verified.IntegerSignParityAlgebra.simplifyIntSignParity_refines _)
                                                (mirCtxRefines_trans (Moist.Verified.ExpModAlgebra.simplifyExpMod_refines _)
                                                  (mirCtxRefines_trans (textAlgebra_refines _)
                                                    (mirCtxRefines_trans (Moist.Verified.StringByteCoalesce.simplifyStringByteCoalesce_refines _)
                                                      (mirCtxRefines_trans (Moist.Verified.StringAlgebraExt.simplifyStringAlgebra_refines _)
                                                        (mirCtxRefines_trans (byteListAlgebra_refines _)
                                                          (mirCtxRefines_trans (Moist.Verified.TailListToDropList.simplifyTailListToDropList_refines _)
                                                            (mirCtxRefines_trans (Moist.Verified.BitwiseByteAlgebra.simplifyBitwiseByte_refines _)
                                                            (mirCtxRefines_trans (Moist.Verified.ByteStringSliceIndex.simplifyByteSliceIndex_refines _)
                                                              (mirCtxRefines_trans (Moist.Verified.ByteStringCmpAlgebra.simplifyByteCmp_refines _)
                                                                (mirCtxRefines_trans (Moist.Verified.ByteStringDeepAlgebra.simplifyByteDeep_refines _)
                                                                  (mirCtxRefines_trans (Moist.Verified.BitwiseMaskShiftAlgebra.simplifyBitwiseMaskShift_refines _)
                                                                    (mirCtxRefines_trans (Moist.Verified.ByteLengthBounds.simplifyByteLengthBounds_refines _)
                                                                      (mirCtxRefines_trans (Moist.Verified.EqualArmsAlgebra.simplifyEqualArms_refines _)
                                                                        (mirCtxRefines_trans (Moist.Verified.ListConstructAlgebra.simplifyListConstruct_refines _)
                                                                          (mirCtxRefines_trans (specializeDataChecks_refines _)
                                                                            (mirCtxRefines_trans (insertKeyGuards_refines _)
                                                                              (mirCtxRefines_trans (shapeDCE_refines _)
                                                                                (mirCtxRefines_trans (Moist.Verified.RichTotalDCE.eliminateRichDeadLets_refines _)
                                                                                  (mirCtxRefines_trans (branchFacts_refines _)
                                                                                    (mirCtxRefines_trans (Moist.Verified.AsymBoolCase.simplifyAsymBoolCase_refines _)
                                                                                      (mirCtxRefines_trans (Moist.Verified.IntSwitchCase.intSwitchCase_refines _)
                                                                                        (mirCtxRefines_trans (Moist.Verified.BranchBounds.simplifyBranchBounds_refines _)
                                                                                        (mirCtxRefines_trans (Moist.Verified.IntCasePrune.pruneIntCases_refines _)
                                                                                          (mirCtxRefines_trans (Moist.Verified.VarRelFacts.simplifyVarRelFacts_refines _)
                                                                                            (mirCtxRefines_trans (Moist.Verified.ConstrPairReuse.reuseConstrPairs_refines _)
                                                                                              (mirCtxRefines_trans (Moist.Verified.DataRoundTrip.simplifyDataRoundTrip_refines _)
                                                                                                (mirCtxRefines_trans (Moist.Verified.CaseFieldUnwrap.simplifyCaseFieldUnwrap_refines _)
                                                                                                  (mirCtxRefines_trans (sameScrutineeCase_refines _)
                                                                                                    (mirCtxRefines_trans (Moist.Verified.SumCaseFacts.simplifySumCaseFacts_refines _)
                                                                                                      (mirCtxRefines_trans (Moist.Verified.PartialBuiltinSplit.splitPartialBuiltins_refines _)
                                                                                                        (mirCtxRefines_trans (caseTagChains_refines _)
                                                                                                          (mirCtxRefines_trans (normalizeIntegerComparisons_refines _)
                                                                                                            (mirCtxRefines_trans (Moist.Verified.RichBoolChoice.lowerRichBoolChoices_refines _)
                                                                                                              (mirCtxRefines_trans (lowerPureDelayedChoices_refines _)
                                                                                                                (mirCtxRefines_trans (Moist.Verified.DelayForceDeep.simplifyDelayForceDeep_refines _)
                                                                                                                  (mirCtxRefines_trans (Moist.Verified.PassthroughAndValueExt.simplifyPassthroughValueExt_refines _)
                                                                                                                    (mirCtxRefines_trans (Moist.Verified.ComparisonNegation.simplifyComparisonNegation_refines _)
                                                                                                                      (mirCtxRefines_trans (Moist.Verified.IntegerRelationalAlgebra.simplifyIntRelational_refines _)
                                                                                                                        (mirCtxRefines_trans (Moist.Verified.CaseWrapperFactor.factorCaseWrappers_refines _)
                                                                                                                          (mirCtxRefines_trans (Moist.Verified.BuiltinIntoCase.pushBuiltinIntoCase_refines _)
                                                                                                                            (mirCtxRefines_trans (Moist.Verified.CaseAppSink.sinkCaseApps_refines _)
                                                                                                                              (mirCtxRefines_trans (Moist.Verified.EtaArity.etaReduceArity_refines _)
                                                                                                                                (mirCtxRefines_trans (constCaseReduce_refines _)
                                                                                                                                  (Moist.Verified.ErrorPropagation.propagateErrors_refines _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Moist.Verified.MIR
