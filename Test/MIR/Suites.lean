import Test.Framework
import Test.MIR.ANF.Golden
import Test.MIR.ANF.Unit
import Test.MIR.Opt.Golden
import Test.MIR.Opt.IsPure
import Test.MIR.Opt.ExprStructEq
import Test.MIR.Opt.LookupStructEq
import Test.MIR.Opt.AllUsesAreForce
import Test.MIR.Opt.OccursUnderFix
import Test.MIR.Opt.ShouldInline
import Test.MIR.Opt.FloatOut
import Test.MIR.Opt.CSE
import Test.MIR.Opt.DCE
import Test.MIR.Opt.ForceDelay
import Test.MIR.Opt.InlinePass
import Test.MIR.Opt.Pipeline
import Test.MIR.Opt.CaseMerge
import Test.MIR.Opt.EtaReduce
import Test.MIR.Opt.BetaReduce
import Test.MIR.Opt.Soundness
import Test.MIR.Opt.Differential
import Test.MIR.Opt.Production
import Test.MIR.Opt.Structural
import Test.MIR.Opt.LowSharing
import Test.MIR.Opt.FailFast
import Test.MIR.Opt.ChecksFirst
import Test.MIR.Lower.Golden
import Test.MIR.Lower.FixCalls
import Test.MIR.Eval.Golden
import Test.MIR.Eval.Compile
import Test.MIR.Eval.Policy
import Test.MIR.Analysis.Unit
import Test.Comparison.Tests
import Test.MIR.Opt.Recursion
import Test.MIR.Opt.BooleanCases
import Test.MIR.Opt.CheckedBranches
import Test.MIR.Opt.TagChains
import Test.MIR.Opt.DataShapes
import Test.MIR.Opt.KeyGuards
import Test.MIR.Opt.KnownLists
import Test.MIR.Opt.BranchFacts
import Test.MIR.Opt.BranchShare
import Test.MIR.Opt.BranchSinking
import Test.MIR.Opt.ByteListAlgebra
import Test.MIR.Opt.CaseOfCase
import Test.MIR.Opt.Commutative
import Test.MIR.Opt.ControlFlow
import Test.MIR.Opt.DataAlgebra
import Test.MIR.Opt.ExtendedConstants
import Test.MIR.Opt.GeneralListFusion
import Test.MIR.Opt.IntegerAlgebra
import Test.MIR.Opt.IntegerComparisons
import Test.MIR.Opt.LetNormalize
import Test.MIR.Opt.PartialBuiltinSplit
import Test.MIR.Opt.RecursionPeeling
import Test.MIR.Opt.SameScrutineeCase
import Test.MIR.Opt.StaticArgsExt
import Test.MIR.Opt.TextAlgebra
import Test.MIR.Opt.BitwiseArrayValue
import Test.MIR.Opt.ConstCaseReduce
import Test.MIR.Opt.DataIdentity
import Test.MIR.Opt.EqualArmsAlgebra
import Test.MIR.Opt.IntegerMulDiv
import Test.MIR.Opt.ListResultFusion
import Test.MIR.Opt.PureDelayedChoice
import Test.MIR.Opt.RichBoolChoice
import Test.MIR.Opt.StructuralClean
import Test.MIR.Opt.ThunkBranchShare
import Test.MIR.Opt.ConstrPairReuse
import Test.MIR.Opt.DataRoundTrip
import Test.MIR.Opt.CaseFieldUnwrap
import Test.MIR.Opt.ComparisonNegation
import Test.MIR.Opt.ValueAlgebra
import Test.MIR.Opt.ArrayAlgebra
import Test.MIR.Opt.IntegerDivMod
import Test.MIR.Opt.ExpModAlgebra
import Test.MIR.Opt.BitwiseByteAlgebra
import Test.MIR.Opt.ByteStringSliceIndex
import Test.MIR.Opt.ByteStringCmpAlgebra
import Test.MIR.Opt.StringByteCoalesce
import Test.MIR.Opt.DataEqualityAlgebra
import Test.MIR.Opt.ListConstructAlgebra
import Test.MIR.Opt.ControlChoiceAlgebra
import Test.MIR.Opt.ErrorPropagation
import Test.MIR.Opt.StrictLetHoist
import Test.MIR.Opt.CaseAppSink
import Test.MIR.Opt.RichTotalDCE
import Test.MIR.Opt.BranchBounds
import Test.MIR.Opt.StaticArgsThird
import Test.MIR.Opt.SumCaseFacts
import Test.MIR.Opt.LoopInvariantHoist
import Test.MIR.Opt.IntegerRelationalAlgebra
import Test.MIR.Opt.ValueDeepAlgebra
import Test.MIR.Opt.DataStructuralAlgebra
import Test.MIR.Opt.CaseWrapperFactor
import Test.MIR.Opt.BuiltinIntoCase
import Test.MIR.Opt.StringAlgebraExt
import Test.MIR.Opt.ByteStringDeepAlgebra
import Test.MIR.Opt.IntegerModDivSign
import Test.MIR.Opt.ArrayDeepAlgebra
import Test.MIR.Opt.StaticArgsFourth
import Test.MIR.Opt.PartialBuiltinHoist
import Test.MIR.Opt.EtaArity
import Test.MIR.Opt.DelayForceDeep
import Test.MIR.Opt.IntCasePrune
import Test.MIR.Opt.VarRelFacts
import Test.MIR.Opt.AsymBoolCase
import Test.MIR.Opt.RecursiveShapeCaseOfCase
import Test.MIR.Opt.IntegerSignParityAlgebra
import Test.MIR.Opt.BitwiseMaskShiftAlgebra
import Test.MIR.Opt.TailListToDropList
import Test.MIR.Opt.ByteLengthBounds
import Test.MIR.Opt.PassthroughAndValueExt
import Test.MIR.Opt.UnboxFixTuple
import Test.MIR.Opt.LoopPartialBuiltinHoist
import Test.MIR.Opt.IntSwitchCase
import Test.MIR.Opt.SoundnessAudit
import Test.MIR.Opt.Acceptance
import Test.MIR.Opt.FormalCoverage
import Test.MIR.Opt.FormalAxioms
import Test.MIR.Opt.Axioms
import Test.Onchain.ConstitutionEncoding
import Test.Onchain.CollectionEncoding
import Test.Onchain.RecursiveEncoding
import Test.CEK.Fidelity

namespace Test.MIR

open Test.Framework

def testTree : TestTree := suite "mir" do
  group "anf" do
    Test.MIR.ANF.Golden.goldenTree
    Test.MIR.ANF.Unit.unitTree
  group "opt" do
    Test.MIR.Opt.Golden.goldenTree
    group "unit" do
      Test.MIR.Opt.IsPure.tests
      Test.MIR.Opt.ExprStructEq.tests
      Test.MIR.Opt.LookupStructEq.tests
      Test.MIR.Opt.AllUsesAreForce.tests
      Test.MIR.Opt.OccursUnderFix.tests
      Test.MIR.Opt.ShouldInline.tests
      Test.MIR.Opt.FloatOut.tests
      Test.MIR.Opt.CSE.tests
      Test.MIR.Opt.DCE.tests
      Test.MIR.Opt.ForceDelay.tests
      Test.MIR.Opt.InlinePass.tests
      Test.MIR.Opt.Pipeline.tests
      Test.MIR.Opt.CaseMerge.tests
      Test.MIR.Opt.EtaReduce.tests
      Test.MIR.Opt.BetaReduce.tests
      Test.MIR.Opt.Soundness.tests
      Test.MIR.Opt.Differential.tests
      Test.MIR.Opt.Production.tests
      Test.MIR.Opt.Structural.tests
      Test.MIR.Opt.LowSharing.tests
      Test.MIR.Opt.FailFast.tests
      Test.MIR.Opt.ChecksFirst.tests
      Test.MIR.Opt.Recursion.tests
      Test.MIR.Opt.BooleanCases.tests
      Test.MIR.Opt.CheckedBranches.tests
      Test.MIR.Opt.TagChains.tests
      Test.MIR.Opt.DataShapes.tests
      Test.MIR.Opt.KeyGuards.tests
      Test.MIR.Opt.KnownLists.tests
      Test.MIR.Opt.BranchFacts.tests
      Test.MIR.Opt.BranchShare.tests
      Test.MIR.Opt.BranchSinking.tests
      Test.MIR.Opt.ByteListAlgebra.tests
      Test.MIR.Opt.CaseOfCase.tests
      Test.MIR.Opt.Commutative.tests
      Test.MIR.Opt.ControlFlow.tests
      Test.MIR.Opt.DataAlgebra.tests
      Test.MIR.Opt.ExtendedConstants.tests
      Test.MIR.Opt.GeneralListFusion.tests
      Test.MIR.Opt.IntegerAlgebra.tests
      Test.MIR.Opt.IntegerComparisons.tests
      Test.MIR.Opt.LetNormalize.tests
      Test.MIR.Opt.PartialBuiltinSplit.tests
      Test.MIR.Opt.RecursionPeeling.tests
      Test.MIR.Opt.SameScrutineeCase.tests
      Test.MIR.Opt.StaticArgsExt.tests
      Test.MIR.Opt.TextAlgebra.tests
      Test.MIR.Opt.BitwiseArrayValue.tests
      Test.MIR.Opt.ConstCaseReduce.tests
      Test.MIR.Opt.DataIdentity.tests
      Test.MIR.Opt.EqualArmsAlgebra.tests
      Test.MIR.Opt.IntegerMulDiv.tests
      Test.MIR.Opt.ListResultFusion.tests
      Test.MIR.Opt.PureDelayedChoice.tests
      Test.MIR.Opt.RichBoolChoice.tests
      Test.MIR.Opt.StructuralClean.tests
      Test.MIR.Opt.ThunkBranchShare.tests
      Test.MIR.Opt.ConstrPairReuse.tests
      Test.MIR.Opt.DataRoundTrip.tests
      Test.MIR.Opt.CaseFieldUnwrap.tests
      Test.MIR.Opt.ComparisonNegation.tests
      Test.MIR.Opt.ValueAlgebra.tests
      Test.MIR.Opt.ArrayAlgebra.tests
      Test.MIR.Opt.IntegerDivMod.tests
      Test.MIR.Opt.ExpModAlgebra.tests
      Test.MIR.Opt.BitwiseByteAlgebra.tests
      Test.MIR.Opt.ByteStringSliceIndex.tests
      Test.MIR.Opt.ByteStringCmpAlgebra.tests
      Test.MIR.Opt.StringByteCoalesce.tests
      Test.MIR.Opt.DataEqualityAlgebra.tests
      Test.MIR.Opt.ListConstructAlgebra.tests
      Test.MIR.Opt.ControlChoiceAlgebra.tests
      Test.MIR.Opt.ErrorPropagation.tests
      Test.MIR.Opt.StrictLetHoist.tests
      Test.MIR.Opt.CaseAppSink.tests
      Test.MIR.Opt.RichTotalDCE.tests
      Test.MIR.Opt.BranchBounds.tests
      Test.MIR.Opt.StaticArgsThird.tests
      Test.MIR.Opt.SumCaseFacts.tests
      Test.MIR.Opt.LoopInvariantHoist.tests
      Test.MIR.Opt.IntegerRelationalAlgebra.tests
      Test.MIR.Opt.ValueDeepAlgebra.tests
      Test.MIR.Opt.DataStructuralAlgebra.tests
      Test.MIR.Opt.CaseWrapperFactor.tests
      Test.MIR.Opt.BuiltinIntoCase.tests
      Test.MIR.Opt.StringAlgebraExt.tests
      Test.MIR.Opt.ByteStringDeepAlgebra.tests
      Test.MIR.Opt.IntegerModDivSign.tests
      Test.MIR.Opt.ArrayDeepAlgebra.tests
      Test.MIR.Opt.StaticArgsFourth.tests
      Test.MIR.Opt.PartialBuiltinHoist.tests
      Test.MIR.Opt.EtaArity.tests
      Test.MIR.Opt.DelayForceDeep.tests
      Test.MIR.Opt.IntCasePrune.tests
      Test.MIR.Opt.VarRelFacts.tests
      Test.MIR.Opt.AsymBoolCase.tests
      Test.MIR.Opt.RecursiveShapeCaseOfCase.tests
      Test.MIR.Opt.IntegerSignParityAlgebra.tests
      Test.MIR.Opt.BitwiseMaskShiftAlgebra.tests
      Test.MIR.Opt.TailListToDropList.tests
      Test.MIR.Opt.ByteLengthBounds.tests
      Test.MIR.Opt.PassthroughAndValueExt.tests
      Test.MIR.Opt.UnboxFixTuple.tests
      Test.MIR.Opt.LoopPartialBuiltinHoist.tests
      Test.MIR.Opt.IntSwitchCase.tests
      Test.MIR.Opt.SoundnessAudit.tests
      Test.MIR.Opt.Acceptance.tests
      Test.MIR.Opt.FormalCoverage.tests
  group "lower" do
    Test.MIR.Lower.Golden.goldenTree
    Test.MIR.Lower.FixCalls.tests
  group "eval" do
    Test.ConstitutionEncoding.tests
    Test.CollectionEncoding.tests
    Test.RecursiveEncoding.tests
    Test.Comparison.tests
    Test.MIR.Eval.Golden.goldenTree
    Test.MIR.Eval.Compile.compileTree
    Test.MIR.Eval.Policy.policyTree
  group "analysis" do
    Test.MIR.Analysis.Unit.unitTree
  group "cek" do
    Test.CEK.Fidelity.tests

end Test.MIR
