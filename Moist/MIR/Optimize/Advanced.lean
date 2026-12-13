import Moist.MIR.Optimize.Advanced.Constants
import Moist.MIR.Optimize.Advanced.Shapes
import Moist.MIR.Optimize.Advanced.DataShapes
import Moist.MIR.Optimize.Advanced.Allocations
import Moist.MIR.Optimize.Advanced.Sharing
import Moist.MIR.Optimize.Advanced.Placement
import Moist.MIR.Optimize.Advanced.Products
import Moist.MIR.Optimize.Advanced.PairLists
import Moist.MIR.Optimize.Advanced.Records
import Moist.MIR.Optimize.Advanced.Recursion
import Moist.MIR.Optimize.Advanced.CheckedBranches
import Moist.MIR.Optimize.Advanced.TagChains
import Moist.MIR.Optimize.Advanced.KnownLists
import Moist.MIR.Optimize.Advanced.FailFast
import Moist.MIR.Optimize.Advanced.TagGuard
import Moist.MIR.Optimize.Advanced.Guards
import Moist.MIR.Optimize.Advanced.IntegerComparisons
import Moist.MIR.Optimize.Advanced.ControlFlow
import Moist.MIR.Optimize.Advanced.LetNormalize
import Moist.MIR.Optimize.Advanced.Commutative
import Moist.MIR.Optimize.Advanced.IntegerAlgebra
import Moist.MIR.Optimize.Advanced.TextAlgebra
import Moist.MIR.Optimize.Advanced.DataAlgebra
import Moist.MIR.Optimize.Advanced.BranchFacts
import Moist.MIR.Optimize.Advanced.CaseOfCase
import Moist.MIR.Optimize.Advanced.GeneralListFusion
import Moist.MIR.Optimize.Advanced.StaticArgsExt
import Moist.MIR.Optimize.Advanced.StaticArgsThird
import Moist.MIR.Optimize.Advanced.StaticArgsFourth
import Moist.MIR.Optimize.Advanced.RecursionPeeling
import Moist.MIR.Optimize.Advanced.BranchSinking
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.SameScrutineeCase
import Moist.MIR.Optimize.Advanced.PartialBuiltinSplit
import Moist.MIR.Optimize.Advanced.BranchShare
import Moist.MIR.Optimize.Advanced.ListResultFusion
import Moist.MIR.Optimize.Advanced.ConstCaseReduce
import Moist.MIR.Optimize.Advanced.PureDelayedChoice
import Moist.MIR.Optimize.Advanced.ThunkBranchShare
import Moist.MIR.Optimize.Advanced.RichBoolChoice
import Moist.MIR.Optimize.Advanced.DataIdentity
import Moist.MIR.Optimize.Advanced.IntegerMulDiv
import Moist.MIR.Optimize.Advanced.BitwiseArrayValue
import Moist.MIR.Optimize.Advanced.StructuralClean
import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra
import Moist.MIR.Optimize.Advanced.ConstrPairReuse
import Moist.MIR.Optimize.Advanced.DataRoundTrip
import Moist.MIR.Optimize.Advanced.CaseFieldUnwrap
import Moist.MIR.Optimize.Advanced.ComparisonNegation
import Moist.MIR.Optimize.Advanced.ValueAlgebra
import Moist.MIR.Optimize.Advanced.ValueDeepAlgebra
import Moist.MIR.Optimize.Advanced.ArrayAlgebra
import Moist.MIR.Optimize.Advanced.ArrayDeepAlgebra
import Moist.MIR.Optimize.Advanced.IntegerDivMod
import Moist.MIR.Optimize.Advanced.IntegerModDivSign
import Moist.MIR.Optimize.Advanced.ExpModAlgebra
import Moist.MIR.Optimize.Advanced.BitwiseByteAlgebra
import Moist.MIR.Optimize.Advanced.ByteStringSliceIndex
import Moist.MIR.Optimize.Advanced.ByteStringCmpAlgebra
import Moist.MIR.Optimize.Advanced.ByteStringDeepAlgebra
import Moist.MIR.Optimize.Advanced.StringByteCoalesce
import Moist.MIR.Optimize.Advanced.StringAlgebraExt
import Moist.MIR.Optimize.Advanced.DataEqualityAlgebra
import Moist.MIR.Optimize.Advanced.DataStructuralAlgebra
import Moist.MIR.Optimize.Advanced.ListConstructAlgebra
import Moist.MIR.Optimize.Advanced.ControlChoiceAlgebra
import Moist.MIR.Optimize.Advanced.ErrorPropagation
import Moist.MIR.Optimize.Advanced.StrictLetHoist
import Moist.MIR.Optimize.Advanced.PartialBuiltinHoist
import Moist.MIR.Optimize.Advanced.CaseAppSink
import Moist.MIR.Optimize.Advanced.CaseWrapperFactor
import Moist.MIR.Optimize.Advanced.BuiltinIntoCase
import Moist.MIR.Optimize.Advanced.RichTotalDCE
import Moist.MIR.Optimize.Advanced.LoopInvariantHoist
import Moist.MIR.Optimize.Advanced.BranchBounds
import Moist.MIR.Optimize.Advanced.IntCasePrune
import Moist.MIR.Optimize.Advanced.VarRelFacts
import Moist.MIR.Optimize.Advanced.SumCaseFacts
import Moist.MIR.Optimize.Advanced.EtaArity
import Moist.MIR.Optimize.Advanced.DelayForceDeep
import Moist.MIR.Optimize.Advanced.IntegerRelationalAlgebra
import Moist.MIR.Optimize.Advanced.AsymBoolCase
import Moist.MIR.Optimize.Advanced.RecursiveShapeCaseOfCase
import Moist.MIR.Optimize.Advanced.IntegerSignParityAlgebra
import Moist.MIR.Optimize.Advanced.BitwiseMaskShiftAlgebra
import Moist.MIR.Optimize.Advanced.TailListToDropList
import Moist.MIR.Optimize.Advanced.ByteLengthBounds
import Moist.MIR.Optimize.Advanced.PassthroughAndValueExt
import Moist.MIR.Optimize.Advanced.UnboxFixTuple
import Moist.MIR.Optimize.Advanced.LoopPartialBuiltinHoist
import Moist.MIR.Optimize.Advanced.IntSwitchCase
import Moist.MIR.Optimize.CaseMerge
import Moist.MIR.Optimize.PreLower

namespace Moist.MIR.Advanced

export UnboxFixTuple (unboxFixTuple unboxFixTupleCore unboxFixTupleRoot)
export LoopPartialBuiltinHoist (hoistLoopPartialBuiltins canonicalizeLoopArith)
export IntSwitchCase (intSwitchCase)

/-! Checked-value simplification and explicitly selected allocation trade-offs.

The intended contract preserves values, failure, divergence, and Trace order,
not exact resource usage. Whole-pass proofs cover only the subset listed in
docs/MIR-Remaining-Pass-Proofs.md and use contextual halting/error refinement
through lowerTotalExpr, not native CEK or trace equivalence.
Cost-sensitive sharing and packing are kept separate from the simplification
loop so inlining cannot undo them.
Structural list and pair deconstruction runs after checked pre-lowering, while
its original builtin provenance is still available and before final allocation.
-/

structure Options where
  packApplications : Bool := true
  /-- Share repeated closed values, large constants and forced builtins at
      their lowest dominating node, keeping only bindings that make no
      successful run slower (`shareLow`). -/
  shareLow : Bool := true
  lowSharing : LowOptions := {}
  shareBuiltinStates : Bool := false
  poolConstants : Bool := false
  minimumBuiltinUses : Nat := 2
  minimumConstantBytes : Nat := 32
  recursionPeelDepth : Nat := 0
  shareThunkBranches : Bool := false
  thunkBranchMinSize : Nat := 16
  deriving Repr

def prepare (expression : Expr) : Expr :=
  eliminateDeadFix (shareDelayedValues expression)

def structural (expression : Expr) : Expr :=
  etaReduceArity (structuralClean (shareCaseBranches (propagateErrors (constCaseReduce
    (sinkBranchLets (destructurePairEntries (checksFirst (failFast (tagGuards
      (simplifyCaseFieldUnwrap (fuseListResultCases (fuseKnownListCases (reuseConstrPairs
        (sinkCaseApps (simplifySumCaseFacts (simplifyRecursiveShapeCase (simplifyAsymBoolCase
          (caseOfCase (lowerPureDelayedChoices (lowerRichBoolChoices (unpackRecords
            (optimizeCheckedBranches (destructureProducts
              (fuseListChoices (normalizeLets expression)))))))))))))))))))))))))

def simplify (expression : Expr) : Expr :=
  propagateErrors (constCaseReduce (etaReduceArity (sinkCaseApps (pushBuiltinIntoCase
    (factorCaseWrappers (simplifyIntRelational (simplifyComparisonNegation
      (simplifyPassthroughValueExt (simplifyDelayForceDeep (lowerPureDelayedChoices (lowerRichBoolChoices
        (normalizeIntegerComparisons (caseTagChains (splitPartialBuiltins
          (simplifySumCaseFacts (sameScrutineeCase (simplifyCaseFieldUnwrap
            (simplifyDataRoundTrip (reuseConstrPairs (simplifyVarRelFacts (pruneIntCases
              (simplifyBranchBounds (intSwitchCase (simplifyAsymBoolCase (branchFacts (eliminateRichDeadLets
                (shapeDCE (insertKeyGuards (specializeDataChecks
                  (simplifyListConstruct (simplifyEqualArms (simplifyByteLengthBounds
                    (simplifyBitwiseMaskShift (simplifyByteDeep (simplifyByteCmp
                      (simplifyByteSliceIndex (simplifyBitwiseByte (simplifyTailListToDropList (byteListAlgebra
                        (simplifyStringAlgebra (simplifyStringByteCoalesce (textAlgebra
                          (simplifyExpMod (simplifyIntSignParity (simplifyIntModDivSign (simplifyIntDivMod
                            (simplifyIntMulDiv (integerAlgebra (simplifyDataStructural
                              (simplifyDataEquality (simplifyDataIdentity (dataAlgebra
                                (simplifyControlChoice (simplifyControl (simplifyArrayDeep
                                  (simplifyArrayAlgebra (simplifyValueDeep
                                    (simplifyValueAlgebra (simplifyBitwiseArrayValue
                                      (foldDataConstructors (constantFold (generalListFusion
                                        (hoistPartialBuiltinLets (hoistStrictLets
                                          (normalizeLets (fuseListDestructors expression))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def preLower (expression : Expr) : Expr :=
  go 4 expression
where
  go : Nat → Expr → Expr
    | 0, current => current
    | fuel + 1, current =>
      let next := normalizeLets (preLowerInlineExpr ((caseMergePass (caseOfCase (simplify current))).1))
      if alphaEq current next then next else go fuel next

def finish (expression : Expr) (options : Options := {}) : Expr :=
  let thunked := if options.shareThunkBranches then
    shareThunkBranches options.thunkBranchMinSize expression else expression
  let packed := if options.packApplications then packApplications 3 thunked else thunked
  let low := if options.shareLow then shareLow options.lowSharing packed else packed
  let shared := if options.shareBuiltinStates then
    hoistBuiltinStates (max 1 options.minimumBuiltinUses) low else low
  if options.poolConstants then poolConstants options.minimumConstantBytes shared else shared

end Moist.MIR.Advanced
