import Test.MIR.Opt.Soundness
import Moist.MIR.Compile
import Moist.MIR.Optimize.Advanced.ListResultFusion

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ListResultFusion

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def input := sourceVar 910
private def list := sourceVar 911
private def headBinder := sourceVar 912
private def tailBinder := sourceVar 913
private def recursive := sourceVar 914
private def accumulator := sourceVar 915
private def other := sourceVar 916
private def escape := sourceVar 917
private def bound := sourceVar 918
private def mapFn := sourceVar 919
private def filterFn := sourceVar 920
private def extraBinder := sourceVar 921
private def fieldsBinder := sourceVar 922
private def tagBinder := sourceVar 923

private def trace (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def null (value : Expr) : Expr := .App (.Force (.Builtin .NullList)) value
private def headList (value : Expr) : Expr := .App (.Force (.Builtin .HeadList)) value
private def tailList (value : Expr) : Expr := .App (.Force (.Builtin .TailList)) value
private def mkCons (h t : Expr) : Expr := .App (.App (.Force (.Builtin .MkCons)) h) t
private def mkNilData : Expr := .App (.Builtin .MkNilData) (.Lit (.Unit, .AtomicType .TypeUnit))
private def mkNilPairData : Expr := .App (.Builtin .MkNilPairData) (.Lit (.Unit, .AtomicType .TypeUnit))
private def add (a b : Expr) : Expr := .App (.App (.Builtin .AddInteger) a) b
private def ltInt (a b : Expr) : Expr := .App (.App (.Builtin .LessThanInteger) a) b
private def iData (n : Expr) : Expr := .App (.Builtin .IData) n
private def unI (value : Expr) : Expr := .App (.Builtin .UnIData) value
private def unList (value : Expr) : Expr := .App (.Builtin .UnListData) value
private def unMap (value : Expr) : Expr := .App (.Builtin .UnMapData) value
private def unConstr (value : Expr) : Expr := .App (.Builtin .UnConstrData) value
private def sndPair (value : Expr) : Expr := .App (.Force (.Force (.Builtin .SndPair))) value
private def ifThenElse (c t e : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) c) (.Delay t)) (.Delay e))
private def chooseList (l e ne : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Force (.Builtin .ChooseList))) l) (.Delay e)) (.Delay ne))

private def listMatch (scrutinee : VarId) (cons empty : Expr) : Expr :=
  .Case (null (.Var scrutinee))
    [.Case (.Var scrutinee) [.Lam headBinder (.Lam tailBinder cons)], empty]

private def dataList (items : List Moist.Plutus.Data) : Expr :=
  .Lit (.Data (.List items), .AtomicType .TypeData)

private def inputs : List Expr :=
  [intLit 0, intLit 3, boolLit false,
   .Lit (.Data (.I 3), .AtomicType .TypeData),
   .Lit (.Data (.Constr 0 []), .AtomicType .TypeData),
   .Lit (.Data (.Constr 1 [.I 10, .I 20, .I 30]), .AtomicType .TypeData),
   .Lit (.Data (.Map [(.I 1, .I 2), (.I 3, .I 4)]), .AtomicType .TypeData),
   .Lit (.Data (.Map []), .AtomicType .TypeData),
   .Constr 0 [], .Lam escape (.Var escape)] ++
  ((List.range 6).map fun count => dataList ((List.range count).map fun n => .I (Int.ofNat n))) ++
  [dataList [.I 1, .B ByteArray.empty, .I 2]]

private def requireTerm (result : Except String Term) : IO Term :=
  match result with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def observe (term : Term) : IO String := do
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private partial def countNull : Expr → Nat
  | .Builtin .NullList => 1
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => countNull body
  | .App f a => countNull f + countNull a
  | .Constr _ fields => (fields.map countNull).foldl (· + ·) 0
  | .Case s alts => countNull s + (alts.map countNull).foldl (· + ·) 0
  | .Let bindings body => (bindings.map fun (_, rhs, _) => countNull rhs).foldl (· + ·) 0 + countNull body
  | _ => 0

private partial def countCase : Expr → Nat
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => countCase body
  | .App f a => countCase f + countCase a
  | .Constr _ fields => (fields.map countCase).foldl (· + ·) 0
  | .Case s alts => 1 + countCase s + (alts.map countCase).foldl (· + ·) 0
  | .Let bindings body => (bindings.map fun (_, rhs, _) => countCase rhs).foldl (· + ·) 0 + countCase body
  | _ => 0

/-- Source and optimized programs agree, including traces, on every input. -/
private def compare (label : String) (script : Expr) (arguments : List Expr := inputs) : IO Unit := do
  let raw ← requireTerm (lowerExpr script)
  let candidates ← [Advanced.fuseListResultCases, Advanced.structural].mapM fun transform =>
    requireTerm (lowerExpr (transform script))
  let compiled ← requireTerm (compileOptimized script)
  let sizeCompiled ← requireTerm (compileOptimized script 0 0
    { shareBuiltinStates := true, poolConstants := true })
  for (argument, index) in arguments.zipIdx do
    let value ← requireTerm (lowerExpr argument)
    let original := Term.Apply raw value
    let expected ← observe original
    let expectedTrace ← Soundness.tracedObservation (liftUPLC original)
    for (candidate, variant) in (candidates ++ [compiled, sizeCompiled]).zipIdx do
      let applied := Term.Apply candidate value
      checkEq s!"{label}/{index}/{variant}/native" (← observe applied) expected
      check s!"{label}/{index}/{variant}/trace"
        ((← Soundness.tracedObservation (liftUPLC applied)) == expectedTrace)

private def kept (script : Expr) : Bool :=
  countNull (Advanced.fuseListResultCases script) == countNull script

/-- Recursive `map` over a Data list: adds 1 to each integer item. -/
private def mapPlusOneFix : Expr :=
  .Fix mapFn (.Lam list (listMatch list
    (mkCons (iData (add (unI (.Var headBinder)) (intLit 1))) (.App (.Var mapFn) (.Var tailBinder)))
    mkNilData))

/-- Recursive `filter` over a Data list: keeps elements > 1. -/
private def filterGtOneFix : Expr :=
  .Fix filterFn (.Lam list (listMatch list
    (.Case (ltInt (intLit 1) (unI (.Var headBinder)))
      [mkCons (.Var headBinder) (.App (.Var filterFn) (.Var tailBinder)),
       .App (.Var filterFn) (.Var tailBinder)])
    mkNilData))

/-- Recursive `count` over a list. -/
private def countFix : Expr :=
  .Fix recursive (.Lam list (listMatch list
    (add (intLit 1) (.App (.Var recursive) (.Var tailBinder)))
    (intLit 0)))

def tests : TestTree := suite "list-result-fusion" do
  test "knownListResult_positive" do
    let d := sourceVar 930
    let env := [(d, unList (.Var input))]
    check "const list literal"
      (Advanced.knownListResult 64 [] [] (.Lit (.ConstList (.AtomicType .TypeData) [], .TypeOperator (.TypeList (.AtomicType .TypeData)))))
    check "error" (Advanced.knownListResult 64 [] [] .Error)
    check "unListData" (Advanced.knownListResult 64 [] [] (unList (.Var input)))
    check "unMapData" (Advanced.knownListResult 64 [] [] (unMap (.Var input)))
    check "mkNilData" (Advanced.knownListResult 64 [] [] mkNilData)
    check "mkNilPairData" (Advanced.knownListResult 64 [] [] mkNilPairData)
    check "mkCons" (Advanced.knownListResult 64 [] [] (mkCons (iData (intLit 1)) mkNilData))
    check "tailList" (Advanced.knownListResult 64 [] [] (tailList (unList (.Var input))))
    check "dropList" (Advanced.knownListResult 64 [] [] (.App (.App (.Force (.Builtin .DropList)) (intLit 1)) mkNilData))
    check "sndPair unConstrData"
      (Advanced.knownListResult 64 [] [] (sndPair (unConstr (.Var input))))
    check "force delay"
      (Advanced.knownListResult 64 [] [] (.Force (.Delay mkNilData)))
    check "force ifThenElse"
      (Advanced.knownListResult 64 [] [] (ifThenElse (boolLit true) mkNilData mkNilData))
    check "force chooseList"
      (Advanced.knownListResult 64 [] [] (chooseList (unList (.Var input)) mkNilData mkNilData))
    check "case unConstr fields"
      (Advanced.knownListResult 64 [] [] (.Case (unConstr (.Var input))
        [.Lam tagBinder (.Lam fieldsBinder (.Var fieldsBinder))]))
    check "case list tail"
      (Advanced.knownListResult 64 [] [] (.Case (unList (.Var input))
        [.Lam headBinder (.Lam tailBinder (.Var tailBinder)), mkNilData]))
    check "saturated recursive map"
      (Advanced.knownListResult 64 [] [] (.App mapPlusOneFix (unList (.Var input))))
    check "saturated recursive filter"
      (Advanced.knownListResult 64 [] [] (.App filterGtOneFix (unList (.Var input))))
    check "let-bound list"
      (Advanced.knownListResult 64 env [] (.Var d))

  test "knownListResult_negative" do
    let f := sourceVar 931
    check "unknown var" (!Advanced.knownListResult 64 [] [] (.Var input))
    check "int literal" (!Advanced.knownListResult 64 [] [] (intLit 42))
    check "unknown function application"
      (!Advanced.knownListResult 64 [] [] (.App (.Var f) (.Var input)))
    check "unIData" (!Advanced.knownListResult 64 [] [] (unI (.Var input)))
    check "fstPair unConstrData"
      (!Advanced.knownListResult 64 [] [] (.App (.Force (.Force (.Builtin .FstPair))) (unConstr (.Var input))))
    check "partial lambda returned from case alt"
      (!Advanced.knownListResult 64 [] [] (.Case (unConstr (.Var input))
        [.Lam tagBinder (.Lam fieldsBinder (.Lam extraBinder mkNilData))]))
    check "over-arity case alt"
      (!Advanced.knownListResult 64 [] [] (.Case (unList (.Var input))
        [.Lam headBinder (.Lam tailBinder (.Lam extraBinder mkNilData)), mkNilData]))
    check "partial fix application"
      (!Advanced.knownListResult 64 [] [] (.App (.Fix recursive (.Lam accumulator (.Lam list mkNilData))) (intLit 0)))

  test "fuse_recursive_map_filter_count" do
    -- MapFilterCount pattern: count (filter (map (unListData input)))
    let mapped := sourceVar 940
    let filtered := sourceVar 941
    let script := Expr.Lam input
      (.Let [(mapped, .App mapPlusOneFix (unList (.Var input)), false),
             (filtered, .App filterGtOneFix (.Var mapped), false)]
        (.Case (null (.Var filtered))
          [.Case (.Var filtered) [.Lam headBinder (.Lam tailBinder
            (add (intLit 1) (.App countFix (.Var tailBinder))))],
           intLit 0]))
    let fused := Advanced.fuseListResultCases script
    check "all nullList over filter(map(xs)) fused" (countNull fused == 0)
    -- Also verify inner duplicate Case on filtered was collapsed directly (total Cases dropped)
    check "inner Case collapsed" (countCase fused < countCase script)
    compare "map_filter_count" script

    -- Inner Case with Error fallback `[Case xs [Lam h (Lam t body), Error], emptyAlt]` on map & unListData
    let mappedWithErr := Expr.Lam input
      (.Let [(mapped, .App mapPlusOneFix (unList (.Var input)), false)]
        (.Case (null (.Var mapped))
          [.Case (.Var mapped) [.Lam headBinder (.Lam tailBinder (unI (.Var headBinder))), .Error],
           intLit 0]))
    let fusedMappedWithErr := Advanced.fuseListResultCases mappedWithErr
    check "map result with Error alt fused" (countNull fusedMappedWithErr == 0)
    check "map result with Error alt inner Case collapsed" (countCase fusedMappedWithErr < countCase mappedWithErr)
    compare "map_with_error_alt" mappedWithErr

    let unListWithErr := Expr.Lam input
      (.Let [(bound, unList (.Var input), false)]
        (.Case (null (.Var bound))
          [.Case (.Var bound) [.Lam headBinder (.Lam tailBinder (unI (.Var headBinder))), .Error],
           intLit 0]))
    check "unListData with Error alt fused to 0 nullList"
      (countNull (Advanced.fuseListResultCases unListWithErr) == 0)
    check "unListData with Error alt inner Case collapsed"
      (countCase (Advanced.fuseListResultCases unListWithErr) < countCase unListWithErr)
    compare "unlist_with_error_alt" unListWithErr

  test "fuse_non_case_projection_branch" do
    -- Case (NullList mapped) [ne using HeadList/TailList without leading Case, 0]
    let mapped := sourceVar 942
    let script := Expr.Lam input
      (.Let [(mapped, .App mapPlusOneFix (unList (.Var input)), false)]
        (.Case (null (.Var mapped))
          [trace "nonempty"
            (add (unI (headList (.Var mapped)))
                 (.App countFix (tailList (.Var mapped)))),
           trace "empty" (intLit 0)]))
    let fused := Advanced.fuseListResultCases script
    check "nullList over map result fused even when branch uses HeadList/TailList"
      (countNull fused == 0)
    compare "map_projections" script

  test "fuse_unconstr_fields" do
    -- Constitution pattern: Case (unConstrData d) [λtag fields. Case (NullList fields) [ne, e]]
    let script := Expr.Lam input
      (.Case (unConstr (.Var input))
        [.Lam tagBinder (.Lam fieldsBinder
          (.Case (null (.Var fieldsBinder))
            [trace "has_fields" (add (.Var tagBinder) (unI (headList (.Var fieldsBinder)))),
             trace "no_fields" (.Var tagBinder)]))])
    let fused := Advanced.fuseListResultCases script
    check "unConstrData fields nullList fused" (countNull fused == 0)
    compare "unconstr_fields" script

    -- SndPair (unConstrData d) bound in Let
    let fields2 := sourceVar 943
    let scriptSnd := Expr.Lam input
      (.Let [(fields2, sndPair (unConstr (.Var input)), false)]
        (.Case (null (.Var fields2))
          [.Case (.Var fields2) [.Lam headBinder (.Lam tailBinder (unI (.Var headBinder)))],
           intLit 99]))
    let fusedSnd := Advanced.fuseListResultCases scriptSnd
    check "sndPair (unConstrData d) nullList fused" (countNull fusedSnd == 0)
    compare "sndpair_unconstr" scriptSnd

  test "negative_and_guard_cases" do
    -- Unknown function returning Data/Int must NOT be fused
    let unknownData := Expr.Lam input
      (.Let [(bound, .App (.Lam escape (.Var escape)) (.Var input), false)]
        (.Case (null (unList (.Var bound)))
          [.Case (unList (.Var bound)) [.Lam headBinder (.Lam tailBinder (intLit 1))], intLit 0]))
    check "un-let-bound non-var scrutinee kept" (kept unknownData)

    let unknownIntFn := Expr.Lam input
      (.Let [(bound, .App (.Lam escape (add (.Var escape) (intLit 1))) (.Var input), false)]
        (.Case (null (.Var bound))
          [.Case (.Var bound) [.Lam headBinder (.Lam tailBinder (intLit 1))], intLit 0]))
    check "int-returning let-bound fn NOT fused" (kept unknownIntFn)
    compare "unknown_int_fn" unknownIntFn

    let unknownVarFn := Expr.Lam input (.Lam other
      (.Let [(bound, .App (.Var other) (.Var input), false)]
        (.Case (null (.Var bound))
          [.Case (.Var bound) [.Lam headBinder (.Lam tailBinder (intLit 1))], intLit 0])))
    check "unknown var fn NOT fused" (kept unknownVarFn)

    -- Case (NullList x) with > 2 alternatives NOT fused
    let threeAlts := Expr.Lam input
      (.Let [(bound, unList (.Var input), false)]
        (.Case (null (.Var bound))
          [unI (headList (.Var bound)), intLit 0, intLit 1]))
    check "3-alt Case (NullList x) NOT fused" (kept threeAlts)
    compare "three_alts" threeAlts

    -- Case (NullList x) with 1 alternative NOT fused
    let oneAlt := Expr.Lam input
      (.Let [(bound, unList (.Var input), false)]
        (.Case (null (.Var bound)) [intLit 1]))
    check "1-alt Case (NullList x) NOT fused" (kept oneAlt)
    compare "one_alt" oneAlt

    -- Shadowing & capture guard: genuine shadowed lambda over listBinder inside nonempty branch
    let shadowedProper := Expr.Lam input
      (.Let [(bound, unList (.Var input), false)]
        (.Case (null (.Var bound))
          [.Case (.Var bound) [.Lam headBinder (.Lam tailBinder
            (.App (.Lam bound (add (unI (.Var headBinder)) (.Var bound))) (intLit 5)))],
           intLit 0]))
    check "shadowed inner binder fused safely" (countNull (Advanced.fuseListResultCases shadowedProper) == 0)
    compare "shadowed_inner" shadowedProper

    -- Unknown parameter `xs` (not knownListResult) with inner Case + Error alt stays untouched
    let unknownParam := Expr.Lam input
      (.Case (null (.Var input))
        [.Case (.Var input) [.Lam headBinder (.Lam tailBinder (unI (.Var headBinder))), .Error],
         intLit 0])
    check "unknown param with inner Case and Error alt kept" (kept unknownParam)
    compare "unknown_param" unknownParam

    -- Non-distinct inner Case binders (Lam b (.Lam b ...)) also preserve semantics cleanly
    let sameInner := Expr.Lam input
      (.Let [(bound, unList (.Var input), false)]
        (.Case (null (.Var bound))
          [.Case (.Var bound) [.Lam other (.Lam other (intLit 7))],
           intLit 0]))
    check "non-distinct inner Case binders fused safely"
      (countNull (Advanced.fuseListResultCases sameInner) == 0)
    compare "non_distinct_inner_case" sameInner

    -- MapFilterCount-style chained lengthOf (keepAbove (affine (unListData values))):
    -- both with affine already fused (post fuseKnownListCases) and unfused, via let-Fix and inline App
    let affineRec := sourceVar 924
    let affineParam := sourceVar 925
    let affineH := sourceVar 926
    let affineT := sourceVar 927
    let keepRec := sourceVar 928
    let keepParam := sourceVar 929
    let keepH := sourceVar 930
    let keepT := sourceVar 931
    let lenRec := sourceVar 932
    let lenParam := sourceVar 933
    let lenH := sourceVar 934
    let lenT := sourceVar 935
    let affineBind := sourceVar 936
    let keepBind := sourceVar 937
    let lenBind := sourceVar 938

    let affineFused := Expr.Fix affineRec
      (.Lam affineParam
        (.Case (.Var affineParam)
          [.Lam affineH (.Lam affineT
            (mkCons (iData (add (unI (.Var affineH)) (intLit 1)))
              (.App (.Var affineRec) (.Var affineT)))),
           mkNilData]))
    let affineUnfused := Expr.Fix affineRec
      (.Lam affineParam
        (.Case (null (.Var affineParam))
          [.Case (.Var affineParam)
            [.Lam affineH (.Lam affineT
              (mkCons (iData (add (unI (.Var affineH)) (intLit 1)))
                (.App (.Var affineRec) (.Var affineT))))],
           mkNilData]))
    let keepAboveFix := Expr.Fix keepRec
      (.Lam keepParam
        (.Case (null (.Var keepParam))
          [.Case (.Var keepParam)
            [.Lam keepH (.Lam keepT
              (ifThenElse (ltInt (intLit 1) (unI (.Var keepH)))
                (mkCons (.Var keepH) (.App (.Var keepRec) (.Var keepT)))
                (.App (.Var keepRec) (.Var keepT))))],
           mkNilData]))
    let lengthOfFix := Expr.Fix lenRec
      (.Lam lenParam
        (.Case (null (.Var lenParam))
          [.Case (.Var lenParam)
            [.Lam lenH (.Lam lenT
              (add (intLit 1) (.App (.Var lenRec) (.Var lenT))))],
           intLit 0]))

    let chainedInline := Expr.Lam input
      (.App lengthOfFix (.App keepAboveFix (.App affineFused (unList (.Var input)))))
    check "MapFilterCount inline chain (post-KnownLists affine) collapses all nullList"
      (countNull (Advanced.fuseListResultCases chainedInline) == 0)
    compare "map_filter_count_inline_fused" chainedInline

    let chainedUnfused := Expr.Lam input
      (.App lengthOfFix (.App keepAboveFix (.App affineUnfused (unList (.Var input)))))
    check "MapFilterCount inline chain (unfused affine) collapses all nullList"
      (countNull (Advanced.fuseListResultCases chainedUnfused) == 0)
    compare "map_filter_count_inline_unfused" chainedUnfused

    let a1 := sourceVar 939
    let a2 := sourceVar 940
    let a3 := sourceVar 941
    let chainedLetFix := Expr.Lam input
      (.Let [(a1, unList (.Var input), false)]
        (.Let [(affineBind, affineFused, false)]
          (.Let [(a2, .App (.Var affineBind) (.Var a1), false)]
            (.Let [(keepBind, keepAboveFix, false)]
              (.Let [(a3, .App (.Var keepBind) (.Var a2), false)]
                (.Let [(lenBind, lengthOfFix, false)]
                  (.App (.Var lenBind) (.Var a3))))))))
    check "MapFilterCount let-bound Fix chain collapses all nullList"
      (countNull (Advanced.fuseListResultCases chainedLetFix) == 0)
    compare "map_filter_count_let_fix" chainedLetFix

    -- Negative guard: let-bound Fix called once with a list and once with a non-list Int stays untouched
    let mixedLetFix := Expr.Lam input
      (.Let [(lenBind, lengthOfFix, false)]
        (add (.App (.Var lenBind) (unList (.Var input)))
             (.App (.Var lenBind) (intLit 5))))
    check "let-bound Fix with mixed list and Int call sites stays untouched"
      (kept mixedLetFix)
    compare "mixed_let_fix_guard" mixedLetFix

end Test.MIR.Opt.ListResultFusion
