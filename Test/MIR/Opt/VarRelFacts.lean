import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.VarRelFacts
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.VarRelFacts

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.VarRelFacts
open Moist.Plutus.Term Test.MIR Test.Framework

private def intType : BuiltinType := .AtomicType .TypeInteger
private def bsType : BuiltinType := .AtomicType .TypeByteString
private def strType : BuiltinType := .AtomicType .TypeString
private def dataType : BuiltinType := .AtomicType .TypeData
private def boolType : BuiltinType := .AtomicType .TypeBool

private def intLit (n : Int) : Expr :=
  .Lit (.Integer n, intType)

private def bsLit (bs : ByteArray) : Expr :=
  .Lit (.ByteString bs, bsType)

private def strLit (s : String) : Expr :=
  .Lit (.String s, strType)

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, dataType)

private def boolLit (b : Bool) : Expr :=
  .Lit (.Bool b, boolType)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def binApp (b : BuiltinFun) (l r : Expr) : Expr :=
  .App (.App (.Builtin b) l) r

private def binVarApp (cmp l r : Expr) : Expr :=
  .App (.App cmp l) r

private def unApp (b : BuiltinFun) (a : Expr) : Expr :=
  .App (.Builtin b) a

private def triApp (b : BuiltinFun) (x y z : Expr) : Expr :=
  .App (.App (.App (.Builtin b) x) y) z

private def sliceExpr (bsExpr : Expr) : Expr :=
  triApp .SliceByteString (intLit 0) (intLit 100) bsExpr

private def v (uid : Nat) (name : String := "v") : VarId :=
  ⟨uid, .source, name⟩

private def bigInt : Int := ((2 ^ 262143 : Nat) : Int)
private def hugeBS : ByteArray := ByteArray.mk (Array.replicate 65537 0x41)
private def bs1 : ByteArray := ByteArray.mk #[0x01, 0x02]
private def bs2 : ByteArray := ByteArray.mk #[0x01, 0x03]

private def requireTerm (result : Except String Term) : IO Term :=
  match result with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def observeNative (term : Term) : IO String := do
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid native observation: {kind}: {message}")
    | _ => return "failure"

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  let optimized := simplifyVarRelFacts original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyVarRelFacts fn
  let origTerm ← requireTerm (lowerExpr fn)
  let optTerm ← requireTerm (lowerExpr optFn)
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))
    let argTerm ← requireTerm (lowerExpr arg)
    checkEq s!"{label}/{idx}/native"
      (← observeNative (.Apply optTerm argTerm))
      (← observeNative (.Apply origTerm argTerm))

private def checkApp2TraceAndNative (label : String) (fn : Expr)
    (pairs : List (Expr × Expr)) : IO Unit := do
  let optFn := simplifyVarRelFacts fn
  let origTerm ← requireTerm (lowerExpr fn)
  let optTerm ← requireTerm (lowerExpr optFn)
  for ((a1, a2), idx) in pairs.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App (.App optFn a1) a2))
      (← Soundness.tracedObservation (.App (.App fn a1) a2))
    let t1 ← requireTerm (lowerExpr a1)
    let t2 ← requireTerm (lowerExpr a2)
    checkEq s!"{label}/{idx}/native"
      (← observeNative (.Apply (.Apply optTerm t1) t2))
      (← observeNative (.Apply (.Apply origTerm t1) t2))

private def checkIdempotent (label : String) (e : Expr) : IO Unit := do
  let once := simplifyVarRelFacts e
  let twice := simplifyVarRelFacts once
  checkAlphaEq s!"{label}/idempotent" twice once

def tests : TestTree := suite "var-rel-facts" do
  test "integer_symmetry_negation_and_order_implications" do
    let x := v 1 "x"
    let y := v 2 "y"
    -- 1. EqualsInteger symmetry & falseAlt negation (unbounded)
    let eEq : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsInteger (.Var x) (.Var y))
          [ .Constr 0
              [ binApp .EqualsInteger (.Var x) (.Var y)
              , binApp .EqualsInteger (.Var y) (.Var x) ]
          , .Constr 0
              [ binApp .EqualsInteger (.Var x) (.Var y)
              , binApp .EqualsInteger (.Var y) (.Var x) ] ]))
    let expectedEq : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsInteger (.Var x) (.Var y))
          [ .Constr 0 [boolLit false, boolLit false]
          , .Constr 0 [boolLit true, boolLit true] ]))
    checkAlphaEq "EqualsInteger symmetry & falseAlt" (simplifyVarRelFacts eEq) expectedEq
    checkApp2TraceAndNative "EqualsInteger symmetry & falseAlt" eEq
      [(intLit 5, intLit 5), (intLit 5, intLit 6), (intLit bigInt, intLit bigInt)]

    -- 2. LessThanInteger: x < y implies x <= y, x != y, y != x, !(y < x), !(y <= x);
    --    in falseAlt: y <= x (true) and !(x < y) (false)
    let eLt : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .LessThanInteger (.Var x) (.Var y))
          [ .Constr 0
              [ binApp .LessThanEqualsInteger (.Var y) (.Var x)
              , binApp .LessThanInteger (.Var x) (.Var y) ]
          , .Constr 0
              [ binApp .LessThanInteger (.Var x) (.Var y)
              , binApp .LessThanInteger (.Var y) (.Var x)
              , binApp .LessThanEqualsInteger (.Var x) (.Var y)
              , binApp .LessThanEqualsInteger (.Var y) (.Var x)
              , binApp .EqualsInteger (.Var x) (.Var y)
              , binApp .EqualsInteger (.Var y) (.Var x) ] ]))
    let expectedLt : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .LessThanInteger (.Var x) (.Var y))
          [ .Constr 0 [boolLit true, boolLit false]
          , .Constr 0
              [ boolLit true
              , boolLit false
              , boolLit true
              , boolLit false
              , boolLit false
              , boolLit false ] ]))
    checkAlphaEq "LessThanInteger implications" (simplifyVarRelFacts eLt) expectedLt
    checkApp2TraceAndNative "LessThanInteger implications" eLt
      [(intLit 1, intLit 5), (intLit 5, intLit 5), (intLit 7, intLit 2)]

    -- 3. LessThanEqualsInteger: x <= y in trueAlt, and falseAlt => y < x (hence x != y, y <= x, etc.)
    let eLe : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .LessThanEqualsInteger (.Var x) (.Var y))
          [ .Constr 0
              [ binApp .LessThanInteger (.Var y) (.Var x)
              , binApp .LessThanEqualsInteger (.Var y) (.Var x)
              , binApp .EqualsInteger (.Var x) (.Var y)
              , binApp .LessThanEqualsInteger (.Var x) (.Var y) ]
          , binApp .LessThanEqualsInteger (.Var x) (.Var y) ]))
    let expectedLe : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .LessThanEqualsInteger (.Var x) (.Var y))
          [ .Constr 0 [boolLit true, boolLit true, boolLit false, boolLit false]
          , boolLit true ]))
    checkAlphaEq "LessThanEqualsInteger implications & falseAlt" (simplifyVarRelFacts eLe) expectedLe
    checkApp2TraceAndNative "LessThanEqualsInteger implications & falseAlt" eLe
      [(intLit 2, intLit 3), (intLit 3, intLit 3), (intLit 9, intLit 1)]

    -- 4. Single-alt Case [falseAlt] refines falseAlt
    let eSingle : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .LessThanInteger (.Var x) (.Var y))
          [ binApp .LessThanEqualsInteger (.Var y) (.Var x) ]))
    let expectedSingle : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .LessThanInteger (.Var x) (.Var y))
          [ boolLit true ]))
    checkAlphaEq "single-alt falseAlt" (simplifyVarRelFacts eSingle) expectedSingle
    checkApp2TraceAndNative "single-alt falseAlt" eSingle [(intLit 5, intLit 2), (intLit 1, intLit 5)]

  test "intEq_with_boundedIntVal_implies_le_and_not_lt" do
    let s1 := v 10 "s1"
    let s2 := v 11 "s2"
    let a := v 12 "a"
    let b := v 13 "b"
    let e : Expr :=
      .Lam s1 (.Lam s2
        (.Let [(a, unApp .LengthOfByteString (sliceExpr (.Var s1)), false),
               (b, unApp .LengthOfByteString (sliceExpr (.Var s2)), false)]
          (.Case (binApp .EqualsInteger (.Var a) (.Var b))
            [ unitLit
            , .Constr 0
                [ binApp .LessThanEqualsInteger (.Var a) (.Var b)
                , binApp .LessThanEqualsInteger (.Var b) (.Var a)
                , binApp .LessThanInteger (.Var a) (.Var b)
                , binApp .LessThanInteger (.Var b) (.Var a) ] ])))
    let expected : Expr :=
      .Lam s1 (.Lam s2
        (.Let [(a, unApp .LengthOfByteString (sliceExpr (.Var s1)), false),
               (b, unApp .LengthOfByteString (sliceExpr (.Var s2)), false)]
          (.Case (binApp .EqualsInteger (.Var a) (.Var b))
            [ unitLit
            , .Constr 0 [boolLit true, boolLit true, boolLit false, boolLit false] ])))
    checkAlphaEq "intEq + boundedIntVal implies <= and not <" (simplifyVarRelFacts e) expected
    checkApp2TraceAndNative "intEq + boundedIntVal" e
      [(bsLit bs1, bsLit bs2), (bsLit bs1, bsLit ByteArray.empty)]

  test "bytestring_string_data_and_let_aliased_cmp" do
    -- 1. ByteString eq/neq with boundedByteString
    let p1 := v 20 "p1"
    let p2 := v 21 "p2"
    let x := v 22 "x"
    let y := v 23 "y"
    let eBSEq : Expr :=
      .Lam p1 (.Lam p2
        (.Let [(x, sliceExpr (.Var p1), false), (y, sliceExpr (.Var p2), false)]
          (.Case (binApp .EqualsByteString (.Var x) (.Var y))
            [ binApp .EqualsByteString (.Var y) (.Var x)
            , .Constr 0
                [ binApp .EqualsByteString (.Var y) (.Var x)
                , binApp .LessThanByteString (.Var x) (.Var y)
                , binApp .LessThanEqualsByteString (.Var y) (.Var x) ] ])))
    let expectedBSEq : Expr :=
      .Lam p1 (.Lam p2
        (.Let [(x, sliceExpr (.Var p1), false), (y, sliceExpr (.Var p2), false)]
          (.Case (binApp .EqualsByteString (.Var x) (.Var y))
            [ boolLit false
            , .Constr 0 [boolLit true, boolLit false, boolLit true] ])))
    checkAlphaEq "bsEq/bsNeq with boundedByteString" (simplifyVarRelFacts eBSEq) expectedBSEq
    checkApp2TraceAndNative "bsEq/bsNeq with boundedByteString" eBSEq [(bsLit bs1, bsLit bs1), (bsLit bs1, bsLit bs2)]

    -- 2. ByteString < / <= without boundedByteString (cByteStringOk already ran)
    let eBSLt : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .LessThanByteString (.Var x) (.Var y))
          [ binApp .LessThanEqualsByteString (.Var y) (.Var x)
          , .Constr 0
              [ binApp .LessThanEqualsInteger (intLit 0) (intLit 0) -- untouched non-var-var
              , binApp .LessThanEqualsByteString (.Var x) (.Var y)
              , binApp .LessThanByteString (.Var y) (.Var x)
              , binApp .EqualsByteString (.Var y) (.Var x) ] ]))
    let expectedBSLt : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .LessThanByteString (.Var x) (.Var y))
          [ boolLit true
          , .Constr 0
              [ binApp .LessThanEqualsInteger (intLit 0) (intLit 0)
              , boolLit true
              , boolLit false
              , boolLit false ] ]))
    checkAlphaEq "bsLt without boundedByteString" (simplifyVarRelFacts eBSLt) expectedBSLt
    checkApp2TraceAndNative "bsLt without boundedByteString" eBSLt [(bsLit bs1, bsLit bs2), (bsLit bs2, bsLit bs1)]

    -- 3. String EqualsString
    let eStr : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsString (.Var x) (.Var y))
          [ binApp .EqualsString (.Var y) (.Var x)
          , binApp .EqualsString (.Var y) (.Var x) ]))
    let expectedStr : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsString (.Var x) (.Var y))
          [ boolLit false
          , boolLit true ]))
    checkAlphaEq "EqualsString facts" (simplifyVarRelFacts eStr) expectedStr
    checkApp2TraceAndNative "EqualsString facts" eStr [(strLit "a", strLit "a"), (strLit "a", strLit "b")]

    -- 4. Data EqualsData
    let eData : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsData (.Var x) (.Var y))
          [ binApp .EqualsData (.Var y) (.Var x)
          , binApp .EqualsData (.Var y) (.Var x) ]))
    let expectedData : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsData (.Var x) (.Var y))
          [ boolLit false
          , boolLit true ]))
    checkAlphaEq "EqualsData facts" (simplifyVarRelFacts eData) expectedData
    checkApp2TraceAndNative "EqualsData facts" eData
      [(dataLit (.I 1), dataLit (.I 1)), (dataLit (.I 1), dataLit (.I 2))]

    -- 5. Let-aliased cmp via resolveHead
    let cmpAlias := v 24 "cmpEq"
    let cmpLt := v 25 "cmpLt"
    let eAlias : Expr :=
      .Lam x (.Lam y
        (.Let [(cmpAlias, .Builtin .EqualsInteger, false),
               (cmpLt, .Builtin .LessThanInteger, false)]
          (.Case (binVarApp (.Var cmpLt) (.Var x) (.Var y))
            [ unitLit
            , binVarApp (.Var cmpAlias) (.Var y) (.Var x) ])))
    let expectedAlias : Expr :=
      .Lam x (.Lam y
        (.Let [(cmpAlias, .Builtin .EqualsInteger, false),
               (cmpLt, .Builtin .LessThanInteger, false)]
          (.Case (binVarApp (.Var cmpLt) (.Var x) (.Var y))
            [ unitLit
            , boolLit false ])))
    checkAlphaEq "Let-aliased cmp via resolveHead" (simplifyVarRelFacts eAlias) expectedAlias
    checkApp2TraceAndNative "Let-aliased cmp" eAlias [(intLit 1, intLit 2), (intLit 3, intLit 1)]

  test "negative_guards" do
    let s1 := v 30 "s1"
    let s2 := v 31 "s2"
    let x := v 32 "x"
    let y := v 33 "y"

    -- 1. intNeq does NOT fold < or <= (even with boundedIntVal)
    let eIntNeq : Expr :=
      .Lam s1 (.Lam s2
        (.Let [(x, unApp .LengthOfByteString (sliceExpr (.Var s1)), false),
               (y, unApp .LengthOfByteString (sliceExpr (.Var s2)), false)]
          (.Case (binApp .EqualsInteger (.Var x) (.Var y))
            [ .Constr 0
                [ binApp .LessThanInteger (.Var x) (.Var y)
                , binApp .LessThanEqualsInteger (.Var x) (.Var y) ]
            , unitLit ])))
    checkAlphaEq "intNeq does not fold < or <=" (simplifyVarRelFacts eIntNeq) eIntNeq

    -- 2. intEq without boundedIntVal does NOT fold < or <= (critical for SemVariant.E!)
    let eIntEqUnbounded : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsInteger (.Var x) (.Var y))
          [ unitLit
          , .Constr 0
              [ binApp .LessThanInteger (.Var x) (.Var y)
              , binApp .LessThanEqualsInteger (.Var x) (.Var y) ] ]))
    checkAlphaEq "intEq without boundedIntVal does not fold < or <="
      (simplifyVarRelFacts eIntEqUnbounded) eIntEqUnbounded
    checkApp2TraceAndNative "intEq without boundedIntVal (bigInt)" eIntEqUnbounded
      [(intLit bigInt, intLit bigInt), (intLit 1, intLit 2)]

    -- 3. bsEq / bsNeq without boundedByteString does NOT fold
    let eBSUnbounded : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsByteString (.Var x) (.Var y))
          [ binApp .EqualsByteString (.Var x) (.Var y)
          , .Constr 0
              [ binApp .EqualsByteString (.Var x) (.Var y)
              , binApp .LessThanByteString (.Var x) (.Var y)
              , binApp .LessThanEqualsByteString (.Var x) (.Var y) ] ]))
    checkAlphaEq "bsEq/bsNeq without boundedByteString does not fold"
      (simplifyVarRelFacts eBSUnbounded) eBSUnbounded
    checkApp2TraceAndNative "bsEq/bsNeq without boundedByteString" eBSUnbounded
      [(bsLit bs1, bsLit bs1), (bsLit hugeBS, bsLit hugeBS)]

    -- 4. alts.length > 2 NOT refined
    let eThreeAlts : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsInteger (.Var x) (.Var y))
          [ binApp .EqualsInteger (.Var x) (.Var y)
          , binApp .EqualsInteger (.Var x) (.Var y)
          , unitLit ]))
    checkAlphaEq "alts.length > 2 not refined" (simplifyVarRelFacts eThreeAlts) eThreeAlts

    -- 5. a == b (same variable) NOT refined or folded
    let eSameVar : Expr :=
      .Lam x
        (.Case (binApp .EqualsInteger (.Var x) (.Var x))
          [ binApp .EqualsInteger (.Var x) (.Var x)
          , binApp .EqualsInteger (.Var x) (.Var x) ])
    checkAlphaEq "same variable a == b unchanged" (simplifyVarRelFacts eSameVar) eSameVar

    -- 6. Shadowed binders (.Lam, .Let, .Fix, Case lambda) clear relFacts and Γ
    let eShadowLam : Expr :=
      .Lam x (.Lam y
        (.Case (binApp .EqualsInteger (.Var x) (.Var y))
          [ unitLit
          , .Lam x (binApp .EqualsInteger (.Var x) (.Var y)) ]))
    checkAlphaEq "shadowed lam binder unchanged" (simplifyVarRelFacts eShadowLam) eShadowLam
    checkApp2TraceAndNative "shadowed lam binder" eShadowLam [(intLit 3, intLit 3)]

    -- Direct walk test without uniqueOptimizationBinders for .Lam, .Fix, .Let, and Case lambda
    let directLam := VarRelFacts.walk [] []
      (.Case (binApp .EqualsInteger (.Var x) (.Var y))
        [ unitLit
        , .Lam x (binApp .EqualsInteger (.Var x) (.Var y)) ])
    checkAlphaEq "direct walk clears shadowed Lam" directLam
      (.Case (binApp .EqualsInteger (.Var x) (.Var y))
        [ unitLit
        , .Lam x (binApp .EqualsInteger (.Var x) (.Var y)) ])

    let fVar := v 34 "f"
    let directFix := VarRelFacts.walk [] []
      (.Case (binApp .EqualsInteger (.Var x) (.Var y))
        [ unitLit
        , .Fix fVar (.Lam y (binApp .EqualsInteger (.Var x) (.Var y))) ])
    checkAlphaEq "direct walk clears shadowed Case/Fix Lam" directFix
      (.Case (binApp .EqualsInteger (.Var x) (.Var y))
        [ unitLit
        , .Fix fVar (.Lam y (binApp .EqualsInteger (.Var x) (.Var y))) ])

    let directLet := VarRelFacts.walk [] []
      (.Case (binApp .EqualsInteger (.Var x) (.Var y))
        [ unitLit
        , .Let [(x, intLit 99, false)] (binApp .EqualsInteger (.Var x) (.Var y)) ])
    checkAlphaEq "direct walk clears shadowed Let" directLet
      (.Case (binApp .EqualsInteger (.Var x) (.Var y))
        [ unitLit
        , .Let [(x, intLit 99, false)] (binApp .EqualsInteger (.Var x) (.Var y)) ])

  test "idempotency_and_fix" do
    let fVar := v 40 "f"
    let nVar := v 41 "n"
    let x := v 42 "x"
    let y := v 43 "y"
    let eFix : Expr :=
      .Lam x (.Lam y
        (.App
          (.Fix fVar (.Lam nVar
            (.Case (binApp .EqualsInteger (.Var nVar) (intLit 0))
              [ .Case (binApp .LessThanInteger (.Var x) (.Var y))
                  [ .App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1))
                  , .Case (binApp .LessThanEqualsInteger (.Var x) (.Var y))
                      [ unitLit
                      , binApp .EqualsInteger (.Var y) (.Var x) ] ]
              , boolLit true ])))
          (intLit 2)))
    let expectedFix : Expr :=
      .Lam x (.Lam y
        (.App
          (.Fix fVar (.Lam nVar
            (.Case (binApp .EqualsInteger (.Var nVar) (intLit 0))
              [ .Case (binApp .LessThanInteger (.Var x) (.Var y))
                  [ .App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1))
                  , .Case (boolLit true)
                      [ unitLit
                      , boolLit false ] ]
              , boolLit true ])))
          (intLit 2)))
    checkAlphaEq "fix with var rel facts" (simplifyVarRelFacts eFix) expectedFix
    checkApp2TraceAndNative "fix with var rel facts" eFix
      [(intLit 1, intLit 5), (intLit 5, intLit 1)]
    checkIdempotent "fix with var rel facts" eFix

end Test.MIR.Opt.VarRelFacts
