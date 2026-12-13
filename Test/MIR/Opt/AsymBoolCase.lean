import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.AsymBoolCase
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.AsymBoolCase

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.AsymBoolCase
open Moist.Plutus.Term Test.MIR Test.Framework

private def p0 := sourceVar 9200
private def p1 := sourceVar 9201
private def p2 := sourceVar 9202
private def p3 := sourceVar 9203
private def xVar := sourceVar 9204
private def yVar := sourceVar 9205
private def cVar := sourceVar 9206
private def fVar := sourceVar 9207
private def uVar := sourceVar 9208
private def xsVar := sourceVar 9209

private def eqInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) lhs) rhs

private def leInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .LessThanEqualsInteger) lhs) rhs

private def addInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def unIData (d : Expr) : Expr :=
  .App (.Builtin .UnIData) d

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def bsLit (bs : ByteArray) : Expr :=
  .Lit (.ByteString bs, .AtomicType .TypeByteString)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

private def largeBranch (tag : Int) (arg : Expr) : Expr :=
  addInt (addInt (addInt (intLit tag) arg) (addInt arg (intLit 3)))
    (addInt (addInt arg (intLit 5)) (addInt arg (intLit 7)))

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

private def checkSameEval (label : String) (before : Expr) (arguments : List (List Expr)) : IO Unit := do
  let after := simplifyAsymBoolCase before
  let rawBefore ← requireTerm (lowerExpr before)
  let rawAfter ← requireTerm (lowerExpr after)
  for (args, index) in arguments.zipIdx do
    let loweredArgs ← args.mapM fun arg => requireTerm (lowerExpr arg)
    let appliedBefore := loweredArgs.foldl Term.Apply rawBefore
    let appliedAfter := loweredArgs.foldl Term.Apply rawAfter
    checkEq s!"{label}/{index}/native" (← observeNative appliedAfter) (← observeNative appliedBefore)
    let beforeMir := args.foldl Expr.App before
    let afterMir := args.foldl Expr.App after
    checkEq s!"{label}/{index}/trace"
      (← Soundness.tracedObservation afterMir) (← Soundness.tracedObservation beforeMir)

private def checkIdempotent (label : String) (e : Expr) : IO Unit := do
  let once := simplifyAsymBoolCase e
  let twice := simplifyAsymBoolCase once
  checkEq s!"{label}/idem" twice once

def tests : TestTree := suite "asym-bool-case" do
  test "all_four_rules_ast_and_semantics" do
    let c := eqInt (.Var p0) (intLit 0)
    let b := eqInt (.Var p1) (intLit 1)
    let bigT := largeBranch 10 (.Var p0)
    let bigF := largeBranch 20 (.Var p0)
    let altF := intLit 0
    let altT := bsLit ⟨#[1, 2, 3]⟩

    -- Rule 1: Case (Case c [false, b]) [altF, altT] -> Case c [altF, Case b [altF, altT]]
    let rule1 := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [altF, bigT]))
    let rule1Exp := .Lam p0 (.Lam p1 (.Case c [altF, .Case b [altF, bigT]]))
    checkAlphaEq "rule1 ast" (simplifyAsymBoolCase rule1) rule1Exp
    checkIdempotent "rule1" rule1
    checkSameEval "rule1" rule1
      [[intLit 0, intLit 1], [intLit 0, intLit 2], [intLit 5, intLit 1], [intLit 5, intLit 2]]

    -- Rule 2: Case (Case c [b, true]) [altF, altT] -> Case c [Case b [altF, altT], altT]
    let rule2 := .Lam p0 (.Lam p1 (.Case (.Case c [b, boolLit true]) [bigF, altT]))
    let rule2Exp := .Lam p0 (.Lam p1 (.Case c [.Case b [bigF, altT], altT]))
    checkAlphaEq "rule2 ast" (simplifyAsymBoolCase rule2) rule2Exp
    checkIdempotent "rule2" rule2
    checkSameEval "rule2" rule2
      [[intLit 0, intLit 1], [intLit 0, intLit 2], [intLit 5, intLit 1], [intLit 5, intLit 2]]

    -- Rule 3: Case (Case c [b, false]) [altF, altT] -> Case c [Case b [altF, altT], altF]
    let rule3 := .Lam p0 (.Lam p1 (.Case (.Case c [b, boolLit false]) [altF, bigT]))
    let rule3Exp := .Lam p0 (.Lam p1 (.Case c [.Case b [altF, bigT], altF]))
    checkAlphaEq "rule3 ast" (simplifyAsymBoolCase rule3) rule3Exp
    checkIdempotent "rule3" rule3
    checkSameEval "rule3" rule3
      [[intLit 0, intLit 1], [intLit 0, intLit 2], [intLit 5, intLit 1], [intLit 5, intLit 2]]

    -- Rule 4: Case (Case c [true, b]) [altF, altT] -> Case c [altT, Case b [altF, altT]]
    let rule4 := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit true, b]) [bigF, altT]))
    let rule4Exp := .Lam p0 (.Lam p1 (.Case c [altT, .Case b [bigF, altT]]))
    checkAlphaEq "rule4 ast" (simplifyAsymBoolCase rule4) rule4Exp
    checkIdempotent "rule4" rule4
    checkSameEval "rule4" rule4
      [[intLit 0, intLit 1], [intLit 0, intLit 2], [intLit 5, intLit 1], [intLit 5, intLit 2]]

  test "small_const_alt_variants_and_boundaries" do
    let c := eqInt (.Var p0) (intLit 0)
    let b := eqInt (.Var p1) (intLit 1)
    let bigT := largeBranch 30 (.Var p0)

    -- Integer boundary: k.natAbs = 2^64 - 1 (both positive and negative)
    let maxInt64 : Int := Int.ofNat (2 ^ 64 - 1)
    let negMaxInt64 : Int := -maxInt64
    let eIntPos := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [intLit maxInt64, bigT]))
    checkAlphaEq "integer 2^64 - 1 accepted" (simplifyAsymBoolCase eIntPos)
      (.Lam p0 (.Lam p1 (.Case c [intLit maxInt64, .Case b [intLit maxInt64, bigT]])))
    let eIntNeg := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [intLit negMaxInt64, bigT]))
    checkAlphaEq "integer -(2^64 - 1) accepted" (simplifyAsymBoolCase eIntNeg)
      (.Lam p0 (.Lam p1 (.Case c [intLit negMaxInt64, .Case b [intLit negMaxInt64, bigT]])))

    -- ByteString boundary: 64 bytes accepted
    let bs64 := ByteArray.mk (Array.replicate 64 0xAB)
    let eBs := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [bsLit bs64, bigT]))
    checkAlphaEq "bytestring 64 bytes accepted" (simplifyAsymBoolCase eBs)
      (.Lam p0 (.Lam p1 (.Case c [bsLit bs64, .Case b [bsLit bs64, bigT]])))
    checkSameEval "bytestring_64" eBs [[intLit 0, intLit 1], [intLit 5, intLit 1]]

    -- String boundary: 64 UTF-8 bytes accepted
    let s64 := String.mk (List.replicate 64 'a')
    let eStr := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [strLit s64, bigT]))
    checkAlphaEq "string 64 bytes accepted" (simplifyAsymBoolCase eStr)
      (.Lam p0 (.Lam p1 (.Case c [strLit s64, .Case b [strLit s64, bigT]])))
    checkSameEval "string_64" eStr [[intLit 0, intLit 1], [intLit 5, intLit 1]]

    -- Nullary Constr _ [] accepted (use Constr 2 [] as altF and wrap result with Case for eval)
    let eConstr := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [.Constr 2 [], bigT]))
    checkAlphaEq "Constr 2 [] accepted" (simplifyAsymBoolCase eConstr)
      (.Lam p0 (.Lam p1 (.Case c [.Constr 2 [], .Case b [.Constr 2 [], bigT]])))
    -- Note: eval via Lean CEK + Plutuz on Constr 2 []
    checkSameEval "constr_0ary" eConstr [[intLit 0, intLit 1], [intLit 5, intLit 1]]

  test "chained_and_or_and_vesting_guards" do
    let c0 := eqInt (.Var p0) (intLit 0)
    let c1 := leInt (.Var p1) (intLit 10)
    let c2 := eqInt (.Var p2) (intLit 42)
    let bigT := largeBranch 99 (.Var p0)
    let failInt := intLit 0

    -- Right-associated chain: c0 && (c1 && c2)
    let rightChain := .Lam p0 (.Lam p1 (.Lam p2
      (.Case (.Case c0 [boolLit false, .Case c1 [boolLit false, c2]]) [failInt, bigT])))
    let rightExp := .Lam p0 (.Lam p1 (.Lam p2
      (.Case c0 [failInt, .Case c1 [failInt, .Case c2 [failInt, bigT]]])))
    checkAlphaEq "right-associated && chain flattens in one pass"
      (simplifyAsymBoolCase rightChain) rightExp
    checkIdempotent "right_chain" rightChain
    checkSameEval "right_chain" rightChain
      [ [intLit 0, intLit 5, intLit 42]
      , [intLit 0, intLit 5, intLit 99]
      , [intLit 0, intLit 20, intLit 42]
      , [intLit 1, intLit 5, intLit 42] ]

    -- Left-associated chain: (c0 && c1) && c2
    let leftChain := .Lam p0 (.Lam p1 (.Lam p2
      (.Case (.Case (.Case c0 [boolLit false, c1]) [boolLit false, c2]) [failInt, bigT])))
    let leftExp := .Lam p0 (.Lam p1 (.Lam p2
      (.Case c0 [failInt, .Case c1 [failInt, .Case c2 [failInt, bigT]]])))
    checkAlphaEq "left-associated && chain flattens in one pass"
      (simplifyAsymBoolCase leftChain) leftExp
    checkIdempotent "left_chain" leftChain
    checkSameEval "left_chain" leftChain
      [ [intLit 0, intLit 5, intLit 42]
      , [intLit 0, intLit 5, intLit 99]
      , [intLit 0, intLit 20, intLit 42]
      , [intLit 1, intLit 5, intLit 42] ]

    -- Chained || (both right and left associated)
    let orRight := .Lam p0 (.Lam p1 (.Lam p2
      (.Case (.Case c0 [.Case c1 [c2, boolLit true], boolLit true]) [bigT, strLit "ok"])))
    let orRightExp := .Lam p0 (.Lam p1 (.Lam p2
      (.Case c0 [.Case c1 [.Case c2 [bigT, strLit "ok"], strLit "ok"], strLit "ok"])))
    checkAlphaEq "right-associated || chain flattens in one pass"
      (simplifyAsymBoolCase orRight) orRightExp
    checkIdempotent "or_right" orRight
    checkSameEval "or_right" orRight
      [ [intLit 0, intLit 5, intLit 42]
      , [intLit 1, intLit 5, intLit 42]
      , [intLit 1, intLit 20, intLit 42]
      , [intLit 1, intLit 20, intLit 99] ]

    let orLeft := .Lam p0 (.Lam p1 (.Lam p2
      (.Case (.Case (.Case c0 [c1, boolLit true]) [c2, boolLit true]) [bigT, strLit "ok"])))
    let orLeftExp := .Lam p0 (.Lam p1 (.Lam p2
      (.Case c0 [.Case c1 [.Case c2 [bigT, strLit "ok"], strLit "ok"], strLit "ok"])))
    checkAlphaEq "left-associated || chain flattens in one pass"
      (simplifyAsymBoolCase orLeft) orLeftExp
    checkIdempotent "or_left" orLeft
    checkSameEval "or_left" orLeft
      [ [intLit 0, intLit 5, intLit 42]
      , [intLit 1, intLit 5, intLit 42]
      , [intLit 1, intLit 20, intLit 42]
      , [intLit 1, intLit 20, intLit 99] ]

    -- Vesting-style nested guard with Let-bound booleans + traces
    let vestingStyle := .Lam p0 (.Lam p1 (.Lam p2
      (.Let
        [ (xVar, unIData (.Var p0), false)
        , (yVar, unIData (.Var p1), false)
        , (cVar, eqInt (traced "guard1" (.Var xVar)) (intLit 0), false) ]
        (.Case
          (.Case (.Var cVar)
            [boolLit false, leInt (traced "guard2" (.Var yVar)) (.Var p2)])
          [intLit 0, traced "vested" (addInt (.Var yVar) (.Var p2))]))))
    let vestingExp := .Lam p0 (.Lam p1 (.Lam p2
      (.Let
        [ (xVar, unIData (.Var p0), false)
        , (yVar, unIData (.Var p1), false)
        , (cVar, eqInt (traced "guard1" (.Var xVar)) (intLit 0), false) ]
        (.Case (.Var cVar)
          [intLit 0, .Case (leInt (traced "guard2" (.Var yVar)) (.Var p2))
            [intLit 0, traced "vested" (addInt (.Var yVar) (.Var p2))]]))))
    checkAlphaEq "vesting-style nested guard" (simplifyAsymBoolCase vestingStyle) vestingExp
    checkIdempotent "vesting_style" vestingStyle
    checkSameEval "vesting_style" vestingStyle
      [ [.Lit (.Data (.I 0), .AtomicType .TypeData), .Lit (.Data (.I 5), .AtomicType .TypeData), intLit 10]
      , [.Lit (.Data (.I 0), .AtomicType .TypeData), .Lit (.Data (.I 15), .AtomicType .TypeData), intLit 10]
      , [.Lit (.Data (.I 1), .AtomicType .TypeData), .Lit (.Data (.I 5), .AtomicType .TypeData), intLit 10]
      , [.Lit (.Data (.B ByteArray.empty), .AtomicType .TypeData), .Lit (.Data (.I 5), .AtomicType .TypeData), intLit 10] ]

    -- Direct traced comparison scrutinee (non-Let-bound) preserves trace order on both paths
    let tracedScrut := .Lam p0 (.Lam p1
      (.Case
        (.Case (eqInt (traced "tr-c" (.Var p0)) (intLit 0))
          [boolLit false, eqInt (traced "tr-b" (.Var p1)) (intLit 1)])
        [strLit "nope", traced "ok" (strLit "yes")]))
    let tracedScrutExp := .Lam p0 (.Lam p1
      (.Case (eqInt (traced "tr-c" (.Var p0)) (intLit 0))
        [strLit "nope", .Case (eqInt (traced "tr-b" (.Var p1)) (intLit 1))
          [strLit "nope", traced "ok" (strLit "yes")]]))
    checkAlphaEq "direct traced comparison scrutinee" (simplifyAsymBoolCase tracedScrut) tracedScrutExp
    checkIdempotent "traced_scrut" tracedScrut
    checkSameEval "traced_scrut" tracedScrut
      [[intLit 0, intLit 1], [intLit 0, intLit 2], [intLit 5, intLit 1]]

  test "negative_guards" do
    let c := eqInt (.Var p0) (intLit 0)
    let b := eqInt (.Var p1) (intLit 1)
    let bigT := largeBranch 10 (.Var p0)
    let bigF := largeBranch 20 (.Var p0)

    -- 1. Non-Bool c (unknown parameter)
    let nonBoolC := .Lam uVar (.Lam p1 (.Case (.Case (.Var uVar) [boolLit false, b]) [intLit 0, bigT]))
    checkAlphaEq "non-Bool c unchanged" (simplifyAsymBoolCase nonBoolC) nonBoolC

    -- 2. Non-small duplicated alt
    let nonSmallAlt := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [bigF, bigT]))
    checkAlphaEq "non-small alt unchanged" (simplifyAsymBoolCase nonSmallAlt) nonSmallAlt

    -- 2b. Non-nullary Constr alt rejected
    let nonNullaryConstr := .Lam p0 (.Lam p1
      (.Case (.Case c [boolLit false, b]) [.Constr 0 [.Var p0], bigT]))
    checkAlphaEq "non-nullary Constr alt unchanged"
      (simplifyAsymBoolCase nonNullaryConstr) nonNullaryConstr

    -- 3. Oversized Integer literal (2^64 and -(2^64))
    let overIntPos : Int := Int.ofNat (2 ^ 64)
    let overIntNeg : Int := -overIntPos
    let eOverIntPos := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [intLit overIntPos, bigT]))
    checkAlphaEq "oversized positive Integer rejected"
      (simplifyAsymBoolCase eOverIntPos) eOverIntPos
    let eOverIntNeg := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [intLit overIntNeg, bigT]))
    checkAlphaEq "oversized negative Integer rejected"
      (simplifyAsymBoolCase eOverIntNeg) eOverIntNeg

    -- 4. Oversized ByteString literal (65 bytes)
    let bs65 := ByteArray.mk (Array.replicate 65 0x01)
    let eOverBs := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [bsLit bs65, bigT]))
    checkAlphaEq "oversized ByteString (65B) rejected" (simplifyAsymBoolCase eOverBs) eOverBs

    -- 5. Oversized String literal (33 'é' chars = 33 chars, 66 UTF-8 bytes)
    let sUtf8Over := String.mk (List.replicate 33 'é')
    let eOverStr := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [strLit sUtf8Over, bigT]))
    checkAlphaEq "oversized UTF-8 String (66B) rejected" (simplifyAsymBoolCase eOverStr) eOverStr

    -- 6. Disjoint from BranchFacts: .Var / .Bool / .Unit / .Error rejected
    let altVar := .Lam p0 (.Lam p1 (.Lam p2 (.Case (.Case c [boolLit false, b]) [.Var p2, bigT])))
    checkAlphaEq ".Var alt rejected (handled by BranchFacts)" (simplifyAsymBoolCase altVar) altVar
    let altBool := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [boolLit false, bigT]))
    checkAlphaEq ".Bool alt rejected (handled by BranchFacts)" (simplifyAsymBoolCase altBool) altBool
    let altUnit := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [unitLit, bigT]))
    checkAlphaEq ".Unit alt rejected (handled by BranchFacts)" (simplifyAsymBoolCase altUnit) altUnit
    let altErr := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [.Error, bigT]))
    checkAlphaEq ".Error alt rejected (handled by BranchFacts)" (simplifyAsymBoolCase altErr) altErr

    -- 7. alts.length != 2 (inner 1 or 3, outer 1 or 3)
    let inner1 := .Lam p0 (.Case (.Case c [boolLit false]) [intLit 0, bigT])
    checkAlphaEq "inner 1-alt Case unchanged" (simplifyAsymBoolCase inner1) inner1
    let inner3 := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b, boolLit true]) [intLit 0, bigT]))
    checkAlphaEq "inner 3-alt Case unchanged" (simplifyAsymBoolCase inner3) inner3
    let outer1 := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [intLit 0]))
    checkAlphaEq "outer 1-alt Case unchanged" (simplifyAsymBoolCase outer1) outer1
    let outer3 := .Lam p0 (.Lam p1 (.Case (.Case c [boolLit false, b]) [intLit 0, bigT, intLit 1]))
    checkAlphaEq "outer 3-alt Case unchanged" (simplifyAsymBoolCase outer3) outer3

    -- 8. Shadowed Γ binders: outer `cVar` is knownBoolean, inner binder shadows `cVar`
    let outerBoolLet (body : Expr) : Expr :=
      .Lam p0 (.Let [(cVar, eqInt (.Var p0) (intLit 0), false)] body)
    -- 8a. Shadowed by .Lam
    let shadLam := outerBoolLet (.Lam cVar (.Lam p1
      (.Case (.Case (.Var cVar) [boolLit false, b]) [intLit 0, bigT])))
    checkEq "asymBoolWalk clears Γ on .Lam" (asymBoolWalk [] shadLam) shadLam
    checkAlphaEq "shadowed Γ by .Lam unchanged" (simplifyAsymBoolCase shadLam) shadLam
    -- 8b. Shadowed by .Fix
    let shadFix := outerBoolLet (.Fix cVar (.Lam p1
      (.Case (.Case (.Var cVar) [boolLit false, b]) [intLit 0, bigT])))
    checkEq "asymBoolWalk clears Γ on .Fix" (asymBoolWalk [] shadFix) shadFix
    checkAlphaEq "shadowed Γ by .Fix unchanged" (simplifyAsymBoolCase shadFix) shadFix
    -- 8c. Shadowed by .Let
    let shadLet := outerBoolLet (.Lam p1 (.Let [(cVar, .Var p1, false)]
      (.Case (.Case (.Var cVar) [boolLit false, b]) [intLit 0, bigT])))
    checkEq "asymBoolWalk clears Γ on .Let" (asymBoolWalk [] shadLet) shadLet
    checkAlphaEq "shadowed Γ by .Let unchanged" (simplifyAsymBoolCase shadLet) shadLet
    -- 8d. Shadowed by Case lambda binder
    let shadCaseLam := outerBoolLet (.Lam xsVar (.Lam p1
      (.Case (.Var xsVar)
        [ .Lam cVar (.Lam p2 (.Case (.Case (.Var cVar) [boolLit false, b]) [intLit 0, bigT]))
        , intLit 1 ])))
    checkEq "asymBoolWalk clears Γ on Case lambda binder" (asymBoolWalk [] shadCaseLam) shadCaseLam
    checkAlphaEq "shadowed Γ by Case lambda binder unchanged"
      (simplifyAsymBoolCase shadCaseLam) shadCaseLam

  test "idempotency_and_fix_recursion" do
    -- Fix loop using asymmetric Boolean Case-of-Case in countdown guard
    let stepBody :=
      .Case
        (.Case (leInt (.Var xVar) (intLit 0))
          [eqInt (.Var p0) (intLit 0), boolLit true])
        [ .App (.Var fVar) (addInt (.Var xVar) (intLit (-1)))
        , intLit 777 ]
    let fixExpr := .Lam p0 (.Fix fVar (.Lam xVar stepBody))
    let fixExp := .Lam p0 (.Fix fVar (.Lam xVar
      (.Case (leInt (.Var xVar) (intLit 0))
        [ .Case (eqInt (.Var p0) (intLit 0))
            [ .App (.Var fVar) (addInt (.Var xVar) (intLit (-1)))
            , intLit 777 ]
        , intLit 777 ])))
    checkAlphaEq "Fix countdown asym bool rewrite" (simplifyAsymBoolCase fixExpr) fixExp
    checkIdempotent "fix_countdown" fixExpr
    checkSameEval "fix_countdown" (.Lam p0 (.Lam xVar (.App (.App fixExpr (.Var p0)) (.Var xVar))))
      [[intLit 0, intLit 3], [intLit 1, intLit 2], [intLit 0, intLit 0]]

    -- Ill-scoped expression (duplicate source binders) safely freshened and idempotent
    let dupBinder :=
      .Lam p0 (.Case (.Case (eqInt (.Var p0) (intLit 0))
        [boolLit false, .Lam p0 (eqInt (.Var p0) (intLit 1))]) [intLit 0, largeBranch 5 (.Var p0)])
    let dupOpt := simplifyAsymBoolCase dupBinder
    checkEq "ill-scoped output is wellScoped" (wellScoped dupOpt) true
    checkIdempotent "ill_scoped_dup" dupBinder

end Test.MIR.Opt.AsymBoolCase
