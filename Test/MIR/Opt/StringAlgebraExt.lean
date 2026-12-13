import Moist.MIR.Optimize.Advanced.StringAlgebraExt
import Moist.Plutus.Eval
import Moist.Plutus.Pretty
import Test.MIR.Helpers
import Test.MIR.Opt.Soundness

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.StringAlgebraExt

open Moist.MIR
open Moist.MIR.Advanced (simplifyStringAlgebra)
open Moist.MIR.Advanced.StringAlgebraExt (stringAlgebraWalk)
open Moist.Plutus.Term
open Moist.Plutus.Eval (evalTerm defaultCpuBudget defaultMemBudget)
open Moist.Plutus.Pretty (prettyTerm)
open Test.MIR
open Test.Framework
open Test.MIR.Opt.Soundness (tracedObservation)

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def bsLit (bytes : ByteArray) : Expr :=
  .Lit (.ByteString bytes, .AtomicType .TypeByteString)

private def binApp (b : BuiltinFun) (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin b) lhs) rhs

private def app1 (b : BuiltinFun) (arg : Expr) : Expr :=
  .App (.Builtin b) arg

private def eqStr (lhs rhs : Expr) : Expr :=
  binApp .EqualsString lhs rhs

private def appStr (lhs rhs : Expr) : Expr :=
  binApp .AppendString lhs rhs

private def encUtf8 (arg : Expr) : Expr :=
  app1 .EncodeUtf8 arg

private def decUtf8 (arg : Expr) : Expr :=
  app1 .DecodeUtf8 arg

private def traced (message : String) (result : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) result

private def u1 : VarId := ⟨201, .source, "u1"⟩
private def u2 : VarId := ⟨202, .source, "u2"⟩
private def bsVar : VarId := ⟨203, .source, "bs"⟩
private def dVar : VarId := ⟨204, .source, "dec"⟩
private def eVar : VarId := ⟨205, .source, "enc"⟩
private def bs1 : VarId := ⟨206, .source, "bs1"⟩
private def bs2 : VarId := ⟨207, .source, "bs2"⟩
private def bs3 : VarId := ⟨208, .source, "bs3"⟩

private def observeNative (expression : Expr) : IO String := do
  let term ← match lowerExpr expression with
    | .ok term => pure term
    | .error message => throw (.userError s!"Lowering failed: {message}")
  match ← evalTerm term defaultCpuBudget defaultMemBudget with
  | .ok result => return prettyTerm result.term
  | .error (err, _, _) =>
    match err with
    | .builtinError | .missingCaseBranch | .nonConstrScrutinee
    | .nonFunctionalApplication | .typeMismatch => return "failure"
    | _ => throw (.userError s!"Native plutuz error: {repr err}")

private def checkTraceAndNative (label : String) (before after : Expr) : IO Unit := do
  let expectedCEK ← tracedObservation before
  let actualCEK ← tracedObservation after
  checkEq s!"{label} (Lean CEK + traces)" actualCEK expectedCEK
  let expectedNative ← observeNative before
  let actualNative ← observeNative after
  checkEq s!"{label} (native plutuz)" actualNative expectedNative
  checkEq s!"{label} (Lean CEK == native plutuz)" actualCEK.1 actualNative

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let opt := simplifyStringAlgebra fn
  let appliedBefore := args.foldl .App fn
  let appliedAfter := args.foldl .App opt
  checkTraceAndNative label appliedBefore appliedAfter

private def checkAlphaEq (label : String) (actual expected : Expr) : IO Unit := do
  unless actual.alphaEq expected do
    throw (.userError s!"FAIL: {label}\n  expected (alpha):\n{reprStr expected}\n  actual:\n{reprStr actual}")

private def checkIdempotent (label : String) (e : Expr) : IO Unit := do
  let once := simplifyStringAlgebra e
  let twice := simplifyStringAlgebra once
  checkAlphaEq s!"{label} (idempotent)" twice once

def tests : TestTree := suite "string-algebra-ext" do
  group "rule1-common-prefix-cancel" do
    test "cancels identical variable prefix" do
      let fn := .Lam bs1 (.Lam bs2 (.Lam bs3
        (.Let [(u1, decUtf8 (.Var bs1), false),
               (a,  decUtf8 (.Var bs2), false),
               (b,  decUtf8 (.Var bs3), false)]
          (eqStr (appStr (.Var u1) (.Var a)) (appStr (.Var u1) (.Var b))))))
      let expected := .Lam bs1 (.Lam bs2 (.Lam bs3
        (.Let [(u1, decUtf8 (.Var bs1), false),
               (a,  decUtf8 (.Var bs2), false),
               (b,  decUtf8 (.Var bs3), false)]
          (eqStr (.Var a) (.Var b)))))
      checkAlphaEq "prefix var cancel AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "prefix var eq" fn
        [bsLit "pre-".toUTF8, bsLit "foo".toUTF8, bsLit "foo".toUTF8]
      checkAppTraceAndNative "prefix var neq" fn
        [bsLit "pre-".toUTF8, bsLit "foo".toUTF8, bsLit "bar".toUTF8]
      checkAppTraceAndNative "prefix var unicode" fn
        [bsLit "héllo 🌍-".toUTF8, bsLit "α".toUTF8, bsLit "α".toUTF8]
      checkIdempotent "prefix var" fn

    test "cancels identical literal prefix including UTF-8" do
      let fn := .Lam bs1 (.Lam bs2
        (.Let [(a, decUtf8 (.Var bs1), false),
               (b, decUtf8 (.Var bs2), false)]
          (eqStr (appStr (strLit "🚀-pre-") (.Var a)) (appStr (strLit "🚀-pre-") (.Var b)))))
      let expected := .Lam bs1 (.Lam bs2
        (.Let [(a, decUtf8 (.Var bs1), false),
               (b, decUtf8 (.Var bs2), false)]
          (eqStr (.Var a) (.Var b))))
      checkAlphaEq "prefix lit cancel AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "prefix lit eq" fn [bsLit "one".toUTF8, bsLit "one".toUTF8]
      checkAppTraceAndNative "prefix lit neq" fn [bsLit "one".toUTF8, bsLit "two".toUTF8]
      checkIdempotent "prefix lit" fn

    test "negative: does not cancel distinct prefixes" do
      let fn := .Lam bs1 (.Lam bs2 (.Lam a (.Lam b
        (.Let [(u1, decUtf8 (.Var bs1), false),
               (u2, decUtf8 (.Var bs2), false)]
          (eqStr (appStr (.Var u1) (.Var a)) (appStr (.Var u2) (.Var b)))))))
      checkAlphaEq "distinct var prefixes unchanged" (simplifyStringAlgebra fn) fn
      checkAppTraceAndNative "distinct var prefixes eval" fn
        [bsLit "p1-".toUTF8, bsLit "p2-".toUTF8, strLit "x", strLit "x"]

    test "negative: does not cancel distinct literal prefixes" do
      let fn := .Lam bs1 (.Lam bs2
        (.Let [(a, decUtf8 (.Var bs1), false),
               (b, decUtf8 (.Var bs2), false)]
          (eqStr (appStr (strLit "a") (.Var a)) (appStr (strLit "b") (.Var b)))))
      checkAlphaEq "distinct lit prefixes unchanged" (simplifyStringAlgebra fn) fn

    test "negative: does not cancel impure non-atom prefix" do
      let fn := .Lam bsVar (.Lam bs1 (.Lam bs2
        (.Let [(a, decUtf8 (.Var bs1), false),
               (b, decUtf8 (.Var bs2), false)]
          (eqStr (appStr (decUtf8 (.Var bsVar)) (.Var a))
                 (appStr (decUtf8 (.Var bsVar)) (.Var b))))))
      checkAlphaEq "impure prefix unchanged" (simplifyStringAlgebra fn) fn

    test "negative: does not cancel unknown-type operands" do
      let fn := .Lam bs1 (.Lam a (.Lam b
        (.Let [(u1, decUtf8 (.Var bs1), false)]
          (.Lam f (eqStr (appStr (.Var u1) (.App (.Var f) (.Var a)))
                         (appStr (.Var u1) (.App (.Var f) (.Var b))))))))
      checkAlphaEq "unknown-type operands unchanged" (simplifyStringAlgebra fn) fn

  group "rule2-common-suffix-cancel" do
    test "cancels identical variable suffix" do
      let fn := .Lam bs1 (.Lam bs2 (.Lam bs3
        (.Let [(u1, decUtf8 (.Var bs1), false),
               (a,  decUtf8 (.Var bs2), false),
               (b,  decUtf8 (.Var bs3), false)]
          (eqStr (appStr (.Var a) (.Var u1)) (appStr (.Var b) (.Var u1))))))
      let expected := .Lam bs1 (.Lam bs2 (.Lam bs3
        (.Let [(u1, decUtf8 (.Var bs1), false),
               (a,  decUtf8 (.Var bs2), false),
               (b,  decUtf8 (.Var bs3), false)]
          (eqStr (.Var a) (.Var b)))))
      checkAlphaEq "suffix var cancel AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "suffix var eq" fn
        [bsLit "-🚀".toUTF8, bsLit "foo".toUTF8, bsLit "foo".toUTF8]
      checkAppTraceAndNative "suffix var neq" fn
        [bsLit "-🚀".toUTF8, bsLit "foo".toUTF8, bsLit "bar".toUTF8]
      checkIdempotent "suffix var" fn

    test "cancels identical literal suffix" do
      let fn := .Lam bs1 (.Lam bs2
        (.Let [(a, decUtf8 (.Var bs1), false),
               (b, decUtf8 (.Var bs2), false)]
          (eqStr (appStr (.Var a) (strLit "-suf")) (appStr (.Var b) (strLit "-suf")))))
      let expected := .Lam bs1 (.Lam bs2
        (.Let [(a, decUtf8 (.Var bs1), false),
               (b, decUtf8 (.Var bs2), false)]
          (eqStr (.Var a) (.Var b))))
      checkAlphaEq "suffix lit cancel AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "suffix lit eq" fn [bsLit "abc".toUTF8, bsLit "abc".toUTF8]
      checkAppTraceAndNative "suffix lit neq" fn [bsLit "abc".toUTF8, bsLit "xyz".toUTF8]
      checkIdempotent "suffix lit" fn

    test "negative: does not cancel distinct or unknown-type suffixes" do
      let fnVar := .Lam bs1 (.Lam bs2 (.Lam bs3 (.Lam dVar
        (.Let [(u1, decUtf8 (.Var bs1), false),
               (u2, decUtf8 (.Var bs2), false),
               (a,  decUtf8 (.Var bs3), false),
               (b,  decUtf8 (.Var dVar), false)]
          (eqStr (appStr (.Var a) (.Var u1)) (appStr (.Var b) (.Var u2)))))))
      checkAlphaEq "distinct var suffixes unchanged" (simplifyStringAlgebra fnVar) fnVar
      let fnUnk := .Lam bs1 (.Lam a (.Lam b (.Lam f
        (.Let [(u1, decUtf8 (.Var bs1), false)]
          (eqStr (appStr (.App (.Var f) (.Var a)) (.Var u1))
                 (appStr (.App (.Var f) (.Var b)) (.Var u1)))))))
      checkAlphaEq "unknown-type suffix args unchanged" (simplifyStringAlgebra fnUnk) fnUnk

  group "rule3-literal-prefix-match" do
    test "forward literal prefix match reduces to remainder equality (ASCII + Unicode)" do
      let fn := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (strLit "abc") (.Var a)) (strLit "abcdef")))
      let expected := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (.Var a) (strLit "def")))
      checkAlphaEq "prefix lit match AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "prefix lit match true" fn [bsLit "def".toUTF8]
      checkAppTraceAndNative "prefix lit match false" fn [bsLit "xyz".toUTF8]
      checkIdempotent "prefix lit match" fn

      let fnUni := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (strLit "α🌍") (.Var a)) (strLit "α🌍β🌕")))
      let expectedUni := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (.Var a) (strLit "β🌕")))
      checkAlphaEq "prefix unicode match AST" (simplifyStringAlgebra fnUni) expectedUni
      checkAppTraceAndNative "prefix unicode match true" fnUni [bsLit "β🌕".toUTF8]
      checkAppTraceAndNative "prefix unicode match false" fnUni [bsLit "β".toUTF8]

      let fnEmptyRem := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (strLit "exact") (.Var a)) (strLit "exact")))
      checkAlphaEq "prefix empty rem AST" (simplifyStringAlgebra fnEmptyRem)
        (.Lam bsVar (.Let [(a, decUtf8 (.Var bsVar), false)] (eqStr (.Var a) (strLit ""))))

    test "symmetric literal prefix match" do
      let fn := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (strLit "αβγ") (appStr (strLit "α") (.Var a))))
      let expected := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (.Var a) (strLit "βγ")))
      checkAlphaEq "sym prefix lit match AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "sym prefix match true" fn [bsLit "βγ".toUTF8]
      checkAppTraceAndNative "sym prefix match false" fn [bsLit "nope".toUTF8]
      checkIdempotent "sym prefix lit match" fn

    test "mismatched prefix folds to False when total and trace-free" do
      let fnFwd := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (strLit "xyz") (.Var a)) (strLit "abcdef")))
      let fnSym := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (strLit "αδ") (appStr (strLit "αβ") (.Var a))))
      checkAlphaEq "prefix mismatch fwd AST" (simplifyStringAlgebra fnFwd)
        (.Lam bsVar (.Let [(a, decUtf8 (.Var bsVar), false)] (boolLit false)))
      checkAlphaEq "prefix mismatch sym AST" (simplifyStringAlgebra fnSym)
        (.Lam bsVar (.Let [(a, decUtf8 (.Var bsVar), false)] (boolLit false)))
      checkAppTraceAndNative "prefix mismatch fwd eval" fnFwd [bsLit "def".toUTF8]
      checkAppTraceAndNative "prefix mismatch sym eval" fnSym [bsLit "γ".toUTF8]
      checkIdempotent "prefix mismatch" fnFwd

    test "negative: non-total or tracing arg blocks mismatch folding to False" do
      let fnNonTotal := .Lam bsVar
        (eqStr (appStr (strLit "xyz") (decUtf8 (.Var bsVar))) (strLit "abcdef"))
      checkAlphaEq "non-total prefix mismatch preserved"
        (simplifyStringAlgebra fnNonTotal) fnNonTotal
      checkAppTraceAndNative "non-total prefix mismatch invalid UTF-8 fails"
        fnNonTotal [bsLit ⟨#[0xff, 0xfe]⟩]
      checkAppTraceAndNative "non-total prefix mismatch valid UTF-8 false"
        fnNonTotal [bsLit "ok".toUTF8]

      let fnTraced := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (strLit "xyz") (traced "side-effect" (.Var a))) (strLit "abcdef")))
      checkAlphaEq "tracing prefix mismatch preserved"
        (simplifyStringAlgebra fnTraced) fnTraced
      checkAppTraceAndNative "tracing prefix mismatch keeps trace" fnTraced [bsLit "q".toUTF8]

    test "negative: non-matching literal prefix on unknown-type arg unchanged" do
      let fn := .Lam f (.Lam a (eqStr (appStr (strLit "abc") (.App (.Var f) (.Var a))) (strLit "abcdef")))
      checkAlphaEq "unknown-type prefix lit unchanged" (simplifyStringAlgebra fn) fn

  group "rule4-literal-suffix-match" do
    test "forward literal suffix match reduces to remainder equality (ASCII + Unicode)" do
      let fn := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (.Var a) (strLit "def")) (strLit "abcdef")))
      let expected := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (.Var a) (strLit "abc")))
      checkAlphaEq "suffix lit match AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "suffix lit match true" fn [bsLit "abc".toUTF8]
      checkAppTraceAndNative "suffix lit match false" fn [bsLit "nope".toUTF8]
      checkIdempotent "suffix lit match" fn

      let fnUni := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (.Var a) (strLit "β🌕")) (strLit "α🌍β🌕")))
      let expectedUni := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (.Var a) (strLit "α🌍")))
      checkAlphaEq "suffix unicode match AST" (simplifyStringAlgebra fnUni) expectedUni
      checkAppTraceAndNative "suffix unicode match true" fnUni [bsLit "α🌍".toUTF8]

    test "symmetric literal suffix match" do
      let fn := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (strLit "αβγ") (appStr (.Var a) (strLit "γ"))))
      let expected := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (.Var a) (strLit "αβ")))
      checkAlphaEq "sym suffix lit match AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "sym suffix match true" fn [bsLit "αβ".toUTF8]
      checkAppTraceAndNative "sym suffix match false" fn [bsLit "wrong".toUTF8]
      checkIdempotent "sym suffix lit match" fn

    test "mismatched suffix folds to False when total and trace-free" do
      let fnFwd := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (.Var a) (strLit "xyz")) (strLit "abcdef")))
      let fnSym := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (strLit "αδ") (appStr (.Var a) (strLit "β"))))
      checkAlphaEq "suffix mismatch fwd AST" (simplifyStringAlgebra fnFwd)
        (.Lam bsVar (.Let [(a, decUtf8 (.Var bsVar), false)] (boolLit false)))
      checkAlphaEq "suffix mismatch sym AST" (simplifyStringAlgebra fnSym)
        (.Lam bsVar (.Let [(a, decUtf8 (.Var bsVar), false)] (boolLit false)))
      checkAppTraceAndNative "suffix mismatch fwd eval" fnFwd [bsLit "abc".toUTF8]
      checkAppTraceAndNative "suffix mismatch sym eval" fnSym [bsLit "α".toUTF8]
      checkIdempotent "suffix mismatch" fnSym

    test "negative: non-total or tracing arg blocks suffix mismatch folding to False" do
      let fnNonTotal := .Lam bsVar
        (eqStr (appStr (decUtf8 (.Var bsVar)) (strLit "xyz")) (strLit "abcdef"))
      checkAlphaEq "non-total suffix mismatch preserved"
        (simplifyStringAlgebra fnNonTotal) fnNonTotal
      checkAppTraceAndNative "non-total suffix mismatch invalid UTF-8 fails"
        fnNonTotal [bsLit ⟨#[0x80]⟩]

      let fnTraced := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (traced "suffix-trace" (.Var a)) (strLit "xyz")) (strLit "abcdef")))
      checkAlphaEq "tracing suffix mismatch preserved"
        (simplifyStringAlgebra fnTraced) fnTraced
      checkAppTraceAndNative "tracing suffix mismatch keeps trace" fnTraced [bsLit "abc".toUTF8]

  group "chained-append" do
    test "chained AppendString prefix peels completely in one pass" do
      let fn := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (strLit "ab") (appStr (strLit "cd") (.Var a))) (strLit "abcdef")))
      let expected := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (.Var a) (strLit "ef")))
      checkAlphaEq "chained prefix AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "chained prefix true" fn [bsLit "ef".toUTF8]
      checkAppTraceAndNative "chained prefix false" fn [bsLit "zz".toUTF8]
      checkIdempotent "chained prefix" fn

    test "chained prefix then suffix reduces completely" do
      let fn := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (appStr (strLit "α") (appStr (.Var a) (strLit "ω"))) (strLit "αβγω")))
      let expected := .Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (eqStr (.Var a) (strLit "βγ")))
      checkAlphaEq "chained prefix+suffix AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "chained prefix+suffix true" fn [bsLit "βγ".toUTF8]
      checkIdempotent "chained prefix+suffix" fn

  group "rule5-utf8-witness" do
    test "rewrites EncodeUtf8 (Var x) to Var bs under dominating x = DecodeUtf8 (Var bs)" do
      let fn := .Lam bsVar
        (.Let [(x, decUtf8 (.Var bsVar), false)]
          (encUtf8 (.Var x)))
      let expected := .Lam bsVar
        (.Let [(x, decUtf8 (.Var bsVar), false)]
          (.Var bsVar))
      checkAlphaEq "utf8 witness basic AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "utf8 witness ASCII" fn [bsLit ("hello".toUTF8)]
      checkAppTraceAndNative "utf8 witness Unicode" fn [bsLit ("héllo 🌍".toUTF8)]
      checkAppTraceAndNative "utf8 witness invalid bytes still fails" fn [bsLit ⟨#[0xff]⟩]
      checkIdempotent "utf8 witness basic" fn

    test "supports aliased DecodeUtf8 and EncodeUtf8 through Γ" do
      let fn := .Lam bsVar
        (.Let [(dVar, .Builtin .DecodeUtf8, false)]
          (.Let [(eVar, .Builtin .EncodeUtf8, false)]
            (.Let [(x, .App (.Var dVar) (.Var bsVar), false)]
              (.App (.Var eVar) (.Var x)))))
      let expected := .Lam bsVar
        (.Let [(dVar, .Builtin .DecodeUtf8, false)]
          (.Let [(eVar, .Builtin .EncodeUtf8, false)]
            (.Let [(x, .App (.Var dVar) (.Var bsVar), false)]
              (.Var bsVar))))
      checkAlphaEq "aliased utf8 witness AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "aliased utf8 witness eval" fn [bsLit ("αβγ".toUTF8)]

    test "preserves witness inside non-shadowing inner Let/Lam" do
      let fn := .Lam bsVar
        (.Let [(x, decUtf8 (.Var bsVar), false)]
          (.Lam y (encUtf8 (.Var x))))
      let expected := .Lam bsVar
        (.Let [(x, decUtf8 (.Var bsVar), false)]
          (.Lam y (.Var bsVar)))
      checkAlphaEq "non-shadowing inner lam AST" (simplifyStringAlgebra fn) expected
      checkAppTraceAndNative "non-shadowing inner lam eval" fn [bsLit ("ok".toUTF8), intLit 1]

    test "negative: x == bs self-shadowing guard in stringAlgebraWalk; safe rename in simplifyStringAlgebra" do
      let inner := .Let [(x, decUtf8 (.Var x), false)] (encUtf8 (.Var x))
      checkAlphaEq "self-shadowing x == bs guard in walk"
        (stringAlgebraWalk [] [] inner) inner
      let fn := .Lam x inner
      checkAppTraceAndNative "self-shadowing x == bs eval" fn [bsLit ("abc".toUTF8)]

    test "negative: shadowing x in inner Let clears witness" do
      let fn := .Lam bsVar (.Lam y
        (.Let [(x, decUtf8 (.Var bsVar), false)]
          (.Let [(x, .Var y, false)]
            (encUtf8 (.Var x)))))
      checkAlphaEq "shadowed x by Let unchanged" (simplifyStringAlgebra fn) fn
      checkAppTraceAndNative "shadowed x by Let eval" fn [bsLit ("outer".toUTF8), strLit "inner"]

    test "negative: shadowing bs in inner Let clears witness in walk and avoids capture" do
      let inner := .Let [(x, decUtf8 (.Var bsVar), false)]
        (.Let [(bsVar, .Var y, false)]
          (encUtf8 (.Var x)))
      checkAlphaEq "shadowed bs by Let guard in walk"
        (stringAlgebraWalk [] [] inner) inner
      let fn := .Lam bsVar (.Lam y inner)
      checkAppTraceAndNative "shadowed bs by Let eval" fn [bsLit ("outer".toUTF8), bsLit ("inner".toUTF8)]

    test "negative: shadowing x or bs in inner Lam clears witness" do
      let fnLamX := .Lam bsVar
        (.Let [(x, decUtf8 (.Var bsVar), false)]
          (.Lam x (encUtf8 (.Var x))))
      checkAlphaEq "shadowed x by Lam unchanged" (simplifyStringAlgebra fnLamX) fnLamX
      checkAppTraceAndNative "shadowed x by Lam eval" fnLamX [bsLit ("outer".toUTF8), strLit "inner"]

      let innerLamBs := .Let [(x, decUtf8 (.Var bsVar), false)]
        (.Lam bsVar (encUtf8 (.Var x)))
      checkAlphaEq "shadowed bs by Lam guard in walk"
        (stringAlgebraWalk [] [] innerLamBs) innerLamBs
      let fnLamBs := .Lam bsVar innerLamBs
      checkAppTraceAndNative "shadowed bs by Lam eval" fnLamBs [bsLit ("outer".toUTF8), bsLit ("inner".toUTF8)]

    test "negative: shadowing x or bs in inner Fix or Case Lam clears witness" do
      let innerFix := .Let [(x, decUtf8 (.Var bsVar), false)]
        (.Fix bsVar (encUtf8 (.Var x)))
      checkAlphaEq "shadowed bs by Fix guard in walk"
        (stringAlgebraWalk [] [] innerFix) innerFix

      let innerCaseX := .Let [(x, decUtf8 (.Var bsVar), false)]
        (.Case (.Constr 0 [.Var y]) [.Lam x (encUtf8 (.Var x))])
      checkAlphaEq "shadowed x by Case alt Lam unchanged"
        (simplifyStringAlgebra (.Lam bsVar (.Lam y innerCaseX)))
        (.Lam bsVar (.Lam y innerCaseX))
      checkAppTraceAndNative "shadowed x by Case alt Lam eval"
        (.Lam bsVar (.Lam y innerCaseX)) [bsLit ("outer".toUTF8), strLit "inner"]

      let innerCaseBs := .Let [(x, decUtf8 (.Var bsVar), false)]
        (.Case (.Constr 0 [.Var bsVar]) [.Lam bsVar (encUtf8 (.Var x))])
      checkAlphaEq "shadowed bs by Case alt Lam guard in walk"
        (stringAlgebraWalk [] [] innerCaseBs) innerCaseBs
      checkAppTraceAndNative "shadowed bs by Case alt Lam eval"
        (.Lam bsVar innerCaseBs) [bsLit ("abc".toUTF8)]

  group "fix-preservation" do
    test "preserves Fix outer Lam and simplifies recursive body" do
      let loop := .Fix f (.Lam n (.Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse))
            (binApp .LessThanEqualsInteger (.Var n) (intLit 0)))
            (.Delay (eqStr (appStr (strLit "go-") (.Var a)) (strLit "go-done"))))
            (.Delay (.App (.App (.Var f) (binApp .SubtractInteger (.Var n) (intLit 1))) (.Var bsVar))))))))
      let expected := .Fix f (.Lam n (.Lam bsVar
        (.Let [(a, decUtf8 (.Var bsVar), false)]
          (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse))
            (binApp .LessThanEqualsInteger (.Var n) (intLit 0)))
            (.Delay (eqStr (.Var a) (strLit "done"))))
            (.Delay (.App (.App (.Var f) (binApp .SubtractInteger (.Var n) (intLit 1))) (.Var bsVar))))))))
      checkAlphaEq "Fix outer Lam AST" (simplifyStringAlgebra loop) expected
      checkAppTraceAndNative "Fix loop eval true" loop [intLit 2, bsLit "done".toUTF8]
      checkAppTraceAndNative "Fix loop eval false" loop [intLit 2, bsLit "other".toUTF8]
      checkIdempotent "Fix loop" loop

end Test.MIR.Opt.StringAlgebraExt
