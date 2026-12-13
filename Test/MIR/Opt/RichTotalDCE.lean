import Moist.MIR.Optimize.Advanced.RichTotalDCE
import Moist.Plutus.Eval
import Moist.Plutus.Pretty
import Test.MIR.Helpers
import Test.MIR.Opt.Soundness

namespace Test.MIR.Opt.RichTotalDCE

open Test.Framework (TestTree)
open Test.MIR (checkAlphaEq intLit boolLit)
open Moist.MIR
open Moist.MIR.Advanced (eliminateRichDeadLets richTotal)
open Moist.Plutus (Data)
open Moist.Plutus.Term (BuiltinFun BuiltinType Const TypeOperator)

private def v (uid : Nat) (hint : String := "v") : VarId :=
  { uid := uid, origin := .source, hint := hint }

private def genV (uid : Nat) (hint : String := "g") : VarId :=
  { uid := uid, origin := .gen, hint := hint }

private def bsLit (bytes : Array UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes⟩, .AtomicType .TypeByteString)

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataLit (d : Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def dataListLit (ds : List Data) : Expr :=
  .Lit (.dataList ds, .TypeOperator (.TypeList (.AtomicType .TypeData)))

private def valueLit (entries : Moist.Plutus.Value.Entries) : Expr :=
  .Lit (.Value entries, .AtomicType .TypeValue)

private def bin (b : BuiltinFun) (x y : Expr) : Expr :=
  .App (.App (.Builtin b) x) y

private def un (b : BuiltinFun) (x : Expr) : Expr :=
  .App (.Builtin b) x

private def forced1 (b : BuiltinFun) : Expr :=
  .Force (.Builtin b)

private def forced2 (b : BuiltinFun) : Expr :=
  .Force (.Force (.Builtin b))

private def app3 (f a b c : Expr) : Expr :=
  .App (.App (.App f a) b) c

private def app6 (f a b c d e g : Expr) : Expr :=
  .App (.App (.App (.App (.App (.App f a) b) c) d) e) g

private def traceExpr (msg : String) (x : Expr) : Expr :=
  .App (.App (forced1 .Trace) (strLit msg)) x

private def observeNative (e : Expr) : IO String := do
  let some term := lowerTotalExpr [] e
    | throw (IO.userError "lowerTotalExpr returned none")
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid native observation: {kind}: {message}")
    | _ => return "failure"

private def checkSemanticsPreserved (name : String) (input expected : Expr) : IO Unit := do
  let actual := eliminateRichDeadLets input
  checkAlphaEq s!"{name} (AST)" actual expected
  let nativeIn ← observeNative input
  let nativeOut ← observeNative actual
  if nativeIn != nativeOut then
    throw (IO.userError s!"{name} native Plutuz mismatch: input={nativeIn}, actual={nativeOut}")
  let traceIn ← Test.MIR.Opt.Soundness.tracedObservation input
  let traceOut ← Test.MIR.Opt.Soundness.tracedObservation actual
  if traceIn != traceOut then
    throw (IO.userError s!"{name} Lean CEK trace mismatch: input={repr traceIn}, actual={repr traceOut}")

private def checkSemanticsPreservedCek (name : String) (input expected : Expr) : IO Unit := do
  let actual := eliminateRichDeadLets input
  checkAlphaEq s!"{name} (AST)" actual expected
  let traceIn ← Test.MIR.Opt.Soundness.tracedObservation input
  let traceOut ← Test.MIR.Opt.Soundness.tracedObservation actual
  if traceIn != traceOut then
    throw (IO.userError s!"{name} Lean CEK trace mismatch: input={repr traceIn}, actual={repr traceOut}")

private def checkAppSemanticsPreserved (name : String) (input expected : Expr) (arg : Expr) : IO Unit := do
  let actual := eliminateRichDeadLets input
  checkAlphaEq s!"{name} (AST)" actual expected
  let appIn : Expr := .App input arg
  let appOut : Expr := .App actual arg
  let nativeIn ← observeNative appIn
  let nativeOut ← observeNative appOut
  if nativeIn != nativeOut then
    throw (IO.userError s!"{name} native Plutuz mismatch: input={nativeIn}, actual={nativeOut}")
  let traceIn ← Test.MIR.Opt.Soundness.tracedObservation appIn
  let traceOut ← Test.MIR.Opt.Soundness.tracedObservation appOut
  if traceIn != traceOut then
    throw (IO.userError s!"{name} Lean CEK trace mismatch: input={repr traceIn}, actual={repr traceOut}")

private def checkPreservedUnchanged (name : String) (input : Expr) : IO Unit := do
  let actual := eliminateRichDeadLets input
  checkAlphaEq s!"{name} (preserved)" actual input
  let nativeIn ← observeNative input
  let nativeOut ← observeNative actual
  if nativeIn != nativeOut then
    throw (IO.userError s!"{name} native Plutuz mismatch: input={nativeIn}, actual={nativeOut}")
  let traceIn ← Test.MIR.Opt.Soundness.tracedObservation input
  let traceOut ← Test.MIR.Opt.Soundness.tracedObservation actual
  if traceIn != traceOut then
    throw (IO.userError s!"{name} Lean CEK trace mismatch: input={repr traceIn}, actual={repr traceOut}")

private def positiveDeadLetTests : TestTree :=
  .group "Positive Dead Let Elimination (AST + Plutuz + CEK)" [
    .test "drops unused AddInteger / SubtractInteger / MultiplyInteger / LessThanInteger" do
      let len := v 1 "len"
      let x := v 2 "x"
      let y := v 3 "y"
      let z := v 4 "z"
      let w := v 5 "w"
      let eq := v 6 "eq"
      let input : Expr :=
        .Let [ (len, un .LengthOfByteString (bsLit #[1, 2, 3]), false)
             , (x, bin .AddInteger (intLit 10) (intLit 32), false)
             , (y, bin .SubtractInteger (intLit 50) (.Var len), false)
             , (z, bin .MultiplyInteger (.Var len) (intLit 2), false)
             , (w, bin .LessThanInteger (.Var len) (intLit 100), false)
             , (eq, bin .EqualsInteger (.Var x) (.Var z), false)
             ] (intLit 7)
      checkSemanticsPreserved "int-arith-cmp" input (intLit 7),

    .test "drops unused DivideInteger / ModInteger / QuotientInteger / RemainderInteger with nonzero bounded divisor" do
      let a := v 1 "a"
      let b := v 2 "b"
      let c := v 3 "c"
      let d := v 4 "d"
      let eq := v 5 "eq"
      let len := un .LengthOfByteString (bsLit #[1, 2, 3, 4, 5])
      let bits := un .CountSetBits (bsLit #[0xFF])
      let input : Expr :=
        .Let [ (a, bin .DivideInteger (intLit 100) (intLit 7), false)
             , (b, bin .ModInteger (intLit 100) (intLit (-7)), false)
             , (c, bin .QuotientInteger len (intLit 3), false)
             , (d, bin .RemainderInteger bits (intLit 5), false)
             , (eq, bin .EqualsInteger (.Var a) (.Var b), false)
             ] (intLit 42)
      checkSemanticsPreserved "nonzero-divmod" input (intLit 42),

    .test "drops unused ConstrData with word64Ok tag + knownDataList" do
      let d1 := v 1 "d1"
      let xs := v 2 "xs"
      let cd := v 3 "cd"
      let input : Expr :=
        .Let [ (d1, un .IData (intLit 5), false)
             , (xs, .App (.App (forced1 .MkCons) (.Var d1)) (dataListLit []), false)
             , (cd, bin .ConstrData (intLit 3) (.Var xs), false)
             ] (intLit 11)
      checkSemanticsPreserved "constrData-word64" input (intLit 11),

    .test "drops unused ByteString / Bitwise / Slice / Replicate / String / Data / Array / Pair builtins" do
      let bs := v 1 "bs"
      let sliced := v 2 "sliced"
      let bitwise := v 3 "bitwise"
      let rep := v 4 "rep"
      let s := v 5 "s"
      let d := v 6 "d"
      let arr := v 7 "arr"
      let alen := v 8 "alen"
      let pr := v 9 "pr"
      let fst := v 10 "fst"
      let input : Expr :=
        .Let [ (bs, un .EncodeUtf8 (strLit "hello"), false)
             , (sliced, app3 (.Builtin .SliceByteString) (intLit 1) (intLit 3) (.Var bs), false)
             , (bitwise, app3 (.Builtin .AndByteString) (boolLit true) (.Var bs) (.Var sliced), false)
             , (rep, bin .ReplicateByte (intLit 4) (intLit 65), false)
             , (s, bin .AppendString (strLit "a") (strLit "b"), false)
             , (d, un .BData (.Var bitwise), false)
             , (arr, .App (forced1 .ListToArray) (dataListLit [.I 1, .I 2]), false)
             , (alen, .App (forced1 .LengthOfArray) (.Var arr), false)
             , (pr, bin .MkPairData (un .IData (intLit 9)) (.Var d), false)
             , (fst, .App (forced2 .FstPair) (.Var pr), false)
             ] (intLit 99)
      checkSemanticsPreserved "bytestring-array-pair" input (intLit 99),

    .test "drops unused LookupCoin and ScaleValue 0" do
      let lc := v 1 "lc"
      let sv := v 2 "sv"
      let val := valueLit [(⟨#[1, 2]⟩, [(⟨#[3]⟩, 10)])]
      let inputCek : Expr :=
        .Let [ (lc, app3 (.Builtin .LookupCoin) (bsLit #[1, 2]) (bsLit #[3]) val, false)
             , (sv, bin .ScaleValue (intLit 0) val, false)
             ] (intLit 55)
      checkSemanticsPreservedCek "lookupCoin-scaleValue0-cek" inputCek (intLit 55)
      let uv := v 3 "uv"
      let valData := dataLit (.Map [(.B ⟨#[1, 2]⟩, .Map [(.B ⟨#[3]⟩, .I 10)])])
      let inputNative : Expr :=
        .Let [ (uv, un .UnValueData valData, false)
             , (lc, app3 (.Builtin .LookupCoin) (bsLit #[1, 2]) (bsLit #[3]) (.Var uv), false)
             , (sv, bin .ScaleValue (intLit 0) (.Var uv), false)
             ] (intLit 55)
      let expectedNative : Expr :=
        .Let [(uv, un .UnValueData valData, false)] (intLit 55)
      checkSemanticsPreserved "lookupCoin-scaleValue0-native" inputNative expectedNative,

    .test "drops unused IfThenElse / ChooseList / ChooseUnit / ChooseData" do
      let r1 := v 1 "r1"
      let r2 := v 2 "r2"
      let r3 := v 3 "r3"
      let r4 := v 4 "r4"
      let input : Expr :=
        .Let [ (r1, app3 (forced1 .IfThenElse) (boolLit true) (intLit 1) (intLit 2), false)
             , (r2, app3 (forced2 .ChooseList) (dataListLit [.I 1]) (intLit 3) (intLit 4), false)
             , (r3, .App (.App (forced1 .ChooseUnit) unitLit) (intLit 5), false)
             , (r4, app6 (forced1 .ChooseData) (dataLit (.I 0)) (intLit 1) (intLit 2)
                 (intLit 3) (intLit 4) (intLit 5), false)
             ] (intLit 88)
      checkSemanticsPreserved "choices" input (intLit 88),

    .test "drops unused total Case on Bool / Unit / List / Constr" do
      let c1 := v 1 "c1"
      let c2 := v 2 "c2"
      let c3 := v 3 "c3"
      let h := v 4 "h"
      let t := v 5 "t"
      let c4 := v 6 "c4"
      let p1 := v 7 "p1"
      let p2 := v 8 "p2"
      let input : Expr :=
        .Let [ (c1, .Case (boolLit true) [intLit 1, intLit 2], false)
             , (c2, .Case unitLit [intLit 3], false)
             , (c3, .Case (dataListLit [.I 7]) [.Lam h (.Lam t (intLit 4)), intLit 5], false)
             , (c4, .Case (.Constr 1 [intLit 10, intLit 20])
                 [intLit 0, .Lam p1 (.Lam p2 (.Constr 0 [.Var p1, .Var p2]))], false)
             ] (intLit 77)
      checkSemanticsPreserved "total-case" input (intLit 77),

    .test "cascading transitive dead Let elimination" do
      let a := v 1 "a"
      let b := v 2 "b"
      let c := v 3 "c"
      let input : Expr :=
        .Let [ (a, bin .AddInteger (intLit 1) (intLit 2), false)
             , (b, bin .EqualsInteger (.Var a) (intLit 3), false)
             , (c, app3 (forced1 .IfThenElse) (.Var b) (intLit 10) (intLit 20), false)
             ] (intLit 123)
      checkSemanticsPreserved "cascading-let" input (intLit 123)
  ]

private def positiveDeadBetaTests : TestTree :=
  .group "Positive Dead App(Lam, arg) Elimination (AST + Plutuz + CEK)" [
    .test "drops unused beta redex with rich total AddInteger argument" do
      let x := v 1 "x"
      let input : Expr :=
        .App (.Lam x (intLit 42)) (bin .AddInteger (intLit 20) (intLit 22))
      checkSemanticsPreserved "beta-add" input (intLit 42),

    .test "drops unused beta redex with ConstrData + EqualsByteString argument" do
      let x := v 1 "x"
      let input : Expr :=
        .App (.Lam x (bin .AddInteger (intLit 5) (intLit 6)))
          (bin .ConstrData (intLit 2)
            (.App (.App (forced1 .MkCons) (un .IData (intLit 9))) (dataListLit [])))
      checkSemanticsPreserved "beta-constrData" input (bin .AddInteger (intLit 5) (intLit 6)),

    .test "drops dead beta redex inside Lam and Case alternatives" do
      let p := v 1 "p"
      let u := v 2 "u"
      let input : Expr :=
        .Lam p
          (.Case (boolLit false)
            [ .App (.Lam u (.Var p)) (bin .EqualsByteString (bsLit #[1, 2]) (bsLit #[1, 2]))
            , intLit 0
            ])
      let expected : Expr :=
        .Lam p (.Case (boolLit false) [.Var p, intLit 0])
      checkAppSemanticsPreserved "beta-inside-lam-case" input expected (intLit 5)
  ]

private def negativeGuardTests : TestTree :=
  .group "Negative Safety Guards (Must Preserve)" [
    .test "preserves DivideInteger and ModInteger with literal 0 divisor" do
      let d := v 1 "d"
      let m := v 2 "m"
      checkPreservedUnchanged "div-zero" (.Let [(d, bin .DivideInteger (intLit 10) (intLit 0), false)] (intLit 1))
      checkPreservedUnchanged "mod-zero" (.Let [(m, bin .ModInteger (intLit 10) (intLit 0), false)] (intLit 1)),

    .test "preserves QuotientInteger and RemainderInteger with unknown divisor" do
      let p := v 1 "p"
      let q := v 2 "q"
      let r := v 3 "r"
      checkPreservedUnchanged "quot-unknown"
        (.Lam p (.Let [(q, bin .QuotientInteger (intLit 10) (.Var p), false)] (intLit 1)))
      checkPreservedUnchanged "rem-unknown"
        (.Lam p (.Let [(r, bin .RemainderInteger (intLit 10) (.Var p), false)] (intLit 1))),

    .test "preserves DivideInteger with oversized literal divisor (>= 2^64)" do
      let d := v 1 "d"
      let big := (2 : Int) ^ 64
      checkPreservedUnchanged "div-oversized"
        (.Let [(d, bin .DivideInteger (intLit 10) (intLit big), false)] (intLit 1)),

    .test "preserves ConstrData with negative tag or oversized tag (>= 2^64)" do
      let c1 := v 1 "c1"
      let c2 := v 2 "c2"
      checkPreservedUnchanged "constrData-neg"
        (.Let [(c1, bin .ConstrData (intLit (-1)) (dataListLit []), false)] (intLit 1))
      checkPreservedUnchanged "constrData-big"
        (.Let [(c2, bin .ConstrData (intLit ((2 : Int) ^ 64)) (dataListLit []), false)] (intLit 1)),

    .test "preserves AddInteger containing non-total IndexByteString subexpression" do
      let x := v 1 "x"
      let e : Expr :=
        .Let [(x, bin .AddInteger (bin .IndexByteString (bsLit #[1]) (intLit 5)) (intLit 1), false)]
          (intLit 9)
      checkPreservedUnchanged "nontotal-subexpr-add" e,

    .test "preserves Trace operand directly and nested inside AddInteger" do
      let x := v 1 "x"
      let y := v 2 "y"
      let e1 : Expr := .Let [(x, traceExpr "side-effect" (intLit 5), false)] (intLit 1)
      let e2 : Expr := .App (.Lam y (intLit 1)) (bin .AddInteger (traceExpr "nested" (intLit 5)) (intLit 2))
      checkAlphaEq "trace-let (AST)" (eliminateRichDeadLets e1) e1
      checkAlphaEq "trace-beta (AST)" (eliminateRichDeadLets e2) e2
      let obs1In ← Test.MIR.Opt.Soundness.tracedObservation e1
      let obs1Out ← Test.MIR.Opt.Soundness.tracedObservation (eliminateRichDeadLets e1)
      if obs1In != obs1Out then
        throw (IO.userError s!"trace-let trace mismatch: {repr obs1In} vs {repr obs1Out}"),

    .test "preserves UnBData / UnIData / IndexByteString dead lets" do
      let d := v 1 "d"
      let bs := v 2 "bs"
      let x := v 3 "x"
      checkPreservedUnchanged "unIData"
        (.Lam d (.Let [(x, un .UnIData (.Var d), false)] (intLit 0)))
      checkPreservedUnchanged "unBData"
        (.Lam d (.Let [(x, un .UnBData (.Var d), false)] (intLit 0)))
      checkPreservedUnchanged "indexBS"
        (.Lam bs (.Let [(x, bin .IndexByteString (.Var bs) (intLit 0), false)] (intLit 0))),

    .test "excludes Opaque.hash builtins from boundedByteString" do
      let x := v 1 "x"
      let e : Expr :=
        .Let [(x, bin .EqualsByteString (un .Sha2_256 (bsLit #[1, 2, 3])) (bsLit #[0]), false)]
          (intLit 7)
      checkPreservedUnchanged "opaque-hash-excluded" e,

    .test "preserves Case with wrong branch count or non-lambda field binder" do
      let b := v 1 "b"
      let x := v 2 "x"
      let c1 : Expr := .Lam b (.Let [(x, .Case (boolLit true) [intLit 1], false)] (intLit 0))
      let c2 : Expr := .Let [(x, .Case unitLit [intLit 1, intLit 2], false)] (intLit 0)
      let c3 : Expr := .Let [(x, .Case (.Constr 0 [intLit 1, intLit 2]) [.Lam b (intLit 5)], false)] (intLit 0)
      checkPreservedUnchanged "case-bool-wrong-arity" c1
      checkPreservedUnchanged "case-unit-wrong-arity" c2
      checkPreservedUnchanged "case-constr-missing-lam" c3,

    .test "preserves used variable in Let and App(Lam)" do
      let x := v 1 "x"
      let y := v 2 "y"
      let usedLet : Expr := .Let [(x, bin .AddInteger (intLit 1) (intLit 2), false)] (.Var x)
      let usedBeta : Expr := .App (.Lam y (bin .AddInteger (.Var y) (intLit 1))) (intLit 4)
      checkPreservedUnchanged "used-let" usedLet
      checkPreservedUnchanged "used-beta" usedBeta,

    .test "clears shadowed binders in Lam / Case so inner partial ops are NOT falsely trusted" do
      let x := v 1 "x"
      let y := v 2 "y"
      -- Outer x = 5 (nonzero), dropped because unused, while inner Lam shadows x (which could be 0!) so inner divideInteger is preserved
      let lamShadow : Expr :=
        .Let [(x, intLit 5, false)]
          (.Lam x (.Let [(y, bin .DivideInteger (intLit 10) (.Var x), false)] (intLit 9)))
      let lamExpected : Expr :=
        .Lam x (.Let [(y, bin .DivideInteger (intLit 10) (.Var x), false)] (intLit 9))
      checkAppSemanticsPreserved "shadow-lam-div" lamShadow lamExpected (intLit 0)
      -- Case lambda shadowing: outer x = 5 (nonzero), Case Constr binds x
      let caseShadow : Expr :=
        .Let [(x, intLit 5, false)]
          (.Case (.Constr 0 [intLit 0])
            [.Lam x (.Let [(y, bin .DivideInteger (intLit 10) (.Var x), false)] (intLit 9))])
      -- Verify AST preserves inner divideInteger because x was cleared on Case lambda!
      let out := eliminateRichDeadLets caseShadow
      let expected : Expr :=
        .Case (.Constr 0 [intLit 0])
          [.Lam x (.Let [(y, bin .DivideInteger (intLit 10) (.Var x), false)] (intLit 9))]
      checkAlphaEq "shadow-case-div (AST)" out expected
      -- Also verify richTotal directly returns false on Case lambda shadowing outer binder
      if richTotal 64 [(x, intLit 5)]
          (.Case (.Constr 0 [intLit 0])
            [.Lam x (.Let [(y, bin .DivideInteger (intLit 10) (.Var x), false)] (intLit 9))]) then
        throw (IO.userError "richTotal should not trust shadowed binder inside Case lambda")
  ]

private def idempotencyAndFixTests : TestTree :=
  .group "Idempotency and Fix Tests" [
    .test "eliminateRichDeadLets is idempotent on complex mixed program" do
      let a := v 1 "a"
      let b := v 2 "b"
      let c := v 3 "c"
      let d := v 4 "d"
      let prog : Expr :=
        .Lam a
          (.Let [ (b, bin .AddInteger (intLit 2) (intLit 3), false)
                , (c, .App (.Lam d (bin .MultiplyInteger (.Var b) (intLit 4))) (intLit 99), false)
                ] (.App (.Lam d (bin .AddInteger (.Var a) (.Var b))) (bin .EqualsData (dataLit (.I 1)) (dataLit (.I 1)))))
      let once := eliminateRichDeadLets prog
      let twice := eliminateRichDeadLets once
      checkAlphaEq "idempotent" twice once
      checkAppSemanticsPreserved "idempotent-sem" prog once (intLit 10),

    .test "Fix: eliminates dead Let inside Fix body while clearing Fix binder" do
      let f := v 1 "f"
      let n := v 2 "n"
      let dead := v 3 "dead"
      let res := v 4 "res"
      -- Recursive countdown using Fix: inner dead Let (AddInteger) dropped, live base case preserved; applied to 3
      let fixProg : Expr :=
        .App
          (.Fix f
            (.Lam n
              (.Let [(dead, bin .AddInteger (intLit 10) (intLit 20), false)]
                (.Force
                  (app3 (forced1 .IfThenElse)
                    (bin .LessThanEqualsInteger (.Var n) (intLit 0))
                    (.Delay (intLit 0))
                    (.Delay
                      (bin .AddInteger (.Var n)
                        (.App (.Var f) (bin .SubtractInteger (.Var n) (intLit 1))))))))))
          (intLit 3)
      let expected : Expr :=
        .App
          (.Fix f
            (.Lam n
              (.Force
                (app3 (forced1 .IfThenElse)
                  (bin .LessThanEqualsInteger (.Var n) (intLit 0))
                  (.Delay (intLit 0))
                  (.Delay
                    (bin .AddInteger (.Var n)
                      (.App (.Var f) (bin .SubtractInteger (.Var n) (intLit 1)))))))))
          (intLit 3)
      checkSemanticsPreserved "fix-dead-let" fixProg expected
      -- Shadowing Fix binder f: outer f = 5 (nonzero) must NOT make inner divideInteger(10, f) total
      let shadowFix : Expr :=
        .Let [(f, intLit 5, false)]
          (.Fix f (.Lam n (.Let [(res, bin .DivideInteger (intLit 10) (.Var f), false)] (intLit 1))))
      let shadowOut := eliminateRichDeadLets shadowFix
      let shadowExpected : Expr :=
        .Fix f (.Lam n (.Let [(res, bin .DivideInteger (intLit 10) (.Var f), false)] (intLit 1)))
      checkAlphaEq "shadow-fix-binder" shadowOut shadowExpected
  ]

def tests : TestTree :=
  .group "RichTotalDCE (W2-M15)" [
    positiveDeadLetTests,
    positiveDeadBetaTests,
    negativeGuardTests,
    idempotencyAndFixTests
  ]

end Test.MIR.Opt.RichTotalDCE
