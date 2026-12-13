import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.PassthroughAndValueExt
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.PassthroughAndValueExt

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.PassthroughAndValueExt
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def valLit (entries : Moist.Plutus.Value.Entries) : Expr :=
  .Lit (.Value entries, .AtomicType .TypeValue)

private def bsOf (bytes : List UInt8) : ByteArray := ⟨bytes.toArray⟩

private def intListLit (values : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (values.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def dataListLit (values : List Moist.Plutus.Data) : Expr :=
  .Lit (.dataList values, .TypeOperator (.TypeList dataType))

private def app1 (builtin : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Builtin builtin) a1

private def app2 (builtin : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Builtin builtin) a1) a2

private def app4 (builtin : BuiltinFun) (a1 a2 a3 a4 : Expr) : Expr :=
  .App (.App (.App (.App (.Builtin builtin) a1) a2) a3) a4

private def unionVal (u1 u2 : Expr) : Expr := app2 .UnionValue u1 u2
private def scaleVal (k u : Expr) : Expr := app2 .ScaleValue k u
private def unValData (dv : Expr) : Expr := app1 .UnValueData dv
private def insertCoin (c1 t1 amt u : Expr) : Expr := app4 .InsertCoin c1 t1 amt u

private def chooseListDirect (sel xs a1 a2 : Expr) : Expr :=
  .App (.App (.App sel xs) a1) a2

private def chooseDataDirect (sel dv c1 m1 l1 i1 b1 : Expr) : Expr :=
  .App (.App (.App (.App (.App (.App sel dv) c1) m1) l1) i1) b1

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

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

private def checkTrace (label : String) (original : Expr) : IO Unit := do
  let optimized := simplifyPassthroughValueExt original
  checkEq s!"{label}/trace"
    (← Soundness.tracedObservation optimized)
    (← Soundness.tracedObservation original)

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  checkTrace label original
  let optimized := simplifyPassthroughValueExt original
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTrace (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyPassthroughValueExt fn
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  checkAppTrace label fn args
  let optFn := simplifyPassthroughValueExt fn
  for (arg, idx) in args.zipIdx do
    let origTerm ← requireTerm (lowerExpr (.App fn arg))
    let optTerm ← requireTerm (lowerExpr (.App optFn arg))
    checkEq s!"{label}/{idx}/native" (← observeNative optTerm) (← observeNative origTerm)

private def validVal1 : Moist.Plutus.Value.Entries :=
  [(bsOf [1], [(bsOf [10], 50), (bsOf [20], -30)])]

private def nearOverflowVal : Moist.Plutus.Value.Entries :=
  [(bsOf [1], [(bsOf [10], Moist.Plutus.Value.maxQuantity)])]

private def validValData1 : Moist.Plutus.Data :=
  .Map [(.B (bsOf [1]), .Map [(.B (bsOf [10]), .I 50)])]

private def overflowValData : Moist.Plutus.Data :=
  .Map [(.B (bsOf [1]), .Map [(.B (bsOf [10]), .I Moist.Plutus.Value.maxQuantity)])]

def tests : TestTree := suite "passthrough-and-value-ext" do
  test "rule1_union_self_to_scale2" do
    -- Literal well-formed Value bound in Let
    let uLit := Expr.Let [(x, valLit validVal1, false)] (unionVal (.Var x) (.Var x))
    checkAlphaEq "union self well-formed lit"
      (simplifyPassthroughValueExt uLit)
      (.Let [(x, valLit validVal1, false)] (scaleVal (intLit 2) (.Var x)))

    -- Identical VarId modulo hint
    let xHint : VarId := ⟨x.uid, .source, "alias"⟩
    let uHint := Expr.Let [(x, valLit validVal1, false)] (unionVal (.Var x) (.Var xHint))
    checkAlphaEq "union self same uid diff hint"
      (simplifyPassthroughValueExt uHint)
      (.Let [(x, valLit validVal1, false)] (scaleVal (intLit 2) (.Var x)))

    -- Empty Value literal
    let uEmpty := Expr.Let [(x, valLit [], false)] (unionVal (.Var x) (.Var x))
    checkAlphaEq "union self empty value"
      (simplifyPassthroughValueExt uEmpty)
      (.Let [(x, valLit [], false)] (scaleVal (intLit 2) (.Var x)))

    -- UnValueData, InsertCoin, ScaleValue, UnionValue, and Case of well-formed values
    let uUnVal := Expr.Lam d (Expr.Let [(x, unValData (.Var d), false)]
      (unionVal (.Var x) (.Var x)))
    checkAlphaEq "union self unValueData"
      (simplifyPassthroughValueExt uUnVal)
      (.Lam d (.Let [(x, unValData (.Var d), false)] (scaleVal (intLit 2) (.Var x))))

    let uInsert := Expr.Lam d (Expr.Let
      [(x, insertCoin (bsLit [1]) (bsLit [2]) (intLit 7) (unValData (.Var d)), false)]
      (unionVal (.Var x) (.Var x)))
    checkAlphaEq "union self insertCoin"
      (simplifyPassthroughValueExt uInsert)
      (.Lam d (.Let [(x, insertCoin (bsLit [1]) (bsLit [2]) (intLit 7) (unValData (.Var d)), false)]
        (scaleVal (intLit 2) (.Var x))))

    let uScale := Expr.Lam d (Expr.Let
      [(x, scaleVal (intLit 3) (unValData (.Var d)), false)]
      (unionVal (.Var x) (.Var x)))
    checkAlphaEq "union self scaleValue"
      (simplifyPassthroughValueExt uScale)
      (.Lam d (.Let [(x, scaleVal (intLit 3) (unValData (.Var d)), false)]
        (scaleVal (intLit 2) (.Var x))))

    let uCase := Expr.Lam c (Expr.Lam d (Expr.Let
      [(x, .Case (.Var c) [valLit validVal1, unValData (.Var d)], false)]
      (unionVal (.Var x) (.Var x))))
    checkAlphaEq "union self case well-formed"
      (simplifyPassthroughValueExt uCase)
      (.Lam c (.Lam d (.Let [(x, .Case (.Var c) [valLit validVal1, unValData (.Var d)], false)]
        (scaleVal (intLit 2) (.Var x)))))

  test "rule2_unforced_chooseList_equal_arms" do
    let selList := .Force (.Force (.Builtin .ChooseList))
    let selVar : VarId := ⟨9801, .source, "sel"⟩

    -- Pure non-delay literal arms on ConstList literal
    let clLit := chooseListDirect selList (intListLit [1, 2]) (intLit 42) (intLit 42)
    checkAlphaEq "unforced chooseList intLit arms"
      (simplifyPassthroughValueExt clLit)
      (intLit 42)

    -- Pure alpha-equivalent Lam arms on Var bound to MkNilData
    let clLam := Expr.Let
      [(selVar, selList, false), (x, .App (.Builtin .MkNilData) (.Lit (.Unit, .AtomicType .TypeUnit)), false)]
      (chooseListDirect (.Var selVar) (.Var x) (.Lam a (.Var a)) (.Lam b (.Var b)))
    checkAlphaEq "unforced chooseList let-sel alphaEq Lam arms"
      (simplifyPassthroughValueExt clLam)
      (.Let [(selVar, selList, false), (x, .App (.Builtin .MkNilData) (.Lit (.Unit, .AtomicType .TypeUnit)), false)]
        (.Lam a (.Var a)))

    -- Pure Constr arms on Var bound to dataListLit
    let clConstr := Expr.Lam v (Expr.Let [(x, dataListLit [.I 1], false)]
      (chooseListDirect selList (.Var x) (.Constr 0 [.Var v]) (.Constr 0 [.Var v])))
    checkAlphaEq "unforced chooseList pure Constr arms"
      (simplifyPassthroughValueExt clConstr)
      (.Lam v (.Let [(x, dataListLit [.I 1], false)] (.Constr 0 [.Var v])))

    -- Pure Force (Delay ...) arms and total FstPair/SndPair list scrutinee
    let clSndPair := Expr.Lam d (Expr.Let
      [(a, .App (.Builtin .IData) (intLit 1), false),
       (b, .App (.Builtin .MkNilData) (.Lit (.Unit, .AtomicType .TypeUnit)), false)]
      (chooseListDirect selList (intListLit [])
        (.Force (.Delay (intLit 9))) (.Force (.Delay (intLit 9)))))
    checkAlphaEq "unforced chooseList Force(Delay) pure arms"
      (simplifyPassthroughValueExt clSndPair)
      (.Lam d (.Let
        [(a, .App (.Builtin .IData) (intLit 1), false),
         (b, .App (.Builtin .MkNilData) (.Lit (.Unit, .AtomicType .TypeUnit)), false)]
        (.Force (.Delay (intLit 9)))))

  test "rule3_unforced_chooseData_equal_arms" do
    let selData := .Force (.Builtin .ChooseData)
    let selVar : VarId := ⟨9802, .source, "sel"⟩

    -- Pure non-delay literal arms on Data literal
    let cdLit := chooseDataDirect selData (dataLit (.I 10))
      (intLit 7) (intLit 7) (intLit 7) (intLit 7) (intLit 7)
    checkAlphaEq "unforced chooseData intLit arms"
      (simplifyPassthroughValueExt cdLit)
      (intLit 7)

    -- Let-bound selector + Let-bound Data var + alpha-equivalent Lam arms
    let cdLam := Expr.Let
      [(selVar, selData, false), (d, dataLit (.B (bsOf [1, 2])), false)]
      (chooseDataDirect (.Var selVar) (.Var d)
        (.Lam a (.Var a)) (.Lam b (.Var b)) (.Lam c (.Var c)) (.Lam x (.Var x)) (.Lam y (.Var y)))
    checkAlphaEq "unforced chooseData let-sel alphaEq Lam arms"
      (simplifyPassthroughValueExt cdLam)
      (.Let [(selVar, selData, false), (d, dataLit (.B (bsOf [1, 2])), false)]
        (.Lam a (.Var a)))

    -- Pure Let/Constr arms
    let cdLet := Expr.Lam v (Expr.Let [(d, dataLit (.Constr 1 []), false)]
      (chooseDataDirect selData (.Var d)
        (.Let [(a, .Var v, false)] (.Constr 0 [.Var a]))
        (.Let [(b, .Var v, false)] (.Constr 0 [.Var b]))
        (.Let [(c, .Var v, false)] (.Constr 0 [.Var c]))
        (.Let [(x, .Var v, false)] (.Constr 0 [.Var x]))
        (.Let [(y, .Var v, false)] (.Constr 0 [.Var y]))))
    checkAlphaEq "unforced chooseData pure Let/Constr arms"
      (simplifyPassthroughValueExt cdLet)
      (.Lam v (.Let [(d, dataLit (.Constr 1 []), false)]
        (.Let [(a, .Var v, false)] (.Constr 0 [.Var a]))))

  test "rule4_force_trace_delay" do
    let selTrace := .Force (.Builtin .Trace)
    let selVar : VarId := ⟨9803, .source, "tr"⟩

    -- Direct Force (Trace msg (Delay pureBody))
    let tInt := Expr.Force (traced "log-int" (.Delay (intLit 42)))
    checkAlphaEq "force trace delay intLit"
      (simplifyPassthroughValueExt tInt)
      (traced "log-int" (intLit 42))

    -- Let-bound Trace selector + Lam body + tracing msg
    let tLet := Expr.Let [(selVar, selTrace, false)]
      (.Force (.App (.App (.Var selVar) (traced "inner-msg" (strLit "outer-msg")))
        (.Delay (.Lam x (.Var x)))))
    checkAlphaEq "force trace delay let-sel Lam body"
      (simplifyPassthroughValueExt tLet)
      (.Let [(selVar, selTrace, false)]
        (.App (.App (.Var selVar) (traced "inner-msg" (strLit "outer-msg"))) (.Lam x (.Var x))))

    -- Nested Delay inside Delay: outer Force strips one Delay
    let tNestedDelay := Expr.Force (traced "nested" (.Delay (.Delay (intLit 5))))
    checkAlphaEq "force trace delay nested delay"
      (simplifyPassthroughValueExt tNestedDelay)
      (traced "nested" (.Delay (intLit 5)))

    -- Bottom-up composition: Rule 2 inside Rule 4's msg, or Rule 4 enabling outer Rule 4
    let tComposed := Expr.Force (traced "outer"
      (.Delay (.Constr 0 [chooseListDirect (.Force (.Force (.Builtin .ChooseList)))
        (intListLit [1]) (intLit 3) (intLit 3)])))
    checkAlphaEq "bottom-up Rule 2 inside Rule 4 body"
      (simplifyPassthroughValueExt tComposed)
      (traced "outer" (.Constr 0 [intLit 3]))

  test "negative_guards" do
    let selList := .Force (.Force (.Builtin .ChooseList))
    let selData := .Force (.Builtin .ChooseData)
    let selTrace := .Force (.Builtin .Trace)

    -- Rule 1: Malformed Value literals
    let unsortedOuter := valLit [(bsOf [2], [(bsOf [1], 1)]), (bsOf [1], [(bsOf [1], 1)])]
    let dupOuter := valLit [(bsOf [1], [(bsOf [10], 5)]), (bsOf [1], [(bsOf [10], 20)])]
    let unsortedInner := valLit [(bsOf [1], [(bsOf [2], 1), (bsOf [1], 1)])]
    let dupInner := valLit [(bsOf [1], [(bsOf [10], 5), (bsOf [10], 20)])]
    let emptyInner := valLit [(bsOf [1], [])]
    let zeroQty := valLit [(bsOf [1], [(bsOf [10], 0)])]
    let hugeQty := valLit [(bsOf [1], [(bsOf [10], Moist.Plutus.Value.maxQuantity + 1)])]
    let bigKey := valLit [(bsOf (List.replicate 33 1), [(bsOf [10], 1)])]

    for (label, bad) in [
        ("unsorted outer", unsortedOuter),
        ("duplicate outer", dupOuter),
        ("unsorted inner", unsortedInner),
        ("duplicate inner", dupInner),
        ("empty inner", emptyInner),
        ("zero quantity", zeroQty),
        ("huge quantity", hugeQty),
        ("oversized key >32", bigKey)] do
      let eBad := Expr.Let [(x, bad, false)] (unionVal (.Var x) (.Var x))
      checkAlphaEq s!"rule1 malformed/{label}" (simplifyPassthroughValueExt eBad) eBad

    -- Rule 1: x != y, unknown lambda var, non-var args
    let uDiffVars := Expr.Let [(x, valLit validVal1, false), (y, valLit validVal1, false)]
      (unionVal (.Var x) (.Var y))
    let uUnknownLam := Expr.Lam x (unionVal (.Var x) (.Var x))
    let uNonVar := unionVal (valLit validVal1) (valLit validVal1)

    -- Rule 2: all-delayed arms, non-pure arms, non-alphaEq arms, unknown/non-total/tracing xs, wrong sel forces
    let clAllDelay := chooseListDirect selList (intListLit [1]) (.Delay (intLit 1)) (.Delay (intLit 1))
    let clImpureApp := chooseListDirect selList (intListLit [1])
      (app2 .AddInteger (intLit 1) (intLit 2)) (app2 .AddInteger (intLit 1) (intLit 2))
    let clImpureErr := chooseListDirect selList (intListLit [1]) .Error .Error
    let clUnequal := chooseListDirect selList (intListLit [1]) (intLit 1) (intLit 2)
    let clUnknownList := Expr.Lam x (chooseListDirect selList (.Var x) (intLit 1) (intLit 1))
    let clNonTotal := Expr.Lam d (chooseListDirect selList (app1 .UnListData (.Var d)) (intLit 1) (intLit 1))
    let clTracing := chooseListDirect selList (traced "xs" (intListLit [1])) (intLit 1) (intLit 1)
    let clLetTracing := Expr.Let [(x, traced "xs" (intListLit [1]), false)]
      (chooseListDirect selList (.Var x) (intLit 1) (intLit 1))
    let clWrongForce := chooseListDirect (.Force (.Builtin .ChooseList)) (intListLit []) (intLit 1) (intLit 1)

    -- Rule 3: all-delayed arms, non-pure arm, non-alphaEq arm, unknown/non-total/tracing d, wrong sel forces
    let cdAllDelay := chooseDataDirect selData (dataLit (.I 1))
      (.Delay (intLit 1)) (.Delay (intLit 1)) (.Delay (intLit 1)) (.Delay (intLit 1)) (.Delay (intLit 1))
    let cdImpure := chooseDataDirect selData (dataLit (.I 1))
      (app2 .AddInteger (intLit 1) (intLit 2))
      (app2 .AddInteger (intLit 1) (intLit 2))
      (app2 .AddInteger (intLit 1) (intLit 2))
      (app2 .AddInteger (intLit 1) (intLit 2))
      (app2 .AddInteger (intLit 1) (intLit 2))
    let cdUnequal := chooseDataDirect selData (dataLit (.I 1))
      (intLit 1) (intLit 1) (intLit 1) (intLit 2) (intLit 1)
    let cdUnknownData := Expr.Lam d (chooseDataDirect selData (.Var d)
      (intLit 1) (intLit 1) (intLit 1) (intLit 1) (intLit 1))
    let cdNonTotal := Expr.Lam x (chooseDataDirect selData
      (app2 .ConstrData (.Var x) (dataListLit []))
      (intLit 1) (intLit 1) (intLit 1) (intLit 1) (intLit 1))
    let cdTracing := chooseDataDirect selData (traced "d" (dataLit (.I 1)))
      (intLit 1) (intLit 1) (intLit 1) (intLit 1) (intLit 1)
    let cdLetTracing := Expr.Let [(d, traced "d" (dataLit (.I 1)), false)]
      (chooseDataDirect selData (.Var d) (intLit 1) (intLit 1) (intLit 1) (intLit 1) (intLit 1))
    let cdWrongForce := chooseDataDirect (.Builtin .ChooseData) (dataLit (.I 1))
      (intLit 1) (intLit 1) (intLit 1) (intLit 1) (intLit 1)

    -- Rule 4: impure body, tracing body, non-Delay arg, wrong sel forces
    let trImpureErr := Expr.Force (traced "msg" (.Delay .Error))
    let trImpureApp := Expr.Force (traced "msg" (.Delay (app2 .DivideInteger (intLit 1) (intLit 0))))
    let trImpureCase := Expr.Force (traced "msg" (.Delay (.Case (boolLit true) [intLit 1, intLit 2])))
    let trTracingBody := Expr.Force (traced "msg" (.Delay (traced "inner" (intLit 1))))
    let trNonDelay := Expr.Force (traced "msg" (intLit 1))
    let trWrongForce := Expr.Force (.App (.App (.Builtin .Trace) (strLit "msg")) (.Delay (intLit 1)))
    let trDoubleForce := Expr.Force (.App (.App (.Force selTrace) (strLit "msg")) (.Delay (intLit 1)))

    for (label, expr) in [
        ("rule1 x != y", uDiffVars),
        ("rule1 unknown lam", uUnknownLam),
        ("rule1 non-var args", uNonVar),
        ("rule2 all-delayed", clAllDelay),
        ("rule2 impure app", clImpureApp),
        ("rule2 impure error", clImpureErr),
        ("rule2 unequal arms", clUnequal),
        ("rule2 unknown xs", clUnknownList),
        ("rule2 non-total xs", clNonTotal),
        ("rule2 tracing xs", clTracing),
        ("rule2 let-bound tracing xs", clLetTracing),
        ("rule2 wrong force", clWrongForce),
        ("rule3 all-delayed", cdAllDelay),
        ("rule3 impure arms", cdImpure),
        ("rule3 unequal arm", cdUnequal),
        ("rule3 unknown d", cdUnknownData),
        ("rule3 non-total d", cdNonTotal),
        ("rule3 tracing d", cdTracing),
        ("rule3 let-bound tracing d", cdLetTracing),
        ("rule3 wrong force", cdWrongForce),
        ("rule4 impure error body", trImpureErr),
        ("rule4 impure app body", trImpureApp),
        ("rule4 impure case body", trImpureCase),
        ("rule4 tracing body", trTracingBody),
        ("rule4 non-delay body", trNonDelay),
        ("rule4 wrong force 0", trWrongForce),
        ("rule4 double force", trDoubleForce)] do
      checkAlphaEq label (simplifyPassthroughValueExt expr) expr

  test "shadowing_fix_and_idempotency" do
    let selList := .Force (.Force (.Builtin .ChooseList))
    let selData := .Force (.Builtin .ChooseData)
    let selTrace := .Force (.Builtin .Trace)

    -- Direct walk shadowing tests (verifying envCleared on Lam, Fix, Let, Case lambda arms)
    let shadowLamVal := Expr.Let [(x, valLit validVal1, false)]
      (.Lam x (unionVal (.Var x) (.Var x)))
    checkAlphaEq "shadow lam Rule 1 unchanged (walk)"
      (PassthroughAndValueExt.passthroughValueWalk [] shadowLamVal) shadowLamVal
    checkAlphaEq "shadow lam Rule 1 unchanged (pass)"
      (simplifyPassthroughValueExt shadowLamVal) shadowLamVal

    let shadowLetList := Expr.Let [(x, intListLit [1], false)]
      (.Let [(x, intLit 5, false)] (chooseListDirect selList (.Var x) (intLit 1) (intLit 1)))
    checkAlphaEq "shadow let Rule 2 unchanged (walk)"
      (PassthroughAndValueExt.passthroughValueWalk [] shadowLetList) shadowLetList
    checkAlphaEq "shadow let Rule 2 unchanged (pass)"
      (simplifyPassthroughValueExt shadowLetList) shadowLetList

    let shadowFixData := Expr.Let [(d, dataLit (.I 1), false)]
      (.Fix d (.Lam y (chooseDataDirect selData (.Var d)
        (intLit 1) (intLit 1) (intLit 1) (intLit 1) (intLit 1))))
    checkAlphaEq "shadow fix Rule 3 unchanged (walk)"
      (PassthroughAndValueExt.passthroughValueWalk [] shadowFixData) shadowFixData
    checkAlphaEq "shadow fix Rule 3 unchanged (pass)"
      (simplifyPassthroughValueExt shadowFixData) shadowFixData

    let shadowCaseArm := Expr.Let [(x, selTrace, false)]
      (.Case (.Constr 0 [intLit 1]) [.Lam x (.Force (.App (.App (.Var x) (strLit "m")) (.Delay (intLit 9))))])
    checkAlphaEq "shadow case arm Rule 4 unchanged (walk)"
      (PassthroughAndValueExt.passthroughValueWalk [] shadowCaseArm) shadowCaseArm
    checkAlphaEq "shadow case arm Rule 4 unchanged (pass)"
      (simplifyPassthroughValueExt shadowCaseArm) shadowCaseArm

    -- Fix with mandatory outer Lam preserved + combined all-4-rules idempotency
    let fixProg := Expr.Fix f (.Lam d
      (Expr.Let [(x, unValData (.Var d), false)]
        (.Constr 0
          [ unionVal (.Var x) (.Var x)
          , chooseListDirect selList (intListLit [1, 2]) (intLit 10) (intLit 10)
          , chooseDataDirect selData (dataLit (.I 0)) (intLit 20) (intLit 20) (intLit 20) (intLit 20) (intLit 20)
          , .Force (traced "fix-log" (.Delay (intLit 30))) ])))
    let once := simplifyPassthroughValueExt fixProg
    let twice := simplifyPassthroughValueExt once
    checkAlphaEq "fix idempotent alphaEq" twice once
    checkEq "fix idempotent structural" (twice == once) true
    check "fix outer lam preserved" (match once with | .Fix _ (.Lam _ _) => true | _ => false)

  test "traced_observation_and_native_eval_equivalence" do
    let selList := .Force (.Force (.Builtin .ChooseList))
    let selData := .Force (.Builtin .ChooseData)
    let selTrace := .Force (.Builtin .Trace)

    -- Rule 1 CEK traced observation (including overflow failure matching UnionValue vs ScaleValue 2)
    let cekValueCases : List (String × Expr) :=
      [ ("rule1 normal value",
          Expr.Let [(x, valLit validVal1, false)] (unionVal (.Var x) (.Var x)))
      , ("rule1 empty value",
          Expr.Let [(x, valLit [], false)] (unionVal (.Var x) (.Var x)))
      , ("rule1 quantity overflow errors identically",
          Expr.Let [(x, valLit nearOverflowVal, false)] (unionVal (.Var x) (.Var x)))
      , ("rule1 unValueData normal",
          Expr.Let [(x, unValData (dataLit validValData1), false)] (unionVal (.Var x) (.Var x)))
      , ("rule1 unValueData overflow",
          Expr.Let [(x, unValData (dataLit overflowValData), false)] (unionVal (.Var x) (.Var x)))
      , ("rule1 unValueData invalid data errors",
          Expr.Let [(x, unValData (dataLit (.I 99)), false)] (unionVal (.Var x) (.Var x))) ]
    for (label, expr) in cekValueCases do
      checkTrace label expr

    let openValueFn := Expr.Lam d (Expr.Let [(x, unValData (.Var d), false)] (unionVal (.Var x) (.Var x)))
    checkAppTrace "rule1 open unValueData" openValueFn
      [ dataLit validValData1
      , dataLit (.Map [])
      , dataLit overflowValData
      , dataLit (.I 7) ]

    -- Non-Value closed cases: BOTH Lean CEK tracedObservation AND native Plutuz evalTerm
    let nonValueCases : List (String × Expr) :=
      [ ("rule2 chooseList empty",
          chooseListDirect selList (intListLit []) (intLit 42) (intLit 42))
      , ("rule2 chooseList nonempty",
          chooseListDirect selList (intListLit [1, 2]) (.Lam a (.Var a)) (.Lam b (.Var b)))
      , ("rule3 chooseData Constr",
          chooseDataDirect selData (dataLit (.Constr 0 [.I 1]))
            (intLit 7) (intLit 7) (intLit 7) (intLit 7) (intLit 7))
      , ("rule3 chooseData Map",
          chooseDataDirect selData (dataLit (.Map []))
            (intLit 7) (intLit 7) (intLit 7) (intLit 7) (intLit 7))
      , ("rule3 chooseData List",
          chooseDataDirect selData (dataLit (.List [.I 1]))
            (intLit 7) (intLit 7) (intLit 7) (intLit 7) (intLit 7))
      , ("rule3 chooseData I",
          chooseDataDirect selData (dataLit (.I 99))
            (.Lam a (.Var a)) (.Lam b (.Var b)) (.Lam c (.Var c)) (.Lam x (.Var x)) (.Lam y (.Var y)))
      , ("rule3 chooseData B",
          chooseDataDirect selData (dataLit (.B (bsOf [1, 2])))
            (intLit 7) (intLit 7) (intLit 7) (intLit 7) (intLit 7))
      , ("rule4 force trace delay pure int",
          Expr.Force (traced "emit-1" (.Delay (intLit 123))))
      , ("rule4 force trace delay traced msg",
          Expr.Force (.App (.App selTrace (traced "msg-inner" (strLit "msg-outer")))
            (.Delay (.Constr 0 [intLit 1, intLit 2]))))
      , ("rule4 force trace delay erroring msg",
          Expr.Force (.App (.App selTrace (traced "before-err" .Error))
            (.Delay (intLit 55))))
      , ("rule4 force trace delay div0 msg",
          Expr.Force (.App (.App selTrace
            (app2 .DivideInteger (intLit 1) (intLit 0))) (.Delay (intLit 55))))
      , ("rule4 force trace delay non-string msg errors",
          Expr.Force (.App (.App selTrace (intLit 99)) (.Delay (intLit 55))))
      , ("rule4 negative guard tracing body preserves trace order",
          Expr.Force (traced "outer-msg" (.Delay (traced "inner-body" (intLit 9)))))
      , ("rule4 negative guard erroring body errors after msg trace",
          Expr.Force (traced "before-body-err" (.Delay .Error))) ]
    for (label, expr) in nonValueCases do
      checkTraceAndNative label expr

    -- Open lambdas verified against both Lean CEK trace and native Plutuz
    let openChooseDataFn := Expr.Lam d
      (.Constr 0
        [ chooseDataDirect selData (.Var d) (intLit 11) (intLit 11) (intLit 11) (intLit 11) (intLit 11)
        , .Force (traced "data-step" (.Delay (intLit 22))) ])
    checkAppTraceAndNative "open_chooseData_and_trace" openChooseDataFn
      [ dataLit (.Constr 0 [])
      , dataLit (.Map [])
      , dataLit (.List [])
      , dataLit (.I 5)
      , dataLit (.B (bsOf [0xaa])) ]

    -- Verify Rule 4 preserves exact trace emission in tracedObservation
    let traceProg := Expr.Force (.App (.App selTrace (traced "first" (strLit "second")))
      (.Delay (intLit 77)))
    let origObs ← Soundness.tracedObservation traceProg
    let optObs ← Soundness.tracedObservation (simplifyPassthroughValueExt traceProg)
    checkEq "rule4 trace emission order" optObs origObs
    checkEq "rule4 trace emission messages" optObs.2 ["first", "second"]

end Test.MIR.Opt.PassthroughAndValueExt
