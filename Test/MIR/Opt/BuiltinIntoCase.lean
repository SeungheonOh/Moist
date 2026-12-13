import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.BuiltinIntoCase
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.BuiltinIntoCase

open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.BuiltinIntoCase
open Moist.Plutus.Term
open Test.MIR
open Test.Framework

private def p : VarId := ⟨12, .source, "p"⟩
private def u : VarId := ⟨13, .source, "u"⟩
private def sVar : VarId := ⟨14, .source, "s"⟩

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def valLit (entries : Moist.Plutus.Value.Entries) : Expr :=
  .Lit (.Value entries, .AtomicType .TypeValue)

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map .Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def dataListLit (ds : List Moist.Plutus.Data) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeData) (ds.map .Data),
    .TypeOperator (.TypeList (.AtomicType .TypeData)))

private def pairDataListLit (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))
      (ps.map Const.pairData),
    .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))

private def app1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Builtin b) a1

private def app1F (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Force (.Builtin b)) a1

private def app1FF (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Force (.Force (.Builtin b))) a1

private def app2 (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Builtin b) a1) a2

private def app2F (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Force (.Builtin b)) a1) a2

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
  let optimized := pushBuiltinIntoCase original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  checkTrace label original
  let optimized := pushBuiltinIntoCase original
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := pushBuiltinIntoCase fn
  for (arg, idx) in args.zipIdx do
    let origApp := .App fn arg
    let optApp := .App optFn arg
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation optApp)
      (← Soundness.tracedObservation origApp)
    let origTerm ← requireTerm (lowerExpr origApp)
    let optTerm ← requireTerm (lowerExpr optApp)
    checkEq s!"{label}/{idx}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTrace (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := pushBuiltinIntoCase fn
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))

private def checkUnchanged (label : String) (e : Expr) : IO Unit := do
  checkAlphaEq s!"{label}/core" (pushBuiltinIntoCaseCore e) e
  checkAlphaEq s!"{label}/full" (pushBuiltinIntoCase e) e

def tests : TestTree := suite "builtin-into-case" do

  -- ## Positive Rule 1: Unary eliminators into `.Lit` / inverse-constructor arms

  test "rule1_unidata_and_data_eliminators_on_bool_and_unit" do
    -- UnIData over IData + Lit on knownBoolean
    let eBool := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1 .UnIData (.Case (.Var b) [
          app1 .IData (intLit 10),
          dataLit (.I 20)
        ]))
    let expBool := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          app1 .UnIData (app1 .IData (intLit 10)),
          app1 .UnIData (dataLit (.I 20))
        ])
    checkAlphaEq "rule1_unidata_bool_ast" (pushBuiltinIntoCase eBool) expBool
    checkAppTraceAndNative "rule1_unidata_bool" eBool [intLit 0, intLit 1]

    -- UnBData over BData on knownUnit (alts.length == 1)
    let eUnit := Expr.Lam a <|
      .Let [(u, unitLit, false)]
        (app1 .UnBData (.Case (.Var u) [app1 .BData (.Var a)]))
    let expUnit := Expr.Lam a <|
      .Let [(u, unitLit, false)]
        (.Case (.Var u) [app1 .UnBData (app1 .BData (.Var a))])
    checkAlphaEq "rule1_unbdata_unit_ast" (pushBuiltinIntoCase eUnit) expUnit
    checkAppTraceAndNative "rule1_unbdata_unit" eUnit [bsLit [1, 2, 3]]

    -- UnListData / UnMapData / UnConstrData / SerializeData on knownInteger (up to 4 arms + .Error)
    let eIntData := Expr.Lam p <| Expr.Lam x <|
      .Let [(n, app2 .AddInteger (.Var p) (intLit 0), false)]
        (app1 .UnConstrData (.Case (.Var n) [
          app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit),
          .Error,
          dataLit (.Constr 2 [.I 7]),
          app2 .ConstrData (.Var x) (app1 .MkNilData unitLit)
        ]))
    let expIntData := Expr.Lam p <| Expr.Lam x <|
      .Let [(n, app2 .AddInteger (.Var p) (intLit 0), false)]
        (.Case (.Var n) [
          app1 .UnConstrData (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit)),
          .Error,
          app1 .UnConstrData (dataLit (.Constr 2 [.I 7])),
          app1 .UnConstrData (app2 .ConstrData (.Var x) (app1 .MkNilData unitLit))
        ])
    checkAlphaEq "rule1_unconstrdata_int_ast" (pushBuiltinIntoCase eIntData) expIntData
    for pv in [0, 1, 2, 3, 4] do
      checkTraceAndNative s!"rule1_unconstrdata_p{pv}"
        (.App (.App eIntData (intLit pv)) (intLit 9))

    -- UnListData, UnMapData, SerializeData
    let eList := Expr.Let [(b, boolLit true, false)]
      (app1 .UnListData (.Case (.Var b) [app1 .ListData (dataListLit [.I 1]), .Error]))
    checkAlphaEq "rule1_unlistdata_ast" (pushBuiltinIntoCase eList)
      (.Let [(b, boolLit true, false)] (.Case (.Var b) [app1 .UnListData (app1 .ListData (dataListLit [.I 1])), .Error]))
    checkTraceAndNative "rule1_unlistdata" eList

    let eMap := Expr.Let [(b, boolLit false, false)]
      (app1 .UnMapData (.Case (.Var b) [app1 .MapData (pairDataListLit [(.I 1, .I 2)]), .Error]))
    checkAlphaEq "rule1_unmapdata_ast" (pushBuiltinIntoCase eMap)
      (.Let [(b, boolLit false, false)] (.Case (.Var b) [app1 .UnMapData (app1 .MapData (pairDataListLit [(.I 1, .I 2)])), .Error]))
    checkTraceAndNative "rule1_unmapdata" eMap

    let eSer := Expr.Let [(u, unitLit, false)]
      (app1 .SerializeData (.Case (.Var u) [app1 .IData (intLit 42)]))
    checkAlphaEq "rule1_serializedata_ast" (pushBuiltinIntoCase eSer)
      (.Let [(u, unitLit, false)] (.Case (.Var u) [app1 .SerializeData (app1 .IData (intLit 42))]))
    checkTraceAndNative "rule1_serializedata" eSer

  test "rule1_list_pair_bytestring_array_and_value_eliminators" do
    -- HeadList / TailList / NullList over MkCons / MkNilData / MkNilPairData
    let eListOps := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1F .HeadList (.Case (.Var b) [
          app1 .MkNilData unitLit,
          app2F .MkCons (dataLit (.I 99)) (dataListLit [.I 1])
        ]))
    check "rule1_headlist_pushed"
      (pushBuiltinIntoCase eListOps matches .Lam _ (.Let _ (.Case _ [.App _ _, .App _ _])))
    checkAppTraceAndNative "rule1_headlist" eListOps [intLit 0, intLit 1]

    let eTail := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1F .TailList (.Case (.Var b) [
          app2F .MkCons (dataLit (.I 5)) (dataListLit [.I 6]),
          app1 .MkNilPairData unitLit
        ]))
    checkAppTraceAndNative "rule1_taillist" eTail [intLit 0, intLit 1]

    let eNull := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1F .NullList (.Case (.Var b) [
          app1 .MkNilData unitLit,
          app2F .MkCons (dataLit (.I 5)) (dataListLit [])
        ]))
    checkAppTraceAndNative "rule1_nulllist" eNull [intLit 0, intLit 1]

    -- FstPair & SndPair (double-forced) over MkPairData
    let ePair := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app2 .AddInteger
          (app1 .UnIData (app1FF .FstPair (.Case (.Var b) [
            app2 .MkPairData (dataLit (.I 10)) (dataLit (.I 20)),
            app2 .MkPairData (dataLit (.I 30)) (dataLit (.I 40))
          ])))
          (app1 .UnIData (app1FF .SndPair (.Case (.Var b) [
            app2 .MkPairData (dataLit (.I 1)) (dataLit (.I 2)),
            .Error
          ]))))
    checkAppTraceAndNative "rule1_fst_snd_pair" ePair [intLit 0, intLit 1]

    -- LengthOfByteString, ComplementByteString, CountSetBits, FindFirstSetBit, DecodeUtf8
    let eBS := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app2 .AddInteger
          (app1 .LengthOfByteString (.Case (.Var b) [
            app2 .ReplicateByte (intLit 4) (intLit 0x41),
            app1 .EncodeUtf8 (strLit "hello")
          ]))
          (app1 .CountSetBits (.Case (.Var b) [
            app1 .ComplementByteString (app2 .ReplicateByte (intLit 2) (intLit 0x0F)) |>
              fun _ => app2 .ReplicateByte (intLit 2) (intLit 0x0F),
            bsLit [0xFF]
          ])))
    checkAppTraceAndNative "rule1_bs_len_popcnt" eBS [intLit 0, intLit 1]

    let eComplement := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1 .FindFirstSetBit (.Case (.Var b) [
          app2 .ReplicateByte (intLit 2) (intLit 0x04),
          bsLit [0x00, 0x00]
        ]))
    checkAppTraceAndNative "rule1_findfirstsetbit" eComplement [intLit 0, intLit 1]

    let eComp := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1 .ComplementByteString (.Case (.Var b) [
          app2 .ReplicateByte (intLit 2) (intLit 0x0F),
          app1 .EncodeUtf8 (strLit "ab")
        ]))
    checkAppTraceAndNative "rule1_complement" eComp [intLit 0, intLit 1]

    let eDecode := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1 .DecodeUtf8 (.Case (.Var b) [
          app1 .EncodeUtf8 (strLit "ok"),
          app2 .ReplicateByte (intLit 1) (intLit 0xFF) -- invalid UTF-8 -> failure preserved
        ]))
    checkAppTraceAndNative "rule1_decodeutf8" eDecode [intLit 0, intLit 1]

    -- LengthOfArray over ListToArray (Lean CEK trace check)
    let eArr := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1F .LengthOfArray (.Case (.Var b) [
          app1F .ListToArray (intListLit [1, 2, 3]),
          app1F .ListToArray (intListLit [])
        ]))
    check "rule1_lengthofarray_pushed"
      (pushBuiltinIntoCase eArr matches .Lam _ (.Let _ (.Case _ [.App _ _, .App _ _])))
    checkAppTrace "rule1_lengthofarray" eArr [intLit 0, intLit 1]

    -- UnValueData over ValueData (Lean CEK trace check)
    let valEntries : Moist.Plutus.Value.Entries := [(⟨#[1]⟩, [(⟨#[2]⟩, 50)])]
    let eVal := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app1 .UnValueData (.Case (.Var b) [
          app1 .ValueData (valLit valEntries),
          .Error
        ]))
    check "rule1_unvaluedata_pushed"
      (pushBuiltinIntoCase eVal matches .Lam _ (.Let _ (.Case _ [.App _ _, .Error])))
    checkAppTrace "rule1_unvaluedata" eVal [intLit 0, intLit 1]

  -- ## Positive Rules 2 & 3: Binary comparisons / arithmetic with `.Lit` on right or left

  test "rule2_and_rule3_binary_lit_right_and_left" do
    -- Rule 2: AddInteger, EqualsInteger, LessThanInteger, EqualsByteString, EqualsString
    let eAddR := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app2 .AddInteger (.Case (.Var b) [intLit 10, intLit 20]) (intLit 5))
    let expAddR := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          app2 .AddInteger (intLit 10) (intLit 5),
          app2 .AddInteger (intLit 20) (intLit 5)
        ])
    checkAlphaEq "rule2_add_right_ast" (pushBuiltinIntoCase eAddR) expAddR
    checkAppTraceAndNative "rule2_add_right" eAddR [intLit 0, intLit 1]

    -- Rule 3: SubtractInteger, DivideInteger (including div-by-zero arm!), LessThanEqualsInteger, LessThanByteString
    let eDivL := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app2 .DivideInteger (intLit 100) (.Case (.Var b) [intLit 0, intLit 4]))
    let expDivL := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          app2 .DivideInteger (intLit 100) (intLit 0),
          app2 .DivideInteger (intLit 100) (intLit 4)
        ])
    checkAlphaEq "rule3_div_left_ast" (pushBuiltinIntoCase eDivL) expDivL
    checkAppTraceAndNative "rule3_div_left" eDivL [intLit 0, intLit 1]

    let eStrR := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app2 .EqualsString (.Case (.Var b) [strLit "abc", .Error]) (strLit "abc"))
    checkAppTraceAndNative "rule2_eq_string_with_error" eStrR [intLit 0, intLit 1]

    let eBsL := Expr.Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app2 .LessThanByteString (bsLit [1, 2]) (.Case (.Var b) [bsLit [1, 1], bsLit [1, 3]]))
    checkAppTraceAndNative "rule3_lt_bs_left" eBsL [intLit 0, intLit 1]

    -- EqualsData over IData/BData/ListData/MapData/ConstrData (Rules 2 & 3)
    let eEqDataR := Expr.Lam p <| Expr.Lam x <|
      .Let [(n, app2 .AddInteger (.Var p) (intLit 0), false)]
        (app2 .EqualsData (.Case (.Var n) [
          app1 .IData (.Var x),
          app1 .BData (bsLit [7]),
          app1 .ListData (dataListLit [.I 1]),
          app1 .MapData (pairDataListLit [(.I 1, .I 2)])
        ]) (dataLit (.I 42)))
    check "rule2_equalsdata_ctors_pushed"
      (pushBuiltinIntoCase eEqDataR matches .Lam _ (.Lam _ (.Let _ (.Case _ [_, _, _, _]))))
    for pv in [0, 1, 2, 3, 4] do
      checkTraceAndNative s!"rule2_equalsdata_p{pv}" (.App (.App eEqDataR (intLit pv)) (intLit 42))

    let eEqDataL := Expr.Lam p <| Expr.Lam x <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app2 .EqualsData (dataLit (.Constr 1 [.I 5])) (.Case (.Var b) [
          app2 .ConstrData (.Var x) (dataListLit [.I 5]),
          .Error
        ]))
    check "rule3_equalsdata_constr_pushed"
      (pushBuiltinIntoCase eEqDataL matches .Lam _ (.Lam _ (.Let _ (.Case _ [_, .Error]))))
    for pv in [0, 1] do
      checkTraceAndNative s!"rule3_equalsdata_p{pv}" (.App (.App eEqDataL (intLit pv)) (intLit 1))

  -- ## Positive Multi-Field Scrutinee with `.Lit` Arms

  test "positive_multifield_scrutinee_with_lit_arms" do
    -- Scrutinee is a non-empty ConstList (2 fields on tag 0!) and alts are all `.Lit` / `.Error`
    let eListScrut := Expr.Lam sVar <|
      app2 .AddInteger
        (.Case (.Var sVar) [intLit 10, intLit 20])
        (intLit 5)
    let expListScrut := Expr.Lam sVar <|
      .Case (.Var sVar) [
        app2 .AddInteger (intLit 10) (intLit 5),
        app2 .AddInteger (intLit 20) (intLit 5)
      ]
    checkAlphaEq "multifield_list_lit_ast" (pushBuiltinIntoCase eListScrut) expListScrut
    -- Empty list takes tag 1 with 0 fields (succeeds); non-empty list takes tag 0 with 2 fields (fails identically!)
    checkAppTraceAndNative "multifield_list_lit" eListScrut
      [intListLit [], intListLit [1], intListLit [1, 2]]

    -- Scrutinee is a multi-field Constr 0 [100, 200] with `.Lit` arms and tracing scrutinee!
    let eConstrScrut := app1 .UnIData
      (.Case (traced "scrut" (.Constr 0 [intLit 100, intLit 200])) [
        dataLit (.B ⟨#[1]⟩), -- UnIData fails on B, and Case also fails on Frame.applyArg!
        dataLit (.I 7)
      ])
    check "multifield_constr_lit_pushed"
      (pushBuiltinIntoCase eConstrScrut matches .Case _ [.App _ _, .App _ _])
    checkTraceAndNative "multifield_constr_lit_fail" eConstrScrut

    -- Unknown scrutinee with 0-field Constr 1 [] and `.Lit` + `.Error` arms
    let eConstr0 := app2 .MultiplyInteger (intLit 3)
      (.Case (.Constr 1 []) [.Error, intLit 14])
    checkTraceAndNative "constr_0field_lit_left" eConstr0

  -- ## Negative Guard Tests

  test "negative_ill_forced_and_non_eligible_builtins" do
    let boolCase := Expr.Case (boolLit true) [dataListLit [.I 1], dataListLit [.I 2]]
    let pairCase := Expr.Case (boolLit true) [
      .Lit (.Pair (.Data (.I 1), .Data (.I 2)),
        .TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))),
      .Error
    ]
    let intCase := Expr.Case (boolLit true) [intLit 1, intLit 2]
    let dataCase := Expr.Case (boolLit true) [dataLit (.I 1), dataLit (.I 2)]

    -- Unforced polymorphic builtins
    checkUnchanged "unforced_headlist" (app1 .HeadList boolCase)
    checkUnchanged "unforced_taillist" (app1 .TailList boolCase)
    checkUnchanged "unforced_nulllist" (app1 .NullList boolCase)
    checkUnchanged "unforced_lengthofarray" (app1 .LengthOfArray boolCase)
    checkUnchanged "unforced_fstpair" (app1 .FstPair pairCase)
    checkUnchanged "unforced_sndpair" (app1 .SndPair pairCase)

    -- Single-forced FstPair/SndPair (need 2 forces!)
    checkUnchanged "one_force_fstpair" (app1F .FstPair pairCase)
    checkUnchanged "one_force_sndpair" (app1F .SndPair pairCase)

    -- Over-forced builtins
    checkUnchanged "overforced_unidata" (app1F .UnIData dataCase)
    checkUnchanged "overforced_headlist" (app1FF .HeadList boolCase)

    -- Passthrough / constructor / non-eligible builtins
    checkUnchanged "trace_not_pushed" (app2F .Trace (strLit "hi") intCase)
    checkUnchanged "chooseunit_not_pushed" (app2F .ChooseUnit unitLit intCase)
    checkUnchanged "idata_not_pushed" (app1 .IData intCase)
    checkUnchanged "binary_non_lit_arg" (app2 .AddInteger intCase (.Var x))
    checkUnchanged "binary_non_lit_arg_left" (app2 .AddInteger (.Var x) intCase)

  test "negative_branch_count_and_all_error_guards" do
    -- Empty alts
    checkUnchanged "empty_alts" (app1 .UnIData (.Case unitLit []))
    -- All Error alts
    checkUnchanged "all_error_alts" (app1 .UnIData (.Case (boolLit true) [.Error, .Error]))
    -- alts.length > 4 (even with all Lit!)
    let fiveLits := [intLit 1, intLit 2, intLit 3, intLit 4, intLit 5]
    checkUnchanged "len5_rule2" (app2 .AddInteger (.Case (intLit 0) fiveLits) (intLit 1))
    checkUnchanged "len5_rule3" (app2 .AddInteger (intLit 1) (.Case (intLit 0) fiveLits))
    checkUnchanged "len5_rule1"
      (app1 .UnIData (.Case (intLit 0) [dataLit (.I 1), dataLit (.I 2), dataLit (.I 3), dataLit (.I 4), dataLit (.I 5)]))

    -- Boolean with 3 arms + constructor arm, Unit with 2 arms + constructor arm
    checkUnchanged "bool_len3_ctor"
      (app1 .UnIData (.Case (boolLit true) [app1 .IData (intLit 1), app1 .IData (intLit 2), .Error]))
    checkUnchanged "unit_len2_ctor"
      (app1 .UnIData (.Case unitLit [app1 .IData (intLit 1), .Error]))

  test "negative_multifield_scrutinee_with_ctor_arms" do
    -- ConstList scrutinee with constructor arm (not `.Lit _`) must be refused
    let eListCtor := Expr.Lam sVar <|
      app1 .UnIData (.Case (.Var sVar) [app1 .IData (intLit 1), app1 .IData (intLit 2)])
    checkUnchanged "multifield_var_ctor" eListCtor

    let eKnownListCtor := Expr.Let [(sVar, intListLit [1, 2], false)]
      (app1 .UnIData (.Case (.Var sVar) [app1 .IData (intLit 1), app1 .IData (intLit 2)]))
    checkUnchanged "multifield_known_list_ctor" eKnownListCtor

    let eConstrCtor := app1 .UnIData
      (.Case (.Constr 0 [intLit 1, intLit 2]) [app1 .IData (intLit 1)])
    checkUnchanged "multifield_constr_ctor" eConstrCtor

  test "negative_non_matching_constructors_and_shadowing" do
    -- Mismatched constructors
    checkUnchanged "unidata_over_bdata"
      (app1 .UnIData (.Case (boolLit true) [app1 .BData (bsLit [1]), dataLit (.I 2)]))
    checkUnchanged "headlist_over_mkpairdata"
      (app1F .HeadList (.Case (boolLit true) [app2 .MkPairData (dataLit (.I 1)) (dataLit (.I 2)), .Error]))
    checkUnchanged "addint_over_idata"
      (app2 .AddInteger (.Case (boolLit true) [app1 .IData (intLit 1), intLit 2]) (intLit 3))
    checkUnchanged "equalsdata_over_valuedata"
      (app2 .EqualsData (.Case (boolLit true) [app1 .ValueData (valLit []), dataLit (.I 1)]) (dataLit (.I 1)))

    -- Shadowed binders in Lam, Fix, Let: constructor arms rely on Γ, so shadowing disables push
    let shadowedLam := Expr.Let [(b, boolLit true, false)]
      (.Lam b (app1 .UnIData (.Case (.Var b) [app1 .IData (intLit 1), app1 .IData (intLit 2)])))
    let shadowedFix := Expr.Let [(b, boolLit true, false)]
      (.Fix b (.Lam y (app1 .UnIData (.Case (.Var b) [app1 .IData (intLit 1), app1 .IData (intLit 2)]))))
    let shadowedLet := Expr.Let [(b, boolLit true, false), (b, intListLit [1, 2], false)]
      (app1 .UnIData (.Case (.Var b) [app1 .IData (intLit 1), app1 .IData (intLit 2)]))
    checkUnchanged "shadowed_lam" shadowedLam
    checkUnchanged "shadowed_fix" shadowedFix
    checkUnchanged "shadowed_let" shadowedLet

  -- ## Fix Preservation & Idempotency Tests

  test "fix_preservation_and_idempotency" do
    let loop := Expr.Fix f <| .Lam p <|
      .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
        (app2 .AddInteger
          (.Case (.Var b) [
            intLit 10,
            intLit 0
          ])
          (intLit 5))
    let opt := pushBuiltinIntoCase loop
    check "fix_outer_lam_preserved"
      (opt matches .Fix _ (.Lam _ (.Let _ (.Case _ [.App _ _, .App _ _]))))
    checkAppTraceAndNative "fix_loop" loop [intLit 0, intLit 1]

    let samples : List Expr := [
      Expr.Lam p <|
        .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
          (app1 .UnIData (.Case (.Var b) [app1 .IData (intLit 10), dataLit (.I 20)])),
      Expr.Lam p <|
        .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
          (app2 .AddInteger (.Case (.Var b) [intLit 10, intLit 20]) (intLit 5)),
      Expr.Lam p <|
        .Let [(b, app2 .EqualsInteger (.Var p) (intLit 0), false)]
          (app2 .SubtractInteger (intLit 100) (.Case (.Var b) [intLit 10, .Error])),
      Expr.Lam sVar <|
        app2 .MultiplyInteger (.Case (.Var sVar) [intLit 2, intLit 3]) (intLit 7),
      loop
    ]
    for (s, i) in samples.zipIdx do
      let once := pushBuiltinIntoCase s
      let twice := pushBuiltinIntoCase once
      checkAlphaEq s!"idempotent_alpha_{i}" twice once
      checkEq s!"idempotent_struct_{i}" (twice == once) true

end Test.MIR.Opt.BuiltinIntoCase
