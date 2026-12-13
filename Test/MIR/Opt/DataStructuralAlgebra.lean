import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.DataStructuralAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.DataStructuralAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.DataStructuralAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def dVar : VarId := ⟨10, .source, "d"⟩
private def dVar2 : VarId := ⟨11, .source, "d2"⟩
private def fsVar1 : VarId := ⟨12, .source, "fs1"⟩
private def fsVar2 : VarId := ⟨13, .source, "fs2"⟩
private def ysVar : VarId := ⟨14, .source, "ys"⟩
private def psVar : VarId := ⟨15, .source, "ps"⟩
private def uVar : VarId := ⟨16, .source, "u"⟩
private def hVar : VarId := ⟨17, .source, "h"⟩
private def tVar : VarId := ⟨18, .source, "t"⟩
private def bsVar : VarId := ⟨19, .source, "bs"⟩
private def kVar1 : VarId := ⟨20, .source, "k1"⟩
private def kVar2 : VarId := ⟨21, .source, "k2"⟩

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def dataListLit (items : List Moist.Plutus.Data) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeData) (items.map Const.Data),
    .TypeOperator (.TypeList (.AtomicType .TypeData)))

private def pairDataListLit (items : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))
      (items.map fun (l, r) => Const.Pair (.Data l, .Data r)),
    .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))

private def dataPairLit (l r : Moist.Plutus.Data) : Expr :=
  .Lit (.Pair (.Data l, .Data r),
    .TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))

private def app1 (builtin : BuiltinFun) (arg : Expr) : Expr :=
  .App (.Builtin builtin) arg

private def app2 (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def app3 (builtin : BuiltinFun) (a1 a2 a3 : Expr) : Expr :=
  .App (.App (.App (.Builtin builtin) a1) a2) a3

private def nullListE (e : Expr) : Expr :=
  .App (.Force (.Builtin .NullList)) e

private def mkConsE (h t : Expr) : Expr :=
  .App (.App (.Force (.Builtin .MkCons)) h) t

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

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  let optimized := simplifyDataStructural original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyDataStructural fn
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

private def checkIdempotent (label : String) (e : Expr) : IO Unit := do
  let once := simplifyDataStructural e
  let twice := simplifyDataStructural once
  checkAlphaEq s!"{label}/idempotent" twice once

private def positiveCases : List (String × Expr × Expr) :=
  [ -- Rule 1: EqualsData (ConstrData k fs1) (ConstrData k fs2) -> EqualsData (ListData fs1) (ListData fs2)
    ("Rule1 ConstrData equal tag 0 with UnListData",
      .Lam dVar (.Lam dVar2
        (.Let [(fsVar1, app1 .UnListData (.Var dVar), false),
               (fsVar2, app1 .UnListData (.Var dVar2), false)]
          (app2 .EqualsData
            (app2 .ConstrData (intLit 0) (.Var fsVar1))
            (app2 .ConstrData (intLit 0) (.Var fsVar2))))),
      .Lam dVar (.Lam dVar2
        (.Let [(fsVar1, app1 .UnListData (.Var dVar), false),
               (fsVar2, app1 .UnListData (.Var dVar2), false)]
          (app2 .EqualsData (app1 .ListData (.Var fsVar1)) (app1 .ListData (.Var fsVar2)))))),
    ("Rule1 ConstrData equal max word64 tag with literals",
      app2 .EqualsData
        (app2 .ConstrData (intLit ((2 ^ 64 : Nat) - 1)) (dataListLit [.I 1, .I 2]))
        (app2 .ConstrData (intLit ((2 ^ 64 : Nat) - 1)) (dataListLit [.I 1, .I 2])),
      app2 .EqualsData
        (app1 .ListData (dataListLit [.I 1, .I 2]))
        (app1 .ListData (dataListLit [.I 1, .I 2]))),
    ("Rule1 feeds Rule4 in single pass",
      app2 .EqualsData
        (app2 .ConstrData (intLit 3) (mkConsE (dataLit (.I 7)) (dataListLit [])))
        (app2 .ConstrData (intLit 3) (app1 .MkNilData unitLit)),
      boolLit false),
    ("Rule1 feeds Rule5 in single pass",
      .Lam dVar
        (.Let [(ysVar, app1 .UnListData (.Var dVar), false)]
          (app2 .EqualsData
            (app2 .ConstrData (intLit 2) (app1 .MkNilData unitLit))
            (app2 .ConstrData (intLit 2) (.Var ysVar)))),
      .Lam dVar
        (.Let [(ysVar, app1 .UnListData (.Var dVar), false)]
          (nullListE (.Var ysVar)))),

    -- Rule 2: EqualsData (ConstrData k fs) (Lit (Data (Constr k []))) <-> NullList fs
    ("Rule2 ConstrData vs literal Constr [] forward",
      .Lam dVar
        (.Let [(fsVar1, app1 .UnListData (.Var dVar), false)]
          (app2 .EqualsData
            (app2 .ConstrData (intLit 5) (.Var fsVar1))
            (dataLit (.Constr 5 [])))),
      .Lam dVar
        (.Let [(fsVar1, app1 .UnListData (.Var dVar), false)]
          (nullListE (.Var fsVar1)))),
    ("Rule2 ConstrData vs literal Constr [] symmetric",
      .Lam dVar
        (.Let [(fsVar1, app1 .UnListData (.Var dVar), false)]
          (app2 .EqualsData
            (dataLit (.Constr ((2 ^ 64 : Nat) - 1) []))
            (app2 .ConstrData (intLit ((2 ^ 64 : Nat) - 1)) (.Var fsVar1)))),
      .Lam dVar
        (.Let [(fsVar1, app1 .UnListData (.Var dVar), false)]
          (nullListE (.Var fsVar1)))),

    -- Rule 3: EqualsData (ConstrData k1 (MkNilData u1)) (ConstrData k2 (MkNilData u2)) -> EqualsInteger k1 k2
    ("Rule3 literals and var unit",
      .Let [(uVar, unitLit, false)]
        (app2 .EqualsData
          (app2 .ConstrData (intLit 0) (app1 .MkNilData (.Var uVar)))
          (app2 .ConstrData (intLit ((2 ^ 64 : Nat) - 1)) (app1 .MkNilData unitLit))),
      .Let [(uVar, unitLit, false)]
        (app2 .EqualsInteger (intLit 0) (intLit ((2 ^ 64 : Nat) - 1)))),
    ("Rule3 universalBoundedByteString LengthOfByteString & CountSetBits",
      .Lam n (.Lam c
        (.Let [(a, app1 .EncodeUtf8 (strLit "hello"), false),
               (b, app2 .ReplicateByte (.Var n) (intLit 0x41), false),
               (x, app3 .AndByteString (boolLit false) (.Var a) (.Var b), false),
               (y, app1 .ComplementByteString (app3 .OrByteString (boolLit true) (.Var b) (bsLit [1, 2])), false),
               (z, .Case (.Var c) [app3 .XorByteString (boolLit false) (.Var x) (.Var y), bsLit [3]], false),
               (kVar1, app1 .LengthOfByteString (.Var z), false),
               (kVar2, app1 .CountSetBits (.Var x), false)]
          (app2 .EqualsData
            (app2 .ConstrData (.Var kVar1) (app1 .MkNilData unitLit))
            (app2 .ConstrData (.Var kVar2) (app1 .MkNilData unitLit))))),
      .Lam n (.Lam c
        (.Let [(a, app1 .EncodeUtf8 (strLit "hello"), false),
               (b, app2 .ReplicateByte (.Var n) (intLit 0x41), false),
               (x, app3 .AndByteString (boolLit false) (.Var a) (.Var b), false),
               (y, app1 .ComplementByteString (app3 .OrByteString (boolLit true) (.Var b) (bsLit [1, 2])), false),
               (z, .Case (.Var c) [app3 .XorByteString (boolLit false) (.Var x) (.Var y), bsLit [3]], false),
               (kVar1, app1 .LengthOfByteString (.Var z), false),
               (kVar2, app1 .CountSetBits (.Var x), false)]
          (app2 .EqualsInteger (.Var kVar1) (.Var kVar2))))),
    ("Rule3 IndexByteString and Case of nonNegBoundedInt64",
      .Lam dVar (.Lam c
        (.Let [(kVar1, app2 .IndexByteString (app1 .UnBData (.Var dVar)) (intLit 0), false),
               (kVar2, .Case (.Var c) [intLit 1, intLit 2], false)]
          (app2 .EqualsData
            (app2 .ConstrData (.Var kVar1) (app1 .MkNilData unitLit))
            (app2 .ConstrData (.Var kVar2) (app1 .MkNilData unitLit))))),
      .Lam dVar (.Lam c
        (.Let [(kVar1, app2 .IndexByteString (app1 .UnBData (.Var dVar)) (intLit 0), false),
               (kVar2, .Case (.Var c) [intLit 1, intLit 2], false)]
          (app2 .EqualsInteger (.Var kVar1) (.Var kVar2))))),

    -- Rule 4: ListData (MkCons h1 t1) vs ListData (MkNilData u), and MapData (MkCons ...) vs MapData (MkNilPairData u)
    ("Rule4 ListData MkCons vs MkNilData forward",
      .Let [(hVar, dataLit (.I 42), false),
            (tVar, dataListLit [.I 99], false),
            (uVar, unitLit, false)]
        (app2 .EqualsData
          (app1 .ListData (mkConsE (.Var hVar) (.Var tVar)))
          (app1 .ListData (app1 .MkNilData (.Var uVar)))),
      .Let [(hVar, dataLit (.I 42), false),
            (tVar, dataListLit [.I 99], false),
            (uVar, unitLit, false)]
        (boolLit false)),
    ("Rule4 ListData MkCons vs MkNilData symmetric",
      .Let [(hVar, dataLit (.B ⟨#[1, 2]⟩), false),
            (tVar, dataListLit [], false)]
        (app2 .EqualsData
          (app1 .ListData (app1 .MkNilData unitLit))
          (app1 .ListData (mkConsE (.Var hVar) (.Var tVar)))),
      .Let [(hVar, dataLit (.B ⟨#[1, 2]⟩), false),
            (tVar, dataListLit [], false)]
        (boolLit false)),
    ("Rule4 MapData MkCons vs MkNilPairData forward",
      .Let [(hVar, dataPairLit (.I 1) (.I 2), false),
            (tVar, pairDataListLit [(.I 3, .I 4)], false),
            (uVar, unitLit, false)]
        (app2 .EqualsData
          (app1 .MapData (mkConsE (.Var hVar) (.Var tVar)))
          (app1 .MapData (app1 .MkNilPairData (.Var uVar)))),
      .Let [(hVar, dataPairLit (.I 1) (.I 2), false),
            (tVar, pairDataListLit [(.I 3, .I 4)], false),
            (uVar, unitLit, false)]
        (boolLit false)),
    ("Rule4 MapData MkCons vs MkNilPairData symmetric",
      .Let [(hVar, dataPairLit (.I 1) (.B ⟨#[5]⟩), false),
            (tVar, pairDataListLit [], false)]
        (app2 .EqualsData
          (app1 .MapData (app1 .MkNilPairData unitLit))
          (app1 .MapData (mkConsE (.Var hVar) (.Var tVar)))),
      .Let [(hVar, dataPairLit (.I 1) (.B ⟨#[5]⟩), false),
            (tVar, pairDataListLit [], false)]
        (boolLit false)),

    -- Rule 5: ListData (MkNilData u) vs ListData ys, and MapData (MkNilPairData u) vs MapData ps
    ("Rule5 ListData MkNilData vs ys forward",
      .Lam dVar
        (.Let [(ysVar, app1 .UnListData (.Var dVar), false)]
          (app2 .EqualsData
            (app1 .ListData (app1 .MkNilData unitLit))
            (app1 .ListData (.Var ysVar)))),
      .Lam dVar
        (.Let [(ysVar, app1 .UnListData (.Var dVar), false)]
          (nullListE (.Var ysVar)))),
    ("Rule5 ListData ys vs MkNilData symmetric",
      .Lam dVar
        (.Let [(ysVar, app1 .UnListData (.Var dVar), false)]
          (app2 .EqualsData
            (app1 .ListData (.Var ysVar))
            (app1 .ListData (app1 .MkNilData unitLit)))),
      .Lam dVar
        (.Let [(ysVar, app1 .UnListData (.Var dVar), false)]
          (nullListE (.Var ysVar)))),
    ("Rule5 MapData MkNilPairData vs ps forward",
      .Lam dVar
        (.Let [(psVar, app1 .UnMapData (.Var dVar), false)]
          (app2 .EqualsData
            (app1 .MapData (app1 .MkNilPairData unitLit))
            (app1 .MapData (.Var psVar)))),
      .Lam dVar
        (.Let [(psVar, app1 .UnMapData (.Var dVar), false)]
          (nullListE (.Var psVar)))),
    ("Rule5 MapData ps vs MkNilPairData symmetric",
      .Lam dVar
        (.Let [(psVar, app1 .UnMapData (.Var dVar), false)]
          (app2 .EqualsData
            (app1 .MapData (.Var psVar))
            (app1 .MapData (app1 .MkNilPairData unitLit)))),
      .Lam dVar
        (.Let [(psVar, app1 .UnMapData (.Var dVar), false)]
          (nullListE (.Var psVar)))),

    -- Rule 6: Mismatched Data destructor-over-constructor error folding (pure literal / Var)
    ("Rule6 UnIData on B lit -> Error",
      app1 .UnIData (dataLit (.B ⟨#[1, 2]⟩)),
      .Error),
    ("Rule6 UnBData on Var IData -> Error",
      .Let [(dVar, app1 .IData (intLit 7), false)]
        (app1 .UnBData (.Var dVar)),
      .Let [(dVar, app1 .IData (intLit 7), false)]
        .Error),
    ("Rule6 UnListData on Var ConstrData -> Error",
      .Let [(dVar, app2 .ConstrData (intLit 0) (dataListLit []), false)]
        (app1 .UnListData (.Var dVar)),
      .Let [(dVar, app2 .ConstrData (intLit 0) (dataListLit []), false)]
        .Error),
    ("Rule6 UnMapData on Var ListData -> Error",
      .Let [(dVar, app1 .ListData (dataListLit []), false)]
        (app1 .UnMapData (.Var dVar)),
      .Let [(dVar, app1 .ListData (dataListLit []), false)]
        .Error),
    ("Rule6 UnConstrData on Var MapData -> Error",
      .Let [(dVar, app1 .MapData (pairDataListLit []), false)]
        (app1 .UnConstrData (.Var dVar)),
      .Let [(dVar, app1 .MapData (pairDataListLit []), false)]
        .Error) ]

private def negativeCases : List (String × Expr) :=
  [ -- Rule 1 & 2 negatives: mismatched tags, negative tag, overflow tag, non-empty Constr lit, unknown fs
    ("Rule1 mismatched ConstrData tags",
      app2 .EqualsData
        (app2 .ConstrData (intLit 0) (dataListLit []))
        (app2 .ConstrData (intLit 1) (dataListLit []))),
    ("Rule1 negative ConstrData tag",
      app2 .EqualsData
        (app2 .ConstrData (intLit (-1)) (dataListLit []))
        (app2 .ConstrData (intLit (-1)) (dataListLit []))),
    ("Rule1 overflow 2^64 ConstrData tag",
      app2 .EqualsData
        (app2 .ConstrData (intLit (2 ^ 64 : Nat)) (dataListLit []))
        (app2 .ConstrData (intLit (2 ^ 64 : Nat)) (dataListLit []))),
    ("Rule1 unknown fs1",
      .Lam fsVar1
        (app2 .EqualsData
          (app2 .ConstrData (intLit 0) (.Var fsVar1))
          (app2 .ConstrData (intLit 0) (dataListLit [])))),
    ("Rule2 mismatched tag vs Constr lit",
      app2 .EqualsData
        (app2 .ConstrData (intLit 0) (dataListLit []))
        (dataLit (.Constr 1 []))),
    ("Rule2 non-empty Constr lit",
      app2 .EqualsData
        (app2 .ConstrData (intLit 0) (dataListLit []))
        (dataLit (.Constr 0 [.I 1]))),
    ("Rule2 negative tag",
      app2 .EqualsData
        (app2 .ConstrData (intLit (-1)) (dataListLit []))
        (dataLit (.Constr (-1) []))),

    -- Rule 3 negatives: SliceByteString, Opaque.hash, UnBData in nonNegBoundedInt64, negative/overflow int, impure u
    ("Rule3 SliceByteString excluded from universalBoundedByteString",
      .Lam dVar
        (app2 .EqualsData
          (app2 .ConstrData
            (app1 .LengthOfByteString (app3 .SliceByteString (intLit 0) (intLit 4) (app1 .UnBData (.Var dVar))))
            (app1 .MkNilData unitLit))
          (app2 .ConstrData (intLit 4) (app1 .MkNilData unitLit)))),
    ("Rule3 Opaque.hash Sha2_256 excluded from universalBoundedByteString",
      .Lam dVar
        (app2 .EqualsData
          (app2 .ConstrData
            (app1 .LengthOfByteString (app1 .Sha2_256 (app1 .UnBData (.Var dVar))))
            (app1 .MkNilData unitLit))
          (app2 .ConstrData (intLit 32) (app1 .MkNilData unitLit)))),
    ("Rule3 Opaque.hash Blake2b_256 excluded from universalBoundedByteString",
      .Lam dVar
        (app2 .EqualsData
          (app2 .ConstrData
            (app1 .CountSetBits (app1 .Blake2b_256 (app1 .UnBData (.Var dVar))))
            (app1 .MkNilData unitLit))
          (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit)))),
    ("Rule3 UnBData excluded from universalBoundedByteString",
      .Lam dVar
        (app2 .EqualsData
          (app2 .ConstrData
            (app1 .LengthOfByteString (app1 .UnBData (.Var dVar)))
            (app1 .MkNilData unitLit))
          (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit)))),
    ("Rule3 negative literal k1",
      app2 .EqualsData
        (app2 .ConstrData (intLit (-1)) (app1 .MkNilData unitLit))
        (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit))),
    ("Rule3 overflow 2^64 literal k2",
      app2 .EqualsData
        (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit))
        (app2 .ConstrData (intLit (2 ^ 64 : Nat)) (app1 .MkNilData unitLit))),
    ("Rule3 oversized >65536 ByteString literal",
      app2 .EqualsData
        (app2 .ConstrData
          (app1 .LengthOfByteString (bsLit (List.replicate 65537 0x41)))
          (app1 .MkNilData unitLit))
        (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit))),
    ("Rule3 tracing u1",
      app2 .EqualsData
        (app2 .ConstrData (intLit 0) (app1 .MkNilData (traced "u1" unitLit)))
        (app2 .ConstrData (intLit 1) (app1 .MkNilData unitLit))),
    ("Rule3 unknown u2",
      .Lam uVar
        (app2 .EqualsData
          (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit))
          (app2 .ConstrData (intLit 1) (app1 .MkNilData (.Var uVar))))),

    -- Rule 4 negatives: ListData vs MapData MkCons mismatch, impure/tracing h1/t1/u
    ("Rule4 ListData with DataPair/PairDataList MkCons mismatch",
      .Let [(hVar, dataPairLit (.I 1) (.I 2), false),
            (tVar, pairDataListLit [], false)]
        (app2 .EqualsData
          (app1 .ListData (mkConsE (.Var hVar) (.Var tVar)))
          (app1 .ListData (app1 .MkNilData unitLit)))),
    ("Rule4 MapData with Data/DataList MkCons mismatch",
      .Let [(hVar, dataLit (.I 1), false),
            (tVar, dataListLit [], false)]
        (app2 .EqualsData
          (app1 .MapData (mkConsE (.Var hVar) (.Var tVar)))
          (app1 .MapData (app1 .MkNilPairData unitLit)))),
    ("Rule4 ListData with Data head and PairDataList tail mismatch",
      .Let [(hVar, dataLit (.I 1), false),
            (tVar, pairDataListLit [], false)]
        (app2 .EqualsData
          (app1 .ListData (mkConsE (.Var hVar) (.Var tVar)))
          (app1 .ListData (app1 .MkNilData unitLit)))),
    ("Rule4 ListData with tracing h1",
      app2 .EqualsData
        (app1 .ListData (mkConsE (traced "h1" (dataLit (.I 1))) (dataListLit [])))
        (app1 .ListData (app1 .MkNilData unitLit))),
    ("Rule4 ListData with tracing u",
      .Let [(hVar, dataLit (.I 1), false),
            (tVar, dataListLit [], false)]
        (app2 .EqualsData
          (app1 .ListData (mkConsE (.Var hVar) (.Var tVar)))
          (app1 .ListData (app1 .MkNilData (traced "u" unitLit))))),
    ("Rule4 MapData with tracing u",
      .Let [(hVar, dataPairLit (.I 1) (.I 2), false),
            (tVar, pairDataListLit [], false)]
        (app2 .EqualsData
          (app1 .MapData (mkConsE (.Var hVar) (.Var tVar)))
          (app1 .MapData (app1 .MkNilPairData (traced "u" unitLit))))),

    -- Rule 5 negatives: tracing u, mismatched ListData vs MapData, unknown ys
    ("Rule5 ListData tracing u",
      app2 .EqualsData
        (app1 .ListData (app1 .MkNilData (traced "u" unitLit)))
        (app1 .ListData (dataListLit []))),
    ("Rule5 MapData unknown ps",
      .Lam psVar
        (app2 .EqualsData
          (app1 .MapData (app1 .MkNilPairData unitLit))
          (app1 .MapData (.Var psVar)))),

    -- Rule 6 negatives: matching constructors, negative/overflow ConstrData tag, unknown d
    ("Rule6 matching UnIData (IData 1)",
      app1 .UnIData (app1 .IData (intLit 1))),
    ("Rule6 matching UnBData (BData #01)",
      app1 .UnBData (app1 .BData (bsLit [1]))),
    ("Rule6 matching UnListData (ListData [])",
      app1 .UnListData (app1 .ListData (dataListLit []))),
    ("Rule6 matching UnMapData (MapData [])",
      app1 .UnMapData (app1 .MapData (pairDataListLit []))),
    ("Rule6 matching UnConstrData (ConstrData 0 [])",
      app1 .UnConstrData (app2 .ConstrData (intLit 0) (dataListLit []))),
    ("Rule6 UnIData on negative ConstrData (-1) []",
      app1 .UnIData (app2 .ConstrData (intLit (-1)) (dataListLit []))),
    ("Rule6 UnIData on overflow ConstrData 2^64 []",
      app1 .UnIData (app2 .ConstrData (intLit (2 ^ 64 : Nat)) (dataListLit []))),
    ("Rule6 UnIData on unknown var",
      .Lam dVar (app1 .UnIData (.Var dVar))) ]

def tests : TestTree := suite "data-structural-algebra" do
  test "positive_ast_rewrites" do
    for (label, input, expected) in positiveCases do
      checkAlphaEq s!"pos {label}" (simplifyDataStructural input) expected

    -- Rule 6 with impure/tracing operand retains evaluation via Let
    let tracedMismatch := app1 .UnIData (app1 .BData (traced "bad-bdata" (bsLit [1, 2])))
    let optTracedMismatch := simplifyDataStructural tracedMismatch
    check "Rule6 impure BData retains Let before Error"
      (optTracedMismatch matches .Let [(_, _, false)] .Error)

  test "negative_guards" do
    for (label, expr) in negativeCases do
      checkAlphaEq s!"neg {label}" (simplifyDataStructural expr) expr
    -- Non-total tail t1 blocks Rule 4 (must NOT fold to Bool false; only Rule 5 nullList preserves eval)
    let r4Impure := Expr.Lam dVar
      (app2 .EqualsData
        (app1 .ListData (mkConsE (dataLit (.I 1)) (app1 .UnListData (.Var dVar))))
        (app1 .ListData (app1 .MkNilData unitLit)))
    let r4ImpureExpected := Expr.Lam dVar
      (nullListE (mkConsE (dataLit (.I 1)) (app1 .UnListData (.Var dVar))))
    checkAlphaEq "neg Rule4 non-total t1 must not fold to false" (simplifyDataStructural r4Impure) r4ImpureExpected
    -- Same-tag ConstrData with tracing MkNilData u1 blocks Rule 3 (only Rule 1+Rule 5 preserves eval)
    let r3SameTagTracing := app2 .EqualsData
      (app2 .ConstrData (intLit 0) (app1 .MkNilData (traced "u1" unitLit)))
      (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit))
    let r3SameTagExpected := nullListE (app1 .MkNilData (traced "u1" unitLit))
    checkAlphaEq "neg Rule3 same-tag tracing u1 preserves eval via nullList" (simplifyDataStructural r3SameTagTracing) r3SameTagExpected

  test "shadowed_binders_and_fix_preservation" do
    -- Outer fsVar1 is knownDataList, inner Lam shadows fsVar1 with unknown
    let shadowLamRule2 := Expr.Let [(fsVar1, dataListLit [.I 1], false)]
      (.Lam fsVar1 (app2 .EqualsData (app2 .ConstrData (intLit 0) (.Var fsVar1)) (dataLit (.Constr 0 []))))
    checkAlphaEq "shadowed lam fsVar1 preserved"
      (simplifyDataStructural shadowLamRule2) shadowLamRule2

    -- Outer kVar1 is nonNegBoundedInt64, inner Let shadows kVar1 with -1
    let shadowLetRule3 := Expr.Let
      [(kVar1, intLit 5, false), (kVar1, intLit (-1), false)]
      (app2 .EqualsData
        (app2 .ConstrData (.Var kVar1) (app1 .MkNilData unitLit))
        (app2 .ConstrData (intLit 5) (app1 .MkNilData unitLit)))
    checkAlphaEq "shadowed let kVar1 negative preserved"
      (simplifyDataStructural shadowLetRule3) shadowLetRule3
    checkTraceAndNative "shadowed let kVar1 parity" shadowLetRule3

    -- Outer dVar is Data.I 1, inner Lam shadows dVar with unknown
    let shadowLamRule6 := Expr.Let [(dVar, dataLit (.I 1), false)]
      (.Lam dVar (app1 .UnBData (.Var dVar)))
    checkAlphaEq "shadowed lam dVar in Rule 6 preserved"
      (simplifyDataStructural shadowLamRule6) shadowLamRule6

    -- Outer dVar is Data.I 1, inner Fix shadows dVar
    let shadowFixRule6 := Expr.Let [(dVar, dataLit (.I 1), false)]
      (.Fix dVar (.Lam x (app1 .UnBData (.Var dVar))))
    checkAlphaEq "shadowed fix dVar in Rule 6 preserved"
      (simplifyDataStructural shadowFixRule6) shadowFixRule6

    -- Fix retains outer Lam and simplifies inside body
    let fixExpr := Expr.Fix f (.Lam n
      (.Case (app2 .EqualsInteger (.Var n) (intLit 0))
        [ app2 .AddInteger
            (.Case (app2 .EqualsData
              (app2 .ConstrData (intLit 1) (app1 .MkNilData unitLit))
              (app2 .ConstrData (.Var n) (app1 .MkNilData unitLit)))
              [intLit 10, intLit 20])
            (.App (.Var f) (app2 .SubtractInteger (.Var n) (intLit 1)))
        , intLit 0 ]))
    let optFix := simplifyDataStructural fixExpr
    check "fix retains outer Lam" (optFix matches .Fix _ (.Lam _ _))
    checkIdempotent "fixExpr" fixExpr
    checkTraceAndNative "fixExpr closed application" (.App fixExpr (intLit 3))

  test "idempotency" do
    for (label, input, _) in positiveCases do
      checkIdempotent s!"pos {label}" input
    for (label, expr) in negativeCases do
      checkIdempotent s!"neg {label}" expr
    checkIdempotent "rule6 traced mismatch"
      (app1 .UnIData (app1 .BData (traced "idem-r6" (bsLit [9]))))

  test "trace_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("Rule1 ConstrData equal tags traced",
          app2 .EqualsData
            (app2 .ConstrData (intLit 4) (app1 .UnListData (traced "r1-a" (dataLit (.List [.I 1, .I 2])))))
            (app2 .ConstrData (intLit 4) (app1 .UnListData (traced "r1-b" (dataLit (.List [.I 1, .I 2]))))))
      , ("Rule1 ConstrData unequal fields traced",
          app2 .EqualsData
            (app2 .ConstrData (intLit 4) (app1 .UnListData (traced "r1-c" (dataLit (.List [.I 1])))))
            (app2 .ConstrData (intLit 4) (app1 .UnListData (traced "r1-d" (dataLit (.List [.I 2]))))))
      , ("Rule1+4 ConstrData MkCons vs MkNilData",
          app2 .EqualsData
            (app2 .ConstrData (intLit 2) (mkConsE (dataLit (.I 7)) (dataListLit [])))
            (app2 .ConstrData (intLit 2) (app1 .MkNilData unitLit)))
      , ("Rule2 ConstrData vs literal forward traced",
          app2 .EqualsData
            (app2 .ConstrData (intLit 1) (app1 .UnListData (traced "r2-f" (dataLit (.List [])))))
            (dataLit (.Constr 1 [])))
      , ("Rule2 ConstrData vs literal symmetric non-empty traced",
          app2 .EqualsData
            (dataLit (.Constr 1 []))
            (app2 .ConstrData (intLit 1) (app1 .UnListData (traced "r2-s" (dataLit (.List [.I 9]))))))
      , ("Rule3 ConstrData empty traced ints",
          app2 .EqualsData
            (app2 .ConstrData
              (app1 .LengthOfByteString (app1 .EncodeUtf8 (traced "r3-a" (strLit "abc"))))
              (app1 .MkNilData unitLit))
            (app2 .ConstrData
              (app1 .CountSetBits (traced "r3-b" (bsLit [0x07])))
              (app1 .MkNilData unitLit)))
      , ("Rule3 ConstrData empty indexByteString equal",
          app2 .EqualsData
            (app2 .ConstrData (app2 .IndexByteString (bsLit [0x0A, 0x0B]) (intLit 1)) (app1 .MkNilData unitLit))
            (app2 .ConstrData (intLit 11) (app1 .MkNilData unitLit)))
      , ("Rule3 negative tag fails identically",
          app2 .EqualsData
            (app2 .ConstrData (intLit (-1)) (app1 .MkNilData unitLit))
            (app2 .ConstrData (intLit 0) (app1 .MkNilData unitLit)))
      , ("Rule4 ListData MkCons vs MkNilData",
          app2 .EqualsData
            (app1 .ListData (mkConsE (dataLit (.I 1)) (dataListLit [.I 2])))
            (app1 .ListData (app1 .MkNilData unitLit)))
      , ("Rule4 MapData MkNilPairData vs MkCons",
          app2 .EqualsData
            (app1 .MapData (app1 .MkNilPairData unitLit))
            (app1 .MapData (mkConsE (dataPairLit (.I 1) (.I 2)) (pairDataListLit []))))
      , ("Rule4 negative ListData MkCons DataPair fails identically",
          .Let [(hVar, dataPairLit (.I 1) (.I 2), false), (tVar, pairDataListLit [], false)]
            (app2 .EqualsData
              (app1 .ListData (mkConsE (.Var hVar) (.Var tVar)))
              (app1 .ListData (app1 .MkNilData unitLit))))
      , ("Rule5 ListData MkNilData vs traced ys",
          app2 .EqualsData
            (app1 .ListData (app1 .MkNilData unitLit))
            (app1 .ListData (app1 .UnListData (traced "r5-l" (dataLit (.List [.I 1]))))))
      , ("Rule5 MapData traced ps vs MkNilPairData",
          app2 .EqualsData
            (app1 .MapData (app1 .UnMapData (traced "r5-m" (dataLit (.Map [])))))
            (app1 .MapData (app1 .MkNilPairData unitLit)))
      , ("Rule6 UnIData on B lit fails",
          app1 .UnIData (dataLit (.B ⟨#[1]⟩)))
      , ("Rule6 UnBData on traced IData preserves trace then fails",
          app1 .UnBData (app1 .IData (traced "r6-i" (intLit 42))))
      , ("Rule6 UnListData on traced ConstrData preserves trace then fails",
          app1 .UnListData (app2 .ConstrData (intLit 0) (app1 .UnListData (traced "r6-c" (dataLit (.List []))))))
      , ("Rule6 UnMapData on ListData fails",
          app1 .UnMapData (app1 .ListData (dataListLit [.I 1])))
      , ("Rule6 UnConstrData on MapData fails",
          app1 .UnConstrData (app1 .MapData (pairDataListLit [(.I 1, .I 2)]))) ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    let openDataFn := Expr.Lam dVar
      (.Constr 0
        [ app2 .EqualsData (app2 .ConstrData (intLit 0) (app1 .UnListData (.Var dVar))) (dataLit (.Constr 0 []))
        , app2 .EqualsData
            (app1 .ListData (app1 .MkNilData unitLit))
            (app1 .ListData (app1 .UnListData (.Var dVar))) ])
    checkAppTraceAndNative "open_list_data" openDataFn
      [ dataLit (.List [])
      , dataLit (.List [.I 1])
      , dataLit (.I 99) ]

end Test.MIR.Opt.DataStructuralAlgebra
