import Moist.MIR.Optimize.Advanced.Traversal
import Moist.Plutus.Encode

namespace Moist.MIR.Advanced

/-! Bounded folding for a deliberately small builtin subset. Scalar folding
checks literal annotations and the complete force/application protocol, rejects
failures and Trace, and bounds intermediate values. Data construction carries
explicit list element types instead of inferring them from empty payloads.
-/

open Moist.Plutus.Term

def foldableBuiltin : BuiltinFun → Bool
  | .AddInteger | .SubtractInteger | .MultiplyInteger | .DivideInteger
  | .QuotientInteger | .RemainderInteger | .ModInteger | .EqualsInteger
  | .LessThanInteger | .LessThanEqualsInteger | .AppendByteString
  | .ConsByteString | .SliceByteString | .LengthOfByteString | .IndexByteString
  | .EqualsByteString | .LessThanByteString | .LessThanEqualsByteString
  | .AppendString | .EqualsString | .EncodeUtf8 | .DecodeUtf8
  | .IntegerToByteString | .ByteStringToInteger
  | .AndByteString | .OrByteString | .XorByteString | .ComplementByteString
  | .ReadBit | .ReplicateByte | .ShiftByteString | .RotateByteString
  | .CountSetBits | .FindFirstSetBit
  | .SerializeData | .EqualsData
  | .UnIData | .UnBData | .UnListData | .UnMapData | .UnConstrData
  | .FstPair | .SndPair
  | .HeadList | .TailList | .NullList | .DropList => true
  | _ => false

mutual
  def checkSmallData (budget : Nat) : Moist.Plutus.Data → Option Nat
    | .I n =>
      match budget with
      | 0 => none
      | b + 1 => if n.natAbs < 2 ^ 256 then some b else none
    | .B bs =>
      match budget with
      | 0 => none
      | b + 1 => if bs.size <= 1024 then some b else none
    | .List ds =>
      match budget with
      | 0 => none
      | b + 1 => if ds.length <= 256 then checkSmallDataList b ds else none
    | .Map ps =>
      match budget with
      | 0 => none
      | b + 1 => if ps.length <= 256 then checkSmallDataPairs b ps else none
    | .Constr tag ds =>
      match budget with
      | 0 => none
      | b + 1 =>
        if tag.natAbs < 2 ^ 256 && ds.length <= 256 then checkSmallDataList b ds else none

  def checkSmallDataList (budget : Nat) : List Moist.Plutus.Data → Option Nat
    | [] => some budget
    | d :: ds => do
      let b ← checkSmallData budget d
      checkSmallDataList b ds

  def checkSmallDataPairs (budget : Nat) : List (Moist.Plutus.Data × Moist.Plutus.Data) → Option Nat
    | [] => some budget
    | (k, v) :: ps => do
      let b1 ← checkSmallData budget k
      let b2 ← checkSmallData b1 v
      checkSmallDataPairs b2 ps
end

mutual
  def smallScalar : Const → Bool
    | .Integer number => number.natAbs < 2 ^ 256
    | .ByteString bytes => bytes.size <= 1024
    | .String string => string.utf8ByteSize <= 1024
    | .Bool _ | .Unit => true
    | .Data datum =>
      (checkSmallData 1024 datum).isSome &&
      (Moist.Plutus.Encode.encode_program
        (.Program (.Version 1 1 0) (.Constant (.Data datum, .AtomicType .TypeData)))).toByteList.length <= 1024
    | .ConstList elemTy items => items.length <= 256 && smallScalarList elemTy items
    | .Pair (first, second) => smallScalar first && smallScalar second
    | _ => false

  def smallScalarList (elemTy : BuiltinType) : List Const → Bool
    | [] => true
    | item :: rest => constType item == elemTy && smallScalar item && smallScalarList elemTy rest
end

def constantValue : Expr → Option Moist.CEK.CekValue
  | .Lit (constant, annotation) =>
    if smallScalar constant && annotation == constType constant then some (.VCon constant) else none
  | .Builtin builtin =>
    if foldableBuiltin builtin then some (.VBuiltin builtin [] (Moist.CEK.expectedArgs builtin)) else none
  | .Force expression => do
    let .VBuiltin builtin arguments remaining ← constantValue expression | none
    if remaining.head != .argQ then none
    else return .VBuiltin builtin arguments (← remaining.tail)
  | .App function argument => do
    let .VBuiltin builtin arguments remaining ← constantValue function | none
    let value ← constantValue argument
    if remaining.head != .argV then none
    else match remaining.tail with
      | some rest => some (.VBuiltin builtin (value :: arguments) rest)
      | none => do
        -- Fold only when every semantics variant (C and E) yields the same constant.
        let constant ← Moist.CEK.evalBuiltinAgreed builtin (value :: arguments)
        if smallScalar constant then some (.VCon constant) else none
  | _ => none

def foldConstant (expression : Expr) : Expr :=
  if expression.isAtom then expression else
  match constantValue expression with
  | some (.VCon constant) =>
    if smallScalar constant then .Lit (constant, constType constant) else expression
  | _ => expression

def constantFold (expression : Expr) : Expr :=
  rewriteBottomUp foldConstant (exprSize expression) expression

def dataListType : BuiltinType :=
  .TypeOperator (.TypeList (.AtomicType .TypeData))

def pairDataListType : BuiltinType :=
  .TypeOperator (.TypeList pairDataType)

def literalData : Expr → Option Moist.Plutus.Data
  | .Lit (.Data value, .AtomicType .TypeData) => some value
  | _ => none

def literalPairData : Expr → Option (Moist.Plutus.Data × Moist.Plutus.Data)
  | .Lit (.Pair (.Data first, .Data second), annotation) =>
    if annotation == pairDataType then some (first, second) else none
  | _ => none

def literalDataList : Expr → Option (List Moist.Plutus.Data)
  | .Lit (.ConstList elementType values, annotation) =>
    if annotation == dataListType && decide (elementType = .AtomicType .TypeData) then
      values.mapM fun value => match value with
        | .Data datum => some datum
        | _ => none
    else none
  | _ => none

def literalPairDataList : Expr → Option (List (Moist.Plutus.Data × Moist.Plutus.Data))
  | .Lit (.ConstList elementType values, annotation) =>
    if annotation == pairDataListType && decide (elementType = pairDataType) then
      values.mapM fun value => match value with
        | .Pair (.Data first, .Data second) => some (first, second)
        | _ => none
    else none
  | _ => none

def foldedDataConstructor : Expr → Option (Const × BuiltinType)
  | .App (.Builtin .IData) (.Lit (.Integer number, .AtomicType .TypeInteger)) =>
    some (.Data (.I number), .AtomicType .TypeData)
  | .App (.Builtin .BData) (.Lit (.ByteString value, .AtomicType .TypeByteString)) =>
    some (.Data (.B value), .AtomicType .TypeData)
  | .App (.Builtin .MkNilData) (.Lit (.Unit, .AtomicType .TypeUnit)) =>
    some (.ConstList (.AtomicType .TypeData) [], dataListType)
  | .App (.Builtin .MkNilPairData) (.Lit (.Unit, .AtomicType .TypeUnit)) =>
    some (.ConstList pairDataType [], pairDataListType)
  | .App (.App (.Builtin .MkPairData) first) second => do
    let d1 ← literalData first
    let d2 ← literalData second
    return (.pairData (d1, d2), pairDataType)
  | .App (.App (.Force (.Builtin .MkCons)) head) tail =>
    match literalData head, literalDataList tail with
    | some headDatum, some tailData =>
      some (.ConstList (.AtomicType .TypeData) ((headDatum :: tailData).map Const.Data), dataListType)
    | _, _ => do
      let values := (← literalPairData head) :: (← literalPairDataList tail)
      return (.ConstList pairDataType (values.map Const.pairData), pairDataListType)
  | .App (.Builtin .ListData) fields => do
    return (.Data (.List (← literalDataList fields)), .AtomicType .TypeData)
  | .App (.Builtin .MapData) entries => do
    return (.Data (.Map (← literalPairDataList entries)), .AtomicType .TypeData)
  | .App (.App (.Builtin .ConstrData) (.Lit (.Integer tag, .AtomicType .TypeInteger))) fields => do
    if tag < 0 || tag >= 2 ^ 64 then none else
      return (.Data (.Constr tag (← literalDataList fields)), .AtomicType .TypeData)
  | _ => none

def foldDataConstructor (expression : Expr) : Expr :=
  match foldedDataConstructor expression with
  | some literal =>
    if (Moist.Plutus.Encode.encode_program
        (.Program (.Version 1 1 0) (.Constant literal))).toByteList.length <= 1024 then
      .Lit literal
    else expression
  | none => expression

def foldDataConstructors (expression : Expr) : Expr :=
  rewriteBottomUp foldDataConstructor (exprSize expression) expression

end Moist.MIR.Advanced
