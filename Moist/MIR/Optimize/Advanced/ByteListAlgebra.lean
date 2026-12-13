import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced.ByteListAlgebra

open Moist.Plutus.Term

/-! # Pass 16: ByteString & Builtin-List Algebraic Simplifications (`byteListAlgebra`)

Simplifies algebraic identities on ByteStrings and builtin lists under
dominating shape facts, preserving evaluation order, errors, divergence, traces,
and Variant E bounds (`cByteStringOk`, `int64Ok`, `word8Ok`, `cIntegerOk`):

1. `shiftByteString bs 0 ⟶ bs` when `knownByteString 64 Γ bs`.
2. `rotateByteString bs 0 ⟶ bs` when `knownByteString 64 Γ bs`.
3. `sliceByteString start len bs ⟶ #""` when `int64Ok start`, `int64Ok len && len ≤ 0`,
   and `boundedByteString 64 Γ bs` (retaining `bs` evaluation unless total and trace-free).
4. `lengthOfByteString (replicateByte n b) ⟶ n` when `0 ≤ n ≤ 8192` and `word8Ok b`.
5. `lengthOfByteString (consByteString w bs) ⟶ addInteger 1 (lengthOfByteString bs)`
   when `word8Ok w` and `boundedByteString 64 Γ bs`.
6. `lengthOfByteString (appendByteString a b) ⟶ addInteger (lengthOfByteString a) (lengthOfByteString b)`
   when `boundedByteString 64 Γ a && boundedByteString 64 Γ b`.
7. `dropList n xs ⟶ xs` when `n ≤ 0` (literal integer) and `knownList 64 Γ xs`.
8. `headList (mkCons h t)`, `tailList (mkCons h t)`, `nullList (mkCons h t)` when
   `mkCons` type compatibility is guaranteed (`Data` + `DataList`, or `Pair Data Data` +
   `PairDataList`), preserving `h`-then-`t` evaluation order and traces.
-/

mutual
  /-- Conservative semantic trace-freedom check: accepts pure expressions and
      saturated builtin applications other than `Trace` whose subexpressions are
      also trace-free, while rejecting unknown `App`/`Force`/`Fix` nodes. -/
  def semanticTraceFree : Expr → Bool
    | .Error | .Var _ | .Lit _ | .Builtin _ | .Lam _ _ | .Delay _ => true
    | .Fix _ _ => false
    | .Constr _ fields => semanticTraceFreeList fields
    | .Force (.Delay body) => semanticTraceFree body
    | .Force body => isForceable body && semanticTraceFree body
    | .Case scrutinee alternatives =>
      semanticTraceFree scrutinee && semanticTraceFreeList alternatives
    | .Let bindings body =>
      semanticTraceFreeBinds bindings && semanticTraceFree body
    | .App function argument =>
      match builtinProtocolAfterSuccess function with
      | some (builtin, remaining) =>
        builtin != .Trace && remaining.head == .argV &&
          semanticTraceFree function && semanticTraceFree argument
      | none => false
  termination_by e => sizeOf e

  def semanticTraceFreeList : List Expr → Bool
    | [] => true
    | e :: rest => semanticTraceFree e && semanticTraceFreeList rest
  termination_by es => sizeOf es

  def semanticTraceFreeBinds : List (VarId × Expr × Bool) → Bool
    | [] => true
    | (_, rhs, _) :: rest => semanticTraceFree rhs && semanticTraceFreeBinds rest
  termination_by bs => sizeOf bs
end

abbrev knownInteger := Moist.MIR.Advanced.knownInteger
abbrev totalExpr := Moist.MIR.Advanced.totalWithFacts

/-- Builtins whose successful result is always a `ByteString`. -/
def byteStringBuiltin : BuiltinFun → Bool
  | .AppendByteString | .SliceByteString | .ConsByteString | .EncodeUtf8
  | .UnBData | .SerializeData | .IntegerToByteString
  | .AndByteString | .OrByteString | .XorByteString | .ComplementByteString
  | .WriteBits | .ReplicateByte | .ShiftByteString | .RotateByteString
  | .Sha2_256 | .Sha3_256 | .Blake2b_224 | .Blake2b_256 | .Keccak_256 | .Ripemd_160
  | .Bls12_381_G1_compress | .Bls12_381_G2_compress => true
  | _ => false

/-- Values known to evaluate (when halting) to a `ByteString` constant. -/
def knownByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString _, _) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownByteString fuel environment entry.2)
    | .App function _ =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal && byteStringBuiltin builtin
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownByteString fuel environment)
    | _ => false

/-- Strings whose UTF-8 byte length is at most `65536` (`maxBoundByteString`). -/
def boundedString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.String s, _) => decide (s.utf8ByteSize ≤ Moist.CEK.maxBoundByteString)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedString fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedString fuel environment)
    | _ => false

/-- ByteStrings proven to satisfy `size ≤ 65536` (`maxBoundByteString`) in every
    semantics variant. `UnBData` is intentionally excluded because it can
    produce ByteStrings exceeding `65536` bytes under Variant E. -/
def boundedByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString bs, _) => decide (bs.size ≤ Moist.CEK.maxBoundByteString)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedByteString fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      (match head with
       | .Builtin .EncodeUtf8 => boundedString fuel environment argument
       | _ => false) ||
      ((builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        (builtin == .ReplicateByte || builtin == .SliceByteString))
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedByteString fuel environment)
    | _ => false

/-- Builtins whose successful result is always a `Data` constant. -/
def dataBuiltin : BuiltinFun → Bool
  | .ConstrData | .IData | .BData | .ListData | .MapData | .ValueData => true
  | _ => false

mutual
  /-- Values known to evaluate (when halting) to a `Data` constant. -/
  def knownData : Nat → List (VarId × Expr) → Expr → Bool
    | 0, _, _ => false
    | fuel + 1, environment, expression =>
      match expression with
      | .Lit (.Data _, _) => true
      | .Var binder =>
        (environment.find? (fun entry => entry.1 == binder)).any
          (fun entry => knownData fuel environment entry.2)
      | .App function argument =>
        let head := resolveHead fuel environment function
        match head with
        | .Force (.Force (.Builtin .FstPair))
        | .Force (.Force (.Builtin .SndPair)) => knownDataPair fuel environment argument
        | .Force (.Builtin .HeadList) => knownDataList fuel environment argument
        | _ =>
          (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
            remaining.head == .argV && remaining.isFinal && dataBuiltin builtin
      | .Case _ alternatives =>
        !alternatives.isEmpty && alternatives.all (knownData fuel environment)
      | _ => false

  /-- Values known to evaluate (when halting) to a `Pair (Data, Data)` constant. -/
  def knownDataPair : Nat → List (VarId × Expr) → Expr → Bool
    | 0, _, _ => false
    | fuel + 1, environment, expression =>
      match expression with
      | .Lit (.Pair (.Data _, .Data _), _) => true
      | .Var binder =>
        (environment.find? (fun entry => entry.1 == binder)).any
          (fun entry => knownDataPair fuel environment entry.2)
      | .App function argument =>
        let head := resolveHead fuel environment function
        match head with
        | .Force (.Builtin .HeadList) => knownPairDataList fuel environment argument
        | _ =>
          (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
            remaining.head == .argV && remaining.isFinal && builtin == .MkPairData
      | .Case _ alternatives =>
        !alternatives.isEmpty && alternatives.all (knownDataPair fuel environment)
      | _ => false

  /-- Values known to evaluate (when halting) to a `list data` constant. -/
  def knownDataList : Nat → List (VarId × Expr) → Expr → Bool
    | 0, _, _ => false
    | fuel + 1, environment, expression =>
      match expression with
      | .Var binder =>
        (environment.find? (fun entry => entry.1 == binder)).any
          (fun entry => knownDataList fuel environment entry.2)
      | .Lit (.ConstList elementType items, _) =>
        decide (elementType = dataType) && items.all isDataConst
      | .App function argument =>
        match resolveHead fuel environment function with
        | .Builtin .UnListData | .Builtin .MkNilData => true
        | .Force (.Force (.Builtin .SndPair)) => constructorPair fuel environment argument
        | .Force (.Builtin .TailList) => knownDataList fuel environment argument
        | .App (.Force (.Builtin .DropList)) _ => knownDataList fuel environment argument
        | .App (.Force (.Builtin .MkCons)) head =>
          knownData fuel environment head && knownDataList fuel environment argument
        | _ => false
      | .Case _ alternatives =>
        !alternatives.isEmpty && alternatives.all (knownDataList fuel environment)
      | _ => false

  /-- Values known to evaluate (when halting) to a `list (pair data data)` constant. -/
  def knownPairDataList : Nat → List (VarId × Expr) → Expr → Bool
    | 0, _, _ => false
    | fuel + 1, environment, expression =>
      match expression with
      | .Var binder =>
        (environment.find? (fun entry => entry.1 == binder)).any
          (fun entry => knownPairDataList fuel environment entry.2)
      | .Lit (.ConstList elementType items, _) =>
        decide (elementType = pairDataType) && items.all isPairDataConst
      | .App function argument =>
        match resolveHead fuel environment function with
        | .Builtin .UnMapData | .Builtin .MkNilPairData => true
        | .Force (.Builtin .TailList) => knownPairDataList fuel environment argument
        | .App (.Force (.Builtin .DropList)) _ => knownPairDataList fuel environment argument
        | .App (.Force (.Builtin .MkCons)) head =>
          knownDataPair fuel environment head && knownPairDataList fuel environment argument
        | _ => false
      | .Case _ alternatives =>
        !alternatives.isEmpty && alternatives.all (knownPairDataList fuel environment)
      | _ => false
end

/-- Values known to evaluate (when halting) to a `ConstList` constant. -/
def knownList : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    knownDataList (fuel + 1) environment expression ||
    knownPairDataList (fuel + 1) environment expression ||
    match expression with
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownList fuel environment entry.2)
    | .Lit (.ConstList _ _, _) => true
    | .App function argument =>
      match resolveHead fuel environment function with
      | .Builtin .UnListData | .Builtin .UnMapData
      | .Builtin .MkNilData | .Builtin .MkNilPairData
      | .Force (.Builtin .TailList) => true
      | .App (.Force (.Builtin .DropList)) _ => true
      | .App (.Force (.Builtin .MkCons)) _ => true
      | .Force (.Force (.Builtin .SndPair)) => constructorPair fuel environment argument
      | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownList fuel environment)
    | _ => false

def isIntLitVal (e : Expr) (value : Int) : Bool :=
  match e with
  | .Lit (.Integer actual, .AtomicType .TypeInteger) => actual == value
  | _ => false

def asIntLit : Expr → Option Int
  | .Lit (.Integer value, .AtomicType .TypeInteger) => some value
  | _ => none

def asInt64Lit : Expr → Option Int
  | .Lit (.Integer value, .AtomicType .TypeInteger) =>
    if Moist.CEK.int64Ok value then some value else none
  | _ => none

def asWord8Lit : Expr → Option Int
  | .Lit (.Integer value, .AtomicType .TypeInteger) =>
    if Moist.CEK.word8Ok value then some value else none
  | _ => none

def asReplicateCountLit : Expr → Option Int
  | .Lit (.Integer value, .AtomicType .TypeInteger) =>
    if 0 ≤ value && value ≤ 8192 then some value else none
  | _ => none

/-- Drop `expression` only when it is both total under facts and semantically
    trace-free; otherwise evaluate it in a `Let` first. -/
def retainEvalTraceFree (base : Nat) (environment : List (VarId × Expr))
    (expression result : Expr) : Expr :=
  if totalWithFacts 64 environment expression && semanticTraceFree expression then result
  else
    let unused : VarId := {
      uid := max base (max (maxUidExpr expression) (maxUidExpr result) + 1)
      origin := .gen
      hint := "evaluated" }
    .Let [(unused, expression, false)] result

/-- Simplify `headList (mkCons h t)` while preserving `h`-then-`t` evaluation order:
    drop `t` only when `t` is total and trace-free; otherwise bind `h` first,
    then `t`, and return `vh`. -/
def preserveHeadConsEval (base : Nat) (environment : List (VarId × Expr))
    (h t : Expr) : Expr :=
  if totalWithFacts 64 environment t && semanticTraceFree t then h
  else
    let m := max base (max (maxUidExpr h) (maxUidExpr t) + 1)
    let vh : VarId := { uid := m, origin := .gen, hint := "head" }
    let unused : VarId := { uid := m + 1, origin := .gen, hint := "evaluated" }
    .Let [(vh, h, false), (unused, t, false)] (.Var vh)

/-- Simplify `nullList (mkCons h t)` to `false` while preserving `h`-then-`t`
    evaluation order when either is non-total or may trace. -/
def preserveNullConsEval (base : Nat) (environment : List (VarId × Expr))
    (h t : Expr) : Expr :=
  retainEvalTraceFree base environment h
    (retainEvalTraceFree base environment t (.Lit (.Bool false, .AtomicType .TypeBool)))

/-- Static type compatibility for `mkCons h t`: either `(Data, List Data)` or
    `(Pair Data Data, List (Pair Data Data))`. -/
def mkConsCompatible (environment : List (VarId × Expr)) (h t : Expr) : Bool :=
  (knownData 64 environment h && knownDataList 64 environment t) ||
  (knownDataPair 64 environment h && knownPairDataList 64 environment t)

/-- Local ByteString algebraic rewrites under dominating facts. -/
def byteAlgebraRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .ShiftByteString) bs) nLit =>
    if isIntLitVal nLit 0 && knownByteString 64 environment bs then bs else expression
  | .App (.App (.Builtin .RotateByteString) bs) nLit =>
    if isIntLitVal nLit 0 && knownByteString 64 environment bs then bs else expression
  | .App (.App (.App (.Builtin .SliceByteString) startLit) lenLit) bs =>
    match asInt64Lit startLit, asInt64Lit lenLit with
    | some _, some len =>
      if len ≤ 0 && boundedByteString 64 environment bs then
        retainEvalTraceFree base environment bs
          (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))
      else expression
    | _, _ => expression
  | .App (.Builtin .LengthOfByteString) (.App (.App (.Builtin .ReplicateByte) nLit) bLit) =>
    if (asReplicateCountLit nLit).isSome && (asWord8Lit bLit).isSome then nLit
    else expression
  | .App (.Builtin .LengthOfByteString) (.App (.App (.Builtin .ConsByteString) wLit) bs) =>
    if (asWord8Lit wLit).isSome && boundedByteString 64 environment bs then
      .App (.App (.Builtin .AddInteger) (.Lit (.Integer 1, .AtomicType .TypeInteger)))
        (.App (.Builtin .LengthOfByteString) bs)
    else expression
  | .App (.Builtin .LengthOfByteString) (.App (.App (.Builtin .AppendByteString) a) b) =>
    if boundedByteString 64 environment a && boundedByteString 64 environment b then
      .App (.App (.Builtin .AddInteger) (.App (.Builtin .LengthOfByteString) a))
        (.App (.Builtin .LengthOfByteString) b)
    else expression
  | _ => expression

/-- Local builtin-list algebraic rewrites under dominating facts. -/
def listAlgebraRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Force (.Builtin .DropList)) nLit) xs =>
    match asIntLit nLit with
    | some n =>
      if n ≤ 0 && knownList 64 environment xs then xs else expression
    | none => expression
  | .App (.Force (.Builtin .HeadList)) (.App (.App (.Force (.Builtin .MkCons)) h) t) =>
    if mkConsCompatible environment h t then preserveHeadConsEval base environment h t
    else expression
  | .App (.Force (.Builtin .TailList)) (.App (.App (.Force (.Builtin .MkCons)) h) t) =>
    if mkConsCompatible environment h t then retainEvalTraceFree base environment h t
    else expression
  | .App (.Force (.Builtin .NullList)) (.App (.App (.Force (.Builtin .MkCons)) h) t) =>
    if mkConsCompatible environment h t then preserveNullConsEval base environment h t
    else expression
  | _ => expression

/-- Local ByteString and builtin-list algebraic rewrites under dominating facts. -/
def byteListAlgebraRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  listAlgebraRewrite base environment (byteAlgebraRewrite base environment expression)

mutual
  /-- Bottom-up ByteString & builtin-list algebraic simplification tracking dominating bindings. -/
  def byteListAlgebraWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := byteListAlgebraBindings base environment bindings
      let body' := byteListAlgebraWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (byteListAlgebraWalk base environment body)
    | .Fix binder body => .Fix binder (byteListAlgebraWalk base environment body)
    | .App function argument =>
      byteListAlgebraRewrite base environment
        (.App (byteListAlgebraWalk base environment function)
          (byteListAlgebraWalk base environment argument))
    | .Force body => .Force (byteListAlgebraWalk base environment body)
    | .Delay body => .Delay (byteListAlgebraWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => byteListAlgebraWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (byteListAlgebraWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => byteListAlgebraWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def byteListAlgebraBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := byteListAlgebraWalk base available rhs
      let processed := byteListAlgebraBindings base ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced

/-- Pass 16: ByteString & builtin-list algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def byteListAlgebra (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (ByteListAlgebra.byteListAlgebraWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
