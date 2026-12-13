import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Direct Data & Pair Builtin Simplifications (Pass 8)

Simplifies direct nested Data and Pair builtin applications under dominating
`ShapeFacts`:

1. `unIData (iData x) ⟶ x` when `knownInteger 64 Γ x`.
2. `unBData (bData x) ⟶ x` when `knownByteString 64 Γ x`.
3. `equalsData (iData a) (iData b) ⟶ equalsInteger a b` when
   `knownInteger 64 Γ a && knownInteger 64 Γ b`.
4. `fstPair (mkPairData a b)` and `sndPair (mkPairData a b)` when
   `knownData 64 Γ a && knownData 64 Γ b`, preserving `a`-then-`b` evaluation
   order and traces.
5. `nullList (mkNilData u)` and `nullList (mkNilPairData u)` when
   `knownUnit 64 Γ u`, preserving non-total/tracing `u` evaluation.
6. `force (chooseData payload (delay c) (delay m) (delay l) (delay i) (delay b))`
   (and non-delayed `chooseData` when all 5 arms are `isPure`) when `payload`
   is a direct `IData`/`BData`/`ListData`/`MapData`/`ConstrData` constructor or a
   `Var` resolving to one, enforcing Variant E `word64Ok` on `ConstrData` tags.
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

namespace DataAlgebra

/-- Builtins whose successful result is always a `ByteString`. -/
def byteStringBuiltin : BuiltinFun → Bool
  | .AppendByteString | .SliceByteString | .ConsByteString | .EncodeUtf8
  | .UnBData | .SerializeData | .AndByteString | .OrByteString | .XorByteString
  | .ComplementByteString | .WriteBits | .ReplicateByte | .ShiftByteString
  | .RotateByteString | .IntegerToByteString | .Sha2_256 | .Sha3_256
  | .Blake2b_224 | .Blake2b_256 | .Keccak_256 | .Ripemd_160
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
    | _ => false

end DataAlgebra

open DataAlgebra (byteStringBuiltin knownByteString)

/-- Values known to evaluate (when halting) to `Unit`. -/
def knownUnit : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Unit, _) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownUnit fuel environment entry.2)
    | _ => false

/-- Builtins whose successful result is always a `Data` constant. -/
def dataBuiltin : BuiltinFun → Bool
  | .ConstrData | .IData | .BData | .ListData | .MapData | .ValueData => true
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
    | .App function _ =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal && builtin == .MkPairData
    | _ => false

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
    | _ => false

/-- Whether `tag` is an integer literal in `[0, 2^64)` (`word64Ok`). -/
def isWord64Lit : Expr → Bool
  | .Lit (.Integer k, .AtomicType .TypeInteger) => Moist.CEK.word64Ok k
  | _ => false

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

/-- Simplify `fstPair (mkPairData a b)` while preserving `a`-then-`b`
    evaluation order: drop `b` only when `b` is total and trace-free; otherwise
    bind `a` first, then `b`, and return `va`. -/
def preserveFstPairEval (base : Nat) (environment : List (VarId × Expr))
    (a b : Expr) : Expr :=
  if totalWithFacts 64 environment b && semanticTraceFree b then a
  else
    let m := max base (max (maxUidExpr a) (maxUidExpr b) + 1)
    let va : VarId := { uid := m, origin := .gen, hint := "fst" }
    let unused : VarId := { uid := m + 1, origin := .gen, hint := "evaluated" }
    .Let [(va, a, false), (unused, b, false)] (.Var va)

/-- Select the branch of `chooseData` for a statically identifiable `Data`
    constructor payload, preserving any effects, errors, or Variant E
    `word64Ok` checks. -/
def chooseDataTarget (base : Nat) (environment : List (VarId × Expr))
    (payload c m l i b : Expr) : Option Expr :=
  match payload with
  | .App (.Builtin .IData) x =>
    if knownInteger 64 environment x then
      some (retainEvalTraceFree base environment x i)
    else
      let unused : VarId := {
        uid := max base (max (maxUidExpr payload) (maxUidExpr i) + 1)
        origin := .gen
        hint := "evaluated" }
      some (.Let [(unused, payload, false)] i)
  | .App (.Builtin .BData) x =>
    if knownByteString 64 environment x then
      some (retainEvalTraceFree base environment x b)
    else
      let unused : VarId := {
        uid := max base (max (maxUidExpr payload) (maxUidExpr b) + 1)
        origin := .gen
        hint := "evaluated" }
      some (.Let [(unused, payload, false)] b)
  | .App (.Builtin .ListData) xs =>
    if knownDataList 64 environment xs then
      some (retainEvalTraceFree base environment xs l)
    else
      let unused : VarId := {
        uid := max base (max (maxUidExpr payload) (maxUidExpr l) + 1)
        origin := .gen
        hint := "evaluated" }
      some (.Let [(unused, payload, false)] l)
  | .App (.Builtin .MapData) ps =>
    if knownPairDataList 64 environment ps then
      some (retainEvalTraceFree base environment ps m)
    else
      let unused : VarId := {
        uid := max base (max (maxUidExpr payload) (maxUidExpr m) + 1)
        origin := .gen
        hint := "evaluated" }
      some (.Let [(unused, payload, false)] m)
  | .App (.App (.Builtin .ConstrData) tag) fields =>
    if isWord64Lit tag && knownDataList 64 environment fields &&
        totalWithFacts 64 environment fields && semanticTraceFree fields then
      some c
    else
      let unused : VarId := {
        uid := max base (max (maxUidExpr payload) (maxUidExpr c) + 1)
        origin := .gen
        hint := "evaluated" }
      some (.Let [(unused, payload, false)] c)
  | .Var _ =>
    match resolveHead 64 environment payload with
    | .App (.Builtin .IData) _ => some i
    | .App (.Builtin .BData) _ => some b
    | .App (.Builtin .ListData) _ => some l
    | .App (.Builtin .MapData) _ => some m
    | .App (.App (.Builtin .ConstrData) _) _ => some c
    | _ => none
  | _ => none

/-- Local unary Data round-trip simplifications (`unIData`/`unBData`/`unMapData`/`unListData`). -/
def unaryDataRewrite (environment : List (VarId × Expr)) (result : Expr) : Expr :=
  match result with
  | .App (.Builtin .UnIData) (.App (.Builtin .IData) x) =>
    if knownInteger 64 environment x then x else result
  | .App (.Builtin .UnBData) (.App (.Builtin .BData) x) =>
    if knownByteString 64 environment x then x else result
  | .App (.Builtin .UnMapData) (.App (.Builtin .MapData) xs) =>
    if knownPairDataList 64 environment xs then xs else result
  | .App (.Builtin .UnListData) (.App (.Builtin .ListData) xs) =>
    if knownDataList 64 environment xs then xs else result
  | _ => result

/-- Local binary Data & Pair simplifications (`equalsData`/`fstPair`/`sndPair`/`nullList`). -/
def binaryDataPairRewrite (base : Nat) (environment : List (VarId × Expr))
    (result : Expr) : Expr :=
  match result with
  | .App (.App (.Builtin .EqualsData) (.App (.Builtin .IData) a)) (.App (.Builtin .IData) b) =>
    if knownInteger 64 environment a && knownInteger 64 environment b then
      .App (.App (.Builtin .EqualsInteger) a) b
    else result
  | .App (.Force (.Force (.Builtin .FstPair))) (.App (.App (.Builtin .MkPairData) a) b) =>
    if knownData 64 environment a && knownData 64 environment b then
      preserveFstPairEval base environment a b
    else result
  | .App (.Force (.Force (.Builtin .SndPair))) (.App (.App (.Builtin .MkPairData) a) b) =>
    if knownData 64 environment a && knownData 64 environment b then
      retainEvalTraceFree base environment a b
    else result
  | .App (.Force (.Builtin .NullList)) (.App (.Builtin .MkNilData) u) =>
    if knownUnit 64 environment u then
      retainEvalTraceFree base environment u (.Lit (.Bool true, .AtomicType .TypeBool))
    else result
  | .App (.Force (.Builtin .NullList)) (.App (.Builtin .MkNilPairData) u) =>
    if knownUnit 64 environment u then
      retainEvalTraceFree base environment u (.Lit (.Bool true, .AtomicType .TypeBool))
    else result
  | _ => result

/-- Local direct Data & Pair simplifications (non-`chooseData`). -/
def dataPairRewrite (base : Nat) (environment : List (VarId × Expr))
    (result : Expr) : Expr :=
  binaryDataPairRewrite base environment (unaryDataRewrite environment result)

/-- Local `chooseData` simplifications (delayed and pure-direct). -/
def chooseDataRewrite (base : Nat) (environment : List (VarId × Expr))
    (result : Expr) : Expr :=
  match result with
  | .Force (.App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) payload)
      (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b)) =>
    (chooseDataTarget base environment payload c m l i b).getD result
  | .App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) payload) c) m) l) i) b =>
    if isPure c && isPure m && isPure l && isPure i && isPure b then
      (chooseDataTarget base environment payload c m l i b).getD result
    else result
  | _ => result

/-- Local direct Data & Pair simplifications applied bottom-up under facts. -/
def dataAlgebraRewrite (base : Nat) (environment : List (VarId × Expr))
    (result : Expr) : Expr :=
  chooseDataRewrite base environment (dataPairRewrite base environment result)

mutual
  /-- Bottom-up Data & Pair algebraic simplification tracking dominating bindings. -/
  def dataAlgebraWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := dataAlgebraBindings base environment bindings
      let body' := dataAlgebraWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (dataAlgebraWalk base environment body)
    | .Fix binder body => .Fix binder (dataAlgebraWalk base environment body)
    | .App function argument =>
      dataAlgebraRewrite base environment
        (.App (dataAlgebraWalk base environment function) (dataAlgebraWalk base environment argument))
    | .Force body =>
      dataAlgebraRewrite base environment (.Force (dataAlgebraWalk base environment body))
    | .Delay body => .Delay (dataAlgebraWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => dataAlgebraWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (dataAlgebraWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => dataAlgebraWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def dataAlgebraBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := dataAlgebraWalk base available rhs
      let processed := dataAlgebraBindings base ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-- Direct Data & Pair builtin simplifications (Pass 8).
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def dataAlgebra (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (dataAlgebraWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
