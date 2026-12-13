import Moist.MIR.Optimize.Advanced.DataIdentity
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra
import Moist.MIR.Optimize.Advanced.ConstrPairReuse

namespace Moist.MIR.Advanced.DataStructuralAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.DataIdentity (boundedString DataKind dataKind)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)

abbrev knownData := Moist.MIR.Advanced.ByteListAlgebra.knownData
abbrev knownDataPair := Moist.MIR.Advanced.ByteListAlgebra.knownDataPair
abbrev knownDataList := Moist.MIR.Advanced.ByteListAlgebra.knownDataList
abbrev knownPairDataList := Moist.MIR.Advanced.ByteListAlgebra.knownPairDataList
abbrev knownUnit := Moist.MIR.Advanced.EqualArmsAlgebra.knownUnit

/-! # Pass W2-M23: Data Structural & Destructor-Error Algebra (`simplifyDataStructural`)

Bottom-up algebraic simplifications on `Data` constructors, `ListData`/`MapData`
comparisons, and mismatched `Data` destructors under dominating shape facts `Γ`:

1. `EqualsData (ConstrData (.Lit (.Integer k1, _)) fs1) (ConstrData (.Lit (.Integer k2, _)) fs2)`
   when `k1 == k2 && word64Ok k1 && knownDataList 64 Γ fs1 && knownDataList 64 Γ fs2`
   ⟶ `EqualsData (.App (.Builtin .ListData) fs1) (.App (.Builtin .ListData) fs2)`.
2. `EqualsData (ConstrData (.Lit (.Integer k1, _)) fs) (.Lit (.Data (.Constr k2 []), _))`
   (and symmetric) when `k1 == k2 && word64Ok k1 && knownDataList 64 Γ fs`
   ⟶ `.App (.Force (.Builtin .NullList)) fs`.
3. `EqualsData (ConstrData k1 (MkNilData u1)) (ConstrData k2 (MkNilData u2))`
   when `nonNegBoundedInt64 64 Γ k1 && nonNegBoundedInt64 64 Γ k2 && knownUnit 64 Γ u1 &&
   knownUnit 64 Γ u2 && totalWithFacts 64 Γ u1 && semanticTraceFree u1 &&
   totalWithFacts 64 Γ u2 && semanticTraceFree u2`
   ⟶ `EqualsInteger k1 k2`.
4. `EqualsData (ListData (MkCons h1 t1)) (ListData (MkNilData u))` (and symmetric)
   when `knownData 64 Γ h1 && knownDataList 64 Γ t1 && knownUnit 64 Γ u &&
   totalWithFacts 64 Γ h1 && semanticTraceFree h1 && totalWithFacts 64 Γ t1 &&
   semanticTraceFree t1 && totalWithFacts 64 Γ u && semanticTraceFree u`
   ⟶ `.Lit (.Bool false, .AtomicType .TypeBool)`;
   analogously `EqualsData (MapData (MkCons h1 t1)) (MapData (MkNilPairData u))` (and symmetric)
   when `knownDataPair 64 Γ h1 && knownPairDataList 64 Γ t1 && knownUnit 64 Γ u &&
   totalWithFacts 64 Γ h1 && semanticTraceFree h1 && totalWithFacts 64 Γ t1 &&
   semanticTraceFree t1 && totalWithFacts 64 Γ u && semanticTraceFree u`
   ⟶ `.Lit (.Bool false, .AtomicType .TypeBool)`.
5. `EqualsData (ListData (MkNilData u)) (ListData ys)` (and symmetric)
   when `knownUnit 64 Γ u && totalWithFacts 64 Γ u && semanticTraceFree u &&
   knownDataList 64 Γ ys`
   ⟶ `.App (.Force (.Builtin .NullList)) ys`;
   analogously `EqualsData (MapData (MkNilPairData u)) (MapData ps)` (and symmetric)
   when `knownUnit 64 Γ u && totalWithFacts 64 Γ u && semanticTraceFree u &&
   knownPairDataList 64 Γ ps`
   ⟶ `.App (.Force (.Builtin .NullList)) ps`.
6. `.App (.Builtin unOp) d` where `unOp ∈ {UnIData, UnBData, UnListData, UnMapData, UnConstrData}`
   and `dataKind 64 Γ d = some dk` strictly mismatched with `unOp`
   ⟶ `retainEvalTraceFree base Γ d .Error`.
-/

/-- ByteStrings whose size is `≤ 65536` (`maxBoundByteString`) in **both** `.C` and `.E`,
    explicitly excluding `SliceByteString`, `Opaque.hash`, and `UnBData`. -/
def universalBoundedByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString bs, _) => decide (bs.size ≤ Moist.CEK.maxBoundByteString)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => universalBoundedByteString fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (universalBoundedByteString fuel environment)
    | .App function argument =>
      match resolveHead fuel environment function with
      | .Builtin .EncodeUtf8 => boundedString fuel environment argument
      | .Builtin .ComplementByteString => universalBoundedByteString fuel environment argument
      | .App (.Builtin .ReplicateByte) _ => true
      | .App (.App (.Builtin .AndByteString) _) left
      | .App (.App (.Builtin .OrByteString) _) left
      | .App (.App (.Builtin .XorByteString) _) left =>
        universalBoundedByteString fuel environment left &&
          universalBoundedByteString fuel environment argument
      | _ => false
    | _ => false

/-- Variant-universal non-negative bounded 64-bit integers (`0 ≤ x < 2^64` in both `.C` and `.E`). -/
def nonNegBoundedInt64 : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, _) => Moist.CEK.word64Ok value
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => nonNegBoundedInt64 fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (nonNegBoundedInt64 fuel environment)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match head with
      | .Builtin .LengthOfByteString => universalBoundedByteString fuel environment argument
      | .Builtin .CountSetBits => universalBoundedByteString fuel environment argument
      | _ =>
        (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
          remaining.head == .argV && remaining.isFinal && builtin == .IndexByteString
    | _ => false

/-- `Data` destructor builtins targeted by Rule 6. -/
def isDataUnOp : BuiltinFun → Bool
  | .UnIData | .UnBData | .UnListData | .UnMapData | .UnConstrData => true
  | _ => false

/-- Whether `dk : DataKind` matches the constructor expected by `unOp`. -/
def dataKindMatchesUnOp : BuiltinFun → DataKind → Bool
  | .UnIData, .i => true
  | .UnBData, .b => true
  | .UnListData, .list => true
  | .UnMapData, .map => true
  | .UnConstrData, .constr _ => true
  | _, _ => false

/-- Rule 6: Mismatched `Data` destructor-over-constructor error folding. -/
def unDataMismatchStep (base : Nat) (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.Builtin unOp) d =>
    if isDataUnOp unOp then
      match dataKind 64 environment d with
      | some dk =>
        if !dataKindMatchesUnOp unOp dk then
          some (retainEvalTraceFree base environment d .Error)
        else none
      | none => none
    else none
  | _ => none

def unDataMismatchRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  (unDataMismatchStep base environment expression).getD expression

/-- Rule 2a: `EqualsData (ConstrData k1 fs) (.Lit (.Data (.Constr k2 []), _))` ⟶ `NullList fs`. -/
def constrLitLeftStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsData)
      (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k1, _))) fs))
      (.Lit (.Data (.Constr k2 []), _)) =>
    if k1 == k2 && Moist.CEK.word64Ok k1 && knownDataList 64 environment fs then
      some (.App (.Force (.Builtin .NullList)) fs)
    else none
  | _ => none

/-- Rule 2b: `EqualsData (.Lit (.Data (.Constr k2 []), _)) (ConstrData k1 fs)` ⟶ `NullList fs`. -/
def constrLitRightStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsData)
      (.Lit (.Data (.Constr k2 []), _)))
      (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k1, _))) fs) =>
    if k1 == k2 && Moist.CEK.word64Ok k1 && knownDataList 64 environment fs then
      some (.App (.Force (.Builtin .NullList)) fs)
    else none
  | _ => none

def constrLitRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (constrLitLeftStep environment expression <|>
   constrLitRightStep environment expression).getD expression

/-- Rule 3: `EqualsData (ConstrData k1 (MkNilData u1)) (ConstrData k2 (MkNilData u2))`
    ⟶ `EqualsInteger k1 k2`. -/
def constrEmptyStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsData)
      (.App (.App (.Builtin .ConstrData) k1) (.App (.Builtin .MkNilData) u1)))
      (.App (.App (.Builtin .ConstrData) k2) (.App (.Builtin .MkNilData) u2)) =>
    if nonNegBoundedInt64 64 environment k1 && nonNegBoundedInt64 64 environment k2 &&
        knownUnit 64 environment u1 && knownUnit 64 environment u2 &&
        totalWithFacts 64 environment u1 && semanticTraceFree u1 &&
        totalWithFacts 64 environment u2 && semanticTraceFree u2 then
      some (.App (.App (.Builtin .EqualsInteger) k1) k2)
    else none
  | _ => none

def constrEmptyRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (constrEmptyStep environment expression).getD expression

/-- Rule 1: `EqualsData (ConstrData k1 fs1) (ConstrData k2 fs2)` (same `word64Ok` tag)
    ⟶ `EqualsData (ListData fs1) (ListData fs2)`. -/
def constrConstrStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsData)
      (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k1, _))) fs1))
      (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k2, _))) fs2) =>
    if k1 == k2 && Moist.CEK.word64Ok k1 &&
        knownDataList 64 environment fs1 && knownDataList 64 environment fs2 then
      some (.App (.App (.Builtin .EqualsData) (.App (.Builtin .ListData) fs1))
        (.App (.Builtin .ListData) fs2))
    else none
  | _ => none

def constrConstrRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (constrConstrStep environment expression).getD expression

/-- Rule 4a (forward): `EqualsData (ListData (MkCons h1 t1)) (ListData (MkNilData u))`
    and `EqualsData (MapData (MkCons h1 t1)) (MapData (MkNilPairData u))` ⟶ `false`. -/
def listMapConsNilLeftStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsData)
      (.App (.Builtin .ListData) (.App (.App (.Force (.Builtin .MkCons)) h1) t1)))
      (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) u)) =>
    if knownData 64 environment h1 && knownDataList 64 environment t1 &&
        knownUnit 64 environment u &&
        totalWithFacts 64 environment h1 && semanticTraceFree h1 &&
        totalWithFacts 64 environment t1 && semanticTraceFree t1 &&
        totalWithFacts 64 environment u && semanticTraceFree u then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | .App (.App (.Builtin .EqualsData)
      (.App (.Builtin .MapData) (.App (.App (.Force (.Builtin .MkCons)) h1) t1)))
      (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) u)) =>
    if knownDataPair 64 environment h1 && knownPairDataList 64 environment t1 &&
        knownUnit 64 environment u &&
        totalWithFacts 64 environment h1 && semanticTraceFree h1 &&
        totalWithFacts 64 environment t1 && semanticTraceFree t1 &&
        totalWithFacts 64 environment u && semanticTraceFree u then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Rule 4b (symmetric): `EqualsData (ListData (MkNilData u)) (ListData (MkCons h1 t1))`
    and `EqualsData (MapData (MkNilPairData u)) (MapData (MkCons h1 t1))` ⟶ `false`. -/
def listMapConsNilRightStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsData)
      (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) u)))
      (.App (.Builtin .ListData) (.App (.App (.Force (.Builtin .MkCons)) h1) t1)) =>
    if knownData 64 environment h1 && knownDataList 64 environment t1 &&
        knownUnit 64 environment u &&
        totalWithFacts 64 environment h1 && semanticTraceFree h1 &&
        totalWithFacts 64 environment t1 && semanticTraceFree t1 &&
        totalWithFacts 64 environment u && semanticTraceFree u then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | .App (.App (.Builtin .EqualsData)
      (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) u)))
      (.App (.Builtin .MapData) (.App (.App (.Force (.Builtin .MkCons)) h1) t1)) =>
    if knownDataPair 64 environment h1 && knownPairDataList 64 environment t1 &&
        knownUnit 64 environment u &&
        totalWithFacts 64 environment h1 && semanticTraceFree h1 &&
        totalWithFacts 64 environment t1 && semanticTraceFree t1 &&
        totalWithFacts 64 environment u && semanticTraceFree u then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

def listMapConsNilRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (listMapConsNilLeftStep environment expression <|>
   listMapConsNilRightStep environment expression).getD expression

/-- Rule 5a (forward): `EqualsData (ListData (MkNilData u)) (ListData ys)` ⟶ `NullList ys`
    and `EqualsData (MapData (MkNilPairData u)) (MapData ps)` ⟶ `NullList ps`. -/
def listMapNilLeftStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsData)
      (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) u)))
      (.App (.Builtin .ListData) ys) =>
    if knownUnit 64 environment u && totalWithFacts 64 environment u &&
        semanticTraceFree u && knownDataList 64 environment ys then
      some (.App (.Force (.Builtin .NullList)) ys)
    else none
  | .App (.App (.Builtin .EqualsData)
      (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) u)))
      (.App (.Builtin .MapData) ps) =>
    if knownUnit 64 environment u && totalWithFacts 64 environment u &&
        semanticTraceFree u && knownPairDataList 64 environment ps then
      some (.App (.Force (.Builtin .NullList)) ps)
    else none
  | _ => none

/-- Rule 5b (symmetric): `EqualsData (ListData ys) (ListData (MkNilData u))` ⟶ `NullList ys`
    and `EqualsData (MapData ps) (MapData (MkNilPairData u))` ⟶ `NullList ps`. -/
def listMapNilRightStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsData)
      (.App (.Builtin .ListData) ys))
      (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) u)) =>
    if knownUnit 64 environment u && totalWithFacts 64 environment u &&
        semanticTraceFree u && knownDataList 64 environment ys then
      some (.App (.Force (.Builtin .NullList)) ys)
    else none
  | .App (.App (.Builtin .EqualsData)
      (.App (.Builtin .MapData) ps))
      (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) u)) =>
    if knownUnit 64 environment u && totalWithFacts 64 environment u &&
        semanticTraceFree u && knownPairDataList 64 environment ps then
      some (.App (.Force (.Builtin .NullList)) ps)
    else none
  | _ => none

def listMapNilRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (listMapNilLeftStep environment expression <|>
   listMapNilRightStep environment expression).getD expression

/-- Combined local Data structural rewrite applied bottom-up under `Γ`.
    Runs Rule 1 before Rules 4 & 5 so `EqualsData (ConstrData k (MkCons h t)) (ConstrData k (MkNilData u))`
    and `EqualsData (ConstrData k (MkNilData u)) (ConstrData k ys)` simplify in a single pass. -/
def dataStructuralRewrite (base : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  listMapNilRewrite environment
    (listMapConsNilRewrite environment
      (constrConstrRewrite environment
        (constrEmptyRewrite environment
          (constrLitRewrite environment
            (unDataMismatchRewrite base environment expression)))))

mutual
  /-- Bottom-up Data structural & destructor-error simplification tracking dominating
      bindings and clearing shadowed `Γ` entries at every binder. -/
  def dataStructuralWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := dataStructuralBindings base environment bindings
      let body' := dataStructuralWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body =>
      .Lam binder (dataStructuralWalk base (dropEnvFact binder environment) body)
    | .Fix binder body =>
      .Fix binder (dataStructuralWalk base (dropEnvFact binder environment) body)
    | .App function argument =>
      dataStructuralRewrite base environment
        (.App (dataStructuralWalk base environment function)
          (dataStructuralWalk base environment argument))
    | .Force body => .Force (dataStructuralWalk base environment body)
    | .Delay body => .Delay (dataStructuralWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => dataStructuralWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (dataStructuralWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => dataStructuralWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, dropping shadowed `Γ` entries. -/
  def dataStructuralBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := dataStructuralWalk base available rhs
      let available' := (binder, rhs') :: dropEnvFact binder available
      let processed := dataStructuralBindings base available' rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.DataStructuralAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M23: Data structural & destructor-error algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyDataStructural (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (DataStructuralAlgebra.dataStructuralWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
