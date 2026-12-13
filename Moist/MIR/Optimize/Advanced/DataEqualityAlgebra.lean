import Moist.MIR.Optimize.Advanced.DataIdentity
import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.DataEqualityAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (knownInteger knownDataList knownPairDataList totalWithFacts
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.DataIdentity (boundedByteString knownDataPair isPureAtomOrDataLit)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree)

/-! # Pass W2-M9: Data Equality & Pair/UnConstr Algebraic Simplifications (`simplifyDataEquality`)

Bottom-up algebraic simplifications on `EqualsData` against `Data` literals,
`FstPair`/`SndPair` over `UnConstrData`, and `MkPairData` eta-reduction under
dominating shape facts `Γ`:

1. `EqualsData (IData a) (.Lit (.Data (.I k), _))` (and symmetric) when
   `knownInteger 64 Γ a` ⟶ `EqualsInteger a (.Lit (.Integer k, .AtomicType .TypeInteger))`.
2. `EqualsData (BData a) (.Lit (.Data (.B bs), _))` (and symmetric) when
   `boundedByteString 64 Γ a && bs.size ≤ 65536` ⟶
   `EqualsByteString a (.Lit (.ByteString bs, .AtomicType .TypeByteString))`.
3. `EqualsData (ListData xs) (.Lit (.Data (.List []), _))` (and symmetric) when
   `knownDataList 64 Γ xs` ⟶ `.App (.Force (.Builtin .NullList)) xs`.
4. `EqualsData (MapData ps) (.Lit (.Data (.Map []), _))` (and symmetric) when
   `knownPairDataList 64 Γ ps` ⟶ `.App (.Force (.Builtin .NullList)) ps`.
5. `FstPair (UnConstrData arg)` when `arg` is `ConstrData (.Lit (.Integer k, _)) fs`
   (with `word64Ok k && knownDataList 64 Γ fs`) or `.Var d` resolving in `Γ` to
   such a `ConstrData` (with `word64Ok k`) ⟶
   `retainEvalTraceFree base Γ fs (.Lit (.Integer k, .AtomicType .TypeInteger))`
   (or directly `.Lit (.Integer k, .AtomicType .TypeInteger)` for `.Var d`).
6. `SndPair (UnConstrData arg)` when `arg` is `ConstrData (.Lit (.Integer k, _)) fs`
   (with `word64Ok k && knownDataList 64 Γ fs`) or `.Var d` resolving in `Γ` to
   `ConstrData (.Lit (.Integer k, _)) fs` (`word64Ok k && isPureAtomOrDataLit fs`) ⟶ `fs`.
7. `MkPairData (FstPair (.Var p)) (SndPair (.Var q))` when
   `p == q && knownDataPair 64 Γ (.Var p)` ⟶ `.Var p`.
-/

/-- Resolve a `.Var` through `Γ` to a `ConstrData` application with an integer literal tag. -/
def resolveConstrArg : Nat → List (VarId × Expr) → Expr → Option (Int × Expr)
  | 0, _, _ => none
  | fuel + 1, environment, expression =>
    match expression with
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).bind fun entry =>
        resolveConstrArg fuel environment entry.2
    | .App (.App (.Builtin .ConstrData) (.Lit (.Integer k, _))) fields =>
      some (k, fields)
    | _ => none

/-- Rules 1–4: `EqualsData` against `Data` literals (`I`, `B`, `List []`, `Map []`)
    for both symmetric operand orders. -/
def equalsDataLitRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .EqualsData) (.App (.Builtin .IData) a)) (.Lit (.Data (.I k), _)) =>
    if knownInteger 64 environment a then
      .App (.App (.Builtin .EqualsInteger) a) (.Lit (.Integer k, .AtomicType .TypeInteger))
    else expression
  | .App (.App (.Builtin .EqualsData) (.Lit (.Data (.I k), _))) (.App (.Builtin .IData) a) =>
    if knownInteger 64 environment a then
      .App (.App (.Builtin .EqualsInteger) a) (.Lit (.Integer k, .AtomicType .TypeInteger))
    else expression
  | .App (.App (.Builtin .EqualsData) (.App (.Builtin .BData) a)) (.Lit (.Data (.B bs), _)) =>
    if boundedByteString 64 environment a && decide (bs.size ≤ Moist.CEK.maxBoundByteString) then
      .App (.App (.Builtin .EqualsByteString) a)
        (.Lit (.ByteString bs, .AtomicType .TypeByteString))
    else expression
  | .App (.App (.Builtin .EqualsData) (.Lit (.Data (.B bs), _))) (.App (.Builtin .BData) a) =>
    if boundedByteString 64 environment a && decide (bs.size ≤ Moist.CEK.maxBoundByteString) then
      .App (.App (.Builtin .EqualsByteString) a)
        (.Lit (.ByteString bs, .AtomicType .TypeByteString))
    else expression
  | .App (.App (.Builtin .EqualsData) (.App (.Builtin .ListData) xs)) (.Lit (.Data (.List []), _)) =>
    if knownDataList 64 environment xs then
      .App (.Force (.Builtin .NullList)) xs
    else expression
  | .App (.App (.Builtin .EqualsData) (.Lit (.Data (.List []), _))) (.App (.Builtin .ListData) xs) =>
    if knownDataList 64 environment xs then
      .App (.Force (.Builtin .NullList)) xs
    else expression
  | .App (.App (.Builtin .EqualsData) (.App (.Builtin .MapData) ps)) (.Lit (.Data (.Map []), _)) =>
    if knownPairDataList 64 environment ps then
      .App (.Force (.Builtin .NullList)) ps
    else expression
  | .App (.App (.Builtin .EqualsData) (.Lit (.Data (.Map []), _))) (.App (.Builtin .MapData) ps) =>
    if knownPairDataList 64 environment ps then
      .App (.Force (.Builtin .NullList)) ps
    else expression
  | _ => expression

/-- Rules 5–7: `FstPair (UnConstrData ...)`, `SndPair (UnConstrData ...)`,
    and `MkPairData (FstPair p) (SndPair p)` simplifications. -/
def unConstrPairRewrite (base : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.Force (.Force (.Builtin .FstPair))) (.App (.Builtin .UnConstrData) arg) =>
    match arg with
    | .App (.App (.Builtin .ConstrData) (.Lit (.Integer k, _))) fs =>
      if Moist.CEK.word64Ok k && knownDataList 64 environment fs then
        retainEvalTraceFree base environment fs (.Lit (.Integer k, .AtomicType .TypeInteger))
      else expression
    | .Var _ =>
      match resolveConstrArg 64 environment arg with
      | some (k, _) =>
        if Moist.CEK.word64Ok k then
          .Lit (.Integer k, .AtomicType .TypeInteger)
        else expression
      | none => expression
    | _ => expression
  | .App (.Force (.Force (.Builtin .SndPair))) (.App (.Builtin .UnConstrData) arg) =>
    match arg with
    | .App (.App (.Builtin .ConstrData) (.Lit (.Integer k, _))) fs =>
      if Moist.CEK.word64Ok k && knownDataList 64 environment fs then fs
      else expression
    | .Var _ =>
      match resolveConstrArg 64 environment arg with
      | some (k, fs) =>
        if Moist.CEK.word64Ok k && isPureAtomOrDataLit fs then fs
        else expression
      | none => expression
    | _ => expression
  | .App (.App (.Builtin .MkPairData) (.App (.Force (.Force (.Builtin .FstPair))) (.Var p)))
      (.App (.Force (.Force (.Builtin .SndPair))) (.Var q)) =>
    if p == q && knownDataPair 64 environment (.Var p) then .Var p
    else expression
  | _ => expression

/-- Combined local Data equality & pair/unConstr rewrite applied bottom-up under `Γ`. -/
def dataEqualityRewrite (base : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  unConstrPairRewrite base environment (equalsDataLitRewrite environment expression)

mutual
  /-- Bottom-up Data equality & pair/unConstr simplification tracking dominating bindings. -/
  def dataEqualityWalk (base : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := dataEqualityBindings base environment bindings
      let body' := dataEqualityWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (dataEqualityWalk base environment body)
    | .Fix binder body => .Fix binder (dataEqualityWalk base environment body)
    | .App function argument =>
      dataEqualityRewrite base environment
        (.App (dataEqualityWalk base environment function)
          (dataEqualityWalk base environment argument))
    | .Force body => .Force (dataEqualityWalk base environment body)
    | .Delay body => .Delay (dataEqualityWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => dataEqualityWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (dataEqualityWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => dataEqualityWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def dataEqualityBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := dataEqualityWalk base available rhs
      let processed := dataEqualityBindings base ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.DataEqualityAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M9: Data equality & pair/unConstr algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyDataEquality (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (DataEqualityAlgebra.dataEqualityWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
