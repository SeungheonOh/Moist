import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.ByteLengthBounds

open Moist.Plutus.Term
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString semanticTraceFree)

/-! # Pass W2-M42: ByteString Length / Popcount / FindFirstSetBit Bounds (`simplifyByteLengthBounds`)

Bottom-up rewrites under dominating `Γ : List (VarId × Expr)` clearing shadowed binders on
`.Lam`, `.Fix`, `.Let`, and `Case` lambda binders, preserving evaluation order, errors,
divergence, traces, and Variant E bounds (`cByteStringOk`, `cIntegerOk`):

All rules match `.Lit (.Integer k, .AtomicType .TypeInteger)` with `k.natAbs < 2 ^ 64` and
require `boundedByteString 64 Γ bs && totalWithFacts 64 Γ bs && semanticTraceFree bs`:

1. `LengthOfByteString bs` (`k < 0`):
   - `LessThanInteger k (LengthOfByteString bs)` ⟶ `True`
   - `LessThanEqualsInteger (LengthOfByteString bs) k` ⟶ `False`
   - `EqualsInteger (LengthOfByteString bs) k` / `EqualsInteger k (LengthOfByteString bs)` ⟶ `False`
2. `CountSetBits bs` (`k < 0`):
   - `LessThanInteger k (CountSetBits bs)` ⟶ `True`
   - `LessThanEqualsInteger (CountSetBits bs) k` ⟶ `False`
   - `EqualsInteger (CountSetBits bs) k` / `EqualsInteger k (CountSetBits bs)` ⟶ `False`
3. `FindFirstSetBit bs`:
   - When `k ≤ -1`:
     - `LessThanInteger (FindFirstSetBit bs) k` ⟶ `False`
     - `LessThanEqualsInteger k (FindFirstSetBit bs)` ⟶ `True`
   - When `k < -1`:
     - `LessThanInteger k (FindFirstSetBit bs)` ⟶ `True`
     - `LessThanEqualsInteger (FindFirstSetBit bs) k` ⟶ `False`
     - `EqualsInteger (FindFirstSetBit bs) k` / `EqualsInteger k (FindFirstSetBit bs)` ⟶ `False`
-/

/-- Clear a single shadowed binder from the dominating fact environment. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

def boolLit (b : Bool) : Expr :=
  .Lit (.Bool b, .AtomicType .TypeBool)

def isBoundedTotalBS (environment : List (VarId × Expr)) (bs : Expr) : Bool :=
  boundedByteString 64 environment bs &&
    totalWithFacts 64 environment bs && semanticTraceFree bs

def asByteUnOp : Expr → Option (BuiltinFun × Expr)
  | .App (.Builtin .LengthOfByteString) bs => some (.LengthOfByteString, bs)
  | .App (.Builtin .CountSetBits) bs => some (.CountSetBits, bs)
  | .App (.Builtin .FindFirstSetBit) bs => some (.FindFirstSetBit, bs)
  | _ => none

def byteLengthCmpResult (cmp unOp : BuiltinFun) (litLeft : Bool) (k : Int) : Option Bool :=
  match unOp with
  | .LengthOfByteString | .CountSetBits =>
    match cmp with
    | .LessThanInteger => if litLeft && k < 0 then some true else none
    | .LessThanEqualsInteger => if !litLeft && k < 0 then some false else none
    | .EqualsInteger => if k < 0 then some false else none
    | _ => none
  | .FindFirstSetBit =>
    match cmp with
    | .LessThanInteger =>
      if litLeft then (if k < -1 then some true else none)
      else (if k ≤ -1 then some false else none)
    | .LessThanEqualsInteger =>
      if litLeft then (if k ≤ -1 then some true else none)
      else (if k < -1 then some false else none)
    | .EqualsInteger => if k < -1 then some false else none
    | _ => none
  | _ => none

/-- Local rewrite step for Rules 1–3 under dominating `Γ`. -/
def byteLengthBoundStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin cmp) (.Lit (.Integer k, .AtomicType .TypeInteger))) unExpr =>
    match asByteUnOp unExpr with
    | some (unOp, bs) =>
      if decide (k.natAbs < 2 ^ 64) && isBoundedTotalBS environment bs then
        (byteLengthCmpResult cmp unOp true k).map boolLit
      else none
    | none => none
  | .App (.App (.Builtin cmp) unExpr) (.Lit (.Integer k, .AtomicType .TypeInteger)) =>
    match asByteUnOp unExpr with
    | some (unOp, bs) =>
      if decide (k.natAbs < 2 ^ 64) && isBoundedTotalBS environment bs then
        (byteLengthCmpResult cmp unOp false k).map boolLit
      else none
    | none => none
  | _ => none

def byteLengthBoundsRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (byteLengthBoundStep environment expression).getD expression

mutual
  /-- Bottom-up ByteString bound simplification tracking dominating `let` bindings
      and clearing shadowed binders from `environment`. -/
  def byteLengthWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := byteLengthBindings environment bindings
      let body' := byteLengthWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (byteLengthWalk (envCleared binder environment) body)
    | .Fix binder body => .Fix binder (byteLengthWalk (envCleared binder environment) body)
    | .App function argument =>
      byteLengthBoundsRewrite environment
        (.App (byteLengthWalk environment function)
          (byteLengthWalk environment argument))
    | .Force body => .Force (byteLengthWalk environment body)
    | .Delay body => .Delay (byteLengthWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => byteLengthWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (byteLengthWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => byteLengthWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`
      while clearing any shadowed earlier binding for `binder`. -/
  def byteLengthBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := byteLengthWalk available rhs
      let processed := byteLengthBindings ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ByteLengthBounds

namespace Moist.MIR.Advanced

/-- Pass W2-M42: Lower-bound comparison simplifications on `LengthOfByteString`,
    `CountSetBits`, and `FindFirstSetBit` under dominating `boundedByteString` facts.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyByteLengthBounds (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    ByteLengthBounds.byteLengthWalk [] unique
  else unique

end Moist.MIR.Advanced
