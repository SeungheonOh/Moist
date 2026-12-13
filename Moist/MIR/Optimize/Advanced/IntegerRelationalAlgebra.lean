import Moist.MIR.Optimize.Advanced.ComparisonNegation
import Moist.MIR.Optimize.Advanced.IntegerAlgebra

namespace Moist.MIR.Advanced.IntegerRelationalAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (isIntegerLiteral isVarOrIntLit asBoundedIntLit isIntComparison
  intBinApp matchZeroNeg totalWithFacts exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal zeroIntLit)

/-! # `W2-M20` (`IntegerRelationalAlgebra`): Integer Relational & Negated-Operand Normalization

Simplifies reflexive `.Var` orderings, negated-operand integer comparisons and
subtractions, and nonzero constant-scaled zero-equality checks under dominating
`boundedIntVal` facts while preserving evaluation order, runtime errors (including
Variant E `CInteger` bounds), divergence, and traces:

1. Reflexive `.Var` comparisons (`x == y` and `boundedIntVal 64 Γ (.Var x)`):
   - `LessThanInteger (.Var x) (.Var y)` ⟶ `False`
   - `LessThanEqualsInteger (.Var x) (.Var y)` ⟶ `True`
2. Negated-operand comparison normalization (`0 - x` with `boundedIntVal 64 Γ`, `k.natAbs < 2^64`):
   - When `(isVarOrIntLit x && isVarOrIntLit y) || (totalWithFacts 64 Γ x && semanticTraceFree x && totalWithFacts 64 Γ y && semanticTraceFree y)`:
     - `EqualsInteger (0 - x) (0 - y)` ⟶ `EqualsInteger x y`
     - `LessThanInteger (0 - x) (0 - y)` ⟶ `LessThanInteger y x`
     - `LessThanEqualsInteger (0 - x) (0 - y)` ⟶ `LessThanEqualsInteger y x`
   - `EqualsInteger (0 - x) k` and `EqualsInteger k (0 - x)` ⟶ `EqualsInteger x (-k)`
   - `LessThanInteger (0 - x) k` ⟶ `LessThanInteger (-k) x`
   - `LessThanInteger k (0 - x)` ⟶ `LessThanInteger x (-k)`
   - `LessThanEqualsInteger (0 - x) k` ⟶ `LessThanEqualsInteger (-k) x`
   - `LessThanEqualsInteger k (0 - x)` ⟶ `LessThanEqualsInteger x (-k)`
3. `EqualsInteger (MultiplyInteger x k) 0` (and symmetric in `MultiplyInteger` and
   `EqualsInteger`) when `k != 0 && k.natAbs < 2^64 && boundedIntVal 64 Γ x` ⟶ `EqualsInteger x 0`.
4. `SubtractInteger (0 - x) (0 - y)` when `isVarOrIntLit x && isVarOrIntLit y && boundedIntVal 64 Γ x && boundedIntVal 64 Γ y` ⟶ `SubtractInteger y x`.
-/

/-- Boolean literal MIR expression. -/
def boolLitExpr (value : Bool) : Expr :=
  .Lit (.Bool value, .AtomicType .TypeBool)

/-- Integer literal MIR expression. -/
def intLitExpr (value : Int) : Expr :=
  .Lit (.Integer value, .AtomicType .TypeInteger)

/-- Extract `x` from `MultiplyInteger x k` or `MultiplyInteger k x` where `k` is a nonzero
    bounded integer literal (`k != 0 && k.natAbs < 2^64`) and `boundedIntVal 64 environment x`. -/
def matchMulNonZeroBoundedConst (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .MultiplyInteger) a1) a2 =>
    match asBoundedIntLit a2 with
    | some k =>
      if k != 0 && boundedIntVal 64 environment a1 then some a1 else none
    | none =>
      match asBoundedIntLit a1 with
      | some k =>
        if k != 0 && boundedIntVal 64 environment a2 then some a2 else none
      | none => none
  | _ => none

/-- Rule 1: Reflexive `.Var` comparisons `x < x` and `x <= x` under `boundedIntVal`. -/
def reflexiveCmpRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .LessThanInteger) (.Var x)) (.Var y) =>
    if x == y && boundedIntVal 64 environment (.Var x) then boolLitExpr false else expression
  | .App (.App (.Builtin .LessThanEqualsInteger) (.Var x)) (.Var y) =>
    if x == y && boundedIntVal 64 environment (.Var x) then boolLitExpr true else expression
  | _ => expression

/-- Rule 2: Negated-operand comparison normalization (`0 - x` vs `0 - y` or bounded literal `k`). -/
def negCmpRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin builtin) left) right =>
    if isIntComparison builtin then
      match matchZeroNeg left, matchZeroNeg right with
      | some x, some y =>
        if boundedIntVal 64 environment x && boundedIntVal 64 environment y &&
            ((isVarOrIntLit x && isVarOrIntLit y) ||
             (totalWithFacts 64 environment x && semanticTraceFree x &&
              totalWithFacts 64 environment y && semanticTraceFree y)) then
          match builtin with
          | .EqualsInteger => intBinApp .EqualsInteger x y
          | .LessThanInteger => intBinApp .LessThanInteger y x
          | .LessThanEqualsInteger => intBinApp .LessThanEqualsInteger y x
          | _ => expression
        else expression
      | some x, none =>
        match asBoundedIntLit right with
        | some k =>
          if boundedIntVal 64 environment x then
            match builtin with
            | .EqualsInteger => intBinApp .EqualsInteger x (intLitExpr (-k))
            | .LessThanInteger => intBinApp .LessThanInteger (intLitExpr (-k)) x
            | .LessThanEqualsInteger => intBinApp .LessThanEqualsInteger (intLitExpr (-k)) x
            | _ => expression
          else expression
        | none => expression
      | none, some x =>
        match asBoundedIntLit left with
        | some k =>
          if boundedIntVal 64 environment x then
            intBinApp builtin x (intLitExpr (-k))
          else expression
        | none => expression
      | none, none => expression
    else expression
  | _ => expression

/-- Rule 3: `EqualsInteger (MultiplyInteger x k) 0` (and symmetric forms) ⟶ `EqualsInteger x 0`
    when `k != 0 && k.natAbs < 2^64 && boundedIntVal 64 Γ x`. -/
def mulZeroEqRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .EqualsInteger) left) right =>
    if isIntegerLiteral right 0 then
      match matchMulNonZeroBoundedConst environment left with
      | some x => intBinApp .EqualsInteger x zeroIntLit
      | none => expression
    else if isIntegerLiteral left 0 then
      match matchMulNonZeroBoundedConst environment right with
      | some x => intBinApp .EqualsInteger x zeroIntLit
      | none => expression
    else expression
  | _ => expression

/-- Rule 4: `SubtractInteger (0 - x) (0 - y)` ⟶ `SubtractInteger y x`
    when `isVarOrIntLit x && isVarOrIntLit y && boundedIntVal 64 Γ x && boundedIntVal 64 Γ y`. -/
def negSubRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .SubtractInteger) left) right =>
    match matchZeroNeg left, matchZeroNeg right with
    | some x, some y =>
      if isVarOrIntLit x && isVarOrIntLit y &&
          boundedIntVal 64 environment x && boundedIntVal 64 environment y then
        intBinApp .SubtractInteger y x
      else expression
    | _, _ => expression
  | _ => expression

/-- Combined local integer relational & negated-operand rewrite.
    Applies `reflexiveCmpRewrite` last so `LessThanInteger (0 - x) (0 - x)` reduces
    in a single pass to `False` (preserving idempotency). -/
def intRelationalRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  reflexiveCmpRewrite environment
    (negSubRewrite environment
      (mulZeroEqRewrite environment
        (negCmpRewrite environment expression)))

mutual
  /-- Bottom-up integer relational simplification carrying dominating binding facts. -/
  def intRelationalWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := intRelationalBindings environment bindings
      let body' := intRelationalWalk processed.2 body
      .Let processed.1 body'
    | .Lam binder body => .Lam binder (intRelationalWalk environment body)
    | .Fix binder body => .Fix binder (intRelationalWalk environment body)
    | .App function argument =>
      intRelationalRewrite environment
        (.App (intRelationalWalk environment function) (intRelationalWalk environment argument))
    | .Force body => .Force (intRelationalWalk environment body)
    | .Delay body => .Delay (intRelationalWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => intRelationalWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (intRelationalWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => intRelationalWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def intRelationalBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := intRelationalWalk available rhs
      let processed := intRelationalBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.IntegerRelationalAlgebra

namespace Moist.MIR.Advanced

/-- `W2-M20` (`IntegerRelationalAlgebra`): simplify reflexive `.Var` comparisons,
    negated-operand integer comparisons/subtractions, and nonzero constant-scaled
    zero-equality checks. Establishes unique binders and verifies well-scopedness
    before rewriting. -/
def simplifyIntRelational (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    IntegerRelationalAlgebra.intRelationalWalk [] unique
  else unique

end Moist.MIR.Advanced
