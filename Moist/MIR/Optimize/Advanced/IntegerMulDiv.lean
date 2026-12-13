import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.IntegerMulDiv

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess isIntegerLiteral
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString)

/-! # M27 (`IntegerMulDiv`): Integer Multiplicative & Divisive Identity Simplification

Simplifies integer additive, multiplicative, and divisive identities under
dominating `boundedIntVal` facts while preserving evaluation order, runtime
errors (including Variant E `CInteger` bounds), divergence, and traces:

- `AddInteger x 0` and `AddInteger 0 x` when `boundedIntVal 64 Γ x` ⟶ `x`
- `SubtractInteger x 0` when `boundedIntVal 64 Γ x` ⟶ `x`
- `SubtractInteger (.Var x) (.Var y)` when `x == y && boundedIntVal 64 Γ (.Var x)` ⟶ `0`
- `MultiplyInteger x 1` and `MultiplyInteger 1 x` when `boundedIntVal 64 Γ x` ⟶ `x`
- `MultiplyInteger x (-1)` and `MultiplyInteger (-1) x` when `boundedIntVal 64 Γ x` ⟶ `SubtractInteger 0 x`
- `MultiplyInteger x 0` and `MultiplyInteger 0 x` when `isPure x && boundedIntVal 64 Γ x` ⟶ `0`
- `DivideInteger x 1` and `QuotientInteger x 1` when `boundedIntVal 64 Γ x` ⟶ `x`
- `ModInteger x 1` and `RemainderInteger x 1` when `isPure x && boundedIntVal 64 Γ x` ⟶ `0`
- `DivideInteger x (-1)` and `QuotientInteger x (-1)` when `boundedIntVal 64 Γ x` ⟶ `SubtractInteger 0 x`
- `ModInteger x (-1)` and `RemainderInteger x (-1)` when `isPure x && boundedIntVal 64 Γ x` ⟶ `0`
-/

/-- Expressions guaranteed (when halting) to evaluate to `.VCon (.Integer n)`
    with `n.natAbs < 2 ^ 64` (under Variant E, so `cIntegerOk sv n = true` in every
    `SemVariant`):
    - `.Lit (.Integer n, .AtomicType .TypeInteger)` with `n.natAbs < 2 ^ 64`
    - `.Var v` via dominating `Γ` lookup
    - saturated `.IndexByteString` (`0 ≤ n < 256`), `.CountSetBits` (`0 ≤ n ≤ 524288`),
      `.FindFirstSetBit` (`-1 ≤ n ≤ 524288`), or `.LengthOfByteString arg` when
      `boundedByteString` holds on `arg` (`0 ≤ n ≤ 65536`)
    - non-empty `.Case _ alts` whose alternatives all satisfy `boundedIntVal`. -/
def boundedIntVal : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => decide (value.natAbs < 2 ^ 64)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedIntVal fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match builtin with
        | .IndexByteString | .CountSetBits | .FindFirstSetBit => true
        | .LengthOfByteString => boundedByteString fuel environment argument
        | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedIntVal fuel environment)
    | _ => false

/-- Well-typed zero integer literal. -/
def zeroIntLit : Expr := .Lit (.Integer 0, .AtomicType .TypeInteger)

/-- Integer negation `SubtractInteger 0 x`. -/
def negIntExpr (x : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) zeroIntLit) x

/-- Local integer additive, multiplicative, and divisive identity rewrites
    under dominating facts. -/
def intMulDivRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin builtin) left) right =>
    match builtin with
    | .AddInteger =>
      if isIntegerLiteral right 0 && boundedIntVal 64 environment left then left
      else if isIntegerLiteral left 0 && boundedIntVal 64 environment right then right
      else expression
    | .SubtractInteger =>
      if isIntegerLiteral right 0 && boundedIntVal 64 environment left then left
      else match left, right with
        | .Var x, .Var y =>
          if x == y && boundedIntVal 64 environment (.Var x) then zeroIntLit
          else expression
        | _, _ => expression
    | .MultiplyInteger =>
      if isIntegerLiteral right 1 && boundedIntVal 64 environment left then left
      else if isIntegerLiteral left 1 && boundedIntVal 64 environment right then right
      else if isIntegerLiteral right 0 && isPure left && boundedIntVal 64 environment left then zeroIntLit
      else if isIntegerLiteral left 0 && isPure right && boundedIntVal 64 environment right then zeroIntLit
      else if isIntegerLiteral right (-1) && boundedIntVal 64 environment left then negIntExpr left
      else if isIntegerLiteral left (-1) && boundedIntVal 64 environment right then negIntExpr right
      else expression
    | .DivideInteger | .QuotientInteger =>
      if isIntegerLiteral right 1 && boundedIntVal 64 environment left then left
      else if isIntegerLiteral right (-1) && boundedIntVal 64 environment left then negIntExpr left
      else expression
    | .ModInteger | .RemainderInteger =>
      if (isIntegerLiteral right 1 || isIntegerLiteral right (-1)) &&
          isPure left && boundedIntVal 64 environment left then zeroIntLit
      else expression
    | _ => expression
  | _ => expression

mutual
  /-- Bottom-up integer multiplicative and divisive simplification carrying dominating binding facts. -/
  def intMulDivWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := intMulDivBindings environment bindings
      let body' := intMulDivWalk processed.2 body
      .Let processed.1 body'
    | .Lam binder body => .Lam binder (intMulDivWalk environment body)
    | .Fix binder body => .Fix binder (intMulDivWalk environment body)
    | .App function argument =>
      intMulDivRewrite environment
        (.App (intMulDivWalk environment function) (intMulDivWalk environment argument))
    | .Force body => .Force (intMulDivWalk environment body)
    | .Delay body => .Delay (intMulDivWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => intMulDivWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (intMulDivWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => intMulDivWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def intMulDivBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := intMulDivWalk available rhs
      let processed := intMulDivBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.IntegerMulDiv

namespace Moist.MIR.Advanced

/-- M27 (`IntegerMulDiv`): simplify integer additive, multiplicative, and divisive identities
    using bounded integer facts. Establishes unique binders and verifies well-scopedness before rewriting. -/
def simplifyIntMulDiv (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then IntegerMulDiv.intMulDivWalk [] unique else unique

end Moist.MIR.Advanced
