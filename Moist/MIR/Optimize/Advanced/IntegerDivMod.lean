import Moist.MIR.Optimize.Advanced.IntegerMulDiv

namespace Moist.MIR.Advanced.IntegerDivMod

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess isIntegerLiteral
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal zeroIntLit)

/-! # `W2-M3` (`IntegerDivMod`): Integer Division, Modulo & Cancellation Simplification

Simplifies integer division/modulo identities, idempotent/divisible modulo/remainder
chains, additive/subtractive cancellation, and double-negation multiplication under
dominating `knownNonZeroBoundedInt` and `boundedIntVal` facts while preserving
evaluation order, runtime errors (including division by zero and Variant E `CInteger`
bounds), divergence, and traces:

1. `DivideInteger (.Var x) (.Var y)` / `QuotientInteger (.Var x) (.Var y)` ⟶ `1`,
   `ModInteger (.Var x) (.Var y)` / `RemainderInteger (.Var x) (.Var y)` ⟶ `0`
   when `x == y && knownNonZeroBoundedInt 64 Γ (.Var x)`.
2. `DivideInteger 0 y` / `QuotientInteger 0 y` / `ModInteger 0 y` / `RemainderInteger 0 y` ⟶ `0`
   when `isPure y && knownNonZeroBoundedInt 64 Γ y`.
3. `ModInteger (ModInteger x k1) k2` ⟶ `ModInteger x k2`
   when `k1, k2` are nonzero bounded integer literals with
   `k1 == k2 || (0 < k1 && 0 < k2 && k1 % k2 == 0)`.
4. `RemainderInteger (RemainderInteger x k1) k2` ⟶ `RemainderInteger x k2`
   when `k1, k2` are nonzero bounded integer literals with `k1.tmod k2 == 0`.
5. Additive/subtractive cancellation (with `boundedIntVal 64 Γ` on both operands and
   matching `.Var` or bounded integer `.Lit` `y`):
   - `SubtractInteger (AddInteger x y) y` / `SubtractInteger (AddInteger y x) y` ⟶ `x`
   - `AddInteger (SubtractInteger x y) y` / `AddInteger y (SubtractInteger x y)` ⟶ `x`
   - `SubtractInteger (.Var x) (SubtractInteger (.Var x') y)` (`x == x'`) ⟶ `y`
6. `MultiplyInteger (SubtractInteger 0 x) (SubtractInteger 0 y)`
   when `x, y` are `.Var` or bounded `.Lit` and `boundedIntVal 64 Γ x && boundedIntVal 64 Γ y`
   ⟶ `MultiplyInteger x y`.
-/

/-- Well-typed one integer literal. -/
def oneIntLit : Expr := .Lit (.Integer 1, .AtomicType .TypeInteger)

/-- Extract a strictly positive integer literal `< 2^64`. -/
def asPosBoundedIntLit : Expr → Option Int
  | .Lit (.Integer value, .AtomicType .TypeInteger) =>
    if 0 < value && value < ((2 ^ 64 : Nat) : Int) then some value else none
  | _ => none

/-- Extract a nonzero integer literal with `value.natAbs < 2^64`. -/
def asNonZeroBoundedIntLit : Expr → Option Int
  | .Lit (.Integer value, .AtomicType .TypeInteger) =>
    if value != 0 && decide (value.natAbs < 2 ^ 64) then some value else none
  | _ => none

/-- Expressions guaranteed (when halting) to evaluate to a non-negative integer
    with `cIntegerOk sv i = true` and `i.natAbs < 2^64` under Variant E:
    - `LengthOfByteString bs` (`boundedByteString` `bs`)
    - `CountSetBits bs` (`boundedByteString` `bs`)
    - `IndexByteString bs idx`. -/
def isNonNegBoundedOp (fuel : Nat) (environment : List (VarId × Expr)) : Expr → Bool
  | .App function argument =>
    let head := resolveHead fuel environment function
    (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
      remaining.head == .argV && remaining.isFinal &&
      match builtin with
      | .LengthOfByteString | .CountSetBits => boundedByteString fuel environment argument
      | .IndexByteString => true
      | _ => false
  | _ => false

/-- Expressions guaranteed (when halting) to evaluate to `.VCon (.Integer i)`
    with `i ≠ 0` and `cIntegerOk sv i = true` in every `SemVariant`:
    - nonzero bounded integer literal (`n != 0 && n.natAbs < 2^64`)
    - `.Var v` via dominating `Γ` lookup
    - `AddInteger op k` or `AddInteger k op` where `op` is a `LengthOfByteString`,
      `CountSetBits` (on `boundedByteString`), or `IndexByteString` application,
      and `k` is a positive integer literal `< 2^64`
    - non-empty `.Case _ alts` whose alternatives all satisfy `knownNonZeroBoundedInt`. -/
def knownNonZeroBoundedInt : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) =>
      value != 0 && decide (value.natAbs < 2 ^ 64)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownNonZeroBoundedInt fuel environment entry.2)
    | .App (.App (.Builtin .AddInteger) left) right =>
      (isNonNegBoundedOp fuel environment left && (asPosBoundedIntLit right).isSome) ||
      (isNonNegBoundedOp fuel environment right && (asPosBoundedIntLit left).isSome)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownNonZeroBoundedInt fuel environment)
    | _ => false

/-- Whether `e` is a `.Var` or bounded integer `.Lit` (`n.natAbs < 2^64`). -/
def isVarOrBoundedIntLit : Expr → Bool
  | .Var _ => true
  | .Lit (.Integer value, .AtomicType .TypeInteger) => decide (value.natAbs < 2 ^ 64)
  | _ => false

/-- Whether `a` and `b` are syntactically matching `.Var`s or identical bounded integer literals. -/
def sameVarOrBoundedIntLit (a b : Expr) : Bool :=
  match a, b with
  | .Var x, .Var y => x == y
  | .Lit (.Integer k1, .AtomicType .TypeInteger),
    .Lit (.Integer k2, .AtomicType .TypeInteger) =>
    k1 == k2 && decide (k1.natAbs < 2 ^ 64)
  | _, _ => false

/-- Extract `(x, y)` from `SubtractInteger x y`. -/
def matchSub : Expr → Option (Expr × Expr)
  | .App (.App (.Builtin .SubtractInteger) x) y => some (x, y)
  | _ => none

/-- Extract `(x, y)` from `AddInteger x y`. -/
def matchAdd : Expr → Option (Expr × Expr)
  | .App (.App (.Builtin .AddInteger) x) y => some (x, y)
  | _ => none

/-- Extract `y` from `SubtractInteger 0 y`. -/
def matchZeroSub : Expr → Option Expr
  | .App (.App (.Builtin .SubtractInteger) z) y =>
    if isIntegerLiteral z 0 then some y else none
  | _ => none

/-- Extract `(x, k)` from `ModInteger x k` with nonzero bounded integer literal `k`. -/
def matchModNonZeroLit : Expr → Option (Expr × Int)
  | .App (.App (.Builtin .ModInteger) x) kExpr =>
    match asNonZeroBoundedIntLit kExpr with
    | some k => some (x, k)
    | none => none
  | _ => none

/-- Extract `(x, k)` from `RemainderInteger x k` with nonzero bounded integer literal `k`. -/
def matchRemNonZeroLit : Expr → Option (Expr × Int)
  | .App (.App (.Builtin .RemainderInteger) x) kExpr =>
    match asNonZeroBoundedIntLit kExpr with
    | some k => some (x, k)
    | none => none
  | _ => none

/-- Extract `(x, y)` when both expressions are `.Var`s. -/
def matchVarPair (left right : Expr) : Option (VarId × VarId) :=
  match left with
  | .Var x =>
    match right with
    | .Var y => some (x, y)
    | _ => none
  | _ => none

/-- Local integer division, modulo, cancellation, and double-negation multiplication rewrites
    under dominating facts. -/
def intDivModRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin builtin) left) right =>
    match builtin with
    | .DivideInteger | .QuotientInteger =>
      match matchVarPair left right with
      | some (x, y) =>
        if x == y && knownNonZeroBoundedInt 64 environment (.Var x) then oneIntLit
        else expression
      | none =>
        if isIntegerLiteral left 0 && isPure right &&
            knownNonZeroBoundedInt 64 environment right then zeroIntLit
        else expression
    | .ModInteger =>
      match matchVarPair left right with
      | some (x, y) =>
        if x == y && knownNonZeroBoundedInt 64 environment (.Var x) then zeroIntLit
        else expression
      | none =>
        if isIntegerLiteral left 0 && isPure right &&
            knownNonZeroBoundedInt 64 environment right then zeroIntLit
        else
          match matchModNonZeroLit left, asNonZeroBoundedIntLit right with
          | some (x, k1), some k2 =>
            if k1 == k2 || (0 < k1 && 0 < k2 && k1 % k2 == 0) then
              .App (.App (.Builtin .ModInteger) x) right
            else expression
          | _, _ => expression
    | .RemainderInteger =>
      match matchVarPair left right with
      | some (x, y) =>
        if x == y && knownNonZeroBoundedInt 64 environment (.Var x) then zeroIntLit
        else expression
      | none =>
        if isIntegerLiteral left 0 && isPure right &&
            knownNonZeroBoundedInt 64 environment right then zeroIntLit
        else
          match matchRemNonZeroLit left, asNonZeroBoundedIntLit right with
          | some (x, k1), some k2 =>
            if k1.tmod k2 == 0 then
              .App (.App (.Builtin .RemainderInteger) x) right
            else expression
          | _, _ => expression
    | .SubtractInteger =>
      match matchAdd left with
      | some (a1, a2) =>
        if sameVarOrBoundedIntLit a2 right &&
            boundedIntVal 64 environment a1 && boundedIntVal 64 environment a2 then a1
        else if sameVarOrBoundedIntLit a1 right &&
            boundedIntVal 64 environment a2 && boundedIntVal 64 environment a1 then a2
        else expression
      | none =>
        match left with
        | .Var x =>
          match matchSub right with
          | some (.Var x', y) =>
            if x == x' && boundedIntVal 64 environment (.Var x) &&
                boundedIntVal 64 environment y then y
            else expression
          | _ => expression
        | _ => expression
    | .AddInteger =>
      match matchSub left with
      | some (x, y1) =>
        if sameVarOrBoundedIntLit y1 right &&
            boundedIntVal 64 environment x && boundedIntVal 64 environment y1 then x
        else expression
      | none =>
        match matchSub right with
        | some (x, y1) =>
          if sameVarOrBoundedIntLit left y1 &&
              boundedIntVal 64 environment x && boundedIntVal 64 environment y1 then x
          else expression
        | none => expression
    | .MultiplyInteger =>
      match matchZeroSub left, matchZeroSub right with
      | some x, some y =>
        if isVarOrBoundedIntLit x && isVarOrBoundedIntLit y &&
            boundedIntVal 64 environment x && boundedIntVal 64 environment y then
          .App (.App (.Builtin .MultiplyInteger) x) y
        else expression
      | _, _ => expression
    | _ => expression
  | _ => expression

mutual
  /-- Bottom-up integer division, modulo, and cancellation simplification carrying dominating binding facts. -/
  def intDivModWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := intDivModBindings environment bindings
      let body' := intDivModWalk processed.2 body
      .Let processed.1 body'
    | .Lam binder body => .Lam binder (intDivModWalk environment body)
    | .Fix binder body => .Fix binder (intDivModWalk environment body)
    | .App function argument =>
      intDivModRewrite environment
        (.App (intDivModWalk environment function) (intDivModWalk environment argument))
    | .Force body => .Force (intDivModWalk environment body)
    | .Delay body => .Delay (intDivModWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => intDivModWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (intDivModWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => intDivModWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def intDivModBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := intDivModWalk available rhs
      let processed := intDivModBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.IntegerDivMod

namespace Moist.MIR.Advanced

/-- `W2-M3` (`IntegerDivMod`): simplify integer division/modulo identities, nested mod/rem
    reductions, additive/subtractive cancellation, and negated-factor multiplication using
    nonzero and bounded integer facts. Establishes unique binders and verifies well-scopedness
    before rewriting. -/
def simplifyIntDivMod (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then IntegerDivMod.intDivModWalk [] unique else unique

end Moist.MIR.Advanced
