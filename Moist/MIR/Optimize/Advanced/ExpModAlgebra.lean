import Moist.MIR.Optimize.Advanced.IntegerMulDiv

namespace Moist.MIR.Advanced.ExpModAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess isIntegerLiteral
  knownInteger totalWithFacts exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree boundedByteString)

/-! # W2-M4 (`ExpModAlgebra`): Modular Exponentiation Algebraic Simplification

Simplifies `ExpModInteger` identities under dominating facts while preserving
evaluation order, runtime errors (including `expModBound`, `m ≤ 0`, `b == 0 && e < 0`,
and missing modular inverses), divergence, traces, and both `SemVariant.C` / `.E`:

1. `ExpModInteger b e 1` (`knownInteger`, `totalWithFacts`, `semanticTraceFree` on `b, e`) ⟶ `0`
2. `ExpModInteger 1 e m` (`1 < m ≤ expModBound`, `universalBoundedInt64`, `totalWithFacts`, `semanticTraceFree` on `e`) ⟶ `1`
3. `ExpModInteger b 0 m` (`1 < m ≤ expModBound`, `universalBoundedInt64`, `totalWithFacts`, `semanticTraceFree` on `b`) ⟶ `1`
4. `ExpModInteger 0 e m` (`1 < m ≤ expModBound`, `knownPosBoundedInt`, `totalWithFacts`, `semanticTraceFree` on `e`) ⟶ `0`
5. `ExpModInteger b 1 m` (`1 < m ≤ expModBound`, `universalBoundedInt64` on `b`) ⟶ `ModInteger b m`
6. `ExpModInteger (ModInteger b m) e m'` (`m == m'`, `1 < m < 2^64`, `universalBoundedInt64` on `b, e`) ⟶ `ExpModInteger b e m`
-/

/-- Variant-universal predicate ensuring an `Integer` result satisfies
    `n.natAbs < 2 ^ 64` under `.E` and `n.natAbs < 2 ^ 66 ≤ expModBound` in **both**
    `SemVariant.C` and `SemVariant.E` (never trusting unconstrained `boundedIntVal`
    under `.C`). -/
def universalBoundedInt64 : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => decide (value.natAbs < 2 ^ 64)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => universalBoundedInt64 fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match builtin with
        | .IndexByteString => true
        | .LengthOfByteString | .CountSetBits | .FindFirstSetBit =>
          boundedByteString fuel environment argument
        | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (universalBoundedInt64 fuel environment)
    | _ => false

/-- Expressions known to evaluate (when halting) to `LengthOfByteString bs` for a
    `boundedByteString` `bs`. -/
def isBoundedBSLength : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => isBoundedBSLength fuel environment entry.2)
    | .App function argument =>
      resolveHead fuel environment function == .Builtin .LengthOfByteString &&
        boundedByteString fuel environment argument
    | _ => false

/-- Expressions guaranteed (when halting) to evaluate to `.VCon (.Integer n)`
    with `0 < n && n < 2 ^ 64` in both `SemVariant.C` and `SemVariant.E`. -/
def knownPosBoundedInt : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => decide (0 < value && value < 2 ^ 64)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownPosBoundedInt fuel environment entry.2)
    | .App (.App addOp left) right =>
      resolveHead fuel environment addOp == .Builtin .AddInteger &&
      ((isBoundedBSLength fuel environment left &&
          match right with
          | .Lit (.Integer k, .AtomicType .TypeInteger) => decide (0 < k && k < 2 ^ 63)
          | _ => false) ||
       (isBoundedBSLength fuel environment right &&
          match left with
          | .Lit (.Integer k, .AtomicType .TypeInteger) => decide (0 < k && k < 2 ^ 63)
          | _ => false))
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownPosBoundedInt fuel environment)
    | _ => false

/-- Well-typed integer literal expression. -/
def intLitExpr (value : Int) : Expr :=
  .Lit (.Integer value, .AtomicType .TypeInteger)

/-- Rule 6: `ExpModInteger (ModInteger b m) e m' ⟶ ExpModInteger b e m`
    when `m == m' && 1 < m && m < 2 ^ 64` and `universalBoundedInt64` holds on `b, e`. -/
def expModRule6Rewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App (.Builtin .ExpModInteger)
        (.App (.App (.Builtin .ModInteger) b) (.Lit (.Integer m, .AtomicType .TypeInteger)))) e)
      (.Lit (.Integer m', .AtomicType .TypeInteger)) =>
    if m == m' && decide (1 < m && m < 2 ^ 64) &&
        universalBoundedInt64 64 environment b && universalBoundedInt64 64 environment e then
      .App (.App (.App (.Builtin .ExpModInteger) b) e) (intLitExpr m)
    else expression
  | _ => expression

/-- Rules 1–5 for `ExpModInteger` under dominating facts. -/
def expModBasicRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App (.Builtin .ExpModInteger) b) e) (.Lit (.Integer m, .AtomicType .TypeInteger)) =>
    if m == 1 then
      if knownInteger 64 environment b && totalWithFacts 64 environment b && semanticTraceFree b &&
          knownInteger 64 environment e && totalWithFacts 64 environment e && semanticTraceFree e then
        intLitExpr 0
      else expression
    else if decide (1 < m && m ≤ Moist.CEK.expModBound) then
      if isIntegerLiteral b 1 &&
          universalBoundedInt64 64 environment e &&
          totalWithFacts 64 environment e && semanticTraceFree e then
        intLitExpr 1
      else if isIntegerLiteral e 0 &&
          universalBoundedInt64 64 environment b &&
          totalWithFacts 64 environment b && semanticTraceFree b then
        intLitExpr 1
      else if isIntegerLiteral b 0 &&
          knownPosBoundedInt 64 environment e &&
          totalWithFacts 64 environment e && semanticTraceFree e then
        intLitExpr 0
      else if isIntegerLiteral e 1 && universalBoundedInt64 64 environment b then
        .App (.App (.Builtin .ModInteger) b) (intLitExpr m)
      else expression
    else expression
  | _ => expression

/-- Local `ExpModInteger` algebraic rewrites under dominating facts. -/
def expModRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  expModBasicRewrite environment (expModRule6Rewrite environment expression)

mutual
  /-- Bottom-up `ExpModInteger` algebraic simplification carrying dominating binding facts. -/
  def expModWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := expModBindings environment bindings
      let body' := expModWalk processed.2 body
      .Let processed.1 body'
    | .Lam binder body => .Lam binder (expModWalk environment body)
    | .Fix binder body => .Fix binder (expModWalk environment body)
    | .App function argument =>
      expModRewrite environment
        (.App (expModWalk environment function) (expModWalk environment argument))
    | .Force body => .Force (expModWalk environment body)
    | .Delay body => .Delay (expModWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => expModWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (expModWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => expModWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def expModBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := expModWalk available rhs
      let processed := expModBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ExpModAlgebra

namespace Moist.MIR.Advanced

/-- W2-M4 (`ExpModAlgebra`): simplify modular exponentiation algebraic identities
    using variant-universal bounded integer facts. Establishes unique binders and
    verifies well-scopedness before rewriting. -/
def simplifyExpMod (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then ExpModAlgebra.expModWalk [] unique else unique

end Moist.MIR.Advanced
