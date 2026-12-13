import Moist.MIR.Optimize.Advanced.IntegerMulDiv

namespace Moist.MIR.Advanced.ComparisonNegation

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt
  knownBoolean totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal)

/-! # M35 (`ComparisonNegation`): Negated Comparison, Boolean `IfThenElse`, and Bounded Offset Comparison Simplification

Bottom-up rewrites under dominating `Γ : List (VarId × Expr)`:

1. **Negated Comparison Elimination**:
   When `totalWithFacts 64 Γ a && semanticTraceFree a && totalWithFacts 64 Γ b && semanticTraceFree b`:
   - `.Case (.App (.App cmp a) b) [.Lit (.Bool true, .AtomicType .TypeBool), .Lit (.Bool false, .AtomicType .TypeBool)]`:
     - `resolveHead 64 Γ cmp == .Builtin .LessThanInteger` ⟶ `.App (.App (.Builtin .LessThanEqualsInteger) b) a`
     - `resolveHead 64 Γ cmp == .Builtin .LessThanEqualsInteger` ⟶ `.App (.App (.Builtin .LessThanInteger) b) a`
     - `resolveHead 64 Γ cmp == .Builtin .LessThanByteString` ⟶ `.App (.App (.Builtin .LessThanEqualsByteString) b) a`
     - `resolveHead 64 Γ cmp == .Builtin .LessThanEqualsByteString` ⟶ `.App (.App (.Builtin .LessThanByteString) b) a`

2. **Unforced Pure `IfThenElse` Boolean Normalization**:
   - `.App (.App (.App sel cond) True) False` when `resolveHead 64 Γ sel == .Force (.Builtin .IfThenElse)`
     and `knownBoolean 64 Γ cond` ⟶ `cond`
   - `.App (.App (.App sel cond) False) True` when `resolveHead 64 Γ sel == .Force (.Builtin .IfThenElse)`
     and `knownBoolean 64 Γ cond` ⟶ `.Case cond [True, False]` (and immediately applies Rule 1 if applicable).

3. **Bounded Integer Offset Comparison Identities**:
   When `boundedIntVal 64 Γ (.Var x)` and `k.natAbs < 2^64` (using `resolveHead 64 Γ` on builtins,
   and checking both `AddInteger (.Var x) k` and `AddInteger k (.Var x)`):
   - `EqualsInteger (AddInteger x k) y` / `EqualsInteger y (AddInteger x k)` (`x == y && k != 0`) ⟶ `False`
   - `LessThanInteger x (AddInteger y k)` (`x == y && 0 < k`) ⟶ `True`
   - `LessThanInteger (AddInteger x k) y` (`x == y && 0 < k`) ⟶ `False`
   - `LessThanEqualsInteger x (AddInteger y k)` (`x == y && 0 ≤ k`) ⟶ `True`
-/

/-- Boolean literal MIR expression. -/
def boolLitExpr (value : Bool) : Expr :=
  .Lit (.Bool value, .AtomicType .TypeBool)

/-- Negated comparison target builtin for `<`/`<=` on Integers and ByteStrings. -/
def negatedCmpTarget : BuiltinFun → Option BuiltinFun
  | .LessThanInteger => some .LessThanEqualsInteger
  | .LessThanEqualsInteger => some .LessThanInteger
  | .LessThanByteString => some .LessThanEqualsByteString
  | .LessThanEqualsByteString => some .LessThanByteString
  | _ => none

/-- Match `AddInteger (.Var x) (.Lit (.Integer k, .AtomicType .TypeInteger))`
    or `AddInteger (.Lit (.Integer k, .AtomicType .TypeInteger)) (.Var x)`,
    resolving the `AddInteger` head through dominating `Γ`. -/
def matchVarPlusIntLit (environment : List (VarId × Expr)) : Expr → Option (VarId × Int)
  | .App (.App addOp (.Var x)) (.Lit (.Integer k, .AtomicType .TypeInteger)) =>
    if resolveHead 64 environment addOp == .Builtin .AddInteger then some (x, k) else none
  | .App (.App addOp (.Lit (.Integer k, .AtomicType .TypeInteger))) (.Var x) =>
    if resolveHead 64 environment addOp == .Builtin .AddInteger then some (x, k) else none
  | _ => none

/-- Rule 1: Eliminate negated `<`/`<=` comparison `Case (.App (.App cmp a) b) [True, False]`
    when both operands are total and trace-free. -/
def negatedCmpRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Case (.App (.App cmp a) b)
      [.Lit (.Bool true, .AtomicType .TypeBool), .Lit (.Bool false, .AtomicType .TypeBool)] =>
    if totalWithFacts 64 environment a && semanticTraceFree a &&
        totalWithFacts 64 environment b && semanticTraceFree b then
      match resolveHead 64 environment cmp with
      | .Builtin bfn =>
        match negatedCmpTarget bfn with
        | some bfn' => .App (.App (.Builtin bfn') b) a
        | none => expression
      | _ => expression
    else expression
  | _ => expression

/-- Rule 2: Normalize unforced `IfThenElse cond True False` / `IfThenElse cond False True`
    when `cond` is a known boolean. -/
def iteBoolRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App sel cond) (.Lit (.Bool true, .AtomicType .TypeBool)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) =>
    if resolveHead 64 environment sel == .Force (.Builtin .IfThenElse) &&
        knownBoolean 64 environment cond then
      cond
    else expression
  | .App (.App (.App sel cond) (.Lit (.Bool false, .AtomicType .TypeBool)))
      (.Lit (.Bool true, .AtomicType .TypeBool)) =>
    if resolveHead 64 environment sel == .Force (.Builtin .IfThenElse) &&
        knownBoolean 64 environment cond then
      .Case cond
        [.Lit (.Bool true, .AtomicType .TypeBool), .Lit (.Bool false, .AtomicType .TypeBool)]
    else expression
  | _ => expression

/-- Rule 3: Bounded integer offset comparison identities under `boundedIntVal` and `k.natAbs < 2^64`. -/
def intOffsetCmpRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App cmp left) right =>
    match resolveHead 64 environment cmp with
    | .Builtin .EqualsInteger =>
      match matchVarPlusIntLit environment left, right with
      | some (x, k), .Var y =>
        if x == y && k != 0 && decide (k.natAbs < 2 ^ 64) &&
            boundedIntVal 64 environment (.Var x) then
          boolLitExpr false
        else expression
      | _, _ =>
        match left, matchVarPlusIntLit environment right with
        | .Var y, some (x, k) =>
          if x == y && k != 0 && decide (k.natAbs < 2 ^ 64) &&
              boundedIntVal 64 environment (.Var x) then
            boolLitExpr false
          else expression
        | _, _ => expression
    | .Builtin .LessThanInteger =>
      match left, matchVarPlusIntLit environment right with
      | .Var x, some (y, k) =>
        if x == y && decide (0 < k) && decide (k.natAbs < 2 ^ 64) &&
            boundedIntVal 64 environment (.Var x) then
          boolLitExpr true
        else expression
      | _, _ =>
        match matchVarPlusIntLit environment left, right with
        | some (x, k), .Var y =>
          if x == y && decide (0 < k) && decide (k.natAbs < 2 ^ 64) &&
              boundedIntVal 64 environment (.Var x) then
            boolLitExpr false
          else expression
        | _, _ => expression
    | .Builtin .LessThanEqualsInteger =>
      match left, matchVarPlusIntLit environment right with
      | .Var x, some (y, k) =>
        if x == y && decide (0 ≤ k) && decide (k.natAbs < 2 ^ 64) &&
            boundedIntVal 64 environment (.Var x) then
          boolLitExpr true
        else expression
      | _, _ => expression
    | _ => expression
  | _ => expression

/-- Combined local comparison-negation, boolean `IfThenElse`, and bounded offset rewrite. -/
def comparisonNegationRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  intOffsetCmpRewrite environment
    (negatedCmpRewrite environment
      (iteBoolRewrite environment expression))

mutual
  /-- Bottom-up comparison negation and offset simplification carrying dominating binding facts. -/
  def comparisonNegationWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := comparisonNegationBindings environment bindings
      let body' := comparisonNegationWalk processed.2 body
      .Let processed.1 body'
    | .Lam binder body => .Lam binder (comparisonNegationWalk environment body)
    | .Fix binder body => .Fix binder (comparisonNegationWalk environment body)
    | .App function argument =>
      comparisonNegationRewrite environment
        (.App (comparisonNegationWalk environment function)
          (comparisonNegationWalk environment argument))
    | .Force body => .Force (comparisonNegationWalk environment body)
    | .Delay body => .Delay (comparisonNegationWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => comparisonNegationWalk environment field)
    | .Case scrutinee alternatives =>
      comparisonNegationRewrite environment
        (.Case (comparisonNegationWalk environment scrutinee)
          (alternatives.attach.map fun ⟨alternative, _⟩ =>
            comparisonNegationWalk environment alternative))
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def comparisonNegationBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := comparisonNegationWalk available rhs
      let processed := comparisonNegationBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ComparisonNegation

namespace Moist.MIR.Advanced

/-- M35 (`ComparisonNegation`): eliminate negated `<`/`<=` comparisons on Integers and
    ByteStrings, normalize unforced boolean `IfThenElse`, and simplify bounded integer offset
    comparisons. Establishes unique binders and verifies well-scopedness before rewriting. -/
def simplifyComparisonNegation (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    ComparisonNegation.comparisonNegationWalk [] unique
  else unique

end Moist.MIR.Advanced
