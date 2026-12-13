import Moist.MIR.Optimize.Advanced.IntegerDivMod
import Moist.MIR.Optimize.Advanced.IntegerAlgebra

namespace Moist.MIR.Advanced.IntegerModDivSign

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess isIntegerLiteral
  asBoundedIntLit intBinApp totalWithFacts exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal zeroIntLit)
open Moist.MIR.Advanced.IntegerDivMod (isVarOrBoundedIntLit asPosBoundedIntLit asNonZeroBoundedIntLit)

/-! # `W2-M28` (`IntegerModDivSign`): Integer Modulo, Division & Sign-Algebra Simplification

Bottom-up rewrites under dominating `Γ : List (VarId × Expr)` (clearing shadowed
binders on `Lam`, `Fix`, and `Let`), preserving evaluation order, runtime errors
(including division by zero and Variant E `CInteger` bounds), divergence, and traces:

1. `SubtractInteger (SubtractInteger (.Var x) y) (.Var x')` when `x == x'`,
   `y` is `.Var` or bounded `.Lit`, and `boundedIntVal 64 Γ (.Var x) && boundedIntVal 64 Γ y`
   ⟶ `SubtractInteger 0 y`.
2. `AddInteger (SubtractInteger 0 (.Var x)) (.Var x')` and
   `AddInteger (.Var x') (SubtractInteger 0 (.Var x))` when `x == x'` and
   `boundedIntVal 64 Γ (.Var x)` ⟶ `0`.
3. Distributive common-factor factoring (`op ∈ {AddInteger, SubtractInteger}`):
   `op (MultiplyInteger a (.Var c)) (MultiplyInteger b (.Var c'))` (all 4 operand-order
   variants inside the two `MultiplyInteger`s) when `c == c'`, `a, b` are `.Var` or
   bounded `.Lit`, and `boundedIntVal 64 Γ` holds on `a, b, .Var c`
   ⟶ `MultiplyInteger (op a b) (.Var c)`.
4. `ModInteger (AddInteger x k1) k2`, `ModInteger (AddInteger k1 x) k2`,
   `ModInteger (SubtractInteger x k1) k2` when `boundedIntVal 64 Γ x`, `k2 != 0`,
   `k1.natAbs < 2^64`, `k2.natAbs < 2^64`, `k1 % k2 == 0` ⟶ `ModInteger x k2`.
5. `ModInteger (MultiplyInteger x k1) k2` (and symmetric in `MultiplyInteger`) when
   `boundedIntVal 64 Γ x`, `k2 != 0`, `k1.natAbs < 2^64`, `k2.natAbs < 2^64`,
   `k1 % k2 == 0`, `totalWithFacts 64 Γ x`, `semanticTraceFree x` ⟶ `0`;
   analogously `RemainderInteger (MultiplyInteger x k1) k2` (and symmetric) when
   `k1.tmod k2 == 0` ⟶ `0`.
6. `DivideInteger (MultiplyInteger x k) k'` and `QuotientInteger (MultiplyInteger x k) k'`
   (and symmetric in `MultiplyInteger`) when `boundedIntVal 64 Γ x`, `k == k'`,
   `k != 0`, `k.natAbs < 2^64` ⟶ `x`.
7. Positive-modulus range identities for `m = ModInteger x k` when `0 < k`,
   `k.natAbs < 2^64`, `boundedIntVal 64 Γ x`, `totalWithFacts 64 Γ x`,
   `semanticTraceFree x`:
   - `LessThanInteger m 0` ⟶ `False`
   - `LessThanEqualsInteger 0 m` ⟶ `True`
   - `LessThanInteger m k` ⟶ `True`
   - `LessThanEqualsInteger k m` ⟶ `False`
-/

/-- Clear a single shadowed binder from the dominating fact environment. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

/-- Boolean literal MIR expression. -/
def boolLitExpr (value : Bool) : Expr :=
  .Lit (.Bool value, .AtomicType .TypeBool)

/-- Check one operand-order assignment for distributive common `.Var` factoring. -/
def checkCommonVar (environment : List (VarId × Expr)) (a vc b vc' : Expr) :
    Option (Expr × Expr × VarId) :=
  match vc, vc' with
  | .Var c, .Var c' =>
    if c == c' && isVarOrBoundedIntLit a && isVarOrBoundedIntLit b &&
        boundedIntVal 64 environment a && boundedIntVal 64 environment b &&
        boundedIntVal 64 environment (.Var c) then
      some (a, b, c)
    else none
  | _, _ => none

/-- Match `MultiplyInteger` pairs sharing a common `.Var` factor (all 4 operand-order variants). -/
def matchMulCommonVar (environment : List (VarId × Expr)) (left right : Expr) :
    Option (Expr × Expr × VarId) :=
  match left, right with
  | .App (.App (.Builtin .MultiplyInteger) l1) l2,
    .App (.App (.Builtin .MultiplyInteger) r1) r2 =>
    checkCommonVar environment l1 l2 r1 r2
    <|> checkCommonVar environment l2 l1 r1 r2
    <|> checkCommonVar environment l1 l2 r2 r1
    <|> checkCommonVar environment l2 l1 r2 r1
  | _, _ => none

/-- Match `ModInteger x (.Lit (.Integer k, .AtomicType .TypeInteger))` with positive bounded `k`
    and total, trace-free, bounded `x`. -/
def matchPosModTotal (environment : List (VarId × Expr)) : Expr → Option (Expr × Int)
  | .App (.App (.Builtin .ModInteger) x) kExpr =>
    match asPosBoundedIntLit kExpr with
    | some k =>
      if boundedIntVal 64 environment x && totalWithFacts 64 environment x &&
          semanticTraceFree x then
        some (x, k)
      else none
    | none => none
  | _ => none

/-- Match `ModInteger` over `AddInteger x k1`, `AddInteger k1 x`, or `SubtractInteger x k1`
    where `k1` is a bounded literal divisible by `k2`. -/
def matchModShift (environment : List (VarId × Expr)) (left : Expr) (k2 : Int) : Option Expr :=
  match left with
  | .App (.App (.Builtin .AddInteger) a1) a2 =>
    match asBoundedIntLit a2 with
    | some k1 =>
      if k1 % k2 == 0 && boundedIntVal 64 environment a1 then some a1
      else match asBoundedIntLit a1 with
        | some k1' =>
          if k1' % k2 == 0 && boundedIntVal 64 environment a2 then some a2 else none
        | none => none
    | none =>
      match asBoundedIntLit a1 with
      | some k1 =>
        if k1 % k2 == 0 && boundedIntVal 64 environment a2 then some a2 else none
      | none => none
  | .App (.App (.Builtin .SubtractInteger) x) a2 =>
    match asBoundedIntLit a2 with
    | some k1 =>
      if k1 % k2 == 0 && boundedIntVal 64 environment x then some x else none
    | none => none
  | _ => none

/-- Match `MultiplyInteger x k` or `MultiplyInteger k x` for a bounded literal `k` satisfying `pred k`
    and `boundedIntVal 64 environment x`. -/
def matchMulBoundedLit (environment : List (VarId × Expr)) (pred : Int → Bool) :
    Expr → Option Expr
  | .App (.App (.Builtin .MultiplyInteger) a1) a2 =>
    match asBoundedIntLit a2 with
    | some k =>
      if pred k && boundedIntVal 64 environment a1 then some a1
      else match asBoundedIntLit a1 with
        | some k' =>
          if pred k' && boundedIntVal 64 environment a2 then some a2 else none
        | none => none
    | none =>
      match asBoundedIntLit a1 with
      | some k =>
        if pred k && boundedIntVal 64 environment a2 then some a2 else none
      | none => none
  | _ => none

/-- Local integer modulo, division, and sign-algebra rewrites under dominating `Γ`. -/
def intModDivSignRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin builtin) left) right =>
    match builtin with
    | .SubtractInteger =>
      match left, right with
      | .App (.App (.Builtin .SubtractInteger) (.Var x)) y, .Var x' =>
        if x == x' && isVarOrBoundedIntLit y &&
            boundedIntVal 64 environment (.Var x) && boundedIntVal 64 environment y then
          intBinApp .SubtractInteger zeroIntLit y
        else expression
      | _, _ =>
        match matchMulCommonVar environment left right with
        | some (a, b, c) =>
          intBinApp .MultiplyInteger (intBinApp .SubtractInteger a b) (.Var c)
        | none => expression
    | .AddInteger =>
      match left, right with
      | .App (.App (.Builtin .SubtractInteger) z) (.Var x), .Var x' =>
        if isIntegerLiteral z 0 && x == x' && boundedIntVal 64 environment (.Var x) then
          zeroIntLit
        else expression
      | .Var x', .App (.App (.Builtin .SubtractInteger) z) (.Var x) =>
        if isIntegerLiteral z 0 && x == x' && boundedIntVal 64 environment (.Var x) then
          zeroIntLit
        else expression
      | _, _ =>
        match matchMulCommonVar environment left right with
        | some (a, b, c) =>
          intBinApp .MultiplyInteger (intBinApp .AddInteger a b) (.Var c)
        | none => expression
    | .ModInteger =>
      match asNonZeroBoundedIntLit right with
      | some k2 =>
        match matchModShift environment left k2 with
        | some x => intBinApp .ModInteger x right
        | none =>
          match matchMulBoundedLit environment (fun k1 => k1 % k2 == 0) left with
          | some x =>
            if totalWithFacts 64 environment x && semanticTraceFree x then zeroIntLit
            else expression
          | none => expression
      | none => expression
    | .RemainderInteger =>
      match asNonZeroBoundedIntLit right with
      | some k2 =>
        match matchMulBoundedLit environment (fun k1 => k1.tmod k2 == 0) left with
        | some x =>
          if totalWithFacts 64 environment x && semanticTraceFree x then zeroIntLit
          else expression
        | none => expression
      | none => expression
    | .DivideInteger | .QuotientInteger =>
      match asNonZeroBoundedIntLit right with
      | some k' =>
        match matchMulBoundedLit environment (fun k => k == k') left with
        | some x => x
        | none => expression
      | none => expression
    | .LessThanInteger =>
      match matchPosModTotal environment left with
      | some (_, k) =>
        if isIntegerLiteral right 0 then boolLitExpr false
        else match asBoundedIntLit right with
          | some k' => if k == k' then boolLitExpr true else expression
          | none => expression
      | none => expression
    | .LessThanEqualsInteger =>
      match matchPosModTotal environment right with
      | some (_, k) =>
        if isIntegerLiteral left 0 then boolLitExpr true
        else match asBoundedIntLit left with
          | some k' => if k == k' then boolLitExpr false else expression
          | none => expression
      | none => expression
    | _ => expression
  | _ => expression

mutual
  /-- Bottom-up integer modulo, division, and sign-algebra simplification tracking
      dominating binding facts and clearing shadowed binders. -/
  def intModDivSignWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := intModDivSignBindings environment bindings
      let body' := intModDivSignWalk processed.2 body
      .Let processed.1 body'
    | .Lam binder body => .Lam binder (intModDivSignWalk (envCleared binder environment) body)
    | .Fix binder body => .Fix binder (intModDivSignWalk (envCleared binder environment) body)
    | .App function argument =>
      intModDivSignRewrite environment
        (.App (intModDivSignWalk environment function) (intModDivSignWalk environment argument))
    | .Force body => .Force (intModDivSignWalk environment body)
    | .Delay body => .Delay (intModDivSignWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => intModDivSignWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (intModDivSignWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => intModDivSignWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment
      while clearing any shadowed earlier binding for `binder`. -/
  def intModDivSignBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := intModDivSignWalk available rhs
      let processed := intModDivSignBindings ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.IntegerModDivSign

namespace Moist.MIR.Advanced

/-- `W2-M28` (`IntegerModDivSign`): simplify integer subtraction/negation cancellation,
    distributive common-factor factoring, modulo shift/multiple reduction, multiplicative
    division/quotient cancellation, and positive-modulus range comparisons.
    Establishes unique binders and verifies well-scopedness before rewriting. -/
def simplifyIntModDivSign (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then IntegerModDivSign.intModDivSignWalk [] unique else unique

end Moist.MIR.Advanced
