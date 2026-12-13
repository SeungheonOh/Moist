import Moist.MIR.Optimize.Advanced.IntegerModDivSign

namespace Moist.MIR.Advanced.IntegerSignParityAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (asBoundedIntLit boundedIntConst intBinApp matchZeroNeg
  totalWithFacts exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal)
open Moist.MIR.Advanced.IntegerDivMod (asPosBoundedIntLit asNonZeroBoundedIntLit)
open Moist.MIR.Advanced.IntegerModDivSign (envCleared)

/-! # `W2-M39` (`IntegerSignParityAlgebra`): Integer Sign, Parity & Reassociation Simplification

Bottom-up rewrites under dominating `Γ : List (VarId × Expr)` (clearing shadowed
binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambda arms), requiring
`boundedIntVal 64 Γ` on integer variable/expr operands and `k.natAbs < 2^64` on
all input and output literals, while preserving evaluation order, runtime errors
(including division by zero and Variant E `CInteger` bounds), divergence, and traces:

1. Left-literal subtraction/addition reassociation:
   - `SubtractInteger c2 (AddInteger x c1)` and `SubtractInteger c2 (AddInteger c1 x)`
     ⟶ `SubtractInteger (c2 - c1) x`
   - `SubtractInteger c2 (SubtractInteger c1 x)` ⟶ `AddInteger (c2 - c1) x`
   - `SubtractInteger c2 (SubtractInteger x c1)` ⟶ `SubtractInteger (c2 + c1) x`
   - `SubtractInteger (SubtractInteger c1 x) c2` ⟶ `SubtractInteger (c1 - c2) x`
   - `AddInteger (SubtractInteger c1 x) c2` and `AddInteger c2 (SubtractInteger c1 x)`
     ⟶ `SubtractInteger (c1 + c2) x`
2. Negated factor absorption:
   - `MultiplyInteger (SubtractInteger 0 x) c` and `MultiplyInteger c (SubtractInteger 0 x)`
     ⟶ `MultiplyInteger x (-c)`
3. `(c1 - x) cmp c2` comparison normalization (`EqualsInteger`, `LessThanInteger`,
   `LessThanEqualsInteger`, both orders):
   - `EqualsInteger (SubtractInteger c1 x) c2` and `EqualsInteger c2 (SubtractInteger c1 x)`
     ⟶ `EqualsInteger x (c1 - c2)`
   - `LessThanInteger (SubtractInteger c1 x) c2` ⟶ `LessThanInteger (c1 - c2) x`
   - `LessThanInteger c2 (SubtractInteger c1 x)` ⟶ `LessThanInteger x (c1 - c2)`
   - `LessThanEqualsInteger (SubtractInteger c1 x) c2` ⟶ `LessThanEqualsInteger (c1 - c2) x`
   - `LessThanEqualsInteger c2 (SubtractInteger c1 x)` ⟶ `LessThanEqualsInteger x (c1 - c2)`
4. Multiple-elimination in `ModInteger` / `DivideInteger`:
   - `ModInteger (AddInteger (MultiplyInteger a k) b) k'` (all `AddInteger`/`MultiplyInteger`
     operand orders) when `k' != 0 && k % k' == 0 && boundedIntVal 64 Γ a &&
     boundedIntVal 64 Γ b && totalWithFacts 64 Γ a && semanticTraceFree a`
     ⟶ `ModInteger b k'`
   - `DivideInteger (AddInteger (MultiplyInteger a k) b) k'` (all `AddInteger`/
     `MultiplyInteger` operand orders) when `k == k' && 0 < k && 0 ≤ b && b < k &&
     boundedIntVal 64 Γ a`
     ⟶ `a`
-/

/-- Extract `(x, c1)` from `AddInteger x c1` or `AddInteger c1 x` where `c1` is a bounded
    integer literal (`c1.natAbs < 2^64`) and `boundedIntVal 64 environment x = true`. -/
def matchAddBoundedLit (environment : List (VarId × Expr)) : Expr → Option (Expr × Int)
  | .App (.App (.Builtin .AddInteger) a1) a2 =>
    match asBoundedIntLit a2 with
    | some c1 =>
      if boundedIntVal 64 environment a1 then some (a1, c1) else none
    | none =>
      match asBoundedIntLit a1 with
      | some c1 =>
        if boundedIntVal 64 environment a2 then some (a2, c1) else none
      | none => none
  | _ => none

/-- Extract `(c1, x)` from `SubtractInteger c1 x` where `c1` is a bounded
    integer literal (`c1.natAbs < 2^64`) and `boundedIntVal 64 environment x = true`. -/
def matchSubLeftBoundedLit (environment : List (VarId × Expr)) : Expr → Option (Int × Expr)
  | .App (.App (.Builtin .SubtractInteger) l1) x =>
    match asBoundedIntLit l1 with
    | some c1 =>
      if boundedIntVal 64 environment x then some (c1, x) else none
    | none => none
  | _ => none

/-- Extract `(x, c1)` from `SubtractInteger x c1` where `c1` is a bounded
    integer literal (`c1.natAbs < 2^64`) and `boundedIntVal 64 environment x = true`. -/
def matchSubRightBoundedLit (environment : List (VarId × Expr)) : Expr → Option (Expr × Int)
  | .App (.App (.Builtin .SubtractInteger) x) l1 =>
    match asBoundedIntLit l1 with
    | some c1 =>
      if boundedIntVal 64 environment x then some (x, c1) else none
    | none => none
  | _ => none

/-- Extract `a` from `MultiplyInteger a k` or `MultiplyInteger k a` where `k` is a bounded
    integer literal divisible by `k'`, `boundedIntVal 64 Γ a`, `totalWithFacts 64 Γ a`,
    and `semanticTraceFree a`. -/
def matchMulDivisibleTotal (environment : List (VarId × Expr)) (k' : Int) : Expr → Option Expr
  | .App (.App (.Builtin .MultiplyInteger) a1) a2 =>
    match asBoundedIntLit a2 with
    | some k =>
      if k % k' == 0 && boundedIntVal 64 environment a1 &&
          totalWithFacts 64 environment a1 && semanticTraceFree a1 then
        some a1
      else match asBoundedIntLit a1 with
        | some k2 =>
          if k2 % k' == 0 && boundedIntVal 64 environment a2 &&
              totalWithFacts 64 environment a2 && semanticTraceFree a2 then
            some a2
          else none
        | none => none
    | none =>
      match asBoundedIntLit a1 with
      | some k =>
        if k % k' == 0 && boundedIntVal 64 environment a2 &&
            totalWithFacts 64 environment a2 && semanticTraceFree a2 then
          some a2
        else none
      | none => none
  | _ => none

/-- Extract `b` from `AddInteger (a*k) b` or `AddInteger b (a*k)` (all `MultiplyInteger`
    operand orders) where `k % k' == 0`, `a` is bounded/total/trace-free, and `b` is bounded. -/
def matchModMulAdd (environment : List (VarId × Expr)) (k' : Int) : Expr → Option Expr
  | .App (.App (.Builtin .AddInteger) l1) l2 =>
    match matchMulDivisibleTotal environment k' l1 with
    | some _ =>
      if boundedIntVal 64 environment l2 then some l2 else none
    | none =>
      match matchMulDivisibleTotal environment k' l2 with
      | some _ =>
        if boundedIntVal 64 environment l1 then some l1 else none
      | none => none
  | _ => none

/-- Extract `a` from `MultiplyInteger a k` or `MultiplyInteger k a` where `k` is a bounded
    integer literal equal to `k'` and `boundedIntVal 64 Γ a`. -/
def matchMulExactLit (environment : List (VarId × Expr)) (k' : Int) : Expr → Option Expr
  | .App (.App (.Builtin .MultiplyInteger) a1) a2 =>
    match asBoundedIntLit a2 with
    | some k =>
      if k == k' && boundedIntVal 64 environment a1 then some a1
      else match asBoundedIntLit a1 with
        | some k2 =>
          if k2 == k' && boundedIntVal 64 environment a2 then some a2 else none
        | none => none
    | none =>
      match asBoundedIntLit a1 with
      | some k =>
        if k == k' && boundedIntVal 64 environment a2 then some a2 else none
      | none => none
  | _ => none

/-- Check whether `e` is a bounded integer literal `b` satisfying `0 ≤ b && b < k'`. -/
def isRemainderLit (k' : Int) (expression : Expr) : Bool :=
  match asBoundedIntLit expression with
  | some b => decide (0 ≤ b) && decide (b < k')
  | none => false

/-- Extract `a` from `AddInteger (a*k) b` or `AddInteger b (a*k)` (all `MultiplyInteger`
    operand orders) where `k == k'` and `b` is a bounded integer literal with `0 ≤ b < k'`. -/
def matchDivMulAdd (environment : List (VarId × Expr)) (k' : Int) : Expr → Option Expr
  | .App (.App (.Builtin .AddInteger) l1) l2 =>
    match matchMulExactLit environment k' l1 with
    | some a =>
      if isRemainderLit k' l2 then some a else none
    | none =>
      match matchMulExactLit environment k' l2 with
      | some a =>
        if isRemainderLit k' l1 then some a else none
      | none => none
  | _ => none

/-- Local integer sign, parity, left-literal reassociation, comparison normalization,
    and modulo/division multiple-elimination rewrites under dominating `Γ`. -/
def intSignParityRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin builtin) left) right =>
    match builtin with
    | .SubtractInteger =>
      match asBoundedIntLit left with
      | some c2 =>
        match matchAddBoundedLit environment right with
        | some (x, c1) =>
          match boundedIntConst (c2 - c1) with
          | some c' => intBinApp .SubtractInteger c' x
          | none => expression
        | none =>
          match matchSubLeftBoundedLit environment right with
          | some (c1, x) =>
            match boundedIntConst (c2 - c1) with
            | some c' => intBinApp .AddInteger c' x
            | none => expression
          | none =>
            match matchSubRightBoundedLit environment right with
            | some (x, c1) =>
              match boundedIntConst (c2 + c1) with
              | some c' => intBinApp .SubtractInteger c' x
              | none => expression
            | none => expression
      | none =>
        match asBoundedIntLit right with
        | some c2 =>
          match matchSubLeftBoundedLit environment left with
          | some (c1, x) =>
            match boundedIntConst (c1 - c2) with
            | some c' => intBinApp .SubtractInteger c' x
            | none => expression
          | none => expression
        | none => expression
    | .AddInteger =>
      match asBoundedIntLit right with
      | some c2 =>
        match matchSubLeftBoundedLit environment left with
        | some (c1, x) =>
          match boundedIntConst (c1 + c2) with
          | some c' => intBinApp .SubtractInteger c' x
          | none => expression
        | none => expression
      | none =>
        match asBoundedIntLit left with
        | some c2 =>
          match matchSubLeftBoundedLit environment right with
          | some (c1, x) =>
            match boundedIntConst (c1 + c2) with
            | some c' => intBinApp .SubtractInteger c' x
            | none => expression
          | none => expression
        | none => expression
    | .MultiplyInteger =>
      match asBoundedIntLit right with
      | some c =>
        match matchZeroNeg left with
        | some x =>
          if boundedIntVal 64 environment x then
            match boundedIntConst (-c) with
            | some nc => intBinApp .MultiplyInteger x nc
            | none => expression
          else expression
        | none => expression
      | none =>
        match asBoundedIntLit left with
        | some c =>
          match matchZeroNeg right with
          | some x =>
            if boundedIntVal 64 environment x then
              match boundedIntConst (-c) with
              | some nc => intBinApp .MultiplyInteger x nc
              | none => expression
            else expression
          | none => expression
        | none => expression
    | .EqualsInteger =>
      match asBoundedIntLit right with
      | some c2 =>
        match matchSubLeftBoundedLit environment left with
        | some (c1, x) =>
          match boundedIntConst (c1 - c2) with
          | some c' => intBinApp .EqualsInteger x c'
          | none => expression
        | none => expression
      | none =>
        match asBoundedIntLit left with
        | some c2 =>
          match matchSubLeftBoundedLit environment right with
          | some (c1, x) =>
            match boundedIntConst (c1 - c2) with
            | some c' => intBinApp .EqualsInteger x c'
            | none => expression
          | none => expression
        | none => expression
    | .LessThanInteger | .LessThanEqualsInteger =>
      match asBoundedIntLit right with
      | some c2 =>
        match matchSubLeftBoundedLit environment left with
        | some (c1, x) =>
          match boundedIntConst (c1 - c2) with
          | some c' => intBinApp builtin c' x
          | none => expression
        | none => expression
      | none =>
        match asBoundedIntLit left with
        | some c2 =>
          match matchSubLeftBoundedLit environment right with
          | some (c1, x) =>
            match boundedIntConst (c1 - c2) with
            | some c' => intBinApp builtin x c'
            | none => expression
          | none => expression
        | none => expression
    | .ModInteger =>
      match asNonZeroBoundedIntLit right with
      | some k' =>
        match matchModMulAdd environment k' left with
        | some b => intBinApp .ModInteger b right
        | none => expression
      | none => expression
    | .DivideInteger =>
      match asPosBoundedIntLit right with
      | some k' =>
        match matchDivMulAdd environment k' left with
        | some a => a
        | none => expression
      | none => expression
    | _ => expression
  | _ => expression

mutual
  /-- Bottom-up integer sign, parity, and reassociation simplification tracking
      dominating binding facts and clearing shadowed binders. -/
  def intSignParityWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := intSignParityBindings environment bindings
      let body' := intSignParityWalk processed.2 body
      .Let processed.1 body'
    | .Lam binder body => .Lam binder (intSignParityWalk (envCleared binder environment) body)
    | .Fix binder body => .Fix binder (intSignParityWalk (envCleared binder environment) body)
    | .App function argument =>
      intSignParityRewrite environment
        (.App (intSignParityWalk environment function) (intSignParityWalk environment argument))
    | .Force body => .Force (intSignParityWalk environment body)
    | .Delay body => .Delay (intSignParityWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => intSignParityWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (intSignParityWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => intSignParityWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment
      while clearing any shadowed earlier binding for `binder`. -/
  def intSignParityBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := intSignParityWalk available rhs
      let processed := intSignParityBindings ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.IntegerSignParityAlgebra

namespace Moist.MIR.Advanced

/-- `W2-M39` (`IntegerSignParityAlgebra`): simplify left-literal subtraction/addition
    reassociation, negated factor multiplication absorption, `(c1 - x) cmp c2` comparison
    normalization, and `ModInteger`/`DivideInteger` multiple-elimination.
    Establishes unique binders and verifies well-scopedness before rewriting. -/
def simplifyIntSignParity (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then IntegerSignParityAlgebra.intSignParityWalk [] unique else unique

end Moist.MIR.Advanced
