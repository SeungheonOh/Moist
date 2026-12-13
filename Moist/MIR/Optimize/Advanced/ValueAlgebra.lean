import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.ValueAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownByteString isIntLitVal
  retainEvalTraceFree)

/-! # Pass W2-M1: Value Algebraic Simplifications (`simplifyValueAlgebra`)

Simplifies algebraic identities on `Value`s under dominating shape facts `Γ`,
preserving evaluation order, errors, divergence, traces, and Variant E / Value
well-formedness invariants:

1. `ScaleValue 0 v` (`knownValue 64 Γ v`) ⟶ `retainEvalTraceFree base Γ v (Value [])`.
2. `ScaleValue 1 v` (`knownWellFormedValue 64 Γ v`) ⟶ `v`.
3. `UnionValue v (Value [])` / `UnionValue (Value []) v` (`knownWellFormedValue 64 Γ v`) ⟶ `v`.
4. `LookupCoin c t (Value [])` (`knownByteString 64 Γ c && knownByteString 64 Γ t`)
   ⟶ `retainEvalTraceFree base Γ c (retainEvalTraceFree base Γ t 0)`.
5. `InsertCoin c t 0 (Value [])` (`knownByteString 64 Γ c && knownByteString 64 Γ t`)
   ⟶ `retainEvalTraceFree base Γ c (retainEvalTraceFree base Γ t (Value []))`.
6. `LookupCoin c1 t1 (InsertCoin c2 t2 0 v)` when `(c1, t1)` and `(c2, t2)` are identical
   `.Var`s or identical `ByteString` literals, `knownByteString` + `totalWithFacts` +
   `semanticTraceFree` on `c1, t1`, and `knownWellFormedValue 64 Γ v`
   ⟶ `retainEvalTraceFree base Γ v 0`.
7. `ValueContains (.Var x) (.Var y)` (`x == y && knownNonNegValue 64 Γ (.Var x)`) ⟶ `true`.
-/

/-- Builtins whose successful result is always a `Value` constant. -/
def valueBuiltin : BuiltinFun → Bool
  | .InsertCoin | .UnionValue | .ScaleValue | .UnValueData => true
  | _ => false

/-- Values known to evaluate (when halting) to a `Value` constant. -/
def knownValue : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Value _, .AtomicType .TypeValue) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownValue fuel environment entry.2)
    | .App function _ =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal && valueBuiltin builtin
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownValue fuel environment)
    | _ => false

/-- Values known to evaluate (when halting) to a normalized well-formed `Value`
    constant (`Moist.Plutus.Value.build? entries = some entries`: sorted keys,
    `keyOk`, nonempty inner maps, nonzero `quantityOk` amounts, no duplicate keys). -/
def knownWellFormedValue : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Value entries, _) => (Moist.Plutus.Value.build? entries).isSome
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownWellFormedValue fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match builtinProtocolAfterSuccess head with
      | some (.UnValueData, remaining) =>
        remaining.head == .argV && remaining.isFinal
      | some (.InsertCoin, remaining)
      | some (.ScaleValue, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
          knownWellFormedValue fuel environment argument
      | some (.UnionValue, remaining) =>
        if remaining.head == .argV && remaining.isFinal then
          match head with
          | .App _ first =>
            knownWellFormedValue fuel environment first &&
              knownWellFormedValue fuel environment argument
          | _ => false
        else false
      | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownWellFormedValue fuel environment)
    | _ => false

/-- Values known to evaluate (when halting) to a well-formed `Value` constant
    with zero negative amounts. -/
def knownNonNegValue : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Value entries, _) =>
      (Moist.Plutus.Value.build? entries).isSome &&
        Moist.Plutus.Value.negativeAmounts entries == 0
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownNonNegValue fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownNonNegValue fuel environment)
    | _ => false

def emptyValueLit : Expr := .Lit (.Value [], .AtomicType .TypeValue)

def zeroIntLit : Expr := .Lit (.Integer 0, .AtomicType .TypeInteger)

def isEmptyValueLit : Expr → Bool
  | .Lit (.Value entries, .AtomicType .TypeValue) => entries.isEmpty
  | _ => false

def sameVarOrByteStringLit : Expr → Expr → Bool
  | .Var x, .Var y => x == y
  | .Lit (.ByteString a, .AtomicType .TypeByteString),
    .Lit (.ByteString b, .AtomicType .TypeByteString) => a == b
  | _, _ => false

/-- Local Value algebraic rewrites under dominating facts `environment`. -/
def valueAlgebraRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .ScaleValue) factor) v =>
    if isIntLitVal factor 0 && knownValue 64 environment v then
      retainEvalTraceFree base environment v emptyValueLit
    else if isIntLitVal factor 1 && knownWellFormedValue 64 environment v then
      v
    else expression
  | .App (.App (.Builtin .UnionValue) v1) v2 =>
    if isEmptyValueLit v2 && knownWellFormedValue 64 environment v1 then v1
    else if isEmptyValueLit v1 && knownWellFormedValue 64 environment v2 then v2
    else expression
  | .App (.App (.App (.Builtin .LookupCoin) c1) t1) val =>
    if isEmptyValueLit val &&
        knownByteString 64 environment c1 && knownByteString 64 environment t1 then
      retainEvalTraceFree base environment c1
        (retainEvalTraceFree base environment t1 zeroIntLit)
    else
      match val with
      | .App (.App (.App (.App (.Builtin .InsertCoin) c2) t2) amount) v =>
        if isIntLitVal amount 0 &&
            sameVarOrByteStringLit c1 c2 && sameVarOrByteStringLit t1 t2 &&
            knownByteString 64 environment c1 && knownByteString 64 environment t1 &&
            knownWellFormedValue 64 environment v &&
            totalWithFacts 64 environment c1 && semanticTraceFree c1 &&
            totalWithFacts 64 environment t1 && semanticTraceFree t1 then
          retainEvalTraceFree base environment v zeroIntLit
        else expression
      | _ => expression
  | .App (.App (.App (.App (.Builtin .InsertCoin) c) t) amount) val =>
    if isIntLitVal amount 0 && isEmptyValueLit val &&
        knownByteString 64 environment c && knownByteString 64 environment t then
      retainEvalTraceFree base environment c
        (retainEvalTraceFree base environment t emptyValueLit)
    else expression
  | .App (.App (.Builtin .ValueContains) (.Var x)) (.Var y) =>
    if x == y && knownNonNegValue 64 environment (.Var x) then
      .Lit (.Bool true, .AtomicType .TypeBool)
    else expression
  | _ => expression

mutual
  /-- Bottom-up Value algebraic simplification tracking dominating bindings. -/
  def valueAlgebraWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := valueAlgebraBindings base environment bindings
      let body' := valueAlgebraWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (valueAlgebraWalk base environment body)
    | .Fix binder body => .Fix binder (valueAlgebraWalk base environment body)
    | .App function argument =>
      valueAlgebraRewrite base environment
        (.App (valueAlgebraWalk base environment function)
          (valueAlgebraWalk base environment argument))
    | .Force body => .Force (valueAlgebraWalk base environment body)
    | .Delay body => .Delay (valueAlgebraWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => valueAlgebraWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (valueAlgebraWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => valueAlgebraWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def valueAlgebraBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := valueAlgebraWalk base available rhs
      let processed := valueAlgebraBindings base ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ValueAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M1: Value algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyValueAlgebra (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (ValueAlgebra.valueAlgebraWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
