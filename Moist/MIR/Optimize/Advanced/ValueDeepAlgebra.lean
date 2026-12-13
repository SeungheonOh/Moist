import Moist.MIR.Optimize.Advanced.ValueAlgebra

namespace Moist.MIR.Advanced.ValueDeepAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt knownInteger)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownByteString boundedByteString
  retainEvalTraceFree)
open Moist.MIR.Advanced.ValueAlgebra (emptyValueLit isEmptyValueLit sameVarOrByteStringLit)

/-! # Pass W2-M22: Deep Value Algebraic Simplifications (`simplifyValueDeep`)

Deep algebraic identities on `Value`s under dominating shape facts `Γ`,
clearing shadowed binders from `Γ` on every binder (`Lam`, `Fix`, `Let`,
and `Case` lambda arms), and preserving evaluation order, errors, divergence,
traces, and Variant E / Value well-formedness invariants:

1. `ScaleValue k (Value [])` (`knownInteger 64 Γ k`)
   ⟶ `retainEvalTraceFree base Γ k (Value [])`.
2. `ValueContains big (Value [])` (`knownNonNegValue 64 Γ big`)
   ⟶ `retainEvalTraceFree base Γ big true`.
3. `ValueContains (Value []) (Value entries)`
   (`(Value.build? entries).isSome && !entries.isEmpty && Value.negativeAmounts entries == 0`)
   ⟶ `false`.
4. `LookupCoin c1 t1 (InsertCoin c2 t2 a v)` when `(c1, t1)` and `(c2, t2)` are identical
   `.Var`s or identical `.Lit (.ByteString _, .AtomicType .TypeByteString)` literals,
   `knownShortKey 64 Γ c1 && knownShortKey 64 Γ t1`, `a != 0 && Value.quantityOk a`,
   and `knownWellFormedValue 64 Γ v`
   ⟶ `retainEvalTraceFree base Γ v a`.
5. `InsertCoin c1 t1 a1 (InsertCoin c2 t2 a2 v)` when `(c1, t1)` and `(c2, t2)` are identical
   `.Var`s or identical `.Lit (.ByteString _, .AtomicType .TypeByteString)` literals,
   `knownInteger 64 Γ a1 && isPure a1 && semanticTraceFree a1`, `knownWellFormedValue 64 Γ v`,
   and `((a2 == 0 && knownByteString 64 Γ c1 && knownByteString 64 Γ t1) ||
        (Value.quantityOk a2 && knownShortKey 64 Γ c1 && knownShortKey 64 Γ t1))`
   ⟶ `InsertCoin c1 t1 a1 v`.
6. `UnValueData (ValueData v)` when `knownWellFormedValue 64 Γ v` and
   `(maxValueSize 64 Γ v).any (· ≤ Value.valueDataMaxSize)`
   ⟶ `v`.
-/

/-- Clear a single shadowed binder from the dominating fact environment. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

/-- Reused normalized well-formed `Value` predicate from `ValueAlgebra`. -/
abbrev knownWellFormedValue := ValueAlgebra.knownWellFormedValue

/-- Values known to evaluate (when halting) to a well-formed `Value` constant
    with zero negative amounts, including `InsertCoin`, `ScaleValue`, and `UnionValue`. -/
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
    | .App function argument =>
      let head := resolveHead fuel environment function
      match builtinProtocolAfterSuccess head with
      | some (.InsertCoin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match head with
        | .App _ (.Lit (.Integer a, _)) =>
          decide (0 ≤ a) && Moist.Plutus.Value.quantityOk a &&
            knownNonNegValue fuel environment argument
        | _ => false
      | some (.ScaleValue, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match head with
        | .App _ (.Lit (.Integer k, _)) =>
          decide (0 ≤ k) && knownNonNegValue fuel environment argument
        | _ => false
      | some (.UnionValue, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match head with
        | .App _ first =>
          knownNonNegValue fuel environment first &&
            knownNonNegValue fuel environment argument
        | _ => false
      | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownNonNegValue fuel environment)
    | _ => false

/-- ByteStrings known to satisfy `Value.keyOk` (`size ≤ 32`) when halting. -/
def knownShortKey : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString bs, _) => Moist.Plutus.Value.keyOk bs
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownShortKey fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match builtinProtocolAfterSuccess head with
      | some (.ReplicateByte, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match head with
        | .App _ (.Lit (.Integer n, _)) => decide (0 ≤ n) && decide (n ≤ 32)
        | _ => false
      | some (.SliceByteString, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match head with
        | .App _ (.Lit (.Integer len, _)) =>
          decide (0 ≤ len) && decide (len ≤ 32) && boundedByteString 64 environment argument
        | _ => false
      | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownShortKey fuel environment)
    | _ => false

/-- Maximum of an `Option Nat` measure over a non-empty list of expressions. -/
def maxOptionList (measure : Expr → Option Nat) : List Expr → Option Nat
  | [] => none
  | [item] => measure item
  | item :: rest => do
    let a ← measure item
    let b ← maxOptionList measure rest
    some (max a b)

/-- Conservative upper bound on `Moist.Plutus.Value.totalSize` of a `Value`. -/
def maxValueSize : Nat → List (VarId × Expr) → Expr → Option Nat
  | 0, _, _ => none
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Value entries, _) =>
      if (Moist.Plutus.Value.build? entries).isSome then
        some (Moist.Plutus.Value.totalSize entries)
      else none
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).bind
        (fun entry => maxValueSize fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match builtinProtocolAfterSuccess head with
      | some (.InsertCoin, remaining) =>
        if remaining.head == .argV && remaining.isFinal then
          (maxValueSize fuel environment argument).map (· + 1)
        else none
      | some (.ScaleValue, remaining) =>
        if remaining.head == .argV && remaining.isFinal then
          maxValueSize fuel environment argument
        else none
      | some (.UnionValue, remaining) =>
        if remaining.head == .argV && remaining.isFinal then
          match head with
          | .App _ first => do
            let s1 ← maxValueSize fuel environment first
            let s2 ← maxValueSize fuel environment argument
            some (s1 + s2)
          | _ => none
        else none
      | _ => none
    | .Case _ alternatives => maxOptionList (maxValueSize fuel environment) alternatives
    | _ => none

/-- Local deep Value algebraic rewrites under dominating facts `environment`. -/
def valueDeepRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .ScaleValue) factor) v =>
    if isEmptyValueLit v && knownInteger 64 environment factor then
      retainEvalTraceFree base environment factor emptyValueLit
    else expression
  | .App (.App (.Builtin .ValueContains) big) small =>
    if isEmptyValueLit small && knownNonNegValue 64 environment big then
      retainEvalTraceFree base environment big (.Lit (.Bool true, .AtomicType .TypeBool))
    else if isEmptyValueLit big then
      match small with
      | .Lit (.Value entries, .AtomicType .TypeValue) =>
        if (Moist.Plutus.Value.build? entries).isSome && !entries.isEmpty &&
            Moist.Plutus.Value.negativeAmounts entries == 0 then
          .Lit (.Bool false, .AtomicType .TypeBool)
        else expression
      | _ => expression
    else expression
  | .App (.App (.App (.Builtin .LookupCoin) c1) t1)
      (.App (.App (.App (.App (.Builtin .InsertCoin) c2) t2)
        (.Lit (.Integer amount, .AtomicType .TypeInteger))) v) =>
    if sameVarOrByteStringLit c1 c2 && sameVarOrByteStringLit t1 t2 &&
        knownShortKey 64 environment c1 && knownShortKey 64 environment t1 &&
        amount != 0 && Moist.Plutus.Value.quantityOk amount &&
        knownWellFormedValue 64 environment v then
      retainEvalTraceFree base environment v (.Lit (.Integer amount, .AtomicType .TypeInteger))
    else expression
  | .App (.App (.App (.App (.Builtin .InsertCoin) c1) t1) a1)
      (.App (.App (.App (.App (.Builtin .InsertCoin) c2) t2)
        (.Lit (.Integer a2, .AtomicType .TypeInteger))) v) =>
    if sameVarOrByteStringLit c1 c2 && sameVarOrByteStringLit t1 t2 &&
        knownInteger 64 environment a1 && isPure a1 && semanticTraceFree a1 &&
        knownWellFormedValue 64 environment v &&
        ((a2 == 0 && knownByteString 64 environment c1 && knownByteString 64 environment t1) ||
         (Moist.Plutus.Value.quantityOk a2 &&
           knownShortKey 64 environment c1 && knownShortKey 64 environment t1)) then
      .App (.App (.App (.App (.Builtin .InsertCoin) c1) t1) a1) v
    else expression
  | .App (.Builtin .UnValueData) (.App (.Builtin .ValueData) v) =>
    if knownWellFormedValue 64 environment v &&
        (maxValueSize 64 environment v).any (· ≤ Moist.Plutus.Value.valueDataMaxSize) then
      v
    else expression
  | _ => expression

mutual
  /-- Bottom-up deep Value algebraic simplification tracking dominating bindings
      and clearing shadowed binders from `environment`. -/
  def valueDeepWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := valueDeepBindings base environment bindings
      let body' := valueDeepWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (valueDeepWalk base (envCleared binder environment) body)
    | .Fix binder body => .Fix binder (valueDeepWalk base (envCleared binder environment) body)
    | .App function argument =>
      valueDeepRewrite base environment
        (.App (valueDeepWalk base environment function)
          (valueDeepWalk base environment argument))
    | .Force body => .Force (valueDeepWalk base environment body)
    | .Delay body => .Delay (valueDeepWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => valueDeepWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (valueDeepWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => valueDeepWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment
      while clearing any shadowed earlier binding for `binder`. -/
  def valueDeepBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := valueDeepWalk base available rhs
      let processed := valueDeepBindings base ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ValueDeepAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M22: Deep Value algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyValueDeep (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (ValueDeepAlgebra.valueDeepWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
