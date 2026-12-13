import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.BitwiseArrayValue

namespace Moist.MIR.Advanced.ControlChoiceAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess constructorPair
  knownBoolean totalWithFacts exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree
  mkConsCompatible)
open Moist.MIR.Advanced.BitwiseArrayValue (knownUnit)

local notation "knownList" => Moist.MIR.Advanced.ByteListAlgebra.knownList

/-! # Pass W2-M11: Control & Choice Algebraic Simplifications (`simplifyControlChoice`)

Simplifies unforced pure `ChooseList` and `ChooseData`, `ChooseUnit` / `Case` on
`Unit`, and invalid constructor-count `Case` eliminations under dominating
shape facts `Γ`, preserving evaluation order, errors, divergence, and traces:

1. Unforced pure `ChooseList`: `.App (.App (.App sel xs) e) n` where
   `resolveHead 64 Γ sel == .Force (.Force (.Builtin .ChooseList))` and
   `isPure e && isPure n && !(isDelay e && isDelay n)`:
   - `xs = .Lit (.ConstList _ l, _)` ⟶ `if l.isEmpty then e else n`
   - `xs = MkCons h t` (`mkConsCompatible Γ h t`)
     ⟶ `retainEvalTraceFree base Γ h (retainEvalTraceFree base Γ t n)`
   - `xs = MkNilData u` or `MkNilPairData u` (`knownUnit 64 Γ u`)
     ⟶ `retainEvalTraceFree base Γ u e`
   - `knownList 64 Γ xs` ⟶ `.Case (.App (.Force (.Builtin .NullList)) xs) [n, e]`
2. Unforced pure `ChooseData`: `.App (.App (.App (.App (.App (.App sel d) c) m) l) i) b`
   where `resolveHead 64 Γ sel == .Force (.Builtin .ChooseData)` and
   `[c, m, l, i, b].all isPure && !([c, m, l, i, b].all isDelay)`:
   - `d = .Lit (.Data datum, _)` ⟶ matching arm (`c`, `m`, `l`, `i`, or `b`)
   - `d = .App (.Builtin .ValueData) v` (`knownWellFormedValueLocal 64 Γ v`)
     ⟶ `retainEvalTraceFree base Γ d m`
3. `ChooseUnit u (.Lit (.Unit, .AtomicType .TypeUnit))` when `knownUnit 64 Γ u`
   (no purity requirement on `u`) ⟶ `u`.
4. `Case u [.Lit (.Unit, .AtomicType .TypeUnit)]` when `knownUnit 64 Γ u`
   (no purity requirement on `u`) ⟶ `u`.
5. Invalid constructor count `Case`: `.Case scrut alts` when
   `totalWithFacts 64 Γ scrut && semanticTraceFree scrut` and
   `((knownBoolean 64 Γ scrut && alts.length > 2) ||
     (knownUnit 64 Γ scrut && alts.length > 1) ||
     (constructorPair 64 Γ scrut && alts.length > 1))`
   ⟶ `.Error` (explicitly excludes `knownList`).
-/

def isDelay : Expr → Bool
  | .Delay _ => true
  | _ => false

def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

/-- Self-contained well-formed `Value` recognizer (without importing `ValueAlgebra`):
    accepts `Value` literals passing `Moist.Plutus.Value.build?`, saturated
    `UnValueData`, saturated `InsertCoin`/`ScaleValue`/`UnionValue` on well-formed
    `Value` arguments, `.Var` bindings, and non-empty `Case` of well-formed `Value`s. -/
def knownWellFormedValueLocal : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Value entries, _) => (Moist.Plutus.Value.build? entries).isSome
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownWellFormedValueLocal fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match builtinProtocolAfterSuccess head with
      | some (.UnValueData, remaining) =>
        remaining.head == .argV && remaining.isFinal
      | some (.InsertCoin, remaining)
      | some (.ScaleValue, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
          knownWellFormedValueLocal fuel environment argument
      | some (.UnionValue, remaining) =>
        if remaining.head == .argV && remaining.isFinal then
          match head with
          | .App _ first =>
            knownWellFormedValueLocal fuel environment first &&
              knownWellFormedValueLocal fuel environment argument
          | _ => false
        else false
      | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownWellFormedValueLocal fuel environment)
    | _ => false

/-- Rule 1: Unforced pure `ChooseList`. -/
def chooseListRewrite (base : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App sel xs) e) n =>
    if resolveHead 64 environment sel == .Force (.Force (.Builtin .ChooseList)) &&
        isPure e && isPure n && !(isDelay e && isDelay n) then
      match xs with
      | .Lit (.ConstList _ l, _) => if l.isEmpty then e else n
      | .App (.App mkCons h) t =>
        if resolveHead 64 environment mkCons == .Force (.Builtin .MkCons) &&
            mkConsCompatible environment h t then
          retainEvalTraceFree base environment h (retainEvalTraceFree base environment t n)
        else if knownList 64 environment xs then
          .Case (.App (.Force (.Builtin .NullList)) xs) [n, e]
        else expression
      | .App mkNil u =>
        if (resolveHead 64 environment mkNil == .Builtin .MkNilData ||
              resolveHead 64 environment mkNil == .Builtin .MkNilPairData) &&
            knownUnit 64 environment u then
          retainEvalTraceFree base environment u e
        else if knownList 64 environment xs then
          .Case (.App (.Force (.Builtin .NullList)) xs) [n, e]
        else expression
      | _ =>
        if knownList 64 environment xs then
          .Case (.App (.Force (.Builtin .NullList)) xs) [n, e]
        else expression
    else expression
  | _ => expression

/-- Rule 2: Unforced pure `ChooseData`. -/
def chooseDataRewrite (base : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App (.App (.App (.App sel d) c) m) l) i) b =>
    if resolveHead 64 environment sel == .Force (.Builtin .ChooseData) &&
        [c, m, l, i, b].all isPure && !([c, m, l, i, b].all isDelay) then
      match d with
      | .Lit (.Data datum, _) =>
        match datum with
        | .Constr _ _ => c
        | .Map _ => m
        | .List _ => l
        | .I _ => i
        | .B _ => b
      | .App valueDataFn v =>
        if resolveHead 64 environment valueDataFn == .Builtin .ValueData &&
            knownWellFormedValueLocal 64 environment v then
          retainEvalTraceFree base environment d m
        else expression
      | _ => expression
    else expression
  | _ => expression

/-- Rule 3: `ChooseUnit u () ⟶ u` when `knownUnit 64 Γ u` (no purity requirement on `u`). -/
def chooseUnitRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App sel u) (.Lit (.Unit, .AtomicType .TypeUnit)) =>
    if resolveHead 64 environment sel == .Force (.Builtin .ChooseUnit) &&
        knownUnit 64 environment u then
      u
    else expression
  | _ => expression

/-- Rules 4 & 5: `Case u [()] ⟶ u` when `knownUnit 64 Γ u` (no purity requirement on `u`),
    and invalid constructor-count `Case scrut alts ⟶ .Error` (excluding `knownList`). -/
def caseChoiceRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Case u [.Lit (.Unit, .AtomicType .TypeUnit)] =>
    if knownUnit 64 environment u then u else expression
  | .Case scrut alts =>
    if totalWithFacts 64 environment scrut && semanticTraceFree scrut &&
        ((knownBoolean 64 environment scrut && alts.length > 2) ||
         (knownUnit 64 environment scrut && alts.length > 1) ||
         (constructorPair 64 environment scrut && alts.length > 1)) then
      .Error
    else expression
  | _ => expression

/-- Combined local rewrites at `.App` nodes under dominating `environment`. -/
def controlChoiceAppRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  chooseUnitRewrite environment
    (chooseDataRewrite base environment
      (chooseListRewrite base environment expression))

mutual
  /-- Bottom-up control/choice algebraic simplification tracking dominating bindings. -/
  def controlChoiceWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := controlChoiceBindings base environment bindings
      let body' := controlChoiceWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body =>
      .Lam binder (controlChoiceWalk base (envCleared binder environment) body)
    | .Fix binder body =>
      .Fix binder (controlChoiceWalk base (envCleared binder environment) body)
    | .App function argument =>
      controlChoiceAppRewrite base environment
        (.App (controlChoiceWalk base environment function)
          (controlChoiceWalk base environment argument))
    | .Force body => .Force (controlChoiceWalk base environment body)
    | .Delay body => .Delay (controlChoiceWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => controlChoiceWalk base environment field)
    | .Case scrutinee alternatives =>
      caseChoiceRewrite environment
        (.Case (controlChoiceWalk base environment scrutinee)
          (alternatives.attach.map fun ⟨alternative, _⟩ =>
            controlChoiceWalk base environment alternative))
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def controlChoiceBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := controlChoiceWalk base available rhs
      let processed := controlChoiceBindings base ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ControlChoiceAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M11: Control and choice algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyControlChoice (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (ControlChoiceAlgebra.controlChoiceWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
