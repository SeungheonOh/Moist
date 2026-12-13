import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.EqualArmsAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt knownBoolean knownInteger totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree boundedByteString knownData)

/-! # Pass M30: Equal-Arms & Length-Comparison Algebraic Simplifications (`simplifyEqualArms`)

Bottom-up rewrites under dominating `Γ : List (VarId × Expr)`:

1. **Identical `Case` arms on total, trace-free 0-field scrutinees (and all-`.Error` cases)**:
   - `.Case scrut (.Error :: rest)` when `rest.all (· == .Error)` and
     `totalWithFacts 64 Γ scrut && semanticTraceFree scrut`
     ⟶ `.Error` (valid regardless of field count).
   - `.Case scrut (first :: rest)` when `rest.all (alphaEq first)`,
     `totalWithFacts 64 Γ scrut && semanticTraceFree scrut`, and `scrut` is a
     sound 0-field scrutinee with valid arm count:
     * `knownUnit 64 Γ scrut` with single arm (`rest.isEmpty`),
     * `knownBoolean 64 Γ scrut` with 2 arms (`rest.length == 1`),
     * `resolveNullaryConstr 64 Γ scrut = some tag` with `tag < rest.length + 1`, or
     * `resolveNonNegIntLit 64 Γ scrut = some k` with `k.toNat < rest.length + 1`
     ⟶ `first`.

2. **Identical pure/delayed conditional builtin arms on total, trace-free known-type scrutinees**:
   - `.Force (.App (.App (.App sel c) (.Delay t)) (.Delay f))`
     (and unforced `.App (.App (.App sel c) t) f` when `!(isDelay t && isDelay f) && isPure t && isPure f`)
     where `resolveHead 64 Γ sel == .Force (.Builtin .IfThenElse)`, `alphaEq t f`,
     `knownBoolean 64 Γ c`, `totalWithFacts 64 Γ c`, `semanticTraceFree c`
     ⟶ `t`.
   - `.Force (.App (.App (.App sel xs) (.Delay e)) (.Delay n))`
     where `resolveHead 64 Γ sel == .Force (.Force (.Builtin .ChooseList))`, `alphaEq e n`,
     `knownList 64 Γ xs`, `totalWithFacts 64 Γ xs`, `semanticTraceFree xs`
     ⟶ `e`.
   - `.Force (.App (.App (.App (.App (.App (.App sel d) (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b))`
     where `resolveHead 64 Γ sel == .Force (.Builtin .ChooseData)`, `[m, l, i, b].all (alphaEq c)`,
     `knownData 64 Γ d`, `totalWithFacts 64 Γ d`, `semanticTraceFree d`
     ⟶ `c`.

3. **List `DropList` & non-negative length/popcount comparison algebraic rules**:
   - `DropList n (DropList m xs)` where `0 ≤ nv`, `0 ≤ mv`, `nv + mv < (2 ^ 63 : Nat)` and
     `knownList 64 Γ xs` ⟶ `DropList (nv + mv) xs`.
   - `DropList n (.Lit (.ConstList elemTy [], listTy))` where `int64Ok nv` and
     `listTy == .TypeOperator (.TypeList elemTy)` ⟶ `.Lit (.ConstList elemTy [], listTy)`.
   - `LessThanInteger (LengthOfByteString bs) 0` when
     `boundedByteString 64 Γ bs && totalWithFacts 64 Γ bs && semanticTraceFree bs`
     ⟶ `.Lit (.Bool false, .AtomicType .TypeBool)`.
   - `LessThanEqualsInteger 0 (LengthOfByteString bs)` when
     `boundedByteString 64 Γ bs && totalWithFacts 64 Γ bs && semanticTraceFree bs`
     ⟶ `.Lit (.Bool true, .AtomicType .TypeBool)`.
   - `LessThanInteger (CountSetBits bs) 0` when
     `boundedByteString 64 Γ bs && totalWithFacts 64 Γ bs && semanticTraceFree bs`
     ⟶ `.Lit (.Bool false, .AtomicType .TypeBool)`.
   - `LessThanEqualsInteger 0 (CountSetBits bs)` when
     `boundedByteString 64 Γ bs && totalWithFacts 64 Γ bs && semanticTraceFree bs`
     ⟶ `.Lit (.Bool true, .AtomicType .TypeBool)`.
-/

/-- Values known to evaluate (when halting) to `Unit`. -/
def knownUnit : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Unit, _) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownUnit fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownUnit fuel environment)
    | _ => false

/-- Direct or `Var`-resolved nullary constructor tag (`Constr tag []`). -/
def resolveNullaryConstr : Nat → List (VarId × Expr) → Expr → Option Nat
  | 0, _, _ => none
  | _ + 1, _, .Constr tag [] => some tag
  | fuel + 1, environment, .Var binder =>
    (environment.find? (fun entry => entry.1 == binder)).bind
      (fun entry => resolveNullaryConstr fuel environment entry.2)
  | _, _, _ => none

/-- Direct or `Var`-resolved non-negative integer literal. -/
def resolveNonNegIntLit : Nat → List (VarId × Expr) → Expr → Option Int
  | 0, _, _ => none
  | _ + 1, _, .Lit (.Integer k, _) =>
    if 0 ≤ k then some k else none
  | fuel + 1, environment, .Var binder =>
    (environment.find? (fun entry => entry.1 == binder)).bind
      (fun entry => resolveNonNegIntLit fuel environment entry.2)
  | _, _, _ => none

def isDelay : Expr → Bool
  | .Delay _ => true
  | _ => false

/-- Rule 1: Identical `Case` arms on total, trace-free 0-field scrutinees (and all-`.Error` cases). -/
def caseEqualArmsRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Case scrut (first :: rest) =>
    if totalWithFacts 64 environment scrut && semanticTraceFree scrut then
      if first == .Error && rest.all (· == .Error) then
        .Error
      else if rest.all (alphaEq first) then
        let altsLen := rest.length + 1
        let validZeroField :=
          (rest.isEmpty && knownUnit 64 environment scrut) ||
          (rest.length == 1 && knownBoolean 64 environment scrut) ||
          (resolveNullaryConstr 64 environment scrut).any (fun tag => decide (tag < altsLen)) ||
          (resolveNonNegIntLit 64 environment scrut).any (fun k => decide (k.toNat < altsLen))
        if validZeroField then first else expression
      else expression
    else expression
  | _ => expression

/-- Rule 2: Identical pure/delayed conditional builtin arms on total, trace-free known-type scrutinees. -/
def builtinEqualArmsRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Force (.App (.App (.App (.App (.App (.App sel d) (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b)) =>
    if resolveHead 64 environment sel == .Force (.Builtin .ChooseData) &&
        [m, l, i, b].all (alphaEq c) &&
        knownData 64 environment d &&
        totalWithFacts 64 environment d && semanticTraceFree d then
      c
    else expression
  | .Force (.App (.App (.App sel scrut) (.Delay a)) (.Delay b)) =>
    if resolveHead 64 environment sel == .Force (.Builtin .IfThenElse) &&
        alphaEq a b &&
        knownBoolean 64 environment scrut &&
        totalWithFacts 64 environment scrut && semanticTraceFree scrut then
      a
    else if resolveHead 64 environment sel == .Force (.Force (.Builtin .ChooseList)) &&
        alphaEq a b &&
        Moist.MIR.Advanced.ByteListAlgebra.knownList 64 environment scrut &&
        totalWithFacts 64 environment scrut && semanticTraceFree scrut then
      a
    else expression
  | .App (.App (.App sel c) t) f =>
    if !(isDelay t && isDelay f) &&
        resolveHead 64 environment sel == .Force (.Builtin .IfThenElse) &&
        isPure t && isPure f && alphaEq t f &&
        knownBoolean 64 environment c &&
        totalWithFacts 64 environment c && semanticTraceFree c then
      t
    else expression
  | _ => expression

/-- Rule 3: List `DropList` & non-negative length/popcount comparison algebraic rules. -/
def listCmpAlgebraRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer nv, .AtomicType .TypeInteger)))
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer mv, .AtomicType .TypeInteger))) xs) =>
    if 0 ≤ nv && 0 ≤ mv && nv + mv < ((2 ^ 63 : Nat) : Int) &&
        Moist.MIR.Advanced.ByteListAlgebra.knownList 64 environment xs then
      .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer (nv + mv), .AtomicType .TypeInteger))) xs
    else expression
  | .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer nv, .AtomicType .TypeInteger)))
      (.Lit (.ConstList elemTy [], listTy)) =>
    if Moist.CEK.int64Ok nv && listTy == .TypeOperator (.TypeList elemTy) then
      .Lit (.ConstList elemTy [], listTy)
    else expression
  | .App (.App (.Builtin .LessThanInteger) (.App (.Builtin .LengthOfByteString) bs))
      (.Lit (.Integer 0, .AtomicType .TypeInteger)) =>
    if boundedByteString 64 environment bs &&
        totalWithFacts 64 environment bs && semanticTraceFree bs then
      .Lit (.Bool false, .AtomicType .TypeBool)
    else expression
  | .App (.App (.Builtin .LessThanEqualsInteger) (.Lit (.Integer 0, .AtomicType .TypeInteger)))
      (.App (.Builtin .LengthOfByteString) bs) =>
    if boundedByteString 64 environment bs &&
        totalWithFacts 64 environment bs && semanticTraceFree bs then
      .Lit (.Bool true, .AtomicType .TypeBool)
    else expression
  | .App (.App (.Builtin .LessThanInteger) (.App (.Builtin .CountSetBits) bs))
      (.Lit (.Integer 0, .AtomicType .TypeInteger)) =>
    if boundedByteString 64 environment bs &&
        totalWithFacts 64 environment bs && semanticTraceFree bs then
      .Lit (.Bool false, .AtomicType .TypeBool)
    else expression
  | .App (.App (.Builtin .LessThanEqualsInteger) (.Lit (.Integer 0, .AtomicType .TypeInteger)))
      (.App (.Builtin .CountSetBits) bs) =>
    if boundedByteString 64 environment bs &&
        totalWithFacts 64 environment bs && semanticTraceFree bs then
      .Lit (.Bool true, .AtomicType .TypeBool)
    else expression
  | _ => expression

/-- Combined local equal-arms and list/comparison algebraic rewrite under dominating facts. -/
def equalArmsRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  listCmpAlgebraRewrite environment
    (builtinEqualArmsRewrite environment
      (caseEqualArmsRewrite environment expression))

mutual
  /-- Bottom-up equal-arms & algebraic simplification tracking dominating bindings. -/
  def equalArmsWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := equalArmsBindings environment bindings
      let body' := equalArmsWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (equalArmsWalk environment body)
    | .Fix binder body => .Fix binder (equalArmsWalk environment body)
    | .App function argument =>
      equalArmsRewrite environment
        (.App (equalArmsWalk environment function)
          (equalArmsWalk environment argument))
    | .Force body =>
      equalArmsRewrite environment (.Force (equalArmsWalk environment body))
    | .Delay body => .Delay (equalArmsWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => equalArmsWalk environment field)
    | .Case scrutinee alternatives =>
      equalArmsRewrite environment
        (.Case (equalArmsWalk environment scrutinee)
          (alternatives.attach.map fun ⟨alternative, _⟩ => equalArmsWalk environment alternative))
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def equalArmsBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := equalArmsWalk available rhs
      let processed := equalArmsBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.EqualArmsAlgebra

namespace Moist.MIR.Advanced

/-- Pass M30: Equal-arms & list/comparison algebraic simplification.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyEqualArms (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (EqualArmsAlgebra.equalArmsWalk [] unique)
  else unique

end Moist.MIR.Advanced
