import Moist.MIR.Optimize.Advanced.ArrayAlgebra

namespace Moist.MIR.Advanced.ArrayDeepAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree)
open Moist.MIR.Advanced.ArrayAlgebra (knownArray knownBoundedArray maxArrayBound)

/-! # Pass W2-M29: Deep Array & `ListToArray` / `DropList` Algebraic Simplifications (`simplifyArrayDeep`)

Bottom-up rewrites under dominating `Γ : List (VarId × Expr)` clearing shadowed binders on
`Lam`, `Fix`, `Let`, and `Case` lambda binders, preserving evaluation order, errors, divergence,
traces, and Variant E bounds (`int64Ok`, `cIntegerOk`):

1. `LengthOfArray (ListToArray (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy'))))`
   when `elemTy == elemTy'` ⟶ `.Lit (.Integer items.length, .AtomicType .TypeInteger)` (any length, including `> 256`).
2. `IndexArray (ListToArray (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy')))) (.Lit (.Integer i, .AtomicType .TypeInteger))`
   when `elemTy == elemTy' && int64Ok i && 0 ≤ i`, `items[i.toNat]? = some c`, `constType c == elemTy`
   ⟶ `.Lit (c, elemTy)`.
3. `IndexArray (ListToArray (DropList (.Lit (.Integer n, _)) xs)) (.Lit (.Integer i, _))`
   when `0 ≤ n && 0 ≤ i && int64Ok n && int64Ok i && int64Ok (n + i) && knownList 64 Γ xs`
   ⟶ `IndexArray (ListToArray xs) (.Lit (.Integer (n + i), .AtomicType .TypeInteger))`.
4. `IndexArray arr (.Lit (.Integer i, _))`
   when `i < 0 && knownArray 64 Γ arr` ⟶ `retainEvalTraceFree base Γ arr .Error`.
5. Strict negative literal bounds on `LengthOfArray arr`
   (`knownBoundedArray (2^64) Γ arr && totalWithFacts 64 Γ arr && semanticTraceFree arr`,
   literal `k < 0 && k.natAbs < 2^64`):
   - `LessThanInteger (.Lit (.Integer k, _)) (LengthOfArray arr)` ⟶ `.Lit (.Bool true, .AtomicType .TypeBool)`
   - `LessThanEqualsInteger (LengthOfArray arr) (.Lit (.Integer k, _))` ⟶ `.Lit (.Bool false, .AtomicType .TypeBool)`
   - `EqualsInteger (LengthOfArray arr) (.Lit (.Integer k, _))` (and symmetric) ⟶ `.Lit (.Bool false, .AtomicType .TypeBool)`.
-/

/-- Clear a single shadowed binder from the dominating fact environment. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

/-- Rule 1: `LengthOfArray (ListToArray (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy'))))`
    ⟶ `.Lit (.Integer items.length, .AtomicType .TypeInteger)`. -/
def arrayDeepLengthStep : Expr → Option Expr
  | .App (.Force (.Builtin .LengthOfArray))
      (.App (.Force (.Builtin .ListToArray))
        (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy')))) =>
    if elemTy == elemTy' then
      some (.Lit (.Integer (Int.ofNat items.length), .AtomicType .TypeInteger))
    else none
  | _ => none

/-- Rule 2: `IndexArray (ListToArray (.Lit (.ConstList ...))) (.Lit (.Integer i, .AtomicType .TypeInteger))`
    ⟶ `.Lit (c, elemTy)`. -/
def arrayDeepConstIndexStep : Expr → Option Expr
  | .App (.App (.Force (.Builtin .IndexArray))
      (.App (.Force (.Builtin .ListToArray))
        (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy')))))
      (.Lit (.Integer i, .AtomicType .TypeInteger)) =>
    if elemTy == elemTy' && Moist.CEK.int64Ok i && 0 ≤ i then
      match items[i.toNat]? with
      | some c => if constType c == elemTy then some (.Lit (c, elemTy)) else none
      | none => none
    else none
  | _ => none

/-- Rule 3: `IndexArray (ListToArray (DropList (.Lit (.Integer n, _)) xs)) (.Lit (.Integer i, _))`
    ⟶ `IndexArray (ListToArray xs) (.Lit (.Integer (n + i), .AtomicType .TypeInteger))`. -/
def arrayDeepDropIndexStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Force (.Builtin .IndexArray))
      (.App (.Force (.Builtin .ListToArray))
        (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, _))) xs)))
      (.Lit (.Integer i, _)) =>
    if 0 ≤ n && 0 ≤ i && Moist.CEK.int64Ok n && Moist.CEK.int64Ok i &&
        Moist.CEK.int64Ok (n + i) && Moist.MIR.Advanced.ByteListAlgebra.knownList 64 environment xs then
      some (.App (.App (.Force (.Builtin .IndexArray)) (.App (.Force (.Builtin .ListToArray)) xs))
        (.Lit (.Integer (n + i), .AtomicType .TypeInteger)))
    else none
  | _ => none

/-- Rule 4: `IndexArray arr (.Lit (.Integer i, _))` when `i < 0 && knownArray 64 Γ arr`
    ⟶ `retainEvalTraceFree base Γ arr .Error`. -/
def arrayDeepNegIndexStep (base : Nat) (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Force (.Builtin .IndexArray)) arr) (.Lit (.Integer i, _)) =>
    if i < 0 && knownArray 64 environment arr then
      some (retainEvalTraceFree base environment arr .Error)
    else none
  | _ => none

/-- Guard for Rule 5: `k < 0`, `k.natAbs < 2^64`, and `arr` is a total, trace-free bounded array. -/
def isNegLengthBound (environment : List (VarId × Expr)) (k : Int) (arr : Expr) : Bool :=
  decide (k < 0) && decide (k.natAbs < 2 ^ 64) &&
    knownBoundedArray 64 maxArrayBound environment arr &&
    totalWithFacts 64 environment arr && semanticTraceFree arr

/-- Rule 5: Strict negative literal bounds on `LengthOfArray arr`. -/
def arrayDeepNegBoundStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .LessThanInteger) (.Lit (.Integer k, _)))
      (.App (.Force (.Builtin .LengthOfArray)) arr) =>
    if isNegLengthBound environment k arr then
      some (.Lit (.Bool true, .AtomicType .TypeBool))
    else none
  | .App (.App (.Builtin .LessThanEqualsInteger) (.App (.Force (.Builtin .LengthOfArray)) arr))
      (.Lit (.Integer k, _)) =>
    if isNegLengthBound environment k arr then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | .App (.App (.Builtin .EqualsInteger) (.App (.Force (.Builtin .LengthOfArray)) arr))
      (.Lit (.Integer k, _)) =>
    if isNegLengthBound environment k arr then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | .App (.App (.Builtin .EqualsInteger) (.Lit (.Integer k, _)))
      (.App (.Force (.Builtin .LengthOfArray)) arr) =>
    if isNegLengthBound environment k arr then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Combined single size-decreasing rewrite step (Rules 1–5) under dominating `Γ`. -/
def arrayDeepDecreasingStep (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Option Expr :=
  arrayDeepLengthStep expression
  <|> arrayDeepConstIndexStep expression
  <|> arrayDeepDropIndexStep environment expression
  <|> arrayDeepNegIndexStep base environment expression
  <|> arrayDeepNegBoundStep environment expression

theorem arrayDeepLengthStep_decreases {expression next : Expr}
    (h : arrayDeepLengthStep expression = some next) :
    exprSize next < exprSize expression := by
  unfold arrayDeepLengthStep at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; omega
    · cases h
  · cases h

theorem arrayDeepConstIndexStep_decreases {expression next : Expr}
    (h : arrayDeepConstIndexStep expression = some next) :
    exprSize next < exprSize expression := by
  unfold arrayDeepConstIndexStep at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; simp only [exprSize]; omega
        · cases h
      · cases h
    · cases h
  · cases h

theorem arrayDeepDropIndexStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : arrayDeepDropIndexStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold arrayDeepDropIndexStep at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; omega
    · cases h
  · cases h

theorem retainEvalTraceFree_error_size (base : Nat) (environment : List (VarId × Expr)) (arr : Expr) :
    exprSize (retainEvalTraceFree base environment arr .Error) ≤ 2 + exprSize arr := by
  unfold retainEvalTraceFree
  split
  · simp only [exprSize]; have := exprSize_pos arr; omega
  · simp only [exprSize, exprSizeBinds]; omega

theorem arrayDeepNegIndexStep_decreases {base : Nat} {environment : List (VarId × Expr)}
    {expression next : Expr}
    (h : arrayDeepNegIndexStep base environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold arrayDeepNegIndexStep at h
  split at h
  · rename_i arr _ _
    split at h
    · cases h
      have hsz := retainEvalTraceFree_error_size base environment arr
      simp only [exprSize]; omega
    · cases h
  · cases h

theorem arrayDeepNegBoundStep_decreases {environment : List (VarId × Expr)}
    {expression next : Expr}
    (h : arrayDeepNegBoundStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold arrayDeepNegBoundStep at h
  split at h <;> first
    | cases h
    | (split at h
       · cases h; simp only [exprSize]; have := exprSize_pos ‹Expr›; omega
       · cases h)

theorem arrayDeepDecreasingStep_decreases {base : Nat} {environment : List (VarId × Expr)}
    {expression next : Expr}
    (h : arrayDeepDecreasingStep base environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold arrayDeepDecreasingStep at h
  rcases h1 : arrayDeepLengthStep expression with _ | r1
  · rw [h1] at h
    rcases h2 : arrayDeepConstIndexStep expression with _ | r2
    · rw [h2] at h
      rcases h3 : arrayDeepDropIndexStep environment expression with _ | r3
      · rw [h3] at h
        rcases h4 : arrayDeepNegIndexStep base environment expression with _ | r4
        · rw [h4] at h
          exact arrayDeepNegBoundStep_decreases (by simpa [Option.orElse] using h)
        · rw [h4] at h; cases h; exact arrayDeepNegIndexStep_decreases h4
      · rw [h3] at h; cases h; exact arrayDeepDropIndexStep_decreases h3
    · rw [h2] at h; cases h; exact arrayDeepConstIndexStep_decreases h2
  · rw [h1] at h; cases h; exact arrayDeepLengthStep_decreases h1

/-- Iteratively apply size-decreasing deep Array rewrites (Rules 1–5) to fixpoint. -/
def arrayDeepLoop (base : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  if h : (arrayDeepDecreasingStep base environment expression).isSome then
    arrayDeepLoop base environment ((arrayDeepDecreasingStep base environment expression).get h)
  else expression
termination_by exprSize expression
decreasing_by
  exact arrayDeepDecreasingStep_decreases (Option.get_mem h)

mutual
  /-- Bottom-up deep Array algebraic simplification tracking dominating `let` bindings
      and clearing shadowed binders from `environment`. -/
  def arrayDeepWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := arrayDeepBindings base environment bindings
      let body' := arrayDeepWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (arrayDeepWalk base (envCleared binder environment) body)
    | .Fix binder body => .Fix binder (arrayDeepWalk base (envCleared binder environment) body)
    | .App function argument =>
      arrayDeepLoop base environment
        (.App (arrayDeepWalk base environment function)
          (arrayDeepWalk base environment argument))
    | .Force body => .Force (arrayDeepWalk base environment body)
    | .Delay body => .Delay (arrayDeepWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => arrayDeepWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (arrayDeepWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => arrayDeepWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`
      while clearing any shadowed earlier binding for `binder`. -/
  def arrayDeepBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := arrayDeepWalk base available rhs
      let processed := arrayDeepBindings base ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ArrayDeepAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M29: Deep Array and `ListToArray`/`DropList` algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyArrayDeep (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (ArrayDeepAlgebra.arrayDeepWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
