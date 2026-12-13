import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.ArrayAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree mkConsCompatible)

/-! # Pass W2-M2: Array & `ListToArray` Algebraic Simplifications (`simplifyArrayAlgebra`)

Bottom-up rewrites under dominating `Γ : List (VarId × Expr)` preserving evaluation order,
errors, divergence, traces, and Variant E bounds (`int64Ok`, `cIntegerOk`):

1. `LengthOfArray (.Lit (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy')))`
   when `elemTy == elemTy'` ⟶ `.Lit (.Integer items.length, .AtomicType .TypeInteger)`.
2. `IndexArray (.Lit (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy'))) (.Lit (.Integer i, .AtomicType .TypeInteger))`
   when `elemTy == elemTy' && int64Ok i && 0 ≤ i`, `items[i.toNat]? = some c`, and
   `constType c == elemTy` ⟶ `.Lit (c, elemTy)`.
3. `LengthOfArray (ListToArray (MkCons h t))` when
   `mkConsCompatible Γ h t && knownBoundedList 64 (2 ^ 64 - 2) Γ t && totalWithFacts 64 Γ h && semanticTraceFree h`
   ⟶ `AddInteger 1 (LengthOfArray (ListToArray t))`.
4. `LengthOfArray (ListToArray (MkNilData u))` / `MkNilPairData u` when `knownUnit 64 Γ u`
   ⟶ `retainEvalTraceFree base Γ u (.Lit (.Integer 0, .AtomicType .TypeInteger))`.
5. `IndexArray (ListToArray (MkCons h t)) (.Lit (.Integer 0, _))` when
   `mkConsCompatible Γ h t && totalWithFacts 64 Γ t && semanticTraceFree t` ⟶ `h`.
6. `IndexArray (ListToArray (MkCons h t)) (.Lit (.Integer k, _))` when
   `0 < k && int64Ok k && mkConsCompatible Γ h t && totalWithFacts 64 Γ h && semanticTraceFree h`
   ⟶ `IndexArray (ListToArray t) (.Lit (.Integer (k - 1), .AtomicType .TypeInteger))`.
7. `LessThanInteger (LengthOfArray arr) 0` when
   `knownBoundedArray 64 (2 ^ 64) Γ arr && totalWithFacts 64 Γ arr && semanticTraceFree arr`
   ⟶ `.Lit (.Bool false, .AtomicType .TypeBool)`;
   `LessThanEqualsInteger 0 (LengthOfArray arr)` under the same conditions
   ⟶ `.Lit (.Bool true, .AtomicType .TypeBool)`.
-/

@[irreducible] def maxArrayBound : Nat := 2 ^ 64

@[irreducible] def maxArrayTailBound : Nat := 2 ^ 64 - 2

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

/-- Values known to evaluate (when halting) to a `ConstArray` constant. -/
def knownArray : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ConstArray _ _, .TypeOperator (.TypeArray _)) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownArray fuel environment entry.2)
    | .App function _ =>
      resolveHead fuel environment function == .Force (.Builtin .ListToArray)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownArray fuel environment)
    | _ => false

/-- Length-bounded list predicate guaranteeing `length < maxLen` (excluding unbounded
    `UnListData`/`UnMapData` and arbitrary `.Var` chains). -/
def knownBoundedList : Nat → Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _, _ => false
  | fuel + 1, maxLen, environment, expression =>
    match expression with
    | .Lit (.ConstList _ items, _) => decide (items.length < maxLen)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownBoundedList fuel maxLen environment entry.2)
    | .App function argument =>
      match resolveHead fuel environment function with
      | .Builtin .MkNilData | .Builtin .MkNilPairData => decide (0 < maxLen)
      | .App (.Force (.Builtin .MkCons)) _ =>
        decide (1 < maxLen) && knownBoundedList fuel (maxLen - 1) environment argument
      | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownBoundedList fuel maxLen environment)
    | _ => false

/-- Length-bounded array predicate guaranteeing `length < maxLen` (so `LengthOfArray`
    satisfies `cIntegerOk` in Variant E when `maxLen ≤ 2 ^ 64`). -/
def knownBoundedArray : Nat → Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _, _ => false
  | fuel + 1, maxLen, environment, expression =>
    match expression with
    | .Lit (.ConstArray _ items, .TypeOperator (.TypeArray _)) => decide (items.length < maxLen)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownBoundedArray fuel maxLen environment entry.2)
    | .App function argument =>
      resolveHead fuel environment function == .Force (.Builtin .ListToArray) &&
        knownBoundedList fuel maxLen environment argument
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownBoundedArray fuel maxLen environment)
    | _ => false

/-- Rules 1, 3, 4: `LengthOfArray` algebraic rewrites under dominating `Γ`. -/
def arrayLengthRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  match expression with
  | .App (.Force (.Builtin .LengthOfArray))
      (.Lit (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy'))) =>
    if elemTy == elemTy' then
      .Lit (.Integer (Int.ofNat items.length), .AtomicType .TypeInteger)
    else expression
  | .App (.Force (.Builtin .LengthOfArray))
      (.App (.Force (.Builtin .ListToArray))
        (.App (.App (.Force (.Builtin .MkCons)) h) t)) =>
    if mkConsCompatible environment h t &&
        knownBoundedList 64 maxArrayTailBound environment t &&
        totalWithFacts 64 environment h && semanticTraceFree h then
      .App (.App (.Builtin .AddInteger) (.Lit (.Integer 1, .AtomicType .TypeInteger)))
        (.App (.Force (.Builtin .LengthOfArray)) (.App (.Force (.Builtin .ListToArray)) t))
    else expression
  | .App (.Force (.Builtin .LengthOfArray))
      (.App (.Force (.Builtin .ListToArray)) (.App (.Builtin .MkNilData) u)) =>
    if knownUnit 64 environment u then
      retainEvalTraceFree base environment u (.Lit (.Integer 0, .AtomicType .TypeInteger))
    else expression
  | .App (.Force (.Builtin .LengthOfArray))
      (.App (.Force (.Builtin .ListToArray)) (.App (.Builtin .MkNilPairData) u)) =>
    if knownUnit 64 environment u then
      retainEvalTraceFree base environment u (.Lit (.Integer 0, .AtomicType .TypeInteger))
    else expression
  | _ => expression

/-- Rules 2, 5, 6: `IndexArray` algebraic rewrites under dominating `Γ`. -/
def arrayIndexRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Force (.Builtin .IndexArray))
      (.Lit (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy'))))
      (.Lit (.Integer i, .AtomicType .TypeInteger)) =>
    if elemTy == elemTy' && Moist.CEK.int64Ok i && 0 ≤ i then
      match items[i.toNat]? with
      | some c => if constType c == elemTy then .Lit (c, elemTy) else expression
      | none => expression
    else expression
  | .App (.App (.Force (.Builtin .IndexArray))
      (.App (.Force (.Builtin .ListToArray))
        (.App (.App (.Force (.Builtin .MkCons)) h) t)))
      (.Lit (.Integer k, _)) =>
    if k == 0 then
      if mkConsCompatible environment h t &&
          totalWithFacts 64 environment t && semanticTraceFree t then
        h
      else expression
    else if 0 < k && Moist.CEK.int64Ok k then
      if mkConsCompatible environment h t &&
          totalWithFacts 64 environment h && semanticTraceFree h then
        .App (.App (.Force (.Builtin .IndexArray)) (.App (.Force (.Builtin .ListToArray)) t))
          (.Lit (.Integer (k - 1), .AtomicType .TypeInteger))
      else expression
    else expression
  | _ => expression

/-- Rule 7: `LengthOfArray` non-negativity comparison rewrites under dominating `Γ`. -/
def arrayCmpRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .LessThanInteger) (.App (.Force (.Builtin .LengthOfArray)) arr))
      (.Lit (.Integer 0, .AtomicType .TypeInteger)) =>
    if knownBoundedArray 64 maxArrayBound environment arr &&
        totalWithFacts 64 environment arr && semanticTraceFree arr then
      .Lit (.Bool false, .AtomicType .TypeBool)
    else expression
  | .App (.App (.Builtin .LessThanEqualsInteger) (.Lit (.Integer 0, .AtomicType .TypeInteger)))
      (.App (.Force (.Builtin .LengthOfArray)) arr) =>
    if knownBoundedArray 64 maxArrayBound environment arr &&
        totalWithFacts 64 environment arr && semanticTraceFree arr then
      .Lit (.Bool true, .AtomicType .TypeBool)
    else expression
  | _ => expression

/-- Combined local Array and `ListToArray` algebraic rewrites under dominating `Γ`. -/
def arrayAlgebraRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  arrayCmpRewrite environment
    (arrayIndexRewrite environment
      (arrayLengthRewrite base environment expression))

mutual
  /-- Bottom-up Array algebraic simplification tracking dominating `let` bindings. -/
  def arrayAlgebraWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := arrayAlgebraBindings base environment bindings
      let body' := arrayAlgebraWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (arrayAlgebraWalk base environment body)
    | .Fix binder body => .Fix binder (arrayAlgebraWalk base environment body)
    | .App function argument =>
      arrayAlgebraRewrite base environment
        (.App (arrayAlgebraWalk base environment function)
          (arrayAlgebraWalk base environment argument))
    | .Force body => .Force (arrayAlgebraWalk base environment body)
    | .Delay body => .Delay (arrayAlgebraWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => arrayAlgebraWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (arrayAlgebraWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => arrayAlgebraWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`. -/
  def arrayAlgebraBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := arrayAlgebraWalk base available rhs
      let processed := arrayAlgebraBindings base ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ArrayAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M2: Array and `ListToArray` algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyArrayAlgebra (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (ArrayAlgebra.arrayAlgebraWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
