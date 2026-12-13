import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Pass W2-M41: `TailList` to `DropList` (`simplifyTailListToDropList`)

Purely local bottom-up pass (`rewriteBottomUp` via `tailDropRoot`) that replaces
`TailList` chains beneath an outer `HeadList` or `TailList` with a single `DropList`,
and coalesces `TailList` + `DropList` pairs beneath an outer `HeadList` or `TailList`.

Valid for ANY `xs` under both `SemVariant.C` and `SemVariant.E`:

1. `HeadList (TailList^k xs)` (`2 ≤ k < 2^63`) ⟶ `HeadList (DropList k xs)`.
2. `TailList (TailList^k xs)` (`2 ≤ k < 2^63`) ⟶ `TailList (DropList k xs)`.
3. For `0 ≤ n && n < 2^63 - 1`:
   - `HeadList (TailList (DropList (.Lit (.Integer n, _)) xs))`
     and `HeadList (DropList (.Lit (.Integer n, _)) (TailList xs))`
     ⟶ `HeadList (DropList (.Lit (.Integer (n + 1), .AtomicType .TypeInteger)) xs)`.
   - `TailList (TailList (DropList (.Lit (.Integer n, _)) xs))`
     and `TailList (DropList (.Lit (.Integer n, _)) (TailList xs))`
     ⟶ `TailList (DropList (.Lit (.Integer (n + 1), .AtomicType .TypeInteger)) xs)`.

`tailDropRoot` loops `tailDropRootStep` to fixpoint (terminating by `exprSize`)
so nested combinations reach fixpoint in a single pass.
-/

/-- Strip leading `TailList` applications, returning `(count, base)`. -/
def stripTailList : Expr → Nat × Expr
  | .App (.Force (.Builtin .TailList)) inner =>
    let (k, base) := stripTailList inner
    (k + 1, base)
  | e => (0, e)

/-- Apply `TailList` `k` times to `xs`. -/
def applyTailList : Nat → Expr → Expr
  | 0, xs => xs
  | k + 1, xs => .App (.Force (.Builtin .TailList)) (applyTailList k xs)

/-- Construct `DropList (.Lit (.Integer n, .AtomicType .TypeInteger)) xs`. -/
def mkDropList (n : Int) (xs : Expr) : Expr :=
  .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, .AtomicType .TypeInteger))) xs

theorem stripTailList_eq (e : Expr) :
    applyTailList (stripTailList e).1 (stripTailList e).2 = e := by
  unfold stripTailList
  split
  · rename_i inner
    have ih := stripTailList_eq inner
    dsimp only
    rw [applyTailList, ih]
  · rfl
termination_by sizeOf e

theorem stripTailList_size (e : Expr) :
    exprSize e = 3 * (stripTailList e).1 + exprSize (stripTailList e).2 := by
  unfold stripTailList
  split
  · rename_i inner
    have ih := stripTailList_size inner
    simp only [exprSize] at ih ⊢
    omega
  · simp
termination_by sizeOf e

/-- Single root rewrite step for `TailListToDropList`. -/
def tailDropRootStep (expression : Expr) : Option Expr :=
  match expression with
  | .App (.Force (.Builtin .HeadList)) inner =>
    match inner with
    | .App (.Force (.Builtin .TailList))
        (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, _))) xs) =>
      if 0 ≤ n && n < ((2 ^ 63 : Nat) : Int) - 1 then
        some (.App (.Force (.Builtin .HeadList)) (mkDropList (n + 1) xs))
      else none
    | .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, _)))
        (.App (.Force (.Builtin .TailList)) xs) =>
      if 0 ≤ n && n < ((2 ^ 63 : Nat) : Int) - 1 then
        some (.App (.Force (.Builtin .HeadList)) (mkDropList (n + 1) xs))
      else none
    | _ =>
      let (k, xs) := stripTailList inner
      if 2 ≤ k && k < 2 ^ 63 then
        some (.App (.Force (.Builtin .HeadList)) (mkDropList (Int.ofNat k) xs))
      else none
  | .App (.Force (.Builtin .TailList)) inner =>
    match inner with
    | .App (.Force (.Builtin .TailList))
        (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, _))) xs) =>
      if 0 ≤ n && n < ((2 ^ 63 : Nat) : Int) - 1 then
        some (.App (.Force (.Builtin .TailList)) (mkDropList (n + 1) xs))
      else none
    | .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, _)))
        (.App (.Force (.Builtin .TailList)) xs) =>
      if 0 ≤ n && n < ((2 ^ 63 : Nat) : Int) - 1 then
        some (.App (.Force (.Builtin .TailList)) (mkDropList (n + 1) xs))
      else none
    | _ =>
      let (k, xs) := stripTailList inner
      if 2 ≤ k && k < 2 ^ 63 then
        some (.App (.Force (.Builtin .TailList)) (mkDropList (Int.ofNat k) xs))
      else none
  | _ => none

theorem tailDropRootStep_decreases {expression next : Expr}
    (h : tailDropRootStep expression = some next) :
    exprSize next < exprSize expression := by
  unfold tailDropRootStep at h
  split at h
  · rename_i inner
    split at h
    · split at h
      · cases h; simp only [mkDropList, exprSize]; omega
      · cases h
    · split at h
      · cases h; simp only [mkDropList, exprSize]; omega
      · cases h
    · dsimp only at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hsize := stripTailList_size inner
        simp only [mkDropList, exprSize] at *
        omega
      · cases h
  · rename_i inner
    split at h
    · split at h
      · cases h; simp only [mkDropList, exprSize]; omega
      · cases h
    · split at h
      · cases h; simp only [mkDropList, exprSize]; omega
      · cases h
    · dsimp only at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hsize := stripTailList_size inner
        simp only [mkDropList, exprSize] at *
        omega
      · cases h
  · cases h

/-- Loop `tailDropRootStep` to fixpoint at the root. -/
def tailDropRoot (expression : Expr) : Expr :=
  if h : (tailDropRootStep expression).isSome then
    tailDropRoot ((tailDropRootStep expression).get h)
  else expression
termination_by exprSize expression
decreasing_by
  exact tailDropRootStep_decreases (Option.get_mem h)

/-- Pass W2-M41: Replace `TailList` chains and `TailList`/`DropList` pairs beneath
    `HeadList` or `TailList` with a single `DropList`. -/
def simplifyTailListToDropList (expression : Expr) : Expr :=
  rewriteBottomUp tailDropRoot (exprSize expression) expression

end Moist.MIR.Advanced
