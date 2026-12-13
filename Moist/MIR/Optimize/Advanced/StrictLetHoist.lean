import Moist.MIR.Optimize.Purity
import Moist.MIR.Optimize.Safety
import Moist.MIR.Optimize.Advanced.Traversal
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.ANF

namespace Moist.MIR.Advanced

open Moist.Plutus.Term
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)

/-! # Strict-Context Let Hoisting (`hoistStrictLets`)

Complements `normalizeLets` (`LetNormalize.lean`) by hoisting `.Let` expressions
across **non-atomic** pure, semantically trace-free left-hand evaluations in
strict application and constructor contexts (`W2-M13`):

1. `.App fn (.Let bs arg)` when `!fn.isAtom && isPure fn && semanticTraceFree fn &&
   bs.all (fun b => !(freeVars fn).contains b.1)`
   ⟶ `wrapLet bs (.App fn arg)` (iterated for nested `.Let`s).
2. `.Constr tag fields` when `fields = prefix ++ (.Let bs e) :: suffix` where
   `prefix.all (fun p => isPure p && semanticTraceFree p)` and
   `bs.all (fun b => prefix.all (fun p => !(freeVars p).contains b.1) &&
   suffix.all (fun s => !(freeVars s).contains b.1))`
   ⟶ `wrapLet bs (.Constr tag (prefix ++ e :: suffix))` (iterated across
   nested and subsequent hoistable `.Let` fields).

Note: `.Lam` nodes are preserved verbatim by `hoistStrictLetsRoot` so `Fix`
retains its mandatory outer `.Lam`. `hoistStrictLets` runs
`uniqueOptimizationBinders` and checks `wellScoped` before traversing. -/

/-- Scan `fields` from left to right (accumulating `revPrefix` of pure,
    semantically trace-free fields) for the first `.Let bs e` whose binders
    are not free in `revPrefix` or the remaining `suffix`. -/
def findHoistableConstrField (revPrefix : List Expr) :
    List Expr → Option (List Expr × List (VarId × Expr × Bool) × Expr × List Expr)
  | [] => none
  | (.Let bs e) :: suffix =>
    let pfx := revPrefix.reverse
    if bs.all (fun b =>
        pfx.all (fun p => !(freeVars p).contains b.1) &&
        suffix.all (fun s => !(freeVars s).contains b.1)) then
      some (pfx, bs, e, suffix)
    else if isPure (.Let bs e) && semanticTraceFree (.Let bs e) then
      findHoistableConstrField (.Let bs e :: revPrefix) suffix
    else
      none
  | f :: suffix =>
    if isPure f && semanticTraceFree f then
      findHoistableConstrField (f :: revPrefix) suffix
    else
      none

private theorem exprSize_pos_hoist (e : Expr) : 0 < exprSize e := by
  cases e <;> simp [exprSize] <;> omega

private theorem exprSizeList_append (xs ys : List Expr) :
    exprSizeList (xs ++ ys) = exprSizeList xs + exprSizeList ys := by
  induction xs with
  | nil => simp [exprSizeList]
  | cons x xs ih => simp only [List.cons_append, exprSizeList, ih]; omega

theorem findHoistableConstrField_spec :
    ∀ (revPrefix rem : List Expr)
      {pfx : List Expr} {bs : List (VarId × Expr × Bool)} {e : Expr} {suffix : List Expr},
      revPrefix.all (fun p => isPure p && semanticTraceFree p) = true →
      findHoistableConstrField revPrefix rem = some (pfx, bs, e, suffix) →
      revPrefix.reverse ++ rem = pfx ++ (.Let bs e) :: suffix ∧
      pfx.all (fun p => isPure p && semanticTraceFree p) = true ∧
      bs.all (fun b =>
        pfx.all (fun p => !(freeVars p).contains b.1) &&
        suffix.all (fun s => !(freeVars s).contains b.1)) = true
  | revPrefix, [], pfx, bs, e, suffix, _, hfind => by
    simp [findHoistableConstrField] at hfind
  | revPrefix, (.Let bs' e') :: rest, pfx, bs, e, suffix, hpfx, hfind => by
    simp only [findHoistableConstrField] at hfind
    split at hfind
    · next hcond =>
      cases hfind
      refine ⟨rfl, ?_, hcond⟩
      simpa [List.all_reverse] using hpfx
    · split at hfind
      · next hpure =>
        have ih := findHoistableConstrField_spec (.Let bs' e' :: revPrefix) rest
          (by simp [List.all_cons, hpure, hpfx]) hfind
        simpa [List.reverse_cons, List.append_assoc] using ih
      · cases hfind
  | revPrefix, (.Var x) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Lit x) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Builtin x) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Error) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Lam x _) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Fix x _) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.App x _) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Force x) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Delay x) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Constr x _) :: rest, pfx, bs, e, suffix, hpfx, hfind
  | revPrefix, (.Case x _) :: rest, pfx, bs, e, suffix, hpfx, hfind => by
    simp only [findHoistableConstrField] at hfind
    split at hfind
    · next hpure =>
      have ih := findHoistableConstrField_spec (_ :: revPrefix) rest
        (by simp [List.all_cons, hpure, hpfx]) hfind
      simpa [List.reverse_cons, List.append_assoc] using ih
    · cases hfind

theorem findHoistableConstrField_size_lt {fields pfx : List Expr}
    {bs : List (VarId × Expr × Bool)} {e : Expr} {suffix : List Expr}
    (hfind : findHoistableConstrField [] fields = some (pfx, bs, e, suffix)) :
    exprSizeList (pfx ++ e :: suffix) < exprSizeList fields := by
  have heq := (findHoistableConstrField_spec [] fields (by rfl) hfind).1
  simp only [List.reverse_nil, List.nil_append] at heq
  rw [heq, exprSizeList_append, exprSizeList_append]
  simp only [exprSizeList, exprSize]
  omega

/-- Repeatedly hoist `.Let` bindings out of the argument position of
    `.App fn arg` when `fn` is non-atomic, pure, semantically trace-free, and
    does not mention the hoisted binders free. -/
def hoistApp (fn arg : Expr) : Expr :=
  if !fn.isAtom && isPure fn && semanticTraceFree fn then
    match arg with
    | .Let bs arg' =>
      if bs.all (fun b => !(freeVars fn).contains b.1) then
        wrapLet bs (hoistApp fn arg')
      else
        .App fn (.Let bs arg')
    | _ => .App fn arg
  else
    .App fn arg
termination_by sizeOf arg

/-- Repeatedly hoist `.Let` bindings out of `.Constr tag fields` past pure,
    semantically trace-free prefixes when the binders are fresh for both prefix
    and suffix. -/
def hoistConstr (tag : Nat) (fields : List Expr) : Expr :=
  match h : findHoistableConstrField [] fields with
  | none =>
    have _ := h
    .Constr tag fields
  | some (pfx, bs, e, suffix) =>
    wrapLet bs (hoistConstr tag (pfx ++ e :: suffix))
termination_by exprSizeList fields
decreasing_by
  exact findHoistableConstrField_size_lt h

/-- Local root rewrite for `hoistStrictLets`.
    Preserves `.Lam` nodes verbatim so `Fix` retains its outer `.Lam`. -/
def hoistStrictLetsRoot : Expr → Expr
  | .App fn arg => hoistApp fn arg
  | .Constr tag fields => hoistConstr tag fields
  | e => e

/-- Bottom-up strict-context let hoisting without initial binder freshening.
    Sound unconditionally on any `Expr`. -/
def hoistStrictLetsCore (expression : Expr) : Expr :=
  rewriteBottomUp hoistStrictLetsRoot (exprSize expression) expression

/-- Pass `W2-M13` (`StrictLetHoist`): hoist strict `.Let` bindings out of
    `.App` arguments past non-atomic pure trace-free functions, and out of
    `.Constr` fields past pure trace-free prefixes.
    Freshens binders first (`uniqueOptimizationBinders`) and checks
    `wellScoped` before running `hoistStrictLetsCore`. -/
def hoistStrictLets (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    hoistStrictLetsCore unique
  else
    unique

end Moist.MIR.Advanced
