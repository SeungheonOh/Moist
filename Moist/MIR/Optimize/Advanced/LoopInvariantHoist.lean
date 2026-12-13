import Moist.MIR.Optimize.Purity
import Moist.MIR.Optimize.Safety
import Moist.MIR.Optimize.Advanced.RichTotalDCE
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.ANF

namespace Moist.MIR.Advanced.LoopInvariantHoist

open Moist.Plutus.Term
open Moist.MIR.Advanced (richTotal exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.RichTotalDCE (envCleared)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)

/-! # Pass W2-M19: Loop-Invariant Code Motion (`hoistLoopInvariants`)

Hoists loop-invariant, non-`isPure`, provably total (`richTotal 64 Γ`),
semantically trace-free (`semanticTraceFree`) `Let` bindings out of `.Lam` and
`.Fix (.Lam ...)` nodes so that invariant computations (e.g. `AddInteger`,
`IData`, `LengthOfByteString`, `EqualsData`) are evaluated once outside the
closure/loop rather than on every invocation/iteration.

## Rules (under dominating `Γ`, after `uniqueOptimizationBinders` + `wellScoped`)

At `.Lam x (.Let binds innerBody)` or `.Fix f (.Lam p (.Let binds innerBody))`:
- Partition `binds` left-to-right into `(floatBinds, stayBinds)` where `(v, rhs, er)`
  floats when:
  1. `!isPure rhs` (pure bindings are already handled by `FloatOut`),
  2. `richTotal 64 floatΓ rhs && semanticTraceFree rhs`,
  3. neither crossed binder (`x`, or `f, p`) nor any earlier staying binder
     appears in `freeVars rhs`,
  4. `v` is not a crossed binder and not in `blocked` (the names and free
     variables of earlier staying bindings).
- Whenever a binding floats, extend `floatΓ` with `(v, rhs)` so chained
  loop-invariant computations hoist in a single pass.
- If `!floatBinds.isEmpty`, hoist `floatBinds` before `.Lam` / `.Fix`
  (preserving `Fix`'s mandatory outer `.Lam`).
-/

/-- Whether binding `(v, rhs)` may float out of a `.Lam` / `.Fix` crossing `binders`. -/
def floatsLoopInvariant (binders stays : List VarId) (blocked : VarSet)
    (floatΓ : List (VarId × Expr)) (v : VarId) (rhs : Expr) : Bool :=
  let rhsFV := freeVars rhs
  !isPure rhs &&
    richTotal 64 floatΓ rhs &&
    semanticTraceFree rhs &&
    !binders.any rhsFV.contains &&
    !stays.any rhsFV.contains &&
    !binders.any (· == v) &&
    !blocked.contains v

/-- Partition `Let` bindings left-to-right into `(floatBinds, stayBinds)`.
    `stays` tracks binders that stay; `blocked` tracks staying binders and all
    free variables of staying bindings' RHSs; `floatΓ` tracks outer facts plus
    previously floated bindings. -/
def partitionLoopFrom (binders : List VarId) (stays : List VarId) (blocked : VarSet)
    (floatΓ : List (VarId × Expr)) :
    List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr × Bool)
  | [] => ([], [])
  | (v, rhs, er) :: rest =>
    if floatsLoopInvariant binders stays blocked floatΓ v rhs then
      let r := partitionLoopFrom binders stays blocked ((v, rhs) :: floatΓ) rest
      ((v, rhs, er) :: r.1, r.2)
    else
      let r := partitionLoopFrom binders (v :: stays) ((blocked.union (freeVars rhs)).insert v) floatΓ rest
      (r.1, (v, rhs, er) :: r.2)

/-- Partition `Let` bindings relative to the crossed `binders` and outer `floatΓ`. -/
def partitionLoopBindings (binders : List VarId) (outerΓ : List (VarId × Expr))
    (binds : List (VarId × Expr × Bool)) :
    List (VarId × Expr × Bool) × List (VarId × Expr × Bool) :=
  partitionLoopFrom binders [] VarSet.empty outerΓ binds

/-- Flatten nested `.Let` expressions into a single binding list and inner body. -/
def flattenLets : List (VarId × Expr × Bool) → Expr → List (VarId × Expr × Bool) × Expr
  | acc, .Let binds body => flattenLets (acc ++ binds) body
  | acc, e => (acc, e)

/-- Try to hoist loop-invariant bindings out of a `.Lam` or `.Fix (.Lam ...)`
    whose inner body has already been simplified. -/
def tryHoistLoopInvariants (binders : List VarId) (outerΓ : List (VarId × Expr))
    (mkWrapper : Expr → Expr) (body : Expr) : Expr :=
  match body with
  | .Let binds innerBody =>
    let (floatBinds, stayBinds) := partitionLoopBindings binders outerΓ binds
    if floatBinds.isEmpty then
      mkWrapper body
    else
      wrapLet floatBinds (mkWrapper (wrapLet stayBinds innerBody))
  | _ => mkWrapper body

mutual
  /-- Bottom-up loop-invariant hoisting walk carrying dominating facts `environment`.
      Clears shadowed binders on `.Lam` and `.Fix` and extends `environment` across
      sequential `.Let` bindings. -/
  def hoistLoopInvariantsWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := hoistLoopInvariantsBindings environment bindings
      let body' := hoistLoopInvariantsWalk processed.2 body
      let flat := flattenLets [] body'
      .Let (processed.1 ++ flat.1) flat.2
    | .Lam binder body =>
      let body' := hoistLoopInvariantsWalk (envCleared binder environment) body
      tryHoistLoopInvariants [binder] environment (.Lam binder) body'
    | .Fix f (.Lam p body) =>
      let body' := hoistLoopInvariantsWalk (envCleared p (envCleared f environment)) body
      tryHoistLoopInvariants [f, p] environment (fun inner => .Fix f (.Lam p inner)) body'
    | .Fix f body =>
      .Fix f (hoistLoopInvariantsWalk (envCleared f environment) body)
    | .App function argument =>
      .App (hoistLoopInvariantsWalk environment function)
        (hoistLoopInvariantsWalk environment argument)
    | .Force body => .Force (hoistLoopInvariantsWalk environment body)
    | .Delay body => .Delay (hoistLoopInvariantsWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => hoistLoopInvariantsWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (hoistLoopInvariantsWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => hoistLoopInvariantsWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify `Let` bindings left-to-right, extending `available` with each `(binder, rhs')`. -/
  def hoistLoopInvariantsBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := hoistLoopInvariantsWalk available rhs
      let processed := hoistLoopInvariantsBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.LoopInvariantHoist

namespace Moist.MIR.Advanced

/-- Pass W2-M19 (`LoopInvariantHoist`): hoist loop-invariant, non-`isPure`,
    provably total (`richTotal 64 Γ`), semantically trace-free bindings out of
    `.Lam` and `.Fix (.Lam ...)` nodes. Establishes unique binders and verifies
    well-scopedness before rewriting. -/
def hoistLoopInvariants (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    LoopInvariantHoist.hoistLoopInvariantsWalk [] unique
  else unique

end Moist.MIR.Advanced
