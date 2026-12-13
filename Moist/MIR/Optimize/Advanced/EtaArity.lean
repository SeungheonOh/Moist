import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.ConstrPairReuse

/-! # Pass W2-M32: Arity-Aware Eta Reduction (`etaReduceArity`)

Environment- and arity-aware bottom-up eta reduction under dominating `Γ` and
`arityMap : List (VarId × Nat)`:

- `lamChainArity : Expr → Nat`: counts consecutive outer `.Lam _`, plus
  `.Fix _ (.Lam _ inner)` counting `1 + lamChainArity inner` (requiring the
  mandatory outer `.Lam`), plus `builtinSeqVArity e` (number of consecutive
  leading `.argV` steps in `builtinRemainder e`).
- `callableArity Γ arityMap : Expr → Nat`:
  - `.Var v` ⟶ `(arityMap.find? (·.1 == v)).map (·.2) |>.getD 0`
  - `.App fn arg` ⟶ `(callableArity Γ arityMap fn) - 1` ONLY when
    `isPure arg || (totalWithFacts 64 Γ arg && semanticTraceFree arg)`, else `0`
  - otherwise `lamChainArity e`.
- Rewrite rule (bottom-up under `Γ` and `arityMap`, after
  `uniqueOptimizationBinders` + `wellScoped`, clearing shadowed `Γ` and
  `arityMap` entries on every `.Lam`, `.Fix`, `.Let`, and `Case` lambda binder):
  - Preserves the mandatory outer `.Lam` directly under `.Fix r (.Lam x body)`
    verbatim, recursing into `body` with `r` and `x` cleared.
  - At non-`Fix`-outer `.Lam x body'`, if `body'` is `.App fn (.Var y)` with
    `x == y && !(freeVars fn).contains x && callableArity Γ arityMap fn ≥ 1`,
    reduces to `fn` (bottom-up peeling multi-argument eta chains).
-/

namespace Moist.MIR.Advanced.EtaArity

open Moist.CEK (ExpectedArgs ArgKind)
open Moist.MIR
open Moist.MIR.Advanced (totalWithFacts exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)

/-- Drop any arity entry for shadowed binder `y`. -/
def dropArity (y : VarId) (arityMap : List (VarId × Nat)) : List (VarId × Nat) :=
  arityMap.filter fun entry => !(entry.1 == y)

/-- Number of consecutive leading `.argV` steps in an `ExpectedArgs`. -/
def seqVArity : ExpectedArgs → Nat
  | .one .argV => 1
  | .more .argV rest => 1 + seqVArity rest
  | _ => 0

/-- Number of consecutive leading `.argV` steps in `builtinRemainder e`. -/
def builtinSeqVArity (e : Expr) : Nat :=
  match builtinRemainder e with
  | some rem => seqVArity rem
  | none => 0

/-- Arity of an expression computed from outer lambdas, `Fix`-over-lambda,
    and consecutive `.argV` builtin remainder steps. -/
def lamChainArity : Expr → Nat
  | .Lam _ body => 1 + lamChainArity body
  | .Fix _ (.Lam _ inner) => 1 + lamChainArity inner
  | e => builtinSeqVArity e

/-- Arity of a callable expression under dominating facts `Γ` and `arityMap`.
    Never decrements arity across fallible, divergent, or tracing arguments. -/
def callableArity (Γ : List (VarId × Expr)) (arityMap : List (VarId × Nat)) : Expr → Nat
  | .Var v => (arityMap.find? (·.1 == v)).map (·.2) |>.getD 0
  | .App fn arg =>
    if isPure arg || (totalWithFacts 64 Γ arg && semanticTraceFree arg) then
      callableArity Γ arityMap fn - 1
    else 0
  | e => lamChainArity e

mutual
  /-- Bottom-up arity-aware eta reduction walk tracking `Γ` and `arityMap`,
      clearing shadowed binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambdas,
      and preserving the mandatory outer `.Lam` directly under `.Fix`. -/
  def etaArityWalk (Γ : List (VarId × Expr)) (arityMap : List (VarId × Nat))
      (expression : Expr) : Expr :=
    match expression with
    | .Lam x body =>
      let body' := etaArityWalk (dropEnvFact x Γ) (dropArity x arityMap) body
      match body' with
      | .App fn (.Var y) =>
        if x == y && !(freeVars fn).contains x && callableArity Γ arityMap fn ≥ 1 then
          fn
        else
          .Lam x body'
      | _ => .Lam x body'
    | .Fix r (.Lam x body) =>
      let body' := etaArityWalk
        (dropEnvFact x (dropEnvFact r Γ))
        (dropArity x (dropArity r arityMap)) body
      .Fix r (.Lam x body')
    | .Fix r body =>
      .Fix r (etaArityWalk (dropEnvFact r Γ) (dropArity r arityMap) body)
    | .App fn arg =>
      .App (etaArityWalk Γ arityMap fn) (etaArityWalk Γ arityMap arg)
    | .Force inner => .Force (etaArityWalk Γ arityMap inner)
    | .Delay inner => .Delay (etaArityWalk Γ arityMap inner)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => etaArityWalk Γ arityMap field)
    | .Case scrut alts =>
      .Case (etaArityWalk Γ arityMap scrut)
        (alts.attach.map fun ⟨alt, _⟩ => etaArityWalk Γ arityMap alt)
    | .Let bindings body =>
      let processed := etaArityBindings Γ arityMap bindings
      let body' := etaArityWalk processed.2.1 processed.2.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Process `let` bindings left-to-right, tracking `Γ` and `arityMap` and
      clearing shadowed entries. -/
  def etaArityBindings (Γ : List (VarId × Expr)) (arityMap : List (VarId × Nat)) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) × List (VarId × Nat)
    | [] => ([], Γ, arityMap)
    | (v, rhs, er) :: rest =>
      let rhs' := etaArityWalk Γ arityMap rhs
      let Γ' := (v, rhs') :: dropEnvFact v Γ
      let a := callableArity Γ arityMap rhs'
      let arityMap' := if a ≥ 1 then (v, a) :: dropArity v arityMap else dropArity v arityMap
      let processed := etaArityBindings Γ' arityMap' rest
      ((v, rhs', er) :: processed.1, processed.2.1, processed.2.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.EtaArity

namespace Moist.MIR.Advanced

/-- Pass W2-M32: Arity-aware eta reduction (`etaReduceArity`).
    Freshens binders once at the root if needed and checks `wellScoped`. -/
def etaReduceArity (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    EtaArity.etaArityWalk [] [] unique
  else unique

end Moist.MIR.Advanced
