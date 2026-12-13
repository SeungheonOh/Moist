import Moist.MIR.Expr
import Moist.MIR.Analysis
import Moist.MIR.Optimize.Safety

namespace Moist.MIR

/-! # Eta Reduction

Simplifies `λx. f x` to `f` when `x` is not free in `f` and `f` is
guaranteed callable. Nested lambdas are checked one layer at a time;
absence of free variables alone does not justify multi-argument eta.

## CEK Safety

Reduction requires a head that is guaranteed to evaluate to a callable
value. Unknown variables, saturated applications, and delayed values do
not satisfy this condition in untyped call-by-value evaluation.
The mandatory outer lambda of a Fix body is preserved for lowering.
-/

/-- `true` when `e` is guaranteed to evaluate to a callable value given `callables`
    in scope: a lambda, a `Fix` over a lambda, an unsaturated value-argument
    builtin state, or a variable in `callables`. -/
def isEtaCallable (callables : List VarId) : Expr → Bool
  | .Fix _ (.Lam _ _) => true
  | .Var v => callables.contains v
  | e => isCallableValue e

/-- `some f` when `λx. f x` may be replaced by `f`, given known callable variables. -/
def etaRuleWith (callables : List VarId) : Expr → Option Expr
  | .Lam parameter (.App function (.Var argument)) =>
    if parameter == argument && !(freeVars function).contains parameter &&
        isEtaCallable callables function then
      some function
    else none
  | _ => none

/-- `some f` when `λx. f x` may be replaced by `f`. -/
def etaRule : Expr → Option Expr :=
  etaRuleWith []

/-- Process a `Let` binding list left-to-right while threading `callables`. -/
def etaReduceEnvBinds (step : List VarId → Expr → Expr × Bool)
    (callables : List VarId) :
    List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × Bool × List VarId
  | [] => ([], false, callables)
  | (v, rhs, er) :: rest =>
    let (rhs', c1) := step callables rhs
    let callables' :=
      if isEtaCallable callables rhs' then v :: callables
      else callables.filter (· != v)
    let (rest', c2, callables'') := etaReduceEnvBinds step callables' rest
    ((v, rhs', er) :: rest', c1 || c2, callables'')

/-- Environment-aware eta reduction with explicit recursion fuel. -/
def etaReduceEnvFuel (callables : List VarId) : Nat → Expr → Expr × Bool
  | 0, e => (e, false)
  | fuel + 1, .Lam x body =>
    let (body', changed) := etaReduceEnvFuel (callables.filter (· != x)) fuel body
    let full := Expr.Lam x body'
    match etaRuleWith callables full with
    | none => (full, changed)
    | some reduced =>
      if alphaEq reduced full then (full, changed)
      else
        -- Recurse into the result in case it exposed more eta opportunities
        let (reduced', changed2) := etaReduceEnvFuel callables fuel reduced
        (reduced', true || changed2)
  | fuel + 1, .Fix f (.Lam parameter body) =>
    let (body', changed) :=
      etaReduceEnvFuel (callables.filter (fun v => v != f && v != parameter)) fuel body
    (.Fix f (.Lam parameter body'), changed)
  | fuel + 1, .Fix f body =>
    let (body', changed) := etaReduceEnvFuel (callables.filter (· != f)) fuel body
    (.Fix f body', changed)
  | fuel + 1, .App f x =>
    let (f', c1) := etaReduceEnvFuel callables fuel f
    let (x', c2) := etaReduceEnvFuel callables fuel x
    (.App f' x', c1 || c2)
  | fuel + 1, .Force e =>
    let (e', changed) := etaReduceEnvFuel callables fuel e
    (.Force e', changed)
  | fuel + 1, .Delay e =>
    let (e', changed) := etaReduceEnvFuel callables fuel e
    (.Delay e', changed)
  | fuel + 1, .Constr tag args =>
    let results := args.map (etaReduceEnvFuel callables fuel)
    let args' := results.map Prod.fst
    let changed := results.any Prod.snd
    (.Constr tag args', changed)
  | fuel + 1, .Case scrut alts =>
    let (scrut', c1) := etaReduceEnvFuel callables fuel scrut
    let results := alts.map (etaReduceEnvFuel callables fuel)
    let alts' := results.map Prod.fst
    let changed := results.any Prod.snd
    (.Case scrut' alts', c1 || changed)
  | fuel + 1, .Let binds body =>
    let (binds', c1, callables') :=
      etaReduceEnvBinds (fun cs e => etaReduceEnvFuel cs fuel e) callables binds
    let (body', c2) := etaReduceEnvFuel callables' fuel body
    (.Let binds' body', c1 || c2)
  | _ + 1, e => (e, false)

/-- Eta reduction with explicit recursion fuel. Every recursive call is on a
    strictly smaller expression (a reduction only shrinks its input), so
    `exprSize` fuel is never exhausted. The result of a reduction is revisited
    only when the rule fired: `alphaEq` is not reflexive on every literal
    (`ConstArray`), so comparing an unreduced lambda with itself could fail. -/
def etaReduceFuel (fuel : Nat) (e : Expr) : Expr × Bool :=
  etaReduceEnvFuel [] fuel e

/-- Run eta reduction over the entire expression tree.
    Returns the reduced expression and whether any reduction occurred. -/
def etaReduce (e : Expr) : Expr × Bool :=
  etaReduceFuel (exprSize e) e

end Moist.MIR
