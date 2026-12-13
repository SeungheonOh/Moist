import Moist.MIR.Optimize.Advanced.Traversal
import Moist.MIR.ANF

namespace Moist.MIR.Advanced

/-- Hoist one `.Let`-valued binding RHS out into the enclosing binding list
    when its inner binders are not free in the remaining bindings or body. -/
def flattenReadyBindsStep (b : VarId × Expr × Bool)
    (rest : List (VarId × Expr × Bool)) (body : Expr) : List (VarId × Expr × Bool) :=
  match b.2.1 with
  | .Let inner innerRhs =>
    if inner.all (fun ib =>
        !((freeVars body).contains ib.1) &&
        rest.all (fun r => !((freeVars r.2.1).contains ib.1))) then
      inner ++ (b.1, innerRhs, b.2.2) :: rest
    else
      b :: rest
  | _ => b :: rest

/-- Flatten `.Let`-valued binding RHSs across a binding list, guarded at every
    step by `freeVars` freshness. -/
def flattenReadyBinds (body : Expr) : List (VarId × Expr × Bool) → List (VarId × Expr × Bool)
  | [] => []
  | b :: rest =>
    let rest' := flattenReadyBinds body rest
    flattenReadyBindsStep b rest' body

/-- Normalize a `.Let binds body` node by merging nested `.Let` bodies,
    flattening safe `.Let`-valued RHSs, and dropping empty `.Let` wrappers. -/
def normalizeLetNode (binds : List (VarId × Expr × Bool)) (body : Expr) : Expr :=
  let (binds1, body1) :=
    match body with
    | .Let bs2 body2 => (binds ++ bs2, body2)
    | _ => (binds, body)
  let binds2 := flattenReadyBinds body1 binds1
  match binds2 with
  | [] => body1
  | _ => .Let binds2 body1

/-- Hoist a `.Let` out of the argument position of an `.App f (.Let bs a')`
    when `f` is an atom and `bs` binders are not free in `f`. -/
def letNormAppAtom (f a : Expr) : Expr :=
  match a with
  | .Let bs a' =>
    if f.isAtom && bs.all (fun b => !((freeVars f).contains b.1)) then
      wrapLet bs (.App f a')
    else
      .App f (.Let bs a')
  | _ => .App f a

/-- Hoist `.Let` bindings out of strict `.App` evaluation positions. -/
def letNormApp (f a : Expr) : Expr :=
  match f with
  | .Let bs f' =>
    if bs.all (fun b => !((freeVars a).contains b.1)) then
      match letNormAppAtom f' a with
      | .Let bs2 innerBody => wrapLet (bs ++ bs2) innerBody
      | inner => wrapLet bs inner
    else
      .App (.Let bs f') a
  | _ => letNormAppAtom f a

/-- Local root rewrite for let-flattening and strict-context let-hoisting.
    Every rule is guarded by explicit `freeVars` freshness checks, and
    `.Lam` nodes are preserved verbatim so `Fix` remains well-formed. -/
def letNormRoot : Expr → Expr
  | .Let binds body => normalizeLetNode binds body
  | .Case (.Let bs scrut) alts =>
    if bs.all (fun b => alts.all (fun a => !((freeVars a).contains b.1))) then
      wrapLet bs (.Case scrut alts)
    else
      .Case (.Let bs scrut) alts
  | .App f a => letNormApp f a
  | .Force (.Let bs e) => wrapLet bs (.Force e)
  | e => e

/-- Bottom-up let normalization without initial binder freshening.
    Sound unconditionally on any `Expr`. -/
def normalizeLetsCore (expression : Expr) : Expr :=
  rewriteBottomUp letNormRoot (exprSize expression) expression

/-- Pass 4: Let-flattening and strict-context let-hoisting.
    Freshens binders first when needed so capture guards do not block hoisting. -/
def normalizeLets (expression : Expr) : Expr :=
  normalizeLetsCore (uniqueOptimizationBinders expression)

end Moist.MIR.Advanced
