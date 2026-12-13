import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Single-Branch Let Sinking / Partial DCE (`sinkBranchLets`, Pass 15)

Sinks total, semantically trace-free, non-atomic `Let` bindings into the single
branch of a `Case` or delayed `IfThenElse` that uses them, skipping evaluation on
all other branches while preserving errors, divergence, and trace order.
-/

mutual
  /-- Conservative semantic trace-freedom check: accepts pure expressions and
      saturated/partial builtin applications other than `Trace` whose
      subexpressions are also trace-free, while rejecting `Fix` and unknown
      `App`/`Force` nodes. -/
  def bsSemanticTraceFree : Expr → Bool
    | .Error | .Var _ | .Lit _ | .Builtin _ | .Lam _ _ | .Delay _ => true
    | .Fix _ _ => false
    | .Constr _ fields => bsSemanticTraceFreeList fields
    | .Force (.Delay body) => bsSemanticTraceFree body
    | .Force body => isForceable body && bsSemanticTraceFree body
    | .Case scrutinee alternatives =>
      bsSemanticTraceFree scrutinee && bsSemanticTraceFreeList alternatives
    | .Let bindings body =>
      bsSemanticTraceFreeBinds bindings && bsSemanticTraceFree body
    | .App function argument =>
      match builtinProtocolAfterSuccess function with
      | some (builtin, remaining) =>
        builtin != .Trace && remaining.head == .argV &&
          bsSemanticTraceFree function && bsSemanticTraceFree argument
      | none => false
  termination_by e => sizeOf e

  def bsSemanticTraceFreeList : List Expr → Bool
    | [] => true
    | e :: rest => bsSemanticTraceFree e && bsSemanticTraceFreeList rest
  termination_by es => sizeOf es

  def bsSemanticTraceFreeBinds : List (VarId × Expr × Bool) → Bool
    | [] => true
    | (_, rhs, _) :: rest => bsSemanticTraceFree rhs && bsSemanticTraceFreeBinds rest
  termination_by bs => sizeOf bs
end

mutual
  /-- Check that no binder inside `expression` clashes with `avoid` or an
      enclosing binder of `expression`. -/
  def sinkFreshIn (avoid : List VarId) : Expr → Bool
    | .Var _ | .Lit _ | .Builtin _ | .Error => true
    | .Lam x body | .Fix x body => (envLookupT avoid x).isNone && sinkFreshIn (x :: avoid) body
    | .App f a => sinkFreshIn avoid f && sinkFreshIn avoid a
    | .Force e | .Delay e => sinkFreshIn avoid e
    | .Constr _ es => sinkFreshInList avoid es
    | .Case s alts => sinkFreshIn avoid s && sinkFreshInList avoid alts
    | .Let bs body => sinkFreshInLet avoid bs body
  termination_by e => sizeOf e

  def sinkFreshInList (avoid : List VarId) : List Expr → Bool
    | [] => true
    | e :: es => sinkFreshIn avoid e && sinkFreshInList avoid es
  termination_by es => sizeOf es

  def sinkFreshInLet (avoid : List VarId) : List (VarId × Expr × Bool) → Expr → Bool
    | [], body => sinkFreshIn avoid body
    | (x, rhs, _) :: rest, body =>
      sinkFreshIn avoid rhs && (envLookupT avoid x).isNone && sinkFreshInLet (x :: avoid) rest body
  termination_by bs body => sizeOf bs + sizeOf body
end

/-- Prepend a single binding, coalescing with an existing `Let` block. -/
def prependLet (binder : VarId) (rhs : Expr) (erased : Bool) : Expr → Expr
  | .Let bindings body => .Let ((binder, rhs, erased) :: bindings) body
  | body => .Let [(binder, rhs, erased)] body

/-- Wrap `body` in leading lambdas for `binders`. -/
def wrapLams : List VarId → Expr → Expr
  | [], body => body
  | binder :: binders, body => .Lam binder (wrapLams binders body)

/-- Split `alts` around the unique alternative containing `x` free, if there is
    exactly one such alternative. -/
def splitSingleFreeAlt (x : VarId) : List Expr → Option (List Expr × Expr × List Expr)
  | [] => none
  | alt :: rest =>
    if (freeVars alt).contains x then
      if rest.all (fun other => !(freeVars other).contains x) then
        some ([], alt, rest)
      else none
    else
      (splitSingleFreeAlt x rest).map fun (pre, hit, post) => (alt :: pre, hit, post)

theorem splitSingleFreeAlt_eq {x : VarId} :
    ∀ {alts : List Expr} {pre : List Expr} {alt : Expr} {post : List Expr},
      splitSingleFreeAlt x alts = some (pre, alt, post) →
      alts = pre ++ alt :: post ∧
        (freeVars alt).contains x = true ∧
        (∀ a ∈ pre, (freeVars a).contains x = false) ∧
        (∀ a ∈ post, (freeVars a).contains x = false)
  | [], _, _, _, h => by simp [splitSingleFreeAlt] at h
  | a :: rest, pre, alt, post, h => by
    unfold splitSingleFreeAlt at h
    split at h
    · rename_i ha
      split at h
      · rename_i hrest
        cases h
        refine ⟨rfl, ha, ?_, ?_⟩
        · intro _ hm; cases hm
        · intro b hb
          simp only [List.all_eq_true, Bool.not_eq_true'] at hrest
          exact hrest b hb
      · cases h
    · rename_i ha
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨pre', alt', post'⟩, hrec, rfl, rfl, rfl⟩ := h
      obtain ⟨heq, halt, hpre, hpost⟩ := splitSingleFreeAlt_eq hrec
      refine ⟨by rw [heq]; rfl, halt, fun b hb => ?_, hpost⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · simpa using ha
      · exact hpre b hb

theorem exprSize_resultParameters (e : Expr) :
    exprSize (resultParameters e).2 ≤ exprSize e := by
  match e with
  | .Lam _ body =>
    simp only [resultParameters, exprSize]
    have := exprSize_resultParameters body
    omega
  | .Var _ | .Lit _ | .Builtin _ | .Error | .Fix _ _ | .App _ _ | .Force _
  | .Delay _ | .Constr _ _ | .Case _ _ | .Let _ _ =>
    simp [resultParameters]

theorem exprSize_lt_case_of_split {x : VarId} {scrut : Expr} {alts pre post : List Expr} {alt : Expr}
    (h : splitSingleFreeAlt x alts = some (pre, alt, post)) :
    exprSize alt < exprSize (.Case scrut alts) := by
  have heq := (splitSingleFreeAlt_eq h).1
  have hmem : alt ∈ alts := by rw [heq]; simp
  have := exprSize_lt_of_mem hmem
  simp only [exprSize]; omega

theorem exprSize_inner_lt_case_of_split {x : VarId} {scrut : Expr} {alts pre post : List Expr} {alt : Expr}
    (h : splitSingleFreeAlt x alts = some (pre, alt, post)) :
    exprSize (resultParameters alt).2 < exprSize (.Case scrut alts) :=
  Nat.lt_of_le_of_lt (exprSize_resultParameters alt) (exprSize_lt_case_of_split h)

set_option linter.unusedVariables false in
/-- Attempt to drop an unused binding or sink it into a single branch of a
    `Case` or delayed `IfThenElse` (crossing intermediate `Let` bindings whose
    right-hand sides do not mention `x` and whose binders are not free in `rhs`).
    Returns `none` if the binding must remain at its current position. -/
def trySinkOne (environment : List (VarId × Expr)) (x : VarId) (rhs : Expr) (er : Bool)
    (body : Expr) : Option Expr :=
  if !(freeVars body).contains x then
    some body
  else
    match body with
    | .Case scrut alts =>
      if !(freeVars scrut).contains x then
        match hsplit : splitSingleFreeAlt x alts with
        | some (pre, alt, post) =>
          match h_lam : alt with
          | .Lam _ _ =>
            let binders := (resultParameters alt).1
            let inner := (resultParameters alt).2
            let counts := scrutineeFieldCounts 64 environment scrut
            if !rhs.isValue && binders.length ≤ counts.getD pre.length 0 &&
                !(binders.any (fun b => b == x || (freeVars rhs).contains b)) &&
                sinkFreshIn binders rhs then
              let innerEnv := environment.filter fun entry => !binders.contains entry.1
              let inner' := (trySinkOne innerEnv x rhs er inner).getD (prependLet x rhs er inner)
              some (.Case scrut (pre ++ wrapLams binders inner' :: post))
            else
              some (.Case scrut (pre ++ prependLet x rhs er alt :: post))
          | _ =>
            let alt' := (trySinkOne environment x rhs er alt).getD (prependLet x rhs er alt)
            some (.Case scrut (pre ++ alt' :: post))
        | none => none
      else none
    | .Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) cond) (.Delay t)) (.Delay f)) =>
      if !(freeVars cond).contains x then
        let inT := (freeVars t).contains x
        let inF := (freeVars f).contains x
        if inT && !inF then
          let t' := (trySinkOne environment x rhs er t).getD (prependLet x rhs er t)
          some (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) cond) (.Delay t')) (.Delay f)))
        else if !inT && inF then
          let f' := (trySinkOne environment x rhs er f).getD (prependLet x rhs er f)
          some (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) cond) (.Delay t)) (.Delay f')))
        else none
      else none
    | .Let [] inner =>
      trySinkOne environment x rhs er inner
    | .Let ((y, m_rhs, m_er) :: rest) inner =>
      if !(freeVars m_rhs).contains x && !(y == x) && !(freeVars rhs).contains y &&
          sinkFreshIn [y] rhs then
        let suffix := if rest.isEmpty then inner else .Let rest inner
        match trySinkOne ((y, m_rhs) :: environment) x rhs er suffix with
        | some suffix' => some (prependLet y m_rhs m_er suffix')
        | none => none
      else none
    | _ => none
termination_by exprSize body
decreasing_by
  all_goals first
    | (rw [h_lam]; simpa [exprSize] using exprSize_inner_lt_case_of_split (scrut := scrut) hsplit)
    | (rw [h_lam]; simpa [exprSize] using exprSize_lt_case_of_split (scrut := scrut) hsplit)
    | (simp only [exprSize]; omega)
    | (simp only [exprSize, exprSizeBinds]; omega)
    | ((try dsimp only [suffix]); simp only [exprSize, exprSizeBinds]
       split <;> ((try simp only [exprSize]); have := exprSize_pos m_rhs; omega))

/-- Sink `(x, rhs, er)` into `body` when `rhs` is non-atomic, total under
    `environment`, and semantically trace-free. -/
def sinkLetBinding (environment : List (VarId × Expr)) (x : VarId) (rhs : Expr) (er : Bool)
    (body : Expr) : Expr :=
  if !rhs.isAtom && (isPure rhs || (totalWithFacts 64 environment rhs && bsSemanticTraceFree rhs)) then
    (trySinkOne environment x rhs er body).getD (prependLet x rhs er body)
  else
    prependLet x rhs er body

/-- Bottom-up single-branch let sinking walk tracking dominating bindings. -/
def sinkBranchWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Let [] body => sinkBranchWalk environment body
  | .Let ((x, rhs, er) :: rest) body =>
    let rhs' := sinkBranchWalk environment rhs
    let body' := sinkBranchWalk ((x, rhs') :: environment) (.Let rest body)
    sinkLetBinding environment x rhs' er body'
  | .Lam binder body =>
    .Lam binder (sinkBranchWalk (environment.filter fun entry => !(entry.1 == binder)) body)
  | .Fix binder body =>
    .Fix binder (sinkBranchWalk (environment.filter fun entry => !(entry.1 == binder)) body)
  | .App function argument =>
    .App (sinkBranchWalk environment function) (sinkBranchWalk environment argument)
  | .Force body => .Force (sinkBranchWalk environment body)
  | .Delay body => .Delay (sinkBranchWalk environment body)
  | .Constr tag fields =>
    .Constr tag (fields.attach.map fun ⟨field, _⟩ => sinkBranchWalk environment field)
  | .Case scrutinee alternatives =>
    .Case (sinkBranchWalk environment scrutinee)
      (alternatives.attach.map fun ⟨alternative, _⟩ => sinkBranchWalk environment alternative)
  | .Var _ | .Lit _ | .Builtin _ | .Error => expression
termination_by exprSize expression
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos rhs; omega)
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

/-- Pass 15: Single-branch let sinking / partial DCE. -/
def sinkBranchLets (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (sinkBranchWalk [] unique)
  else unique

end Moist.MIR.Advanced
