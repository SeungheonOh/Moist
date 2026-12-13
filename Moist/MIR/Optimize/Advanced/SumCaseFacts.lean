import Moist.MIR.Optimize.Advanced.Records

namespace Moist.MIR.Advanced.SumCaseFacts

open Moist.Plutus.Term
open Moist.MIR.Advanced (walkBinder shapeOf recordFuel recordDepth stripLams lambdas
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)

/-! # Sum-Type Case Fact Specialization (`simplifySumCaseFacts`)

Inside alternative `tag` of `Case (.Var x) alts` where `x` has a non-tag-0-only
constructor shape `sh := shapeOf recordFuel recordDepth Γ (.Var x)` with
`sh.atTag tag = .fields shapes`, and `alts[tag]` peels `shapes.length` distinct
fresh lambdas (`stripLams shapes.length alts[tag] = some (binders, body)` with
`namesDistinctBool binders && !binders.contains x && binders.all (walkBinder base)`),
the branch establishes `(x, tag, binders)` in `sumFacts` while walking `body`.

Inside `body`, any dominating `Case (.Var x) innerAlts` reduces directly to:
- `binders.foldl (fun f b => .App f (.Var b)) (walk alt)` when `innerAlts[tag]? = some alt`
- `.Error` when `innerAlts[tag]? = none`

Whenever `x` or any binder mentioned by a `sumFacts` entry is shadowed by a
`Lam`, `Fix`, `Let`, or `Case` lambda binder, shadowed entries are dropped from
both `Γ` and `sumFacts`.
-/

def dropEnvFact (y : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter fun entry => !(entry.1 == y)

def dropEnvFacts (ys : List VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter fun entry => !ys.contains entry.1

def sumFactMentions (y : VarId) (entry : VarId × Nat × List VarId) : Bool :=
  entry.1 == y || entry.2.2.contains y

def dropSumFact (y : VarId) (sumFacts : List (VarId × Nat × List VarId)) :
    List (VarId × Nat × List VarId) :=
  sumFacts.filter fun entry => !sumFactMentions y entry

def dropSumFacts (ys : List VarId) (sumFacts : List (VarId × Nat × List VarId)) :
    List (VarId × Nat × List VarId) :=
  sumFacts.filter fun entry =>
    !ys.contains entry.1 && ys.all (fun y => !entry.2.2.contains y)

def lookupSumFact (sumFacts : List (VarId × Nat × List VarId)) (x : VarId) :
    Option (Nat × List VarId) :=
  (sumFacts.find? fun entry => entry.1 == x).map (·.2)

def namesDistinctBool : List VarId → Bool
  | [] => true
  | x :: xs => !xs.contains x && namesDistinctBool xs

set_option linter.unusedVariables false in
mutual
  def sumCaseWalk (base : Nat) (environment : List (VarId × Expr))
      (sumFacts : List (VarId × Nat × List VarId)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      if walkBinder base binder then
        .Lam binder
          (sumCaseWalk base (dropEnvFact binder environment)
            (dropSumFact binder sumFacts) body)
      else expression
    | .Fix binder body =>
      if walkBinder base binder then
        .Fix binder
          (sumCaseWalk base (dropEnvFact binder environment)
            (dropSumFact binder sumFacts) body)
      else expression
    | .App function argument =>
      .App (sumCaseWalk base environment sumFacts function)
        (sumCaseWalk base environment sumFacts argument)
    | .Force body => .Force (sumCaseWalk base environment sumFacts body)
    | .Delay body => .Delay (sumCaseWalk base environment sumFacts body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => sumCaseWalk base environment sumFacts field)
    | .Let bindings body =>
      let processed := sumCaseBindings base environment sumFacts bindings
      let body' := sumCaseWalk base processed.2.1 processed.2.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Case scrutinee alternatives =>
      let scrutinee' := sumCaseWalk base environment sumFacts scrutinee
      match scrutinee' with
      | .Var x =>
        match lookupSumFact sumFacts x with
        | some (tag, binders) =>
          match hget : alternatives[tag]? with
          | some alt =>
            have _hmem : alt ∈ alternatives := List.mem_of_getElem? hget
            let alt' := sumCaseWalk base environment sumFacts alt
            binders.foldl (fun f b => .App f (.Var b)) alt'
          | none => .Error
        | none =>
          let sh := shapeOf recordFuel recordDepth environment (.Var x)
          if !sh.tagZeroOnly then
            .Case scrutinee' (sumCaseAlts base environment sumFacts x sh 0 alternatives)
          else
            .Case scrutinee' (sumCaseList base environment sumFacts alternatives)
      | _ => .Case scrutinee' (sumCaseList base environment sumFacts alternatives)
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  def sumCaseList (base : Nat) (environment : List (VarId × Expr))
      (sumFacts : List (VarId × Nat × List VarId)) : List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      sumCaseWalk base environment sumFacts alt ::
        sumCaseList base environment sumFacts rest
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def sumCaseAlts (base : Nat) (environment : List (VarId × Expr))
      (sumFacts : List (VarId × Nat × List VarId)) (x : VarId) (sh : Shape)
      (tag : Nat) : List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      sumCaseAlt base environment sumFacts x sh tag alt ::
        sumCaseAlts base environment sumFacts x sh (tag + 1) rest
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def sumCaseAlt (base : Nat) (environment : List (VarId × Expr))
      (sumFacts : List (VarId × Nat × List VarId)) (x : VarId) (sh : Shape)
      (tag : Nat) (alt : Expr) : Expr :=
    match sh.atTag tag with
    | .fields shapes =>
      match hstrip : stripLams shapes.length alt with
      | some (binders, body) =>
        if namesDistinctBool binders && !binders.contains x && binders.all (walkBinder base) then
          have hle : exprSize body ≤ exprSize alt := by
            have := (stripLams_size _ _ _ _ hstrip).2
            omega
          let env' := dropEnvFacts binders environment
          let sf' := (x, tag, binders) :: dropSumFacts binders sumFacts
          lambdas binders (sumCaseWalk base env' sf' body)
        else
          sumCaseWalk base environment sumFacts alt
      | none =>
        sumCaseWalk base environment sumFacts alt
    | _ =>
      sumCaseWalk base environment sumFacts alt
  termination_by (exprSize alt, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.right _ (by omega)
      | (rcases Nat.lt_or_eq_of_le (by assumption : exprSize body ≤ exprSize alt) with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def sumCaseBindings (base : Nat) (environment : List (VarId × Expr))
      (sumFacts : List (VarId × Nat × List VarId)) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) × List (VarId × Nat × List VarId)
    | [] => ([], environment, sumFacts)
    | (binder, rhs, erased) :: rest =>
      let rhs' := sumCaseWalk base environment sumFacts rhs
      let env' := (binder, rhs') :: dropEnvFact binder environment
      let sf' := dropSumFact binder sumFacts
      let processed := sumCaseBindings base env' sf' rest
      ((binder, rhs', erased) :: processed.1, processed.2.1, processed.2.2)
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.SumCaseFacts

namespace Moist.MIR.Advanced

/-- Specialize nested `Case` on multi-constructor ADT scrutinees using dominating
    branch tag and field-binder facts (`SumCaseFacts`).
    Establishes unique lexical binders and skips the rewrite if not well-scoped. -/
def simplifySumCaseFacts (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (SumCaseFacts.sumCaseWalk (maxUidExpr unique + 1) [] [] unique)
  else unique

end Moist.MIR.Advanced
