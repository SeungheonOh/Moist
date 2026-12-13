import Moist.MIR.Optimize.Advanced.CaseOfCase
import Moist.MIR.Optimize.Advanced.KnownLists

namespace Moist.MIR.Advanced.RecursiveShapeCaseOfCase

open Moist.Plutus.Term
open Moist.MIR.Advanced
  (walkBinder stripLams lambdas smallAlternative AltAction actionUsesOuterAlt profitableActions
   freshInExpr freshInExprList resolveConstOuterAlt resultParameters
   knownBoolean knownInteger knownList knownListValue listedParameters constructorPair
   exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)

/-! # Recursive Shape Case-of-Case (`simplifyRecursiveShapeCase`, `W2-M38`)

Eliminates intermediate constructor allocations (`Constr 0 []` / `Constr 1 [x]`)
and nested `Case` dispatches over `Option`/`Either`/ADT values returned by
recursive `Fix` calls (e.g., `AssocMap.lookup`).

`knownCtorArities` infers exact per-tag constructor field counts
(`some none` = unreachable tag, `some (some k)` = exact `k` fields) up to 8 tags,
enforcing CEK `numCtors` bounds and exact `stripLams k` arities on every
reachable `Case` arm, and clearing shadowed binders from `Γ`, `summaries`, and
tracked `listBinders` on every `.Lam`, `.Fix`, `.Let`, and `Case` lambda binder.
-/

/-- Maximum number of constructor tags tracked by `knownCtorArities`. -/
def maxCtorTags : Nat := 8

def dropEnvFact (y : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter fun entry => !(entry.1 == y)

def dropEnvFacts (ys : List VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter fun entry => !ys.contains entry.1

def dropSummaryFacts (ys : List VarId)
    (summaries : List (VarId × Nat × List Nat × List (Option Nat))) :
    List (VarId × Nat × List Nat × List (Option Nat)) :=
  summaries.filter fun entry => !ys.contains entry.1

def dropListBinders (ys : List VarId) (listBinders : List VarId) : List VarId :=
  listBinders.filter fun b => !ys.contains b

def addSecondBinder (ps : List VarId) (listBinders : List VarId) : List VarId :=
  match ps with
  | [_, secondBinder] => secondBinder :: listBinders
  | _ => listBinders

def addNullListBinder (nullListVar : Option VarId) (ps : List VarId)
    (listBinders : List VarId) : List VarId :=
  match nullListVar with
  | some listBinder =>
    if ps.contains listBinder then listBinders else listBinder :: listBinders
  | none => listBinders

def mergeArityOpt : Option Nat → Option Nat → Option (Option Nat)
  | none, b => some b
  | a, none => some a
  | some k1, some k2 => if k1 == k2 then some (some k1) else none

def mergeAritiesGo : List (Option Nat) → List (Option Nat) → Option (List (Option Nat))
  | [], b => some b
  | a, [] => some a
  | x :: xs, y :: ys => do
    let z ← mergeArityOpt x y
    let zs ← mergeAritiesGo xs ys
    some (z :: zs)

def mergeArities (a b : List (Option Nat)) : Option (List (Option Nat)) := do
  let res ← mergeAritiesGo a b
  if res.length ≤ maxCtorTags then some res else none

def mergeArityList : List (List (Option Nat)) → Option (List (Option Nat))
  | [] => some []
  | x :: xs => do
    let rest ← mergeArityList xs
    mergeArities x rest

def fixAritiesLoop (check : List (Option Nat) → Option (List (Option Nat))) :
    Nat → List (Option Nat) → Option (List (Option Nat))
  | 0, _ => none
  | steps + 1, candidate =>
    match check candidate with
    | some arities =>
      if arities == candidate then some arities
      else fixAritiesLoop check steps arities
    | none => none

/-- Seed heuristic collecting candidate constructor arities from non-recursive
    branches of a `Fix` body, treating saturated calls to `target` as `[]`. -/
def inferCandidateCtorArities :
    Nat → List (VarId × Expr) → List (VarId × Nat × List Nat × List (Option Nat)) →
    List VarId → Option (VarId × Nat) → Expr → Option (List (Option Nat))
  | 0, _, _, _, _, _ => none
  | fuel + 1, environment, summaries, listBinders, target, expression =>
    let recur := inferCandidateCtorArities fuel environment summaries listBinders target
    match expression with
    | .Error => some []
    | .Constr tag fields =>
      if tag < maxCtorTags then
        some (List.replicate tag none ++ [some fields.length])
      else none
    | .Var binder =>
      match environment.find? (fun entry => entry.1 == binder) with
      | some entry => recur entry.2
      | none => none
    | .Let bindings body =>
      let bound := bindings.map (·.1)
      let environment' := bindings.foldl
        (fun available (binder, rhs, _) => (binder, rhs) :: dropEnvFact binder available)
        (dropEnvFacts bound environment)
      let target' := match target with
        | some (r, n) => if bound.contains r then none else some (r, n)
        | none => none
      inferCandidateCtorArities fuel environment' (dropSummaryFacts bound summaries)
        (dropListBinders bound listBinders) target' body
    | .Force body =>
      match resolveHead fuel environment body with
      | .Delay delayed => recur delayed
      | .App (.App (.App selector _) (.Delay first)) (.Delay second) =>
        if selector == .Force (.Builtin .IfThenElse) ||
            selector == .Force (.Force (.Builtin .ChooseList)) then do
          let a1 ← recur first
          let a2 ← recur second
          mergeArities a1 a2
        else none
      | _ => none
    | .Case scrutinee alternatives =>
      let nullListVar :=
        match resolveHead fuel environment scrutinee with
        | .App (.Force (.Builtin .NullList)) (.Var listBinder) => some listBinder
        | _ => none
      if alternatives.isEmpty then none
      else if knownBoolean fuel environment scrutinee then
        if alternatives.length ≤ 2 then do
          let lists' := addNullListBinder nullListVar [] listBinders
          let branchArities ← alternatives.mapM fun alt =>
            if alt == .Error then some []
            else inferCandidateCtorArities fuel environment summaries lists' target alt
          mergeArityList branchArities
        else none
      else if knownInteger fuel environment scrutinee then do
        let branchArities ← alternatives.mapM fun alt =>
          if alt == .Error then some [] else recur alt
        mergeArityList branchArities
      else if knownListValue fuel environment listBinders scrutinee then
        if alternatives.length ≤ 2 then do
          let branchArities ← alternatives.zipIdx.mapM fun (alt, tag) =>
            if alt == .Error then some []
            else
              let k := if tag == 0 then 2 else 0
              match stripLams k alt with
              | some (ps, body) =>
                let baseLists := dropListBinders ps listBinders
                let lists' := if tag == 0 then addSecondBinder ps baseLists else baseLists
                let target' := match target with
                  | some (r, n) => if ps.contains r then none else some (r, n)
                  | none => none
                inferCandidateCtorArities fuel (dropEnvFacts ps environment)
                  (dropSummaryFacts ps summaries) lists' target' body
              | none => none
          mergeArityList branchArities
        else none
      else if constructorPair fuel environment scrutinee then
        if alternatives.length ≤ 1 then do
          let branchArities ← alternatives.mapM fun alt =>
            if alt == .Error then some []
            else
              match stripLams 2 alt with
              | some (ps, body) =>
                let lists' := addSecondBinder ps (dropListBinders ps listBinders)
                let target' := match target with
                  | some (r, n) => if ps.contains r then none else some (r, n)
                  | none => none
                inferCandidateCtorArities fuel (dropEnvFacts ps environment)
                  (dropSummaryFacts ps summaries) lists' target' body
              | none => none
          mergeArityList branchArities
        else none
      else
        match recur scrutinee with
        | some scrArities => do
          let branchArities ← alternatives.zipIdx.mapM fun (alt, tag) =>
            match scrArities.getD tag none with
            | none => some []
            | some k =>
              if alt == .Error then some []
              else
                match stripLams k alt with
                | some (ps, body) =>
                  let target' := match target with
                    | some (r, n) => if ps.contains r then none else some (r, n)
                    | none => none
                  inferCandidateCtorArities fuel (dropEnvFacts ps environment)
                    (dropSummaryFacts ps summaries) (dropListBinders ps listBinders) target' body
                | none => none
          mergeArityList branchArities
        | none => none
    | .App _ _ =>
      let (head, arguments) := applicationSpine expression
      match head with
      | .Var binder =>
        match target with
        | some (r, n) =>
          if binder == r && arguments.length == n then some []
          else
            match summaries.find? (fun entry => entry.1 == binder) with
            | some entry =>
              if entry.2.1 == arguments.length &&
                  (entry.2.2.1.all fun p =>
                    match arguments[p]? with
                    | some arg => knownListValue fuel environment listBinders arg
                    | none => false) then
                some entry.2.2.2
              else none
            | none =>
              match environment.find? (fun entry => entry.1 == binder) with
              | some (_, .Lam p b) =>
                let (ps, body) := resultParameters (.Lam p b)
                if ps.length == arguments.length then
                  let target' := if ps.contains r then none else some (r, n)
                  inferCandidateCtorArities fuel (dropEnvFacts ps environment)
                    (dropSummaryFacts ps summaries) (dropListBinders ps listBinders) target' body
                else none
              | _ => none
        | none =>
          match summaries.find? (fun entry => entry.1 == binder) with
          | some entry =>
            if entry.2.1 == arguments.length &&
                (entry.2.2.1.all fun p =>
                  match arguments[p]? with
                  | some arg => knownListValue fuel environment listBinders arg
                  | none => false) then
              some entry.2.2.2
            else none
          | none =>
            match environment.find? (fun entry => entry.1 == binder) with
            | some (_, .Lam p b) =>
              let (ps, body) := resultParameters (.Lam p b)
              if ps.length == arguments.length then
                inferCandidateCtorArities fuel (dropEnvFacts ps environment)
                  (dropSummaryFacts ps summaries) (dropListBinders ps listBinders) none body
              else none
            | _ => none
      | .Lam p b =>
        let (ps, body) := resultParameters (.Lam p b)
        if ps.length == arguments.length then
          let target' := match target with
            | some (r, n) => if ps.contains r then none else some (r, n)
            | none => none
          inferCandidateCtorArities fuel (dropEnvFacts ps environment)
            (dropSummaryFacts ps summaries) (dropListBinders ps listBinders) target' body
        else none
      | _ => none
    | _ => none

def knownCtorAritiesCore :
    Nat → List (VarId × Expr) → List (VarId × Nat × List Nat × List (Option Nat)) →
    List VarId → Expr → Option (List (Option Nat))
  | 0, _, _, _, _ => none
  | fuel + 1, environment, summaries, listBinders, expression =>
    let recur := knownCtorAritiesCore fuel environment summaries listBinders
    let checkFixWithPositions (recursive : VarId) (parameters : List VarId) (result : Expr)
        (positions : List Nat) (lists : List VarId) : Option (List (Option Nat)) :=
      let hidden := recursive :: parameters
      let available := dropEnvFacts hidden environment
      let inherited := dropSummaryFacts hidden summaries
      let seed := (inferCandidateCtorArities fuel available inherited lists
        (some (recursive, parameters.length)) result).getD []
      fixAritiesLoop (fun candidate =>
        knownCtorAritiesCore fuel available
          ((recursive, parameters.length, positions, candidate) :: inherited) lists result) 4 seed
    let checkFix (recursive : VarId) (parameters : List VarId) (result : Expr)
        (arguments : List Expr) : Option (List (Option Nat)) :=
      if !parameters.isEmpty && !parameters.contains recursive &&
          parameters.length == arguments.length then
        let hidden := recursive :: parameters
        let lists := dropListBinders hidden listBinders
        let positions := (List.range parameters.length).filter fun p =>
          match arguments[p]? with
          | some arg => knownListValue fuel environment listBinders arg
          | none => false
        match checkFixWithPositions recursive parameters result [] lists with
        | some ar => some ar
        | none =>
          if !positions.isEmpty then
            checkFixWithPositions recursive parameters result positions
              (listedParameters parameters positions ++ lists)
          else none
      else none
    match expression with
    | .Error => some []
    | .Constr tag fields =>
      if tag < maxCtorTags then
        some (List.replicate tag none ++ [some fields.length])
      else none
    | .Var binder =>
      match environment.find? (fun entry => entry.1 == binder) with
      | some entry => recur entry.2
      | none => none
    | .Let bindings body =>
      let bound := bindings.map (·.1)
      let environment' := bindings.foldl
        (fun available (binder, rhs, _) => (binder, rhs) :: dropEnvFact binder available)
        (dropEnvFacts bound environment)
      knownCtorAritiesCore fuel environment' (dropSummaryFacts bound summaries)
        (dropListBinders bound listBinders) body
    | .Force body =>
      match resolveHead fuel environment body with
      | .Delay delayed => recur delayed
      | .App (.App (.App selector _) (.Delay first)) (.Delay second) =>
        if selector == .Force (.Builtin .IfThenElse) ||
            selector == .Force (.Force (.Builtin .ChooseList)) then do
          let a1 ← recur first
          let a2 ← recur second
          mergeArities a1 a2
        else none
      | _ => none
    | .Case scrutinee alternatives =>
      let nullListVar :=
        match resolveHead fuel environment scrutinee with
        | .App (.Force (.Builtin .NullList)) (.Var listBinder) => some listBinder
        | _ => none
      if alternatives.isEmpty then none
      else if knownBoolean fuel environment scrutinee then
        if alternatives.length ≤ 2 then do
          let lists' := addNullListBinder nullListVar [] listBinders
          let branchArities ← alternatives.mapM fun alt =>
            if alt == .Error then some []
            else knownCtorAritiesCore fuel environment summaries lists' alt
          mergeArityList branchArities
        else none
      else if knownInteger fuel environment scrutinee then do
        let branchArities ← alternatives.mapM fun alt =>
          if alt == .Error then some [] else recur alt
        mergeArityList branchArities
      else if knownListValue fuel environment listBinders scrutinee then
        if alternatives.length ≤ 2 then do
          let branchArities ← alternatives.zipIdx.mapM fun (alt, tag) =>
            if alt == .Error then some []
            else
              let k := if tag == 0 then 2 else 0
              match stripLams k alt with
              | some (ps, body) =>
                let baseLists := dropListBinders ps listBinders
                let lists' := if tag == 0 then addSecondBinder ps baseLists else baseLists
                knownCtorAritiesCore fuel (dropEnvFacts ps environment)
                  (dropSummaryFacts ps summaries) lists' body
              | none => none
          mergeArityList branchArities
        else none
      else if constructorPair fuel environment scrutinee then
        if alternatives.length ≤ 1 then do
          let branchArities ← alternatives.mapM fun alt =>
            if alt == .Error then some []
            else
              match stripLams 2 alt with
              | some (ps, body) =>
                let lists' := addSecondBinder ps (dropListBinders ps listBinders)
                knownCtorAritiesCore fuel (dropEnvFacts ps environment)
                  (dropSummaryFacts ps summaries) lists' body
              | none => none
          mergeArityList branchArities
        else none
      else
        match recur scrutinee with
        | some scrArities => do
          let branchArities ← alternatives.zipIdx.mapM fun (alt, tag) =>
            match scrArities.getD tag none with
            | none => some []
            | some k =>
              if alt == .Error then some []
              else
                match stripLams k alt with
                | some (ps, body) =>
                  knownCtorAritiesCore fuel (dropEnvFacts ps environment)
                    (dropSummaryFacts ps summaries) (dropListBinders ps listBinders) body
                | none => none
          mergeArityList branchArities
        | none => none
    | .App _ _ =>
      let (head, arguments) := applicationSpine expression
      match head with
      | .Var binder =>
        match summaries.find? (fun entry => entry.1 == binder) with
        | some entry =>
          if entry.2.1 == arguments.length &&
              (entry.2.2.1.all fun p =>
                match arguments[p]? with
                | some arg => knownListValue fuel environment listBinders arg
                | none => false) then
            some entry.2.2.2
          else none
        | none =>
          match environment.find? (fun entry => entry.1 == binder) with
          | some (_, .Lam parameter body) =>
            let (parameters, result) := resultParameters (.Lam parameter body)
            if parameters.length == arguments.length then
              knownCtorAritiesCore fuel (dropEnvFacts parameters environment)
                (dropSummaryFacts parameters summaries)
                (dropListBinders parameters listBinders) result
            else none
          | some (_, .Fix recursive body) =>
            let (parameters, result) := resultParameters body
            checkFix recursive parameters result arguments
          | _ => none
      | .Fix recursive body =>
        let (parameters, result) := resultParameters body
        checkFix recursive parameters result arguments
      | .Lam parameter body =>
        let (parameters, result) := resultParameters (.Lam parameter body)
        if parameters.length == arguments.length then
          knownCtorAritiesCore fuel (dropEnvFacts parameters environment)
            (dropSummaryFacts parameters summaries)
            (dropListBinders parameters listBinders) result
        else none
      | _ => none
    | _ => none

end Moist.MIR.Advanced.RecursiveShapeCaseOfCase

namespace Moist.MIR.Advanced

open Moist.Plutus.Term
open Moist.MIR.Advanced.RecursiveShapeCaseOfCase

/-- Conservative post-success constructor-arity analysis (`knownCtorArities`).
    Infers exact per-tag constructor field counts (`some none` = unreachable tag,
    `some (some k)` = exact `k` fields) up to 8 tags. -/
def knownCtorArities (fuel : Nat) (environment : List (VarId × Expr))
    (summaries : List (VarId × Nat × List (Option Nat))) (expression : Expr) :
    Option (List (Option Nat)) :=
  knownCtorAritiesCore fuel environment (summaries.map fun (x, n, ars) => (x, n, [], ars)) [] expression

end Moist.MIR.Advanced

namespace Moist.MIR.Advanced.RecursiveShapeCaseOfCase

open Moist.Plutus.Term
open Moist.MIR.Advanced

def planRecAlt (Γ : List (VarId × Expr)) (arities : List (Option Nat))
    (outerAlts : List Expr) (tag : Nat) (alt : Expr) : Option AltAction :=
  if alt == .Error then some .error
  else
    match arities.getD tag none with
    | none => some (.keep alt)
    | some 0 =>
      match resolveConstOuterAlt outerAlts alt with
      | some (j, res) => some (.resolve j res)
      | none => some (.push [] alt Γ)
    | some k =>
      match stripLams k alt with
      | some (binders, body) =>
        if binders.all (fun b => !(freeVarsList outerAlts).contains b) &&
            freshInExprList binders.reverse outerAlts then
          some (.push binders body (dropEnvFacts binders Γ))
        else none
      | none => none

def planRecAlts (Γ : List (VarId × Expr)) (arities : List (Option Nat))
    (outerAlts : List Expr) : Nat → List Expr → Option (List AltAction)
  | _, [] => some []
  | tag, alt :: rest => do
    let action ← planRecAlt Γ arities outerAlts tag alt
    let restActions ← planRecAlts Γ arities outerAlts (tag + 1) rest
    some (action :: restActions)

def tryPlanRecCase (Γ : List (VarId × Expr)) (s : Expr) (innerAlts outerAlts : List Expr) :
    Option (List AltAction) := do
  if innerAlts.isEmpty then none
  else
    let arities ← knownCtorArities 64 Γ [] s
    let actions ← planRecAlts Γ arities outerAlts 0 innerAlts
    if profitableActions outerAlts actions then some actions else none

def pushRecOuterCase (fuel : Nat) (Γ : List (VarId × Expr)) (expr : Expr)
    (outerAlts : List Expr) : Expr :=
  match fuel with
  | 0 => .Case expr outerAlts
  | fuel' + 1 =>
    match expr with
    | .Case s innerAlts =>
      match tryPlanRecCase Γ s innerAlts outerAlts with
      | some actions =>
        let pushed := actions.map fun action =>
          match action with
          | .error => .Error
          | .keep alt => alt
          | .resolve _ res => res
          | .push binders body Γ' =>
            lambdas binders (pushRecOuterCase fuel' Γ' body outerAlts)
        match s with
        | .Case _ _ => pushRecOuterCase fuel' Γ s pushed
        | _ => .Case s pushed
      | none => .Case expr outerAlts
    | _ => .Case expr outerAlts

mutual
  def recCaseWalk (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body => .Lam binder (recCaseWalk (dropEnvFact binder Γ) body)
    | .Fix binder body => .Fix binder (recCaseWalk (dropEnvFact binder Γ) body)
    | .App function argument =>
      .App (recCaseWalk Γ function) (recCaseWalk Γ argument)
    | .Force body => .Force (recCaseWalk Γ body)
    | .Delay body => .Delay (recCaseWalk Γ body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => recCaseWalk Γ field)
    | .Let bindings body =>
      let (bindings', Γ') := recCaseBinds Γ bindings
      .Let bindings' (recCaseWalk Γ' body)
    | .Case scrutinee alternatives =>
      let scrutinee' := recCaseWalk Γ scrutinee
      let alternatives' := alternatives.attach.map fun ⟨alt, _⟩ => recCaseWalk Γ alt
      pushRecOuterCase 32 Γ scrutinee' alternatives'
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)

  def recCaseBinds (Γ : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], Γ)
    | (binder, rhs, erased) :: rest =>
      let rhs' := recCaseWalk Γ rhs
      let (rest', Γ') := recCaseBinds ((binder, rhs') :: dropEnvFact binder Γ) rest
      ((binder, rhs', erased) :: rest', Γ')
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.RecursiveShapeCaseOfCase

namespace Moist.MIR.Advanced

open Moist.MIR.Advanced.RecursiveShapeCaseOfCase

/-- Core Recursive-Shape Case-of-Case walk without initial binder freshening.
    Protected by explicit `freeVarsList`, `freshInExprList`, and binder clearing. -/
def simplifyRecursiveShapeCaseCore (expression : Expr) : Expr :=
  recCaseWalk [] expression

/-- Pass `W2-M38`: Case-of-Case over recursive and multi-branch constructor-arity
    scrutinees (`knownCtorArities`). Establishes unique lexical binders and skips
    the rewrite if not well-scoped. -/
def simplifyRecursiveShapeCase (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then uniqueOptimizationBinders (recCaseWalk [] unique) else unique

end Moist.MIR.Advanced
