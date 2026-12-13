import Moist.MIR.Optimize.Advanced.Shapes

/-! # Constructor Pair Reuse & Data List Branch Specialization (`M32 ConstrPairReuse`)

Walks the MIR AST tracking:
- dominating `Let` bindings (`Γ`),
- constructor-pair decompositions from `Case (UnConstrData d) [λ tag fields. body]`
  and `Case p [λ tag fields. body]` where `p` resolves to `UnConstrData d`,
- `UnListData d` / `UnMapData d` case branch facts `(d, isMap, isNonEmpty?)`.

Under these facts, eliminates redundant `FstPair`/`SndPair`/`Case` on
`UnConstrData d` or `p`, specializes `ChooseData` on `d`, and simplifies
`NullList (UnListData d)` / `NullList (UnMapData d)` and empty `UnListData d` /
`UnMapData d` inside the corresponding branches.
-/

namespace Moist.MIR.Advanced.ConstrPairReuse

open Moist.Plutus.Term
open Moist.MIR.Advanced

def emptyDataListLit : Expr :=
  .Lit (.ConstList (.AtomicType .TypeData) [],
    .TypeOperator (.TypeList (.AtomicType .TypeData)))

def emptyPairDataListLit : Expr :=
  .Lit (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))) [],
    .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))

def boolLit (b : Bool) : Expr :=
  .Lit (.Bool b, .AtomicType .TypeBool)

def isDelay : Expr → Bool
  | .Delay _ => true
  | _ => false

def dropEnvFact (y : VarId) (Γ : List (VarId × Expr)) : List (VarId × Expr) :=
  Γ.filter fun entry => !(entry.1 == y)

def dropConstrFacts (y : VarId)
    (cf : List (VarId × VarId × VarId × Option VarId)) :
    List (VarId × VarId × VarId × Option VarId) :=
  cf.filter fun (d, tag, fields, p?) =>
    !(d == y || tag == y || fields == y || p?.any (· == y))

def dropDataListFacts (y : VarId)
    (dlf : List (VarId × Bool × Option Bool)) :
    List (VarId × Bool × Option Bool) :=
  dlf.filter fun (d, _, _) => !(d == y)

def lookupConstrByData
    (cf : List (VarId × VarId × VarId × Option VarId)) (d : VarId) :
    Option (VarId × VarId × Option VarId) :=
  cf.findSome? fun (d', tag, fields, p?) =>
    if d' == d then some (tag, fields, p?) else none

def lookupConstrByPair
    (cf : List (VarId × VarId × VarId × Option VarId)) (p : VarId) :
    Option (VarId × VarId × VarId) :=
  cf.findSome? fun (d, tag, fields, p?) =>
    match p? with
    | some p' => if p' == p then some (d, tag, fields) else none
    | none => none

def lookupDataList
    (dlf : List (VarId × Bool × Option Bool)) (d : VarId) :
    Option (Bool × Option Bool) :=
  dlf.findSome? fun (d', isMap, ne?) =>
    if d' == d then some (isMap, ne?) else none

def unListOrMapBuiltin? (Γ : List (VarId × Expr)) (fn : Expr) : Option Bool :=
  match resolveHead 64 Γ fn with
  | .Builtin .UnListData => some false
  | .Builtin .UnMapData => some true
  | _ => none

def matchConstrScrutinee (Γ : List (VarId × Expr)) : Expr → Option (VarId × Option VarId)
  | .App fn (.Var d) =>
    if resolveHead 64 Γ fn == .Builtin .UnConstrData then some (d, none) else none
  | .Var p =>
    match resolveHead 64 Γ (.Var p) with
    | .App fn (.Var d) =>
      if resolveHead 64 Γ fn == .Builtin .UnConstrData then some (d, some p) else none
    | _ => none
  | _ => none

def matchDataListScrutinee (Γ : List (VarId × Expr)) : Expr → Option (VarId × Bool)
  | .App fn (.Var d) => (unListOrMapBuiltin? Γ fn).map (d, ·)
  | .Var p =>
    match resolveHead 64 Γ (.Var p) with
    | .App fn (.Var d) => (unListOrMapBuiltin? Γ fn).map (d, ·)
    | _ => none
  | _ => none

def resolvePairConstr (Γ : List (VarId × Expr))
    (cf : List (VarId × VarId × VarId × Option VarId)) :
    Expr → Option (VarId × VarId)
  | .App unConstr (.Var d) =>
    if resolveHead 64 Γ unConstr == .Builtin .UnConstrData then
      (lookupConstrByData cf d).map fun (tag, fields, _) => (tag, fields)
    else none
  | .Var p =>
    match lookupConstrByPair cf p with
    | some (_, tag, fields) => some (tag, fields)
    | none =>
      match resolveHead 64 Γ (.Var p) with
      | .App unConstr (.Var d) =>
        if resolveHead 64 Γ unConstr == .Builtin .UnConstrData then
          (lookupConstrByData cf d).map fun (tag, fields, _) => (tag, fields)
        else none
      | _ => none
  | _ => none

def chooseDataArm
    (cf : List (VarId × VarId × VarId × Option VarId))
    (dlf : List (VarId × Bool × Option Bool))
    (d : VarId) (c m l : Expr) : Option Expr :=
  match lookupConstrByData cf d with
  | some _ => some c
  | none =>
    match lookupDataList dlf d with
    | some (isMap, _) => some (if isMap then m else l)
    | none => none

def rewriteForce (Γ : List (VarId × Expr))
    (cf : List (VarId × VarId × VarId × Option VarId))
    (dlf : List (VarId × Bool × Option Bool)) (expr : Expr) : Expr :=
  match expr with
  | .Force (.App (.App (.App (.App (.App (.App sel (.Var d))
      (.Delay c)) (.Delay m)) (.Delay l)) (.Delay _)) (.Delay _)) =>
    if resolveHead 64 Γ sel == .Force (.Builtin .ChooseData) then
      (chooseDataArm cf dlf d c m l).getD expr
    else expr
  | _ => expr

def rewriteApp (Γ : List (VarId × Expr))
    (cf : List (VarId × VarId × VarId × Option VarId))
    (dlf : List (VarId × Bool × Option Bool)) (expr : Expr) : Expr :=
  match expr with
  | .App (.App (.App (.App (.App (.App sel (.Var d)) c) m) l) i) b =>
    if resolveHead 64 Γ sel == .Force (.Builtin .ChooseData) &&
        isPure c && isPure m && isPure l && isPure i && isPure b &&
        !(isDelay c && isDelay m && isDelay l && isDelay i && isDelay b) then
      (chooseDataArm cf dlf d c m l).getD expr
    else expr
  | .App fn arg =>
    match resolveHead 64 Γ fn with
    | .Force (.Force (.Builtin .FstPair)) =>
      match resolvePairConstr Γ cf arg with
      | some (tag, _) => .Var tag
      | none => expr
    | .Force (.Force (.Builtin .SndPair)) =>
      match resolvePairConstr Γ cf arg with
      | some (_, fields) => .Var fields
      | none => expr
    | .Force (.Builtin .NullList) =>
      match arg with
      | .App unFn (.Var d) =>
        match unListOrMapBuiltin? Γ unFn, lookupDataList dlf d with
        | some isMap, some (isMap', some ne) =>
          if isMap == isMap' then boolLit (!ne) else expr
        | _, _ => expr
      | _ => expr
    | .Builtin .UnListData =>
      match arg with
      | .Var d =>
        match lookupDataList dlf d with
        | some (false, some false) => emptyDataListLit
        | _ => expr
      | _ => expr
    | .Builtin .UnMapData =>
      match arg with
      | .Var d =>
        match lookupDataList dlf d with
        | some (true, some false) => emptyPairDataListLit
        | _ => expr
      | _ => expr
    | _ => expr
  | _ => expr

set_option linter.unusedVariables false in
mutual
  def walk (Γ : List (VarId × Expr))
      (cf : List (VarId × VarId × VarId × Option VarId))
      (dlf : List (VarId × Bool × Option Bool))
      (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (walk (dropEnvFact binder Γ) (dropConstrFacts binder cf) (dropDataListFacts binder dlf) body)
    | .Fix binder body =>
      .Fix binder (walk (dropEnvFact binder Γ) (dropConstrFacts binder cf) (dropDataListFacts binder dlf) body)
    | .App fn arg =>
      let fn' := walk Γ cf dlf fn
      let nullRewrite? : Option Expr :=
        if resolveHead 64 Γ fn' == .Force (.Builtin .NullList) then
          match arg with
          | .App unFn (.Var d) =>
            match unListOrMapBuiltin? Γ unFn, lookupDataList dlf d with
            | some isMap, some (isMap', some ne) =>
              if isMap == isMap' then some (boolLit (!ne)) else none
            | _, _ => none
          | _ => none
        else none
      match nullRewrite? with
      | some e => e
      | none =>
        have _hfn := exprSize_pos fn
        rewriteApp Γ cf dlf (.App fn' (walk Γ cf dlf arg))
    | .Force body =>
      rewriteForce Γ cf dlf (.Force (walk Γ cf dlf body))
    | .Delay body => .Delay (walk Γ cf dlf body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => walk Γ cf dlf field)
    | .Let bindings body =>
      let (bindings', Γ', cf', dlf') := walkBindings Γ cf dlf bindings
      let body' := walk Γ' cf' dlf' body
      if bindings'.isEmpty then body' else .Let bindings' body'
    | .Case scrut alternatives =>
      let scrut' := walk Γ cf dlf scrut
      have _hscrut := exprSize_pos scrut
      match halts : alternatives with
      | [.Lam t2 (.Lam f2 inner)] =>
        match resolvePairConstr Γ cf scrut' with
        | some (tag, fields) =>
          if t2 != f2 && t2 != fields then
            let Γ1 := (t2, .Var tag) :: dropEnvFact t2 Γ
            let Γ2 := (f2, .Var fields) :: dropEnvFact f2 Γ1
            let cf2 := dropConstrFacts f2 (dropConstrFacts t2 cf)
            let dlf2 := dropDataListFacts f2 (dropDataListFacts t2 dlf)
            let inner' := walk Γ2 cf2 dlf2 inner
            .Let [(t2, .Var tag, false), (f2, .Var fields, false)] inner'
          else
            .Case scrut' (walkList Γ cf dlf alternatives)
        | none =>
          match matchConstrScrutinee Γ scrut' with
          | some (d, p?) =>
            if t2 != f2 && t2 != d && f2 != d && p?.all (fun p => t2 != p && f2 != p) then
              let Γ' := dropEnvFact f2 (dropEnvFact t2 Γ)
              let cf' := (d, t2, f2, p?) :: dropConstrFacts f2 (dropConstrFacts t2 cf)
              let dlf' := dropDataListFacts f2 (dropDataListFacts t2 dlf)
              let inner' := walk Γ' cf' dlf' inner
              .Case scrut' [.Lam t2 (.Lam f2 inner')]
            else
              .Case scrut' (walkList Γ cf dlf alternatives)
          | none =>
            match matchDataListScrutinee Γ scrut' with
            | some (d, isMap) =>
              .Case scrut' [walk Γ cf ((d, isMap, some true) :: dlf) (.Lam t2 (.Lam f2 inner))]
            | none =>
              .Case scrut' (walkList Γ cf dlf alternatives)
      | [nonEmpty] =>
        match matchDataListScrutinee Γ scrut' with
        | some (d, isMap) =>
          .Case scrut' [walk Γ cf ((d, isMap, some true) :: dlf) nonEmpty]
        | none =>
          .Case scrut' (walkList Γ cf dlf alternatives)
      | [nonEmpty, empty] =>
        match matchDataListScrutinee Γ scrut' with
        | some (d, isMap) =>
          .Case scrut'
            [walk Γ cf ((d, isMap, some true) :: dlf) nonEmpty,
             walk Γ cf ((d, isMap, some false) :: dlf) empty]
        | none =>
          .Case scrut' (walkList Γ cf dlf alternatives)
      | _ =>
        .Case scrut' (walkList Γ cf dlf alternatives)
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  def walkList (Γ : List (VarId × Expr))
      (cf : List (VarId × VarId × VarId × Option VarId))
      (dlf : List (VarId × Bool × Option Bool)) :
      List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      walk Γ cf dlf alt :: walkList Γ cf dlf rest
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def walkBindings (Γ : List (VarId × Expr))
      (cf : List (VarId × VarId × VarId × Option VarId))
      (dlf : List (VarId × Bool × Option Bool)) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) ×
          List (VarId × VarId × VarId × Option VarId) ×
          List (VarId × Bool × Option Bool)
    | [] => ([], Γ, cf, dlf)
    | (binder, rhs, erased) :: rest =>
      let rhs' := walk Γ cf dlf rhs
      let Γ' := (binder, rhs') :: dropEnvFact binder Γ
      let cf' := dropConstrFacts binder cf
      let dlf' := dropDataListFacts binder dlf
      let (rest', Γ'', cf'', dlf'') := walkBindings Γ' cf' dlf' rest
      ((binder, rhs', erased) :: rest', Γ'', cf'', dlf'')
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ConstrPairReuse

namespace Moist.MIR.Advanced

/-- Pass 32 (`ConstrPairReuse`): Reuse `UnConstrData` pairs and specialize `UnListData`/`UnMapData` case branches.
    Establishes unique lexical binders and skips the rewrite if not well-scoped. -/
def reuseConstrPairs (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (ConstrPairReuse.walk [] [] [] unique)
  else unique

end Moist.MIR.Advanced
