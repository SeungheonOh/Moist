import Moist.MIR.Optimize.Advanced.Records

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Redundant Nested Scrutinee Case & Destructor Elimination (Pass 17)

Inside a branch of `case (.Var x) alts` where `x` has a known runtime shape
(`knownList`, `constructorPair`, `knownBoolean`, `knownInteger`, or `shapeOf`
tag-0 record), the branch establishes a `ScrutineeFact` for `x`:
1. Known list `x` (`alts.length ≤ 2`):
   - `alts[0] = .Lam h (.Lam t body)`: `(x, .cons h t)` eliminates inner
     `case x [cons2, _]` (`innerAlts.length ≤ 2`), `nullList x`, `headList x`,
     and `tailList x`.
   - `alts[1]`: `(x, .nil)` eliminates inner `case x [_, nil2]`
     (`innerAlts.length ≤ 2`), `nullList x`, `headList x`, and `tailList x`.
2. Known constructor pair `x` (`alts.length ≤ 1`):
   - `alts[0] = .Lam a (.Lam b body)`: `(x, .pair a b)` eliminates inner
     `case x [pair2]`, `fstPair x`, and `sndPair x`.
3. Known Boolean `x` (`alts.length ≤ 2`):
   - `alts[0]` / `alts[1]`: `(x, .bool false)` / `(x, .bool true)` eliminates
     inner `case x innerAlts` (`innerAlts.length ≤ 2`).
4. Known Integer `x`:
   - `alts[k]`: `(x, .int k)` eliminates inner `case x innerAlts` and
     `equalsInteger x c` / `equalsInteger c x`.
5. Known Record `x` (`shapeOf` tag 0 with arity `n`):
   - `alts[0] = lambdas binders body`: `(x, .constr 0 binders)` eliminates
     inner `case x (alt0 :: _)` into `binders.foldl (fun f b => .App f (.Var b)) alt0`.

Whenever `x` or any binder mentioned by a `ScrutineeFact` is shadowed by a
`Lam`, `Fix`, `Let`, or `Case` alternative binder, any fact mentioning that
binder is dropped.
-/

inductive ScrutineeFact where
  | cons (h t : VarId)
  | nil
  | pair (a b : VarId)
  | bool (value : Bool)
  | int (tag : Nat)
  | constr (tag : Nat) (binders : List VarId)
  deriving BEq, Repr

def ScrutineeFact.mentions (y : VarId) : ScrutineeFact → Bool
  | .cons h t => h == y || t == y
  | .nil => false
  | .pair a b => a == y || b == y
  | .bool _ => false
  | .int _ => false
  | .constr _ binders => binders.contains y

def dropEnvFact (y : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter fun entry => !(entry.1 == y)

def dropEnvFacts (ys : List VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter fun entry => !ys.contains entry.1

def dropBranchFact (y : VarId) (branchFacts : List (VarId × ScrutineeFact)) :
    List (VarId × ScrutineeFact) :=
  branchFacts.filter fun entry => !(entry.1 == y || entry.2.mentions y)

def dropBranchFacts (ys : List VarId) (branchFacts : List (VarId × ScrutineeFact)) :
    List (VarId × ScrutineeFact) :=
  branchFacts.filter fun entry =>
    !ys.contains entry.1 && ys.all (fun y => !entry.2.mentions y)

def lookupBranchFact (branchFacts : List (VarId × ScrutineeFact)) (x : VarId) :
    Option ScrutineeFact :=
  (branchFacts.find? fun entry => entry.1 == x).map (·.2)

def namesDistinctBool : List VarId → Bool
  | [] => true
  | x :: xs => !xs.contains x && namesDistinctBool xs

def recordArity? (shape : Shape) : Option Nat :=
  if shape.tagZeroOnly then
    match shape.atTag 0 with
    | .fields shapes => some shapes.length
    | _ => none
  else none

def sameScrutineeRewriteApp (environment : List (VarId × Expr))
    (branchFacts : List (VarId × ScrutineeFact)) (expr : Expr) : Expr :=
  match expr with
  | .App function argument =>
    match argument with
    | .Var x =>
      match lookupBranchFact branchFacts x with
      | some (.cons h t) =>
        match resolveHead 64 environment function with
        | .Force (.Builtin .NullList) => .Lit (.Bool false, .AtomicType .TypeBool)
        | .Force (.Builtin .HeadList) => .Var h
        | .Force (.Builtin .TailList) => .Var t
        | _ => expr
      | some .nil =>
        match resolveHead 64 environment function with
        | .Force (.Builtin .NullList) => .Lit (.Bool true, .AtomicType .TypeBool)
        | .Force (.Builtin .HeadList) => .Error
        | .Force (.Builtin .TailList) => .Error
        | _ => expr
      | some (.pair a b) =>
        match resolveHead 64 environment function with
        | .Force (.Force (.Builtin .FstPair)) => .Var a
        | .Force (.Force (.Builtin .SndPair)) => .Var b
        | _ => expr
      | some (.int k) =>
        match resolveHead 64 environment function with
        | .App fn (.Lit (.Integer c, .AtomicType .TypeInteger)) =>
          if resolveHead 64 environment fn == .Builtin .EqualsInteger then
            .Lit (.Bool (Int.ofNat k == c), .AtomicType .TypeBool)
          else expr
        | _ => expr
      | _ => expr
    | .Lit (.Integer c, .AtomicType .TypeInteger) =>
      match resolveHead 64 environment function with
      | .App fn (.Var x) =>
        if resolveHead 64 environment fn == .Builtin .EqualsInteger then
          match lookupBranchFact branchFacts x with
          | some (.int k) => .Lit (.Bool (Int.ofNat k == c), .AtomicType .TypeBool)
          | _ => expr
        else expr
      | _ => expr
    | _ => expr
  | _ => expr

set_option linter.unusedVariables false in
mutual
  def sameScrutineeWalk (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      if walkBinder base binder then
        .Lam binder
          (sameScrutineeWalk base (dropEnvFact binder environment)
            (dropBranchFact binder branchFacts) body)
      else expression
    | .Fix binder body =>
      if walkBinder base binder then
        .Fix binder
          (sameScrutineeWalk base (dropEnvFact binder environment)
            (dropBranchFact binder branchFacts) body)
      else expression
    | .App function argument =>
      let function' := sameScrutineeWalk base environment branchFacts function
      let argument' := sameScrutineeWalk base environment branchFacts argument
      sameScrutineeRewriteApp environment branchFacts (.App function' argument')
    | .Force body => .Force (sameScrutineeWalk base environment branchFacts body)
    | .Delay body => .Delay (sameScrutineeWalk base environment branchFacts body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => sameScrutineeWalk base environment branchFacts field)
    | .Let bindings body =>
      let processed := sameScrutineeBindings base environment branchFacts bindings
      let body' := sameScrutineeWalk base processed.2.1 processed.2.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Case scrutinee alternatives =>
      let scrutinee' := sameScrutineeWalk base environment branchFacts scrutinee
      match scrutinee' with
      | .Var x =>
        match lookupBranchFact branchFacts x with
        | some (.cons h t) =>
          if alternatives.length ≤ 2 then
            match halts : alternatives with
            | cons2 :: _ =>
              have _hpos := exprSize_pos scrutinee
              .App (.App (sameScrutineeWalk base environment branchFacts cons2) (.Var h)) (.Var t)
            | [] => .Error
          else
            .Case scrutinee' (sameScrutineeList base environment branchFacts alternatives)
        | some .nil =>
          if alternatives.length ≤ 2 then
            match halts : alternatives with
            | [] => .Error
            | [_] => .Error
            | _ :: nil2 :: _ =>
              have _hpos := exprSize_pos scrutinee
              sameScrutineeWalk base environment branchFacts nil2
          else
            .Case scrutinee' (sameScrutineeList base environment branchFacts alternatives)
        | some (.pair a b) =>
          if alternatives.length ≤ 1 then
            match halts : alternatives with
            | [pair2] =>
              have _hpos := exprSize_pos scrutinee
              .App (.App (sameScrutineeWalk base environment branchFacts pair2) (.Var a)) (.Var b)
            | _ => .Error
          else
            .Case scrutinee' (sameScrutineeList base environment branchFacts alternatives)
        | some (.bool b) =>
          if alternatives.length ≤ 2 then
            if !b then
              match halts : alternatives with
              | alt0 :: _ =>
                have _hpos := exprSize_pos scrutinee
                sameScrutineeWalk base environment branchFacts alt0
              | [] => .Error
            else
              match halts : alternatives with
              | _ :: alt1 :: _ =>
                have _hpos := exprSize_pos scrutinee
                sameScrutineeWalk base environment branchFacts alt1
              | _ => .Error
          else
            .Case scrutinee' (sameScrutineeList base environment branchFacts alternatives)
        | some (.int k) =>
          match hget : alternatives[k]? with
          | some alt =>
            have _hmem : alt ∈ alternatives := List.mem_of_getElem? hget
            sameScrutineeWalk base environment branchFacts alt
          | none => .Error
        | some (.constr 0 binders) =>
          match halts : alternatives with
          | alt0 :: _ =>
            have _hpos := exprSize_pos scrutinee
            let alt0' := sameScrutineeWalk base environment branchFacts alt0
            binders.foldl (fun f b => .App f (.Var b)) alt0'
          | [] => .Error
        | some (.constr _ _) =>
          .Case scrutinee' (sameScrutineeList base environment branchFacts alternatives)
        | none =>
          if knownList 64 environment (.Var x) && alternatives.length ≤ 2 then
            .Case scrutinee' (sameScrutineeListAlts base environment branchFacts x alternatives)
          else if constructorPair 64 environment (.Var x) && alternatives.length ≤ 1 then
            .Case scrutinee' (sameScrutineePairAlts base environment branchFacts x alternatives)
          else if knownBoolean 64 environment (.Var x) && alternatives.length ≤ 2 then
            .Case scrutinee' (sameScrutineeBoolAlts base environment branchFacts x alternatives)
          else if knownInteger 64 environment (.Var x) then
            .Case scrutinee' (sameScrutineeIntAlts base environment branchFacts x 0 alternatives)
          else
            match recordArity? (shapeOf recordFuel recordDepth environment (.Var x)) with
            | some n =>
              .Case scrutinee' (sameScrutineeRecordAlts base environment branchFacts x n alternatives)
            | none =>
              .Case scrutinee' (sameScrutineeList base environment branchFacts alternatives)
      | _ => .Case scrutinee' (sameScrutineeList base environment branchFacts alternatives)
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  def sameScrutineeList (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) : List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      sameScrutineeWalk base environment branchFacts alt ::
        sameScrutineeList base environment branchFacts rest
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def sameScrutineeListAlts (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) (x : VarId) : List Expr → List Expr
    | [] => []
    | consAlt :: rest =>
      have hsize1 : exprSize consAlt ≤ exprSizeList (consAlt :: rest) := by
        simp only [exprSizeList]; omega
      let consAlt' := sameScrutineeConsAlt base environment branchFacts x consAlt
      match rest with
      | [] => [consAlt']
      | nilAlt :: rest' =>
        have hsize2 : exprSize nilAlt ≤ exprSizeList (consAlt :: nilAlt :: rest') := by
          simp only [exprSizeList]; omega
        have hrest : exprSizeList rest' < exprSizeList (consAlt :: nilAlt :: rest') := by
          simp only [exprSizeList]; have := exprSize_pos consAlt; have := exprSize_pos nilAlt; omega
        consAlt' ::
          sameScrutineeWalk base environment ((x, .nil) :: branchFacts) nilAlt ::
          sameScrutineeList base environment branchFacts rest'
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize1 with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by decide))
      | (rcases Nat.lt_or_eq_of_le hsize2 with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by decide))

  def sameScrutineeConsAlt (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) (x : VarId) (consAlt : Expr) : Expr :=
    match hmatch : consAlt with
    | .Lam h (.Lam t body) =>
      if walkBinder base h && walkBinder base t && h != x && t != x && h != t then
        let env' := dropEnvFact t (dropEnvFact h environment)
        let bf' := (x, .cons h t) :: dropBranchFact t (dropBranchFact h branchFacts)
        .Lam h (.Lam t (sameScrutineeWalk base env' bf' body))
      else
        sameScrutineeWalk base environment branchFacts (.Lam h (.Lam t body))
    | _ => sameScrutineeWalk base environment branchFacts consAlt
  termination_by (exprSize consAlt, 1)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize]; omega)
      | (try subst_vars; exact Prod.Lex.right _ (by omega))

  def sameScrutineePairAlts (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) (x : VarId) : List Expr → List Expr
    | [] => []
    | pairAlt :: rest =>
      have hsize : exprSize pairAlt ≤ exprSizeList (pairAlt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (pairAlt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos pairAlt; omega
      sameScrutineePairAlt base environment branchFacts x pairAlt ::
        sameScrutineeList base environment branchFacts rest
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def sameScrutineePairAlt (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) (x : VarId) (pairAlt : Expr) : Expr :=
    match hmatch : pairAlt with
    | .Lam a (.Lam b body) =>
      if walkBinder base a && walkBinder base b && a != x && b != x && a != b then
        let env' := dropEnvFact b (dropEnvFact a environment)
        let bf' := (x, .pair a b) :: dropBranchFact b (dropBranchFact a branchFacts)
        .Lam a (.Lam b (sameScrutineeWalk base env' bf' body))
      else
        sameScrutineeWalk base environment branchFacts (.Lam a (.Lam b body))
    | _ => sameScrutineeWalk base environment branchFacts pairAlt
  termination_by (exprSize pairAlt, 1)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize]; omega)
      | (try subst_vars; exact Prod.Lex.right _ (by omega))

  def sameScrutineeBoolAlts (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) (x : VarId) : List Expr → List Expr
    | [] => []
    | altF :: rest =>
      have hsize1 : exprSize altF ≤ exprSizeList (altF :: rest) := by
        simp only [exprSizeList]; omega
      let altF' := sameScrutineeWalk base environment ((x, .bool false) :: branchFacts) altF
      match rest with
      | [] => [altF']
      | altT :: rest' =>
        have hsize2 : exprSize altT ≤ exprSizeList (altF :: altT :: rest') := by
          simp only [exprSizeList]; omega
        have hrest : exprSizeList rest' < exprSizeList (altF :: altT :: rest') := by
          simp only [exprSizeList]; have := exprSize_pos altF; have := exprSize_pos altT; omega
        altF' ::
          sameScrutineeWalk base environment ((x, .bool true) :: branchFacts) altT ::
          sameScrutineeList base environment branchFacts rest'
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize1 with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by decide))
      | (rcases Nat.lt_or_eq_of_le hsize2 with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by decide))

  def sameScrutineeIntAlts (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) (x : VarId) (index : Nat) :
      List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      sameScrutineeWalk base environment ((x, .int index) :: branchFacts) alt ::
        sameScrutineeIntAlts base environment branchFacts x (index + 1) rest
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def sameScrutineeRecordAlts (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) (x : VarId) (arity : Nat) :
      List Expr → List Expr
    | [] => []
    | alt0 :: rest =>
      have hsize : exprSize alt0 ≤ exprSizeList (alt0 :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt0 :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt0; omega
      match hstrip : stripLams arity alt0 with
      | some (binders, body) =>
        if binders.all (walkBinder base) && !binders.contains x && namesDistinctBool binders then
          have hle : exprSize body ≤ exprSizeList (alt0 :: rest) := by
            have := (stripLams_size _ _ _ _ hstrip).2
            simp only [exprSizeList]; omega
          let env' := dropEnvFacts binders environment
          let bf' := (x, .constr 0 binders) :: dropBranchFacts binders branchFacts
          let body' := sameScrutineeWalk base env' bf' body
          lambdas binders body' :: sameScrutineeList base environment branchFacts rest
        else
          sameScrutineeWalk base environment branchFacts alt0 ::
            sameScrutineeList base environment branchFacts rest
      | none =>
        sameScrutineeWalk base environment branchFacts alt0 ::
          sameScrutineeList base environment branchFacts rest
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))
      | (rcases Nat.lt_or_eq_of_le hle with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))

  def sameScrutineeBindings (base : Nat) (environment : List (VarId × Expr))
      (branchFacts : List (VarId × ScrutineeFact)) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) × List (VarId × ScrutineeFact)
    | [] => ([], environment, branchFacts)
    | (binder, rhs, erased) :: rest =>
      let rhs' := sameScrutineeWalk base environment branchFacts rhs
      let env' := (binder, rhs') :: dropEnvFact binder environment
      let bf' := dropBranchFact binder branchFacts
      let processed := sameScrutineeBindings base env' bf' rest
      ((binder, rhs', erased) :: processed.1, processed.2.1, processed.2.2)
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-- Pass 17: Redundant nested scrutinee `Case` and destructor elimination.
    Establishes unique lexical binders and skips the rewrite if not well-scoped. -/
def sameScrutineeCase (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (sameScrutineeWalk (maxUidExpr unique + 1) [] [] unique)
  else unique

end Moist.MIR.Advanced
