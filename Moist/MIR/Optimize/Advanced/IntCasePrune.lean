import Moist.MIR.Optimize.Advanced.BranchBounds

namespace Moist.MIR.Advanced.IntCasePrune

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead knownInteger exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)
open Moist.MIR.Advanced.BranchBounds (IntBounds boundedIntVal dropIntBounds
  lookupIntBounds refineIntBounds seedBindingIntBounds)

/-! # Pass W2-M34: Integer `Case` Arm Pruning & Collapse (`pruneIntCases`)

Tracks dominating `Γ : List (VarId × Expr)` and `intBounds : List (VarId × IntBounds)`,
clearing shadowed binders whenever entering `.Lam`, `.Fix`, `.Let`, or `Case` lambda
binders:

- `intBounds` is seeded from `Γ` via `BranchBounds.seedIntBounds`
  (`LengthOfByteString` excluding `Opaque.hash`/`UnBData`, `LengthOfArray`,
  `CountSetBits`, `IndexByteString`, `FindFirstSetBit`, and bounded literals `< 2^64`).
- Refines `intBounds` in both arms of `Case` (`alts.length ≤ 2`) on
  `EqualsInteger`, `LessThanInteger`, `LessThanEqualsInteger` against bounded
  literals `k` (`k.natAbs < 2^64`).
- Refines `intBounds` in arm `tag` of `Case (.Var x) alts` as `x == Int.ofNat tag`
  when `knownInteger 64 Γ (.Var x)`.
- Rewrites `.Case (.Var x) alts` when `knownInteger 64 Γ (.Var x)`:
  1. If `intBounds` implies `x < 0` or `x ≥ alts.length` ⟶ `.Error`.
  2. If `intBounds` implies exact `x == k` (`0 ≤ k < alts.length`) ⟶ `alts[k.toNat]!`.
  3. Otherwise, replaces every arm `alts[i]` (`i < alts.length`) where `intBounds`
     implies `x ≠ Int.ofNat i` with `.Error`, and walks surviving arms with
     `x == Int.ofNat i`.
-/

/-- Expressions guaranteed (when halting) to evaluate to an `Integer` constant,
    combining `Shapes.knownInteger` with `BranchBounds.boundedIntVal` (which adds
    `CountSetBits`, `FindFirstSetBit`, `LengthOfArray`, and integer `Case`s). -/
def isKnownInteger (Γ : List (VarId × Expr)) (e : Expr) : Bool :=
  knownInteger 64 Γ e || boundedIntVal 64 Γ e

/-- Check whether every integer in `[start, start + count)` is in `neq`. -/
def allInRangeNeq (neq : List Int) (start : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => neq.contains (Int.ofNat start) && allInRangeNeq neq (start + 1) count

/-- True iff `b` implies `x < 0 ∨ x ≥ numAlts`. -/
def boundsImpliesOutOfRange (b : IntBounds) (numAlts : Nat) : Bool :=
  if numAlts == 0 then true
  else if b.hi.any (· < 0) || b.lo.any (Int.ofNat numAlts ≤ ·) then true
  else
    let emptyInterval := match b.lo, b.hi with
      | some l, some h => decide (h < l)
      | _, _ => false
    if emptyInterval then true
    else
      let lo := match b.lo with | some l => max 0 l | none => 0
      let hi := match b.hi with | some h => min (Int.ofNat numAlts - 1) h | none => Int.ofNat numAlts - 1
      if hi < lo then true
      else if (hi - lo + 1).toNat ≤ b.neq.length then
        allInRangeNeq b.neq lo.toNat (hi - lo + 1).toNat
      else false

/-- Return `some k` when `b` implies `x == Int.ofNat k` with `k < numAlts`. -/
def boundsExactTag? (b : IntBounds) (numAlts : Nat) : Option Nat :=
  match b.lo, b.hi with
  | some l, some h =>
    if l == h && 0 ≤ l && l < Int.ofNat numAlts && !b.neq.contains l then
      some l.toNat
    else none
  | _, _ => none

/-- True iff `b` implies `x ≠ c`. -/
def boundsImpliesNeq (b : IntBounds) (c : Int) : Bool :=
  b.lo.any (c < ·) || b.hi.any (· < c) || b.neq.contains c

inductive IntCaseBranchRefinement where
  | intCmp (x : VarId) (falseDelta trueDelta : IntBounds)
  deriving BEq, Repr

/-- Extract `IntBounds` refinements from an integer comparison `Case` scrutinee
    against a bounded literal `k` (`k.natAbs < 2^64`). -/
def matchIntCaseScrutinee (Γ : List (VarId × Expr)) (scrut : Expr) :
    Option IntCaseBranchRefinement :=
  match scrut with
  | .App (.App cmp left) right =>
    match resolveHead 64 Γ cmp with
    | .Builtin .EqualsInteger =>
      match left, right with
      | .Var x, .Lit (.Integer k, .AtomicType .TypeInteger)
      | .Lit (.Integer k, .AtomicType .TypeInteger), .Var x =>
        if k.natAbs < 2 ^ 64 then
          some (.intCmp x (IntBounds.ne k) (IntBounds.exact k))
        else none
      | _, _ => none
    | .Builtin .LessThanInteger =>
      match left, right with
      | .Var x, .Lit (.Integer k, .AtomicType .TypeInteger) =>
        if k.natAbs < 2 ^ 64 then
          some (.intCmp x (IntBounds.ge k) (IntBounds.le (k - 1)))
        else none
      | .Lit (.Integer k, .AtomicType .TypeInteger), .Var x =>
        if k.natAbs < 2 ^ 64 then
          some (.intCmp x (IntBounds.le k) (IntBounds.ge (k + 1)))
        else none
      | _, _ => none
    | .Builtin .LessThanEqualsInteger =>
      match left, right with
      | .Var x, .Lit (.Integer k, .AtomicType .TypeInteger) =>
        if k.natAbs < 2 ^ 64 then
          some (.intCmp x (IntBounds.ge (k + 1)) (IntBounds.le k))
        else none
      | .Lit (.Integer k, .AtomicType .TypeInteger), .Var x =>
        if k.natAbs < 2 ^ 64 then
          some (.intCmp x (IntBounds.le (k - 1)) (IntBounds.ge k))
        else none
      | _, _ => none
    | _ => none
  | _ => none

set_option linter.unusedVariables false in
mutual
  /-- Walk MIR AST propagating `Γ` and `intBounds`, pruning unreachable integer
      `Case` arms and clearing shadowed binders on `.Lam`, `.Fix`, `.Let`, and
      `Case` lambda binders. -/
  def walk (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (walk (dropEnvFact binder Γ) (dropIntBounds binder ib) body)
    | .Fix binder body =>
      .Fix binder (walk (dropEnvFact binder Γ) (dropIntBounds binder ib) body)
    | .App function argument =>
      .App (walk Γ ib function) (walk Γ ib argument)
    | .Force body => .Force (walk Γ ib body)
    | .Delay body => .Delay (walk Γ ib body)
    | .Constr tag fields => .Constr tag (walkList Γ ib fields)
    | .Let bindings body =>
      let (bindings', Γ', ib') := walkBindings Γ ib bindings
      let body' := walk Γ' ib' body
      if bindings'.isEmpty then body' else .Let bindings' body'
    | .Case scrutinee alternatives =>
      let scrut' := walk Γ ib scrutinee
      have _hscrut := exprSize_pos scrutinee
      match scrut' with
      | .Var x =>
        if isKnownInteger Γ (.Var x) then
          let b := (lookupIntBounds ib x).getD {}
          if boundsImpliesOutOfRange b alternatives.length then
            .Error
          else
            match boundsExactTag? b alternatives.length with
            | some k =>
              match hget : alternatives[k]? with
              | some alt =>
                have _hmem : alt ∈ alternatives := List.mem_of_getElem? hget
                walk Γ ib alt
              | none => .Error
            | none =>
              .Case scrut' (walkIntCaseAlts Γ ib x 0 b alternatives)
        else
          .Case scrut' (walkList Γ ib alternatives)
      | _ =>
        match halts : alternatives with
        | [falseAlt] =>
          match matchIntCaseScrutinee Γ scrut' with
          | some (.intCmp x falseDelta _) =>
            .Case scrut' [walk Γ (refineIntBounds x falseDelta ib) falseAlt]
          | none =>
            .Case scrut' [walk Γ ib falseAlt]
        | [falseAlt, trueAlt] =>
          match matchIntCaseScrutinee Γ scrut' with
          | some (.intCmp x falseDelta trueDelta) =>
            .Case scrut'
              [walk Γ (refineIntBounds x falseDelta ib) falseAlt,
               walk Γ (refineIntBounds x trueDelta ib) trueAlt]
          | none =>
            .Case scrut' [walk Γ ib falseAlt, walk Γ ib trueAlt]
        | _ =>
          .Case scrut' (walkList Γ ib alternatives)
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  def walkList (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds)) :
      List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      walk Γ ib alt :: walkList Γ ib rest
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def walkIntCaseAlts (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (x : VarId) (tag : Nat) (b : IntBounds) : List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      let alt' :=
        if boundsImpliesNeq b (Int.ofNat tag) then .Error
        else walk Γ (refineIntBounds x (IntBounds.exact (Int.ofNat tag)) ib) alt
      alt' :: walkIntCaseAlts Γ ib x (tag + 1) b rest
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def walkBindings (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds)) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) × List (VarId × IntBounds)
    | [] => ([], Γ, ib)
    | (binder, rhs, erased) :: rest =>
      let rhs' := walk Γ ib rhs
      let Γ1 := dropEnvFact binder Γ
      let ib1 := dropIntBounds binder ib
      let Γ' := (binder, rhs') :: Γ1
      let ib' := match seedBindingIntBounds Γ1 ib1 rhs' with
        | some b => (binder, b) :: ib1
        | none => ib1
      let (rest', Γ'', ib'') := walkBindings Γ' ib' rest
      ((binder, rhs', erased) :: rest', Γ'', ib'')
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.IntCasePrune

namespace Moist.MIR.Advanced

/-- Pass W2-M34: Integer `Case` arm pruning and collapse using dominating `IntBounds`.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def pruneIntCases (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    IntCasePrune.walk [] [] unique
  else unique

end Moist.MIR.Advanced
