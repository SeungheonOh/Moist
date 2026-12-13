import Moist.MIR.Optimize.Advanced.IntegerMulDiv
import Moist.MIR.Optimize.Advanced.ArrayAlgebra
import Moist.MIR.Optimize.Advanced.DataIdentity
import Moist.MIR.Optimize.Advanced.ConstrPairReuse

namespace Moist.MIR.Advanced.BranchBounds

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString boundedString knownData)
open Moist.MIR.Advanced.DataIdentity (knownString)
open Moist.MIR.Advanced.ArrayAlgebra (knownBoundedArray maxArrayBound)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)

/-! # Pass W2-M16: Branch Bounds & Constant Fact Propagation (`simplifyBranchBounds`)

Tracks dominating `Γ : List (VarId × Expr)`, `intBounds : List (VarId × IntBounds)`,
and `constFacts : List (VarId × Bool × Const)`, clearing shadowed binders whenever
entering `.Lam`, `.Fix`, `.Let`, or `Case` lambda binders:

- `intBounds` is seeded from `Γ` for `LengthOfByteString`, `CountSetBits`,
  `FindFirstSetBit`, `IndexByteString`, `LengthOfArray`, and bounded literals.
- Rule 1: Refines `intBounds` in `falseAlt` and `trueAlt` of `Case` on
  `EqualsInteger`, `LessThanInteger`, `LessThanEqualsInteger` against bounded
  literals `k` (`k.natAbs < 2^64`).
- Rule 2: Refines `constFacts` in `falseAlt` and `trueAlt` of `Case` on
  `EqualsByteString` (`boundedByteString`, `bs.size ≤ 65536`), `EqualsString`
  (`knownString`), and `EqualsData` (`knownData`).
- Rule 3: Simplifies any comparison `EqualsInteger`, `LessThanInteger`,
  `LessThanEqualsInteger`, `EqualsByteString`, `EqualsString`, `EqualsData`
  on `(.Var x)` and `.Lit c` (either order) to `.Lit (.Bool res, .AtomicType .TypeBool)`
  whenever implied by `intBounds` or `constFacts` under `boundedIntVal`
  (plus `c.natAbs < 2^64` on literal `c` for `LessThanInteger`/`LessThanEqualsInteger`),
  `boundedByteString` (plus `bs.size ≤ 65536`), `knownString`, or `knownData`.
-/

/-- Inclusive integer bounds `[lo, hi]` with excluded values `neq`. -/
structure IntBounds where
  lo : Option Int := none
  hi : Option Int := none
  neq : List Int := []
  deriving BEq, Repr, Inhabited

def maxLoOpt : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

def minHiOpt : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def joinLoOpt : Option Int → Option Int → Option Int
  | some a, some b => some (min a b)
  | _, _ => none

def joinHiOpt : Option Int → Option Int → Option Int
  | some a, some b => some (max a b)
  | _, _ => none

/-- Tighten inclusive endpoints `[lo, hi]` using disequalities in `neq`. -/
def tightenBounds : Nat → IntBounds → IntBounds
  | 0, b => b
  | fuel + 1, b =>
    let lo' := match b.lo with
      | some l => if b.neq.contains l then some (l + 1) else some l
      | none => none
    let hi' := match b.hi with
      | some h => if b.neq.contains h then some (h - 1) else some h
      | none => none
    if lo' == b.lo && hi' == b.hi then b
    else tightenBounds fuel { b with lo := lo', hi := hi' }

def IntBounds.meet (b1 b2 : IntBounds) : IntBounds :=
  let lo := maxLoOpt b1.lo b2.lo
  let hi := minHiOpt b1.hi b2.hi
  let neq := b1.neq ++ (b2.neq.filter fun k => !b1.neq.contains k)
  tightenBounds neq.length { lo, hi, neq }

def IntBounds.join (b1 b2 : IntBounds) : IntBounds :=
  { lo := joinLoOpt b1.lo b2.lo
  , hi := joinHiOpt b1.hi b2.hi
  , neq := b1.neq.filter (b2.neq.contains ·) }

def IntBounds.exact (k : Int) : IntBounds :=
  { lo := some k, hi := some k, neq := [] }

def IntBounds.ge (k : Int) : IntBounds :=
  { lo := some k, hi := none, neq := [] }

def IntBounds.le (k : Int) : IntBounds :=
  { lo := none, hi := some k, neq := [] }

def IntBounds.ne (k : Int) : IntBounds :=
  { lo := none, hi := none, neq := [k] }

def IntBounds.impliesEq (b : IntBounds) (c : Int) : Option Bool :=
  if b.lo == some c && b.hi == some c then some true
  else if b.lo.any (c < ·) || b.hi.any (· < c) || b.neq.contains c then some false
  else none

def IntBounds.impliesLtVarLit (b : IntBounds) (c : Int) : Option Bool :=
  if b.hi.any (· < c) then some true
  else if b.lo.any (c ≤ ·) then some false
  else none

def IntBounds.impliesLtLitVar (b : IntBounds) (c : Int) : Option Bool :=
  if b.lo.any (c < ·) then some true
  else if b.hi.any (· ≤ c) then some false
  else none

def IntBounds.impliesLeVarLit (b : IntBounds) (c : Int) : Option Bool :=
  if b.hi.any (· ≤ c) then some true
  else if b.lo.any (c < ·) then some false
  else none

def IntBounds.impliesLeLitVar (b : IntBounds) (c : Int) : Option Bool :=
  if b.lo.any (c ≤ ·) then some true
  else if b.hi.any (· < c) then some false
  else none

/-- ByteStrings proven to have `size ≤ 65536` (`maxBoundByteString`) in every
    `SemVariant` (`C` and `E`), explicitly excluding `Opaque.hash` and `UnBData`. -/
def universalBoundedByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString bs, _) => decide (bs.size ≤ Moist.CEK.maxBoundByteString)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => universalBoundedByteString fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match head with
      | .Builtin .EncodeUtf8 => boundedString fuel environment argument
      | .App (.App (.Builtin .SliceByteString) _) _ =>
        universalBoundedByteString fuel environment argument
      | _ =>
        (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
          remaining.head == .argV && remaining.isFinal && builtin == .ReplicateByte
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (universalBoundedByteString fuel environment)
    | _ => false

/-- Expressions guaranteed (when halting) to evaluate to `.VCon (.Integer n)`
    satisfying `cIntegerOk sv n = true` (and `n.natAbs < 2 ^ 64` under `.E`). -/
def boundedIntVal : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => decide (value.natAbs < 2 ^ 64)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedIntVal fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match builtin with
        | .IndexByteString | .CountSetBits | .FindFirstSetBit => true
        | .LengthOfByteString => boundedByteString fuel environment argument
        | .LengthOfArray => knownBoundedArray fuel (maxArrayBound - 1) environment argument
        | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedIntVal fuel environment)
    | _ => false

mutual
  /-- Seed `IntBounds` for an expression from `Γ` (in both `SemVariant.C` and `.E`). -/
  def seedIntBounds : Nat → List (VarId × Expr) → Expr → Option IntBounds
    | 0, _, _ => none
    | fuel + 1, environment, expression =>
      match expression with
      | .Lit (.Integer value, .AtomicType .TypeInteger) =>
        if value.natAbs < 2 ^ 64 then some (IntBounds.exact value) else none
      | .Var binder =>
        (environment.find? (fun entry => entry.1 == binder)).bind fun entry =>
          seedIntBounds fuel environment entry.2
      | .App function argument =>
        let head := resolveHead fuel environment function
        match builtinProtocolAfterSuccess head with
        | some (.IndexByteString, remaining) =>
          if remaining.head == .argV && remaining.isFinal then
            some { lo := some 0, hi := some 255, neq := [] }
          else none
        | some (.CountSetBits, remaining) =>
          if remaining.head == .argV && remaining.isFinal then
            let hi? := if universalBoundedByteString fuel environment argument then
              some (Int.ofNat (8 * Moist.CEK.maxBoundByteString)) else none
            some { lo := some 0, hi := hi?, neq := [] }
          else none
        | some (.FindFirstSetBit, remaining) =>
          if remaining.head == .argV && remaining.isFinal then
            let hi? := if universalBoundedByteString fuel environment argument then
              some (Int.ofNat (8 * Moist.CEK.maxBoundByteString) - 1) else none
            some { lo := some (-1), hi := hi?, neq := [] }
          else none
        | some (.LengthOfByteString, remaining) =>
          if remaining.head == .argV && remaining.isFinal &&
              boundedByteString fuel environment argument then
            let hi? := if universalBoundedByteString fuel environment argument then
              some (Int.ofNat Moist.CEK.maxBoundByteString) else none
            some { lo := some 0, hi := hi?, neq := [] }
          else none
        | some (.LengthOfArray, remaining) =>
          if remaining.head == .argV && remaining.isFinal &&
              knownBoundedArray fuel (maxArrayBound - 1) environment argument then
            some { lo := some 0, hi := some (Int.ofNat (maxArrayBound - 1)), neq := [] }
          else none
        | _ => none
      | .Case _ alternatives =>
        seedIntBoundsList fuel environment alternatives
      | _ => none

  def seedIntBoundsList : Nat → List (VarId × Expr) → List Expr → Option IntBounds
    | _, _, [] => none
    | fuel, environment, [alt] => seedIntBounds fuel environment alt
    | fuel, environment, alt :: rest => do
      let b1 ← seedIntBounds fuel environment alt
      let b2 ← seedIntBoundsList fuel environment rest
      return b1.join b2
end

def dropIntBounds (y : VarId) (ib : List (VarId × IntBounds)) : List (VarId × IntBounds) :=
  ib.filter fun entry => !(entry.1 == y)

def dropConstFacts (y : VarId) (cf : List (VarId × Bool × Const)) :
    List (VarId × Bool × Const) :=
  cf.filter fun entry => !(entry.1 == y)

def lookupIntBounds (ib : List (VarId × IntBounds)) (x : VarId) : Option IntBounds :=
  (ib.find? fun entry => entry.1 == x).map (·.2)

def refineIntBounds (x : VarId) (delta : IntBounds) (ib : List (VarId × IntBounds)) :
    List (VarId × IntBounds) :=
  let current := (lookupIntBounds ib x).getD {}
  (x, current.meet delta) :: dropIntBounds x ib

def seedBindingIntBounds (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (rhs : Expr) : Option IntBounds :=
  match rhs with
  | .Var y =>
    match lookupIntBounds ib y, seedIntBounds 64 Γ rhs with
    | some b1, some b2 => some (b1.meet b2)
    | some b1, none => some b1
    | none, b2? => b2?
  | _ => seedIntBounds 64 Γ rhs

def constFactsImpliesBS (cf : List (VarId × Bool × Const)) (x : VarId) (bs : ByteArray) :
    Option Bool :=
  cf.findSome? fun (y, isEq, c) =>
    if y == x then
      match c with
      | .ByteString bs0 =>
        if isEq then some (bs0 == bs)
        else if bs0 == bs then some false
        else none
      | _ => none
    else none

def constFactsImpliesStr (cf : List (VarId × Bool × Const)) (x : VarId) (s : String) :
    Option Bool :=
  cf.findSome? fun (y, isEq, c) =>
    if y == x then
      match c with
      | .String s0 =>
        if isEq then some (s0 == s)
        else if s0 == s then some false
        else none
      | _ => none
    else none

def constFactsImpliesData (cf : List (VarId × Bool × Const)) (x : VarId)
    (d : Moist.Plutus.Data) : Option Bool :=
  cf.findSome? fun (y, isEq, c) =>
    if y == x then
      match c with
      | .Data d0 =>
        if isEq then some (d0 == d)
        else if d0 == d then some false
        else none
      | _ => none
    else none

def boolLit (b : Bool) : Expr :=
  .Lit (.Bool b, .AtomicType .TypeBool)

/-- Rule 3: simplify comparisons on `(.Var x)` and `.Lit c` (either order)
    implied by `intBounds` or `constFacts` under appropriate domain guards. -/
def simplifyComparison (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (cf : List (VarId × Bool × Const)) (cmp left right : Expr) : Option Expr :=
  match resolveHead 64 Γ cmp with
  | .Builtin .EqualsInteger =>
    let pair? := match left, right with
      | .Var x, .Lit (.Integer c, .AtomicType .TypeInteger) => some (x, c)
      | .Lit (.Integer c, .AtomicType .TypeInteger), .Var x => some (x, c)
      | _, _ => none
    pair?.bind fun (x, c) =>
      if boundedIntVal 64 Γ (.Var x) then
        (lookupIntBounds ib x).bind fun b => (b.impliesEq c).map boolLit
      else none
  | .Builtin .LessThanInteger =>
    match left, right with
    | .Var x, .Lit (.Integer c, .AtomicType .TypeInteger) =>
      if c.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
        (lookupIntBounds ib x).bind fun b => (b.impliesLtVarLit c).map boolLit
      else none
    | .Lit (.Integer c, .AtomicType .TypeInteger), .Var x =>
      if c.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
        (lookupIntBounds ib x).bind fun b => (b.impliesLtLitVar c).map boolLit
      else none
    | _, _ => none
  | .Builtin .LessThanEqualsInteger =>
    match left, right with
    | .Var x, .Lit (.Integer c, .AtomicType .TypeInteger) =>
      if c.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
        (lookupIntBounds ib x).bind fun b => (b.impliesLeVarLit c).map boolLit
      else none
    | .Lit (.Integer c, .AtomicType .TypeInteger), .Var x =>
      if c.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
        (lookupIntBounds ib x).bind fun b => (b.impliesLeLitVar c).map boolLit
      else none
    | _, _ => none
  | .Builtin .EqualsByteString =>
    let pair? := match left, right with
      | .Var x, .Lit (.ByteString bs, .AtomicType .TypeByteString) => some (x, bs)
      | .Lit (.ByteString bs, .AtomicType .TypeByteString), .Var x => some (x, bs)
      | _, _ => none
    pair?.bind fun (x, bs) =>
      if decide (bs.size ≤ Moist.CEK.maxBoundByteString) &&
          boundedByteString 64 Γ (.Var x) then
        (constFactsImpliesBS cf x bs).map boolLit
      else none
  | .Builtin .EqualsString =>
    let pair? := match left, right with
      | .Var x, .Lit (.String s, .AtomicType .TypeString) => some (x, s)
      | .Lit (.String s, .AtomicType .TypeString), .Var x => some (x, s)
      | _, _ => none
    pair?.bind fun (x, s) =>
      if knownString 64 Γ (.Var x) then
        (constFactsImpliesStr cf x s).map boolLit
      else none
  | .Builtin .EqualsData =>
    let pair? := match left, right with
      | .Var x, .Lit (.Data d, .AtomicType .TypeData) => some (x, d)
      | .Lit (.Data d, .AtomicType .TypeData), .Var x => some (x, d)
      | _, _ => none
    pair?.bind fun (x, d) =>
      if knownData 64 Γ (.Var x) then
        (constFactsImpliesData cf x d).map boolLit
      else none
  | _ => none

def rewriteApp (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (cf : List (VarId × Bool × Const)) (expr : Expr) : Expr :=
  match expr with
  | .App (.App cmp left) right =>
    (simplifyComparison Γ ib cf cmp left right).getD expr
  | _ => expr

inductive CaseBranchRefinement where
  | intCmp (x : VarId) (falseDelta trueDelta : IntBounds)
  | constEq (x : VarId) (c : Const)
  deriving BEq, Repr

/-- Rules 1 & 2: extract branch refinements from a `Case` comparison scrutinee. -/
def matchCaseScrutinee (Γ : List (VarId × Expr)) (scrut : Expr) :
    Option CaseBranchRefinement :=
  match scrut with
  | .App (.App cmp left) right =>
    match resolveHead 64 Γ cmp with
    | .Builtin .EqualsInteger =>
      match left, right with
      | .Var x, .Lit (.Integer k, .AtomicType .TypeInteger)
      | .Lit (.Integer k, .AtomicType .TypeInteger), .Var x =>
        if k.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
          some (.intCmp x (IntBounds.ne k) (IntBounds.exact k))
        else none
      | _, _ => none
    | .Builtin .LessThanInteger =>
      match left, right with
      | .Var x, .Lit (.Integer k, .AtomicType .TypeInteger) =>
        if k.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
          some (.intCmp x (IntBounds.ge k) (IntBounds.le (k - 1)))
        else none
      | .Lit (.Integer k, .AtomicType .TypeInteger), .Var x =>
        if k.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
          some (.intCmp x (IntBounds.le k) (IntBounds.ge (k + 1)))
        else none
      | _, _ => none
    | .Builtin .LessThanEqualsInteger =>
      match left, right with
      | .Var x, .Lit (.Integer k, .AtomicType .TypeInteger) =>
        if k.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
          some (.intCmp x (IntBounds.ge (k + 1)) (IntBounds.le k))
        else none
      | .Lit (.Integer k, .AtomicType .TypeInteger), .Var x =>
        if k.natAbs < 2 ^ 64 && boundedIntVal 64 Γ (.Var x) then
          some (.intCmp x (IntBounds.le (k - 1)) (IntBounds.ge k))
        else none
      | _, _ => none
    | .Builtin .EqualsByteString =>
      match left, right with
      | .Var x, .Lit (.ByteString bs, .AtomicType .TypeByteString)
      | .Lit (.ByteString bs, .AtomicType .TypeByteString), .Var x =>
        if decide (bs.size ≤ Moist.CEK.maxBoundByteString) &&
            boundedByteString 64 Γ (.Var x) then
          some (.constEq x (.ByteString bs))
        else none
      | _, _ => none
    | .Builtin .EqualsString =>
      match left, right with
      | .Var x, .Lit (.String s, .AtomicType .TypeString)
      | .Lit (.String s, .AtomicType .TypeString), .Var x =>
        if knownString 64 Γ (.Var x) then
          some (.constEq x (.String s))
        else none
      | _, _ => none
    | .Builtin .EqualsData =>
      match left, right with
      | .Var x, .Lit (.Data d, .AtomicType .TypeData)
      | .Lit (.Data d, .AtomicType .TypeData), .Var x =>
        if knownData 64 Γ (.Var x) then
          some (.constEq x (.Data d))
        else none
      | _, _ => none
    | _ => none
  | _ => none

set_option linter.unusedVariables false in
mutual
  /-- Walk MIR AST propagating `Γ`, `intBounds`, and `constFacts` into branches
      and clearing shadowed binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambdas. -/
  def walk (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (cf : List (VarId × Bool × Const)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (walk (dropEnvFact binder Γ) (dropIntBounds binder ib)
        (dropConstFacts binder cf) body)
    | .Fix binder body =>
      .Fix binder (walk (dropEnvFact binder Γ) (dropIntBounds binder ib)
        (dropConstFacts binder cf) body)
    | .App function argument =>
      rewriteApp Γ ib cf (.App (walk Γ ib cf function) (walk Γ ib cf argument))
    | .Force body => .Force (walk Γ ib cf body)
    | .Delay body => .Delay (walk Γ ib cf body)
    | .Constr tag fields => .Constr tag (walkList Γ ib cf fields)
    | .Let bindings body =>
      let (bindings', Γ', ib', cf') := walkBindings Γ ib cf bindings
      let body' := walk Γ' ib' cf' body
      if bindings'.isEmpty then body' else .Let bindings' body'
    | .Case scrutinee alternatives =>
      let scrut' := walk Γ ib cf scrutinee
      have _hscrut := exprSize_pos scrutinee
      match halts : alternatives with
      | [falseAlt] =>
        match matchCaseScrutinee Γ scrut' with
        | some (.intCmp x falseDelta _) =>
          .Case scrut' [walk Γ (refineIntBounds x falseDelta ib) cf falseAlt]
        | some (.constEq x c) =>
          .Case scrut' [walk Γ ib ((x, false, c) :: cf) falseAlt]
        | none =>
          .Case scrut' [walk Γ ib cf falseAlt]
      | [falseAlt, trueAlt] =>
        match matchCaseScrutinee Γ scrut' with
        | some (.intCmp x falseDelta trueDelta) =>
          .Case scrut'
            [walk Γ (refineIntBounds x falseDelta ib) cf falseAlt,
             walk Γ (refineIntBounds x trueDelta ib) cf trueAlt]
        | some (.constEq x c) =>
          .Case scrut'
            [walk Γ ib ((x, false, c) :: cf) falseAlt,
             walk Γ ib ((x, true, c) :: cf) trueAlt]
        | none =>
          .Case scrut' [walk Γ ib cf falseAlt, walk Γ ib cf trueAlt]
      | _ =>
        .Case scrut' (walkList Γ ib cf alternatives)
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)

  def walkList (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (cf : List (VarId × Bool × Const)) : List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      walk Γ ib cf alt :: walkList Γ ib cf rest
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def walkBindings (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (cf : List (VarId × Bool × Const)) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) ×
          List (VarId × IntBounds) × List (VarId × Bool × Const)
    | [] => ([], Γ, ib, cf)
    | (binder, rhs, erased) :: rest =>
      let rhs' := walk Γ ib cf rhs
      let Γ1 := dropEnvFact binder Γ
      let ib1 := dropIntBounds binder ib
      let cf1 := dropConstFacts binder cf
      let Γ' := (binder, rhs') :: Γ1
      let ib' := match seedBindingIntBounds Γ1 ib1 rhs' with
        | some b => (binder, b) :: ib1
        | none => ib1
      let (rest', Γ'', ib'', cf'') := walkBindings Γ' ib' cf1 rest
      ((binder, rhs', erased) :: rest', Γ'', ib'', cf'')
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.BranchBounds

namespace Moist.MIR.Advanced

/-- Pass W2-M16: Branch bounds and constant equality fact propagation.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyBranchBounds (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    BranchBounds.walk [] [] [] unique
  else unique

end Moist.MIR.Advanced