import Moist.MIR.Optimize.Advanced.ByteStringCmpAlgebra

namespace Moist.MIR.Advanced.ByteStringDeepAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt knownInteger totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.ByteStringCmpAlgebra (isEmptyByteStringLiteral
  maxByteStringSize strictlyBoundedByteString boundedByteString)

/-! # Pass W2-M27: Deep ByteString Algebraic Simplifications (`simplifyByteDeep`)

Bottom-up rewrites under dominating shape facts `Γ : List (VarId × Expr)` clearing
shadowed binders on `Lam`, `Fix`, `Let`, and `Case` lambda binders, preserving
evaluation order, errors, divergence, traces, and Variant E bounds (`cByteStringOk`,
`word8Ok`, `int64Ok`):

1. `AndByteString true #"" x` and `AndByteString true x #""` (`boundedByteString 64 Γ x`) ⟶ `x`.
2. `EqualsByteString (AppendByteString p a) (AppendByteString p' b)` and
   `EqualsByteString (AppendByteString a s) (AppendByteString b s')`
   when `p == p'` (identical `.Var` or identical `.Lit (.ByteString _, _)`),
   `mp + ma ≤ 65536 && mp + mb ≤ 65536` (resp. `ma + ms ≤ 65536 && mb + ms ≤ 65536`)
   ⟶ `EqualsByteString a b`.
3. `EqualsByteString (AppendByteString (.Lit (.ByteString b1, _)) a) (.Lit (.ByteString b2, _))`
   (and symmetric, plus suffix `(AppendByteString a b1) == b2`) when `b2.size ≤ 65536`,
   `maxByteStringSize 64 Γ a = some ma`, `b1.size + ma ≤ 65536`:
   - mismatch (`b2.size < b1.size` or prefix/suffix unequal) when
     `totalWithFacts 64 Γ a && semanticTraceFree a` ⟶ `False`.
   - match ⟶ `EqualsByteString a (.Lit (.ByteString rem, .AtomicType .TypeByteString))`.
4. `ConsByteString` matching-head comparison congruence:
   - for `cmp ∈ {EqualsByteString, LessThanByteString, LessThanEqualsByteString}`:
     `cmp (ConsByteString (.Lit (.Integer w1, _)) a) (ConsByteString (.Lit (.Integer w2, _)) b)`
     when `word8Ok w1 && word8Ok w2 && strictlyBoundedByteString 64 Γ a && strictlyBoundedByteString 64 Γ b`:
     - `w1 == w2` ⟶ `cmp a b`.
     - `w1 != w2` for `<`/`<=` when `totalWithFacts && semanticTraceFree` on both `a` and `b`
       ⟶ `.Lit (.Bool (decide (w1 < w2)), .AtomicType .TypeBool)`.
   - `EqualsByteString (ConsByteString (.Lit (.Integer w, _)) a) (.Lit (.ByteString bs, _))`
     (and symmetric) when `word8Ok w && 0 < bs.size && bs.size ≤ 65536 &&
     w.toNat == (bs.get! 0).toNat && strictlyBoundedByteString 64 Γ a`
     ⟶ `EqualsByteString a (.Lit (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString))`.
5. `ReadBit (ComplementByteString bs) idx` (`boundedByteString 64 Γ bs && knownInteger 64 Γ idx`)
   ⟶ `.Case (.App (.App (.Builtin .ReadBit) bs) idx) [.Lit (.Bool true, .AtomicType .TypeBool), .Lit (.Bool false, .AtomicType .TypeBool)]`.
6. `ShiftByteString (ReplicateByte (.Lit (.Integer n, _)) (.Lit (.Integer b, _))) (.Lit (.Integer shift, _))`
   (`0 ≤ n ≤ 8192 && word8Ok b && int64Ok shift && n.toNat * 8 ≤ shift.natAbs`)
   ⟶ `.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, .AtomicType .TypeInteger))) (.Lit (.Integer 0, .AtomicType .TypeInteger))`.
-/

/-- Clear a single shadowed binder from the dominating fact environment. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

abbrev maxByteStringSize := ByteStringCmpAlgebra.maxByteStringSize
abbrev strictlyBoundedByteString := ByteStringCmpAlgebra.strictlyBoundedByteString
abbrev boundedByteString := ByteStringCmpAlgebra.boundedByteString

/-- Match two expressions that are identical `.Var`s or identical `.Lit (.ByteString _, _)` literals. -/
def sameVarOrByteStringLit : Expr → Expr → Bool
  | .Var x, .Var y => x == y
  | .Lit (.ByteString a, _), .Lit (.ByteString b, _) => a == b
  | _, _ => false

/-- Check whether a builtin is one of the ByteString comparison builtins `{=, <, <=}`. -/
def isByteCmpBuiltin : BuiltinFun → Bool
  | .EqualsByteString | .LessThanByteString | .LessThanEqualsByteString => true
  | _ => false

/-- Rule 1: `AndByteString true #"" x` and `AndByteString true x #""` ⟶ `x`
    when `boundedByteString 64 Γ x`. -/
def andPadStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.App (.Builtin .AndByteString) (.Lit (.Bool true, _))) first) second =>
    if isEmptyByteStringLiteral first && boundedByteString 64 environment second then
      some second
    else if isEmptyByteStringLiteral second && boundedByteString 64 environment first then
      some first
    else none
  | _ => none

/-- Rule 2: `EqualsByteString` prefix and suffix cancellation on `AppendByteString`. -/
def eqAppendCancelStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString)
      (.App (.App (.Builtin .AppendByteString) l1) r1))
      (.App (.App (.Builtin .AppendByteString) l2) r2) =>
    if sameVarOrByteStringLit l1 l2 then
      match maxByteStringSize 64 environment l1,
            maxByteStringSize 64 environment r1,
            maxByteStringSize 64 environment r2 with
      | some mp, some ma, some mb =>
        if mp + ma ≤ Moist.CEK.maxBoundByteString && mp + mb ≤ Moist.CEK.maxBoundByteString then
          some (.App (.App (.Builtin .EqualsByteString) r1) r2)
        else none
      | _, _, _ => none
    else if sameVarOrByteStringLit r1 r2 then
      match maxByteStringSize 64 environment r1,
            maxByteStringSize 64 environment l1,
            maxByteStringSize 64 environment l2 with
      | some ms, some ma, some mb =>
        if ma + ms ≤ Moist.CEK.maxBoundByteString && mb + ms ≤ Moist.CEK.maxBoundByteString then
          some (.App (.App (.Builtin .EqualsByteString) l1) l2)
        else none
      | _, _, _ => none
    else none
  | _ => none

/-- Match or refute `b1 ++ ba == b2` (when `isPrefix = true`) or `ba ++ b1 == b2`
    (when `isPrefix = false`) under `b2.size ≤ 65536` and `b1.size + ma ≤ 65536`. -/
def matchAppendLit (environment : List (VarId × Expr)) (isPrefix : Bool)
    (b1 b2 : ByteArray) (a : Expr) : Option Expr :=
  if b2.size ≤ Moist.CEK.maxBoundByteString then
    match maxByteStringSize 64 environment a with
    | some ma =>
      if b1.size + ma ≤ Moist.CEK.maxBoundByteString then
        if b1.size ≤ b2.size then
          if isPrefix then
            if b2.extract 0 b1.size == b1 then
              let rem := b2.extract b1.size b2.size
              some (.App (.App (.Builtin .EqualsByteString) a)
                (.Lit (.ByteString rem, .AtomicType .TypeByteString)))
            else if totalWithFacts 64 environment a && semanticTraceFree a then
              some (.Lit (.Bool false, .AtomicType .TypeBool))
            else none
          else
            if b2.extract (b2.size - b1.size) b2.size == b1 then
              let rem := b2.extract 0 (b2.size - b1.size)
              some (.App (.App (.Builtin .EqualsByteString) a)
                (.Lit (.ByteString rem, .AtomicType .TypeByteString)))
            else if totalWithFacts 64 environment a && semanticTraceFree a then
              some (.Lit (.Bool false, .AtomicType .TypeBool))
            else none
        else if totalWithFacts 64 environment a && semanticTraceFree a then
          some (.Lit (.Bool false, .AtomicType .TypeBool))
        else none
      else none
    | none => none
  else none

/-- Match `AppendByteString (.Lit (.ByteString b1, _)) a` (`isPrefix = true`)
    or `AppendByteString a (.Lit (.ByteString b1, _))` (`isPrefix = false`). -/
def asAppendLitParts : Expr → Option (Bool × ByteArray × Expr)
  | .App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b1, _))) a =>
    some (true, b1, a)
  | .App (.App (.Builtin .AppendByteString) a) (.Lit (.ByteString b1, _)) =>
    some (false, b1, a)
  | _ => none

theorem asAppendLitParts_size {e : Expr} {isP : Bool} {b1 : ByteArray} {a : Expr}
    (h : asAppendLitParts e = some (isP, b1, a)) : exprSize a + 4 ≤ exprSize e := by
  unfold asAppendLitParts at h
  split at h <;> cases h <;> (simp only [exprSize]; omega)

/-- Rule 3: `EqualsByteString` literal prefix and suffix matching on `AppendByteString`. -/
def eqAppendLitStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString) lhs) rhs =>
    match lhs, rhs with
    | appExpr, .Lit (.ByteString b2, _) =>
      match asAppendLitParts appExpr with
      | some (isP, b1, a) => matchAppendLit environment isP b1 b2 a
      | none => none
    | .Lit (.ByteString b2, _), appExpr =>
      match asAppendLitParts appExpr with
      | some (isP, b1, a) => matchAppendLit environment isP b1 b2 a
      | none => none
    | _, _ => none
  | _ => none

/-- Rule 4a: `cmp (ConsByteString w1 a) (ConsByteString w2 b)` for `cmp ∈ {=, <, <=}`. -/
def consConsCmpStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin cmp)
      (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w1, _))) a))
      (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w2, _))) b) =>
    if isByteCmpBuiltin cmp && Moist.CEK.word8Ok w1 && Moist.CEK.word8Ok w2 &&
        strictlyBoundedByteString 64 environment a &&
        strictlyBoundedByteString 64 environment b then
      if w1 == w2 then
        some (.App (.App (.Builtin cmp) a) b)
      else if cmp != .EqualsByteString &&
          totalWithFacts 64 environment a && semanticTraceFree a &&
          totalWithFacts 64 environment b && semanticTraceFree b then
        some (.Lit (.Bool (decide (w1 < w2)), .AtomicType .TypeBool))
      else none
    else none
  | _ => none

/-- Rule 4b: `EqualsByteString (ConsByteString w a) lit` (and symmetric) when first byte matches. -/
def consLitMatchStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString) lhs) rhs =>
    match lhs, rhs with
    | .App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, _))) a,
      .Lit (.ByteString bs, _) =>
      if Moist.CEK.word8Ok w && 0 < bs.size && bs.size ≤ Moist.CEK.maxBoundByteString &&
          w.toNat == (bs.get! 0).toNat && strictlyBoundedByteString 64 environment a then
        some (.App (.App (.Builtin .EqualsByteString) a)
          (.Lit (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString)))
      else none
    | .Lit (.ByteString bs, _),
      .App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, _))) a =>
      if Moist.CEK.word8Ok w && 0 < bs.size && bs.size ≤ Moist.CEK.maxBoundByteString &&
          w.toNat == (bs.get! 0).toNat && strictlyBoundedByteString 64 environment a then
        some (.App (.App (.Builtin .EqualsByteString) a)
          (.Lit (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString)))
      else none
    | _, _ => none
  | _ => none

/-- Rule 6: `ShiftByteString (ReplicateByte n b) shift ⟶ ReplicateByte n 0`
    when `0 ≤ n ≤ 8192 && word8Ok b && int64Ok shift && n.toNat * 8 ≤ shift.natAbs`. -/
def shiftReplicateStep : Expr → Option Expr
  | .App (.App (.Builtin .ShiftByteString)
      (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, _))) (.Lit (.Integer b, _))))
      (.Lit (.Integer shift, _)) =>
    if 0 ≤ n && n ≤ 8192 && Moist.CEK.word8Ok b && Moist.CEK.int64Ok shift &&
        n.toNat * 8 ≤ shift.natAbs then
      some (.App (.App (.Builtin .ReplicateByte)
        (.Lit (.Integer n, .AtomicType .TypeInteger)))
        (.Lit (.Integer 0, .AtomicType .TypeInteger)))
    else none
  | _ => none

/-- Single size-decreasing rewrite step (Rules 1, 2, 3, 4, 6) under dominating facts `Γ`. -/
def byteDeepDecreasingStep (environment : List (VarId × Expr)) (expression : Expr) : Option Expr :=
  andPadStep environment expression
  <|> eqAppendCancelStep environment expression
  <|> eqAppendLitStep environment expression
  <|> consConsCmpStep environment expression
  <|> consLitMatchStep environment expression
  <|> shiftReplicateStep expression

theorem andPadStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : andPadStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold andPadStep at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; omega
    · split at h
      · cases h; simp only [exprSize]; omega
      · cases h
  · cases h

theorem eqAppendCancelStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : eqAppendCancelStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold eqAppendCancelStep at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; simp only [exprSize]
          have := exprSize_pos ‹Expr›; omega
        · cases h
      · cases h
    · split at h
      · split at h
        · split at h
          · cases h; simp only [exprSize]
            have := exprSize_pos ‹Expr›; omega
          · cases h
        · cases h
      · cases h
  · cases h

theorem matchAppendLit_decreases {environment : List (VarId × Expr)} {isPrefix : Bool}
    {b1 b2 : ByteArray} {a next : Expr}
    (h : matchAppendLit environment isPrefix b1 b2 a = some next) :
    exprSize next ≤ 4 + exprSize a := by
  unfold matchAppendLit at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · cases h; simp only [exprSize]; omega
            · split at h
              · cases h; simp only [exprSize]; have := exprSize_pos a; omega
              · cases h
          · split at h
            · cases h; simp only [exprSize]; omega
            · split at h
              · cases h; simp only [exprSize]; have := exprSize_pos a; omega
              · cases h
        · split at h
          · cases h; simp only [exprSize]; have := exprSize_pos a; omega
          · cases h
      · cases h
    · cases h
  · cases h

theorem eqAppendLitStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : eqAppendLitStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold eqAppendLitStep at h
  split at h
  · rename_i lhs rhs
    split at h
    · rename_i b2 _
      cases hparts : asAppendLitParts lhs with
      | none => rw [hparts] at h; cases h
      | some triple =>
        obtain ⟨isP, b1, a⟩ := triple
        rw [hparts] at h
        have hs := asAppendLitParts_size hparts
        have hm := matchAppendLit_decreases h
        simp only [exprSize] at hs ⊢; omega
    · rename_i b2 _
      cases hparts : asAppendLitParts rhs with
      | none => rw [hparts] at h; cases h
      | some triple =>
        obtain ⟨isP, b1, a⟩ := triple
        rw [hparts] at h
        have hs := asAppendLitParts_size hparts
        have hm := matchAppendLit_decreases h
        simp only [exprSize] at hs ⊢; omega
    · cases h
  · cases h

theorem consConsCmpStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : consConsCmpStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold consConsCmpStep at h
  split at h
  · split at h
    · split at h
      · cases h; simp only [exprSize]; omega
      · split at h
        · cases h; simp only [exprSize]
          have := exprSize_pos ‹Expr›; omega
        · cases h
    · cases h
  · cases h

theorem consLitMatchStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : consLitMatchStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold consLitMatchStep at h
  split at h
  · split at h
    · split at h
      · cases h; simp only [exprSize]; omega
      · cases h
    · split at h
      · cases h; simp only [exprSize]; omega
      · cases h
    · cases h
  · cases h

theorem shiftReplicateStep_decreases {expression next : Expr}
    (h : shiftReplicateStep expression = some next) :
    exprSize next < exprSize expression := by
  unfold shiftReplicateStep at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; omega
    · cases h
  · cases h

theorem byteDeepDecreasingStep_decreases {environment : List (VarId × Expr)}
    {expression next : Expr}
    (h : byteDeepDecreasingStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold byteDeepDecreasingStep at h
  rcases h1 : andPadStep environment expression with _ | r1
  · rw [h1] at h
    rcases h2 : eqAppendCancelStep environment expression with _ | r2
    · rw [h2] at h
      rcases h3 : eqAppendLitStep environment expression with _ | r3
      · rw [h3] at h
        rcases h4 : consConsCmpStep environment expression with _ | r4
        · rw [h4] at h
          rcases h5 : consLitMatchStep environment expression with _ | r5
          · rw [h5] at h
            exact shiftReplicateStep_decreases (by simpa [Option.orElse] using h)
          · rw [h5] at h; cases h; exact consLitMatchStep_decreases h5
        · rw [h4] at h; cases h; exact consConsCmpStep_decreases h4
      · rw [h3] at h; cases h; exact eqAppendLitStep_decreases h3
    · rw [h2] at h; cases h; exact eqAppendCancelStep_decreases h2
  · rw [h1] at h; cases h; exact andPadStep_decreases h1

/-- Iteratively apply decreasing ByteString deep rewrites (Rules 1, 2, 3, 4, 6) until fixpoint. -/
def byteDeepLoop (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  if h : (byteDeepDecreasingStep environment expression).isSome then
    byteDeepLoop environment ((byteDeepDecreasingStep environment expression).get h)
  else expression
termination_by exprSize expression
decreasing_by
  exact byteDeepDecreasingStep_decreases (Option.get_mem h)

/-- Rule 5: `ReadBit (ComplementByteString bs) idx ⟶ Case (ReadBit bs idx) [true, false]`
    when `boundedByteString 64 Γ bs && knownInteger 64 Γ idx`. -/
def readBitComplementStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .ReadBit) (.App (.Builtin .ComplementByteString) bs)) idx =>
    if boundedByteString 64 environment bs && knownInteger 64 environment idx then
      some (.Case (.App (.App (.Builtin .ReadBit) bs) idx)
        [.Lit (.Bool true, .AtomicType .TypeBool),
         .Lit (.Bool false, .AtomicType .TypeBool)])
    else none
  | _ => none

def readBitComplementRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (readBitComplementStep environment expression).getD expression

/-- Combined local ByteString deep rewrite: iterates decreasing rules to fixpoint,
    then applies `ReadBit (ComplementByteString bs) idx` negation lowering. -/
def byteDeepRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  readBitComplementRewrite environment (byteDeepLoop environment expression)

mutual
  /-- Bottom-up deep ByteString algebraic simplification tracking dominating `let` bindings
      and clearing shadowed binders from `environment`. -/
  def byteDeepWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := byteDeepBindings environment bindings
      let body' := byteDeepWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (byteDeepWalk (envCleared binder environment) body)
    | .Fix binder body => .Fix binder (byteDeepWalk (envCleared binder environment) body)
    | .App function argument =>
      byteDeepRewrite environment
        (.App (byteDeepWalk environment function)
          (byteDeepWalk environment argument))
    | .Force body => .Force (byteDeepWalk environment body)
    | .Delay body => .Delay (byteDeepWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => byteDeepWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (byteDeepWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => byteDeepWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`
      while clearing any shadowed earlier binding for `binder`. -/
  def byteDeepBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := byteDeepWalk available rhs
      let processed := byteDeepBindings ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ByteStringDeepAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M27: Deep ByteString algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyByteDeep (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    ByteStringDeepAlgebra.byteDeepWalk [] unique
  else unique

end Moist.MIR.Advanced
