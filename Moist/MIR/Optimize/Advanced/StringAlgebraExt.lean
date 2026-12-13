import Moist.MIR.Optimize.Advanced.TextAlgebra
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.ConstrPairReuse

namespace Moist.MIR.Advanced.StringAlgebraExt

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead knownString exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)

/-! # Pass W2-M26: Extended String Algebra & UTF-8 Witness (`simplifyStringAlgebra`)

Bottom-up algebraic simplifications on `EqualsString`, `AppendString`, and `EncodeUtf8`
under dominating shape facts `Γ` and UTF-8 decode-encode witnesses `utf8SourceFacts`
(clearing shadowed entries on `.Lam`, `.Fix`, `.Let`, and `Case` lambda binders):

1. **Common prefix cancellation**:
   `EqualsString (AppendString p a) (AppendString p' b)` when `p` and `p'` are identical
   `.Var`s or `.Lit (.String _, _)`s, `knownString 64 Γ p && knownString 64 Γ a && knownString 64 Γ b`
   ⟶ `EqualsString a b`.
2. **Common suffix cancellation**:
   `EqualsString (AppendString a s) (AppendString b s')` when `s` and `s'` are identical
   `.Var`s or `.Lit (.String _, _)`s, `knownString 64 Γ s && knownString 64 Γ a && knownString 64 Γ b`
   ⟶ `EqualsString a b`.
3. **Literal prefix matching**:
   `EqualsString (AppendString (.Lit (.String s1, _)) a) (.Lit (.String s2, _))` (and symmetric)
   when `knownString 64 Γ a`:
   - if `!s2.startsWith s1` and `totalWithFacts 64 Γ a && semanticTraceFree a` ⟶ `Bool false`;
   - if `s2.startsWith s1` ⟶ `EqualsString a (.Lit (.String rem, .AtomicType .TypeString))`
     where `s1 ++ rem == s2`.
4. **Literal suffix matching**:
   `EqualsString (AppendString a (.Lit (.String s1, _))) (.Lit (.String s2, _))` (and symmetric)
   when `knownString 64 Γ a`:
   - if `!s2.endsWith s1` and `totalWithFacts 64 Γ a && semanticTraceFree a` ⟶ `Bool false`;
   - if `s2.endsWith s1` ⟶ `EqualsString a (.Lit (.String rem, .AtomicType .TypeString))`
     where `rem ++ s1 == s2`.
5. **UTF-8 decode-encode witness**:
   `EncodeUtf8 (.Var x)` when `(x, bs) ∈ utf8SourceFacts` ⟶ `.Var bs`.
-/

/-- Drop any `(x, bs)` witness entry mentioning shadowed binder `y`. -/
def dropUtf8Facts (y : VarId) (utf8Facts : List (VarId × VarId)) : List (VarId × VarId) :=
  utf8Facts.filter fun entry => !(entry.1 == y || entry.2 == y)

/-- Look up the originating ByteString variable `bs` for decoded string variable `x`. -/
def lookupUtf8Source (utf8Facts : List (VarId × VarId)) (x : VarId) : Option VarId :=
  (utf8Facts.find? fun entry => entry.1 == x).map (·.2)

/-- Extract `bs` when `rhs` is `DecodeUtf8 (.Var bs)` (resolving `DecodeUtf8` through `Γ`). -/
def extractDecodeUtf8Var (Γ : List (VarId × Expr)) : Expr → Option VarId
  | .App fn (.Var bs) =>
    if resolveHead 64 Γ fn == .Builtin .DecodeUtf8 then some bs else none
  | _ => none

/-- Pure string atom comparison (`Var` or `String` literal). -/
def sameStringAtom (p p' : Expr) : Bool :=
  match p, p' with
  | .Var x, .Var y => x == y
  | .Lit (.String s1, _), .Lit (.String s2, _) => s1 == s2
  | _, _ => false

/-- Rule 1: `EqualsString (AppendString p a) (AppendString p' b) ⟶ EqualsString a b`. -/
def commonPrefixCancelStep (Γ : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsString)
      (.App (.App (.Builtin .AppendString) p) a))
      (.App (.App (.Builtin .AppendString) p') b) =>
    if sameStringAtom p p' && knownString 64 Γ p && knownString 64 Γ a && knownString 64 Γ b then
      some (.App (.App (.Builtin .EqualsString) a) b)
    else none
  | _ => none

/-- Rule 2: `EqualsString (AppendString a s) (AppendString b s') ⟶ EqualsString a b`. -/
def commonSuffixCancelStep (Γ : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsString)
      (.App (.App (.Builtin .AppendString) a) s))
      (.App (.App (.Builtin .AppendString) b) s') =>
    if sameStringAtom s s' && knownString 64 Γ s && knownString 64 Γ a && knownString 64 Γ b then
      some (.App (.App (.Builtin .EqualsString) a) b)
    else none
  | _ => none

/-- Helper for Rule 3 literal prefix matching on `s1 ++ a == s2`. -/
def matchPrefixLit (Γ : List (VarId × Expr)) (s1 : String) (a : Expr) (s2 : String) : Option Expr :=
  if knownString 64 Γ a then
    if s2.startsWith s1 then
      let rem := s2.drop s1.length
      if s1 ++ rem == s2 then
        some (.App (.App (.Builtin .EqualsString) a) (.Lit (.String rem, .AtomicType .TypeString)))
      else none
    else if !(s1.data.isPrefixOf s2.data) && totalWithFacts 64 Γ a && semanticTraceFree a then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  else none

/-- Rule 3 (forward and symmetric): `EqualsString (AppendString s1 a) s2` / `EqualsString s2 (AppendString s1 a)`. -/
def litPrefixMatchStep (Γ : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsString)
      (.App (.App (.Builtin .AppendString) (.Lit (.String s1, _))) a))
      (.Lit (.String s2, _)) =>
    matchPrefixLit Γ s1 a s2
  | .App (.App (.Builtin .EqualsString) (.Lit (.String s2, _)))
      (.App (.App (.Builtin .AppendString) (.Lit (.String s1, _))) a) =>
    matchPrefixLit Γ s1 a s2
  | _ => none

/-- Helper for Rule 4 literal suffix matching on `a ++ s1 == s2`. -/
def matchSuffixLit (Γ : List (VarId × Expr)) (a : Expr) (s1 s2 : String) : Option Expr :=
  if knownString 64 Γ a then
    if s2.endsWith s1 then
      let rem := s2.dropRight s1.length
      if rem ++ s1 == s2 then
        some (.App (.App (.Builtin .EqualsString) a) (.Lit (.String rem, .AtomicType .TypeString)))
      else none
    else if !(s1.data.isSuffixOf s2.data) && totalWithFacts 64 Γ a && semanticTraceFree a then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  else none

/-- Rule 4 (forward and symmetric): `EqualsString (AppendString a s1) s2` / `EqualsString s2 (AppendString a s1)`. -/
def litSuffixMatchStep (Γ : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsString)
      (.App (.App (.Builtin .AppendString) a) (.Lit (.String s1, _))))
      (.Lit (.String s2, _)) =>
    matchSuffixLit Γ a s1 s2
  | .App (.App (.Builtin .EqualsString) (.Lit (.String s2, _)))
      (.App (.App (.Builtin .AppendString) a) (.Lit (.String s1, _))) =>
    matchSuffixLit Γ a s1 s2
  | _ => none

/-- Rule 5: `EncodeUtf8 (.Var x) ⟶ .Var bs` when `(x, bs) ∈ utf8SourceFacts`. -/
def utf8WitnessStep (Γ : List (VarId × Expr)) (utf8Facts : List (VarId × VarId)) : Expr → Option Expr
  | .App encFn (.Var x) =>
    if resolveHead 64 Γ encFn == .Builtin .EncodeUtf8 then
      (lookupUtf8Source utf8Facts x).map .Var
    else none
  | _ => none

/-- Single-step local rewrite for Rules 1–5. -/
def stringAlgebraStep (Γ : List (VarId × Expr)) (utf8Facts : List (VarId × VarId))
    (expression : Expr) : Option Expr :=
  commonPrefixCancelStep Γ expression
  <|> commonSuffixCancelStep Γ expression
  <|> litPrefixMatchStep Γ expression
  <|> litSuffixMatchStep Γ expression
  <|> utf8WitnessStep Γ utf8Facts expression

/-- Bounded-fuel local rewrite so chained `AppendString` prefix/suffix cancellations and
    literal prefix/suffix reductions normalize in one bottom-up pass. -/
def stringAlgebraRewrite : Nat → List (VarId × Expr) → List (VarId × VarId) → Expr → Expr
  | 0, _, _, expression => expression
  | fuel + 1, Γ, utf8Facts, expression =>
    match stringAlgebraStep Γ utf8Facts expression with
    | some next => stringAlgebraRewrite fuel Γ utf8Facts next
    | none => expression

mutual
  /-- Bottom-up extended String algebra walk tracking `Γ` and `utf8SourceFacts` and
      clearing shadowed binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambda binders. -/
  def stringAlgebraWalk (Γ : List (VarId × Expr)) (utf8Facts : List (VarId × VarId))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := stringAlgebraBindings Γ utf8Facts bindings
      let body' := stringAlgebraWalk processed.2.1 processed.2.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body =>
      .Lam binder (stringAlgebraWalk (dropEnvFact binder Γ) (dropUtf8Facts binder utf8Facts) body)
    | .Fix binder body =>
      .Fix binder (stringAlgebraWalk (dropEnvFact binder Γ) (dropUtf8Facts binder utf8Facts) body)
    | .App function argument =>
      stringAlgebraRewrite 16 Γ utf8Facts
        (.App (stringAlgebraWalk Γ utf8Facts function)
          (stringAlgebraWalk Γ utf8Facts argument))
    | .Force body => .Force (stringAlgebraWalk Γ utf8Facts body)
    | .Delay body => .Delay (stringAlgebraWalk Γ utf8Facts body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => stringAlgebraWalk Γ utf8Facts field)
    | .Case scrutinee alternatives =>
      .Case (stringAlgebraWalk Γ utf8Facts scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => stringAlgebraWalk Γ utf8Facts alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, dropping shadowed binders
      and recording `x = DecodeUtf8 (.Var bs)` (`x != bs`) in `utf8SourceFacts`. -/
  def stringAlgebraBindings (Γ : List (VarId × Expr)) (utf8Facts : List (VarId × VarId)) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) × List (VarId × VarId)
    | [] => ([], Γ, utf8Facts)
    | (binder, rhs, erased) :: rest =>
      let rhs' := stringAlgebraWalk Γ utf8Facts rhs
      let Γ1 := dropEnvFact binder Γ
      let utf8_1 := dropUtf8Facts binder utf8Facts
      let Γ' := (binder, rhs') :: Γ1
      let utf8' := match extractDecodeUtf8Var Γ rhs' with
        | some bs => if binder != bs then (binder, bs) :: utf8_1 else utf8_1
        | none => utf8_1
      let processed := stringAlgebraBindings Γ' utf8' rest
      ((binder, rhs', erased) :: processed.1, processed.2.1, processed.2.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.StringAlgebraExt

namespace Moist.MIR.Advanced

/-- Pass W2-M26: Extended String algebraic simplifications and UTF-8 decode-encode witness.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyStringAlgebra (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    StringAlgebraExt.stringAlgebraWalk [] [] unique
  else unique

end Moist.MIR.Advanced
