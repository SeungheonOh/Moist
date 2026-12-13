import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced.DataRoundTrip

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)

/-! # Pass M33: Data Round-Trip & Unwrap Witness Simplifications (`simplifyDataRoundTrip`)

Walks bottom-up under dominating `Let` bindings, recording `unwrapFacts : List (VarId × UnwrapFact)`
whenever a dominating binding `x = unwrapFn (.Var d)` evaluates strictly before the body:
- `.i` (`UnIData (.Var d)`)
- `.b` (`UnBData (.Var d)`)
- `.list` (`UnListData (.Var d)`)
- `.map` (`UnMapData (.Var d)`)

Facts mentioning a binder are dropped whenever entering `Lam`, `Fix`, `Let`, or `Case`
alternative lambdas.

Inside the scope of `(x, { kind, source := d }) ∈ unwrapFacts`, rewrites:
1. Re-wrap elimination: `IData (.Var x)` / `BData (.Var x)` / `ListData (.Var x)` /
   `MapData (.Var x)` matching `kind` ⟶ `.Var d`.
2. Duplicate unwrap elimination (even across `Case` / `Force` / non-CSE scopes):
   `UnIData (.Var d)` / `UnBData (.Var d)` / `UnListData (.Var d)` /
   `UnMapData (.Var d)` matching `kind` ⟶ `.Var x`.
3. `ChooseData` elimination on unwrapped `.Var d`:
   `Force (ChooseData (.Var d) (.Delay c) (.Delay m) (.Delay l) (.Delay i) (.Delay b))`
   (and unforced pure `ChooseData (.Var d) c m l i b` where all 5 arms are `isPure`
   and not all `.Delay`) ⟶ the arm matching `kind` (`i` / `b` / `l` / `m`).
-/

inductive UnwrapKind where
  | i
  | b
  | list
  | map
  deriving DecidableEq, BEq, Repr

structure UnwrapFact where
  kind : UnwrapKind
  source : VarId
  deriving BEq, Repr

def UnwrapFact.mentions (y : VarId) (fact : UnwrapFact) : Bool :=
  fact.source == y

def dropEnvFact (y : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter fun entry => !(entry.1 == y)

def dropUnwrapFact (y : VarId) (unwrapFacts : List (VarId × UnwrapFact)) :
    List (VarId × UnwrapFact) :=
  unwrapFacts.filter fun entry => !(entry.1 == y || entry.2.mentions y)

def lookupUnwrapByVar (unwrapFacts : List (VarId × UnwrapFact)) (x : VarId) : Option UnwrapFact :=
  (unwrapFacts.find? fun entry => entry.1 == x).map (·.2)

def findUnwrapBySource (unwrapFacts : List (VarId × UnwrapFact)) (kind : UnwrapKind) (d : VarId) :
    Option VarId :=
  (unwrapFacts.find? fun entry => entry.2.kind == kind && entry.2.source == d).map (·.1)

def findAnyUnwrapBySource (unwrapFacts : List (VarId × UnwrapFact)) (d : VarId) :
    Option UnwrapKind :=
  (unwrapFacts.find? fun entry => entry.2.source == d).map (·.2.kind)

def unwrapKindOfBuiltin : BuiltinFun → Option UnwrapKind
  | .UnIData => some .i
  | .UnBData => some .b
  | .UnListData => some .list
  | .UnMapData => some .map
  | _ => none

def rewrapKindOfBuiltin : BuiltinFun → Option UnwrapKind
  | .IData => some .i
  | .BData => some .b
  | .ListData => some .list
  | .MapData => some .map
  | _ => none

def isDelayExpr : Expr → Bool
  | .Delay _ => true
  | _ => false

def selectUnwrapArm {α : Type} (m l i b : α) : UnwrapKind → α
  | .map => m
  | .list => l
  | .i => i
  | .b => b

def extendUnwrapFacts (environment : List (VarId × Expr)) (binder : VarId) (rhs : Expr)
    (unwrapFacts : List (VarId × UnwrapFact)) : List (VarId × UnwrapFact) :=
  let cleaned := dropUnwrapFact binder unwrapFacts
  match rhs with
  | .Var y =>
    match lookupUnwrapByVar cleaned y with
    | some fact =>
      if !(binder == fact.source) then (binder, fact) :: cleaned else cleaned
    | none => cleaned
  | .App fn (.Var d) =>
    if binder == d then cleaned
    else
      match resolveHead 64 environment fn with
      | .Builtin b =>
        match unwrapKindOfBuiltin b with
        | some kind => (binder, { kind := kind, source := d }) :: cleaned
        | none => cleaned
      | _ => cleaned
  | _ => cleaned

def unaryRoundTripRewrite (environment : List (VarId × Expr))
    (unwrapFacts : List (VarId × UnwrapFact)) (expression : Expr) : Expr :=
  match expression with
  | .App fn (.Var arg) =>
    match resolveHead 64 environment fn with
    | .Builtin b =>
      match rewrapKindOfBuiltin b with
      | some kind =>
        match lookupUnwrapByVar unwrapFacts arg with
        | some fact => if fact.kind == kind then .Var fact.source else expression
        | none => expression
      | none =>
        match unwrapKindOfBuiltin b with
        | some kind =>
          match findUnwrapBySource unwrapFacts kind arg with
          | some x => .Var x
          | none => expression
        | none => expression
    | _ => expression
  | _ => expression

def chooseDataRoundTripRewrite (environment : List (VarId × Expr))
    (unwrapFacts : List (VarId × UnwrapFact)) (expression : Expr) : Expr :=
  match expression with
  | .Force (.App (.App (.App (.App (.App (.App head (.Var d))
      (.Delay _c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b)) =>
    match resolveHead 64 environment head with
    | .Force (.Builtin .ChooseData) =>
      match findAnyUnwrapBySource unwrapFacts d with
      | some kind => selectUnwrapArm m l i b kind
      | none => expression
    | _ => expression
  | .App (.App (.App (.App (.App (.App head (.Var d)) c) m) l) i) b =>
    if isPure c && isPure m && isPure l && isPure i && isPure b &&
        !(isDelayExpr c && isDelayExpr m && isDelayExpr l && isDelayExpr i && isDelayExpr b) then
      match resolveHead 64 environment head with
      | .Force (.Builtin .ChooseData) =>
        match findAnyUnwrapBySource unwrapFacts d with
        | some kind => selectUnwrapArm m l i b kind
        | none => expression
      | _ => expression
    else expression
  | _ => expression

def dataRoundTripRewrite (environment : List (VarId × Expr))
    (unwrapFacts : List (VarId × UnwrapFact)) (expression : Expr) : Expr :=
  chooseDataRoundTripRewrite environment unwrapFacts
    (unaryRoundTripRewrite environment unwrapFacts expression)

mutual
  def dataRoundTripWalk (environment : List (VarId × Expr))
      (unwrapFacts : List (VarId × UnwrapFact)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := dataRoundTripBindings environment unwrapFacts bindings
      let body' := dataRoundTripWalk processed.2.1 processed.2.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body =>
      .Lam binder (dataRoundTripWalk (dropEnvFact binder environment)
        (dropUnwrapFact binder unwrapFacts) body)
    | .Fix binder body =>
      .Fix binder (dataRoundTripWalk (dropEnvFact binder environment)
        (dropUnwrapFact binder unwrapFacts) body)
    | .App function argument =>
      dataRoundTripRewrite environment unwrapFacts
        (.App (dataRoundTripWalk environment unwrapFacts function)
          (dataRoundTripWalk environment unwrapFacts argument))
    | .Force body =>
      dataRoundTripRewrite environment unwrapFacts
        (.Force (dataRoundTripWalk environment unwrapFacts body))
    | .Delay body => .Delay (dataRoundTripWalk environment unwrapFacts body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ =>
        dataRoundTripWalk environment unwrapFacts field)
    | .Case scrutinee alternatives =>
      .Case (dataRoundTripWalk environment unwrapFacts scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ =>
          dataRoundTripWalk environment unwrapFacts alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  def dataRoundTripBindings (environment : List (VarId × Expr))
      (unwrapFacts : List (VarId × UnwrapFact)) :
      List (VarId × Expr × Bool) →
      List (VarId × Expr × Bool) × List (VarId × Expr) × List (VarId × UnwrapFact)
    | [] => ([], environment, unwrapFacts)
    | (binder, rhs, erased) :: rest =>
      let rhs' := dataRoundTripWalk environment unwrapFacts rhs
      let environment' := (binder, rhs') :: dropEnvFact binder environment
      let unwrapFacts' := extendUnwrapFacts environment binder rhs'
        (dropUnwrapFact binder unwrapFacts)
      let processed := dataRoundTripBindings environment' unwrapFacts' rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.DataRoundTrip

namespace Moist.MIR.Advanced

/-- Pass M33 (`simplifyDataRoundTrip`): Data round-trip, duplicate unwrap, and
    `ChooseData` simplifications under dominating unwrap witnesses.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyDataRoundTrip (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (DataRoundTrip.dataRoundTripWalk [] [] unique)
  else unique

end Moist.MIR.Advanced
