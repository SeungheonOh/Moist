import Moist.MIR.Optimize.Advanced.Shapes
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.PureDelayedChoice

namespace Moist.MIR.Advanced.CaseFieldUnwrap

open Moist.Plutus.Term

/-! # Pass M34: Case-Field Unwrapping (`simplifyCaseFieldUnwrap`)

Propagates constructor field shape facts discovered from `knownCaseFieldKind`
across `Case` alternatives into lambda-bound field variables, eliminating
redundant `UnMapData (MapData v)`, `UnListData (ListData v)`,
`UnIData (IData v)`, `UnBData (BData v)`, and lowering pure/delayed
`Force (IfThenElse v arg1 arg2)` on Boolean field binders to `Case v`.
-/

/-- Static shape classification of a constructor field. -/
inductive FieldKind where
  | pairDataList
  | dataList
  | data
  | integer
  | byteString
  | bool
  deriving BEq, Repr

/-- All tracked field kinds in deterministic order. -/
def allFieldKinds : List FieldKind :=
  [.pairDataList, .dataList, .data, .integer, .byteString, .bool]

/-- Check whether `e` is statically known to evaluate (when halting) to `kind`. -/
def matchesFieldKind (fuel : Nat) (env : List (VarId × Expr)) : FieldKind → Expr → Bool
  | .pairDataList, e => knownPairDataList fuel env e
  | .dataList, e => knownDataList fuel env e
  | .data, e => ByteListAlgebra.knownData fuel env e
  | .integer, e => knownInteger fuel env e
  | .byteString, e => ByteListAlgebra.knownByteString fuel env e
  | .bool, e => knownBoolean fuel env e

/-- Conservative syntactic check that an expression, whenever it halts,
    does not evaluate to a function (`VLam` / `VBuiltin`), so applying any
    extra arguments to its result fails rather than invoking a returned closure. -/
def noLamResult : Expr → Bool
  | .Error | .Constr _ _ | .Lit _ => true
  | .Let _ body => noLamResult body
  | .Case _ alts => !alts.isEmpty && alts.attach.all fun ⟨alt, _⟩ => noLamResult alt
  | .Force body =>
    match body with
    | .Delay d => noLamResult d
    | .App (.App (.App selector _) (.Delay t)) (.Delay f) =>
      (selector == .Force (.Builtin .IfThenElse) ||
        selector == .Force (.Force (.Builtin .ChooseList))) &&
        noLamResult t && noLamResult f
    | _ => false
  | .App (.App (.App selector _) t) f =>
    (selector == .Force (.Builtin .IfThenElse) ||
      selector == .Force (.Force (.Builtin .ChooseList))) &&
      noLamResult t && noLamResult f
  | _ => false
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos _; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

/-- Conservative post-success analysis: checks whether every halting value of
    `expression` that has constructor tag `tag` supplies at least `fieldIdx + 1`
    fields whose `fieldIdx`-th field evaluates to a value of `kind`.
    Summaries record `(fn, arity, tag, fieldIdx, kind)`. -/
def knownCaseFieldKind :
    Nat → List (VarId × Expr) → List (VarId × Nat × Nat × Nat × FieldKind) →
      Nat → Nat → FieldKind → Expr → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, env, summaries, tag, fieldIdx, kind, expression =>
    match expression with
    | .Error => true
    | .Constr t args =>
      if t != tag then true
      else match args[fieldIdx]? with
        | some arg => matchesFieldKind fuel env kind arg
        | none => false
    | .Var v =>
      (env.find? (fun entry => entry.1 == v)).any fun entry =>
        knownCaseFieldKind fuel env summaries tag fieldIdx kind entry.2
    | .Let [] body =>
      knownCaseFieldKind fuel env summaries tag fieldIdx kind body
    | .Let ((x, rhs, _) :: rest) body =>
      knownCaseFieldKind fuel ((x, rhs) :: env)
        (summaries.filter (fun entry => !(entry.1 == x)))
        tag fieldIdx kind (.Let rest body)
    | .Case scrut alts =>
      let counts := scrutineeFieldCounts fuel env scrut
      !alts.isEmpty && alts.zipIdx.all fun (alt, idx) =>
        let (ps, res) := resultParameters alt
        (noLamResult res || (counts[idx]?.isSome && decide (ps.length == counts.getD idx 0))) &&
          knownCaseFieldKind fuel
            (env.filter (fun entry => !ps.contains entry.1))
            (summaries.filter (fun entry => !ps.contains entry.1))
            tag fieldIdx kind res
    | .Force body =>
      match resolveHead fuel env body with
      | .Delay delayed =>
        knownCaseFieldKind fuel env summaries tag fieldIdx kind delayed
      | .App (.App (.App selector _) (.Delay first)) (.Delay second) =>
        (selector == .Force (.Builtin .IfThenElse) ||
          selector == .Force (.Force (.Builtin .ChooseList))) &&
          knownCaseFieldKind fuel env summaries tag fieldIdx kind first &&
          knownCaseFieldKind fuel env summaries tag fieldIdx kind second
      | _ => false
    | .App _ _ =>
      let isBranch := match expression with
        | .App (.App (.App selector _) first) second =>
          (resolveHead fuel env selector == Expr.Force (.Builtin .IfThenElse) ||
            resolveHead fuel env selector == Expr.Force (.Force (.Builtin .ChooseList))) &&
            knownCaseFieldKind fuel env summaries tag fieldIdx kind first &&
            knownCaseFieldKind fuel env summaries tag fieldIdx kind second
        | _ => false
      if isBranch then true else
        let (head, arguments) := applicationSpine expression
        match head with
        | .Var binder =>
          (summaries.find? (fun entry => entry.1 == binder)).any
            (fun entry => entry.2 == (arguments.length, tag, fieldIdx, kind)) ||
            match env.find? (fun entry => entry.1 == binder) with
            | some (_, .Lam parameter body) =>
              let (parameters, result) := resultParameters (.Lam parameter body)
              parameters.length == arguments.length &&
                knownCaseFieldKind fuel
                  (env.filter (fun entry => !parameters.contains entry.1))
                  (summaries.filter (fun entry => !parameters.contains entry.1))
                  tag fieldIdx kind result
            | some (_, .Fix recursive body) =>
              let (parameters, result) := resultParameters body
              let hidden := recursive :: parameters
              !parameters.isEmpty && parameters.length == arguments.length &&
                knownCaseFieldKind fuel
                  (env.filter (fun entry => !hidden.contains entry.1))
                  ((recursive, parameters.length, tag, fieldIdx, kind) ::
                    summaries.filter (fun entry => !hidden.contains entry.1))
                  tag fieldIdx kind result
            | _ => false
        | .Fix recursive body =>
          let (parameters, result) := resultParameters body
          let hidden := recursive :: parameters
          !parameters.isEmpty && parameters.length == arguments.length &&
            knownCaseFieldKind fuel
              (env.filter (fun entry => !hidden.contains entry.1))
              ((recursive, parameters.length, tag, fieldIdx, kind) ::
                summaries.filter (fun entry => !hidden.contains entry.1))
              tag fieldIdx kind result
        | .Lam binder body =>
          let (parameters, result) := resultParameters (.Lam binder body)
          parameters.length == arguments.length &&
            knownCaseFieldKind fuel
              ((parameters.zip arguments).reverse ++
                env.filter (fun entry => !parameters.contains entry.1))
              (summaries.filter (fun entry => !parameters.contains entry.1))
              tag fieldIdx kind result
        | _ => false
    | _ => false

/-- Check whether `(v, kind)` is recorded in `fieldFacts`. -/
def hasFieldKind (fieldFacts : List (VarId × FieldKind)) (v : VarId) (kind : FieldKind) : Bool :=
  fieldFacts.any fun entry => entry.1 == v && entry.2 == kind

/-- Local bottom-up unwrap & Bool-IfThenElse rewrites under `fieldFacts`. -/
def caseFieldRewrite (env : List (VarId × Expr)) (fieldFacts : List (VarId × FieldKind))
    (expression : Expr) : Expr :=
  match expression with
  | .App outer (.App inner (.Var v)) =>
    match resolveHead 64 env outer, resolveHead 64 env inner with
    | .Builtin .UnMapData, .Builtin .MapData =>
      if hasFieldKind fieldFacts v .pairDataList then .Var v else expression
    | .Builtin .UnListData, .Builtin .ListData =>
      if hasFieldKind fieldFacts v .dataList then .Var v else expression
    | .Builtin .UnIData, .Builtin .IData =>
      if hasFieldKind fieldFacts v .integer then .Var v else expression
    | .Builtin .UnBData, .Builtin .BData =>
      if hasFieldKind fieldFacts v .byteString then .Var v else expression
    | _, _ => expression
  | .Force (.App (.App (.App sel (.Var v)) arg1) arg2) =>
    if resolveHead 64 env sel == Expr.Force (.Builtin .IfThenElse) &&
        hasFieldKind fieldFacts v .bool &&
        isPure arg1 && isPure arg2 &&
        (match arg1, arg2 with | .Delay _, _ => true | _, .Delay _ => true | _, _ => false) then
      .Case (.Var v) [unwrapForce arg2, unwrapForce arg1]
    else expression
  | _ => expression

/-- Wrap a body in leading lambdas. -/
def wrapLams : List VarId → Expr → Expr
  | [], body => body
  | p :: ps, body => .Lam p (wrapLams ps body)

/-- Field facts inferred for the leading lambda parameters `ps` of alternative `tag`
    of `Case scrut alts`. -/
def addedFieldFacts (env : List (VarId × Expr)) (scrut : Expr) (tag : Nat)
    (ps : List VarId) : List (VarId × FieldKind) :=
  ps.zipIdx.flatMap fun (v, idx) =>
    allFieldKinds.filterMap fun kind =>
      if knownCaseFieldKind 32 env [] tag idx kind scrut then some (v, kind) else none

theorem exprSize_resultParameters : ∀ e : Expr, exprSize (resultParameters e).2 ≤ exprSize e
  | .Lam _ b => by
    have := exprSize_resultParameters b
    simp only [resultParameters, exprSize]
    omega
  | .Var _ | .Lit _ | .Builtin _ | .Error | .Fix _ _ | .App _ _ | .Force _
  | .Delay _ | .Constr _ _ | .Case _ _ | .Let _ _ => by simp [resultParameters]
termination_by e => exprSize e
decreasing_by simp only [exprSize]; omega

set_option linter.unusedVariables false in
/-- Bottom-up walk propagating `env` and `fieldFacts` into `Case` alternatives. -/
def caseFieldUnwrapWalk (env : List (VarId × Expr)) (fieldFacts : List (VarId × FieldKind))
    (expression : Expr) : Expr :=
  match expression with
  | .Let [] body => caseFieldUnwrapWalk env fieldFacts body
  | .Let ((binder, rhs, erased) :: rest) body =>
    let rhs' := caseFieldUnwrapWalk env fieldFacts rhs
    let env' := (binder, rhs') :: env.filter (fun entry => !(entry.1 == binder))
    let ff' := fieldFacts.filter (fun entry => !(entry.1 == binder))
    .Let [(binder, rhs', erased)] (caseFieldUnwrapWalk env' ff' (.Let rest body))
  | .Lam binder body =>
    let env' := env.filter (fun entry => !(entry.1 == binder))
    let ff' := fieldFacts.filter (fun entry => !(entry.1 == binder))
    .Lam binder (caseFieldUnwrapWalk env' ff' body)
  | .Fix binder body =>
    let env' := env.filter (fun entry => !(entry.1 == binder))
    let ff' := fieldFacts.filter (fun entry => !(entry.1 == binder))
    .Fix binder (caseFieldUnwrapWalk env' ff' body)
  | .App function argument =>
    caseFieldRewrite env fieldFacts
      (.App (caseFieldUnwrapWalk env fieldFacts function)
        (caseFieldUnwrapWalk env fieldFacts argument))
  | .Force body =>
    caseFieldRewrite env fieldFacts (.Force (caseFieldUnwrapWalk env fieldFacts body))
  | .Delay body => .Delay (caseFieldUnwrapWalk env fieldFacts body)
  | .Constr tag fields =>
    .Constr tag (fields.attach.map fun ⟨field, _⟩ => caseFieldUnwrapWalk env fieldFacts field)
  | .Case scrutinee alternatives =>
    let scrut' := caseFieldUnwrapWalk env fieldFacts scrutinee
    let alts' := alternatives.attach.zipIdx.map fun (⟨alt, hmem⟩, tag) =>
      match hpr : resultParameters alt with
      | (ps, body) =>
        let env' := env.filter (fun entry => !ps.contains entry.1)
        let baseFF := fieldFacts.filter (fun entry => !ps.contains entry.1)
        let ff' := addedFieldFacts env scrutinee tag ps ++ baseFF
        wrapLams ps (caseFieldUnwrapWalk env' ff' body)
    .Case scrut' alts'
  | .Var _ | .Lit _ | .Builtin _ | .Error => expression
termination_by exprSize expression
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos rhs; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have hlt := exprSize_lt_of_mem hmem
       have hrp := exprSize_resultParameters alt
       rw [hpr] at hrp; dsimp only at hrp
       simp only [exprSize] at hlt ⊢; omega)

end Moist.MIR.Advanced.CaseFieldUnwrap

namespace Moist.MIR.Advanced

/-- Pass M34 (`CaseFieldUnwrap`): infer constructor-field types across `Case`
    alternatives and simplify redundant Data wrapper round-trips and `IfThenElse`
    branches on Boolean fields. -/
def simplifyCaseFieldUnwrap (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (CaseFieldUnwrap.caseFieldUnwrapWalk [] [] unique)
  else unique

end Moist.MIR.Advanced
