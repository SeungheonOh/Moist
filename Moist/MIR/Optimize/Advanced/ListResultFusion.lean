import Moist.MIR.Optimize.Advanced.Shapes
import Moist.MIR.Optimize.Advanced.KnownLists

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Recursive List-Return Analysis & List Choice Fusion (`fuseListResultCases`)

Conservative post-success builtin list-return analysis (`knownListResult`)
and `nullList` choice fusion (`fuseListResultCases`).

`knownListResult` mirrors `knownBooleanResult`: recursive summaries are checked
with unknown formal parameters and apply only to saturated calls. A `case`
alternative may bind fields only up to the number the scrutinee is known to
supply; when the scrutinee is a known list or an `unConstrData` pair, the
second field binder of its constructor alternative is recorded as a known list,
and when the scrutinee resolves to `nullList l`, `l` is known to hold a list in
every alternative.

`fuseListResultCases` rewrites `case (nullList l) [ne, e]` whenever `l` is
known to return a list (either via `knownListResult` or from an enclosing
`case` on `unConstrData` / known list) to `case l [λhead tail. ne', e']`,
replacing `headList l` / `tailList l` projections in `ne'` and collapsing an
immediate inner `case l [λh2 t2. body2, _]` to avoid a duplicate dispatch.
-/

/-- Builtins whose successful saturated evaluation always returns a `ConstList`. -/
def listBuiltin : BuiltinFun → Bool
  | .UnListData | .UnMapData | .TailList | .DropList
  | .MkCons | .MkNilData | .MkNilPairData => true
  | _ => false

/-- Conservative post-success builtin list-return analysis with tracked list
    binders (`listBinders`) and arity/list-position summaries (`summaries`). -/
def knownListResultCore :
    Nat → List (VarId × Expr) → List (VarId × Nat × List Nat) → List VarId → Expr → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, environment, summaries, listBinders, expression =>
    let recur := knownListResultCore fuel environment summaries
    match expression with
    | .Lit (.ConstList _ _, .TypeOperator (.TypeList _)) | .Error => true
    | .Var binder =>
      listBinders.contains binder ||
        (environment.find? (fun entry => entry.1 == binder)).any (fun entry => recur listBinders entry.2)
    | .Let bindings body =>
      let environment' := bindings.foldl (fun available (binder, rhs, _) => (binder, rhs) :: available) environment
      let bound := bindings.map (·.1)
      knownListResultCore fuel environment'
        (summaries.filter (fun entry => !bound.contains entry.1))
        (listBinders.filter (fun b => !bound.contains b))
        body
    | .Case scrutinee alternatives =>
      let isList := knownListResultCore fuel environment summaries listBinders scrutinee
      let isPair := !isList && constructorPair fuel environment scrutinee
      let counts := if isList then [2, 0] else if isPair then [2] else []
      let nullListVar :=
        match resolveHead fuel environment scrutinee with
        | .App (.Force (.Builtin .NullList)) (.Var listBinder) => some listBinder
        | _ => none
      !alternatives.isEmpty && alternatives.zipIdx.all fun (alternative, index) =>
        let (parameters, result) := resultParameters alternative
        let env' := environment.filter (fun entry => !parameters.contains entry.1)
        let summaries' := summaries.filter (fun entry => !parameters.contains entry.1)
        let baseLists := listBinders.filter (fun b => !parameters.contains b)
        let withNull := match nullListVar with
          | some listBinder =>
            if parameters.contains listBinder then baseLists else listBinder :: baseLists
          | none => baseLists
        let lists' :=
          if index == 0 && (isList || isPair) then
            match parameters with
            | [_, secondBinder] => secondBinder :: withNull
            | _ => withNull
          else withNull
        decide (parameters.length ≤ counts.getD index 0) &&
          knownListResultCore fuel env' summaries' lists' result
    | .Force body =>
      match resolveHead fuel environment body with
      | .Delay delayed => recur listBinders delayed
      | .App (.App (.App selector _) (.Delay first)) (.Delay second) =>
        (selector == .Force (.Builtin .IfThenElse) ||
          selector == .Force (.Force (.Builtin .ChooseList))) &&
          recur listBinders first && recur listBinders second
      | _ => false
    | .App function argument =>
      let resolved := resolveHead fuel environment function
      let builtinResult :=
        (resolved == .Force (.Force (.Builtin .SndPair)) &&
          constructorPair fuel environment argument) ||
        (builtinProtocolAfterSuccess resolved).any fun (builtin, remaining) =>
          remaining.head == .argV && remaining.isFinal && listBuiltin builtin
      if builtinResult then true else
        let (head, arguments) := applicationSpine expression
        match head with
        | .Var binder =>
          (summaries.find? (fun entry => entry.1 == binder)).any (fun entry =>
            entry.2.1 == arguments.length &&
            entry.2.2.all fun p =>
              match arguments[p]? with
              | some arg => recur listBinders arg
              | none => false) ||
            match environment.find? (fun entry => entry.1 == binder) with
            | some (_, .Lam parameter body) =>
              let (parameters, result) := resultParameters (.Lam parameter body)
              parameters.length == arguments.length &&
                knownListResultCore fuel
                  (environment.filter (fun entry => !parameters.contains entry.1))
                  (summaries.filter (fun entry => !parameters.contains entry.1))
                  (listBinders.filter (fun b => !parameters.contains b))
                  result
            | some (_, .Fix recursive body) =>
              let (parameters, result) := resultParameters body
              let hidden := recursive :: parameters
              let available := environment.filter (fun entry => !hidden.contains entry.1)
              let inherited := summaries.filter (fun entry => !hidden.contains entry.1)
              let lists := listBinders.filter (fun b => !hidden.contains b)
              let positions := (List.range parameters.length).filter fun p =>
                match arguments[p]? with
                | some arg => recur listBinders arg
                | none => false
              !parameters.isEmpty && parameters.length == arguments.length &&
                (knownListResultCore fuel available ((recursive, parameters.length, []) :: inherited) lists result ||
                  (!positions.isEmpty &&
                    knownListResultCore fuel available ((recursive, parameters.length, positions) :: inherited)
                      (listedParameters parameters positions ++ lists) result))
            | _ => false
        | .Fix recursive body =>
          let (parameters, result) := resultParameters body
          let hidden := recursive :: parameters
          let available := environment.filter (fun entry => !hidden.contains entry.1)
          let inherited := summaries.filter (fun entry => !hidden.contains entry.1)
          let lists := listBinders.filter (fun b => !hidden.contains b)
          let positions := (List.range parameters.length).filter fun p =>
            match arguments[p]? with
            | some arg => recur listBinders arg
            | none => false
          !parameters.isEmpty && parameters.length == arguments.length &&
            (knownListResultCore fuel available ((recursive, parameters.length, []) :: inherited) lists result ||
              (!positions.isEmpty &&
                knownListResultCore fuel available ((recursive, parameters.length, positions) :: inherited)
                  (listedParameters parameters positions ++ lists) result))
        | .Lam binder body =>
          let (parameters, result) := resultParameters (.Lam binder body)
          let available := environment.filter (fun entry => !parameters.contains entry.1)
          let inherited := summaries.filter (fun entry => !parameters.contains entry.1)
          let lists := listBinders.filter (fun b => !parameters.contains b)
          parameters.length == arguments.length &&
            knownListResultCore fuel ((parameters.zip arguments).reverse ++ available) inherited lists result
        | _ => false
    | _ => false

def knownListResult (fuel : Nat) (environment : List (VarId × Expr))
    (summaries : List (VarId × Nat)) (expression : Expr) : Bool :=
  knownListResultCore fuel environment (summaries.map fun (x, n) => (x, n, [])) [] expression

/-- Positions of a recursive function's parameters holding expressions that
    return lists in every call (`knownListResultCore`). -/
def listResultPositions (environment : List (VarId × Expr)) (lists : List VarId) (recursive : VarId)
    (parameters : List VarId) (arguments : List Expr) (body : Expr) : List Nat :=
  if arguments.length < parameters.length then [] else
    let initial := (List.range parameters.length).filter fun position =>
      match arguments[position]? with
      | some argument => knownListResultCore 64 environment [] lists argument
      | none => false
    stable (initial.length + 1) initial
where
  stable : Nat → List Nat → List Nat
    | 0, _ => []
    | fuel + 1, positions =>
      if positions.isEmpty then [] else
        let assumed := listedParameters parameters positions ++ lists
        let kept := positions.filter fun position =>
          listCallsOK recursive parameters.length [position] assumed body
        if kept.length == positions.length then
          if listCallsOK recursive parameters.length positions assumed body then positions else []
        else stable fuel kept

/-- Names bound by `environment` to expressions returning lists. -/
def environmentResultLists (environment : List (VarId × Expr)) (lists : List VarId) : List VarId :=
  environment.filterMap fun entry =>
    if knownListResultCore 64 environment [] lists (.Var entry.1) then some entry.1 else none

/-- Positions of a let-bound recursive function's parameters holding lists in
    every call under `knownListResultCore`. -/
def letResultFixPositions (environment : List (VarId × Expr)) (lists : List VarId) (binder recursive : VarId)
    (parameters : List VarId) (inner scope : Expr) : List Nat :=
  stable (parameters.length + 1) (List.range parameters.length)
where
  stable : Nat → List Nat → List Nat
    | 0, _ => []
    | fuel + 1, positions =>
      if positions.isEmpty then [] else
        let assumed := listedParameters parameters positions ++ lists
        let outer := environmentResultLists environment lists ++ lists
        let kept := positions.filter fun position =>
          listCallsOK recursive parameters.length [position] assumed inner &&
            listCallsOK binder parameters.length [position] outer scope
        if kept.length == positions.length then
          if listCallsOK recursive parameters.length positions assumed inner &&
              listCallsOK binder parameters.length positions outer scope then positions else []
        else stable fuel kept

set_option linter.unusedVariables false in
def listResultWalk (base : Nat) (environment : List (VarId × Expr))
    (listVars : List VarId) (expression : Expr) : Expr :=
  match expression with
  | .Let [] body => listResultWalk base environment listVars body
  | .Let ((binder, rhs, erased) :: rest) body =>
    match hr : rhs with
    | .Fix recursive (.Lam parameter fixBody) =>
      let parameters := parameter :: (lambdaChain fixBody).1
      let inner := (lambdaChain fixBody).2
      let positions := letResultFixPositions environment listVars binder recursive parameters inner (.Let rest body)
      if positions.isEmpty then
        let rhs' := listResultWalk base environment listVars (.Fix recursive (.Lam parameter fixBody))
        .Let [(binder, rhs', erased)]
          (listResultWalk base ((binder, rhs') :: environment) listVars (.Let rest body))
      else
        let rhs' := Expr.Fix recursive (lambdaWrap parameters
          (listResultWalk base environment (listedParameters parameters positions ++ listVars) inner))
        .Let [(binder, rhs', erased)]
          (listResultWalk base ((binder, rhs') :: environment) listVars (.Let rest body))
    | other =>
      let rhs' := listResultWalk base environment listVars other
      .Let [(binder, rhs', erased)]
        (listResultWalk base ((binder, rhs') :: environment) listVars (.Let rest body))
  | .Lam binder body => .Lam binder (listResultWalk base environment listVars body)
  | .Fix binder body => .Fix binder (listResultWalk base environment listVars body)
  | .App function argument =>
    match hfix : fixApplication (.App function argument) [] with
    | some (recursive, parameter, body, arguments) =>
      let parameters := parameter :: (lambdaChain body).1
      let inner := (lambdaChain body).2
      let positions := listResultPositions environment listVars recursive parameters arguments inner
      let listVars' := listedParameters parameters positions ++ listVars
      applyAll (.Fix recursive (lambdaWrap parameters (listResultWalk base environment listVars' inner)))
        (arguments.attach.map fun ⟨argument, _⟩ => listResultWalk base environment listVars argument)
    | none =>
      .App (listResultWalk base environment listVars function)
        (listResultWalk base environment listVars argument)
  | .Force body => .Force (listResultWalk base environment listVars body)
  | .Delay body => .Delay (listResultWalk base environment listVars body)
  | .Constr tag fields =>
    .Constr tag (fields.attach.map fun ⟨field, _⟩ => listResultWalk base environment listVars field)
  | .Case scrutinee alternatives =>
    match hs : scrutinee, halts : alternatives with
    | .App selector (.Var listBinder), [nonempty, empty] =>
      if resolveHead 64 environment selector == .Force (.Builtin .NullList) &&
          knownListResultCore 64 environment [] listVars (.Var listBinder) then
        let empty' := listResultWalk base environment listVars empty
        let fallback (nonempty' : Expr) : Expr :=
          let nextUid := max base (max (maxUidExpr nonempty') (max (maxUidExpr empty') listBinder.uid) + 1)
          let headBinder : VarId := { uid := nextUid, origin := .gen, hint := "head" }
          let tailBinder : VarId := { uid := nextUid + 1, origin := .gen, hint := "tail" }
          .Case (.Var listBinder)
            [.Lam headBinder (.Lam tailBinder
              (replaceListProjections listBinder headBinder tailBinder nonempty')),
             empty']
        match hn : nonempty with
        | .Case (.Var inner) (.Lam h2 (.Lam t2 body2) :: rest) =>
          if inner == listBinder && rest.length ≤ 1 then
            let body2' := listResultWalk base environment (t2 :: listVars) body2
            .Case (.Var listBinder) [.Lam h2 (.Lam t2 body2'), empty']
          else
            fallback (listResultWalk base environment listVars nonempty)
        | _ =>
          fallback (listResultWalk base environment listVars nonempty)
      else
        .Case (listResultWalk base environment listVars scrutinee)
          [listResultWalk base environment listVars nonempty,
           listResultWalk base environment listVars empty]
    | _, .Lam headBinder (.Lam tailBinder body) :: rest =>
      if knownListResultCore 64 environment [] listVars scrutinee ||
          constructorPair 64 environment scrutinee then
        .Case (listResultWalk base environment listVars scrutinee)
          (.Lam headBinder (.Lam tailBinder (listResultWalk base environment (tailBinder :: listVars) body)) ::
            rest.attach.map fun ⟨alternative, _⟩ => listResultWalk base environment listVars alternative)
      else
        .Case (listResultWalk base environment listVars scrutinee)
          (alternatives.attach.map fun ⟨alternative, _⟩ => listResultWalk base environment listVars alternative)
    | _, _ =>
      .Case (listResultWalk base environment listVars scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => listResultWalk base environment listVars alternative)
  | .Var _ | .Lit _ | .Builtin _ | .Error => expression
termination_by exprSize expression
decreasing_by
  all_goals first
    | (have := fixApplication_inner_size hfix
       simp only [exprSize] at *; omega)
    | (have bound := fixApplication_size _ _ hfix
       have := bound.2.2 _ (by assumption)
       simp only [exprSize, exprSizeList] at *; omega)
    | (subst_vars; simp only [exprSize, exprSizeList]; omega)
    | (subst_vars; simp only [exprSize, exprSizeBinds]; omega)
    | (subst_vars; simp only [exprSize, exprSizeBinds]; have := exprSize_pos other; omega)
    | (subst_vars; have := exprSize_lambdaChain fixBody; simp only [exprSize, exprSizeBinds] at *; omega)
    | (subst_vars; have := exprSize_lt_of_mem (by assumption); simp only [exprSize, exprSizeList] at *; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

def fuseListResultCases (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (listResultWalk (maxUidExpr unique + 1) [] [] unique)
  else unique

end Moist.MIR.Advanced
