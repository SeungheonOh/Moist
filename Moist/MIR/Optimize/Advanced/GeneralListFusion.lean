import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Non-Adjacent & Swapped List Destructor Fusion (`generalListFusion`)

Generalizes adjacent `HeadList`/`TailList` fusion (`fuseListDestructors`) to:
1. Swapped adjacent destructors (`let t = tailList l; let h = headList l; ...`), and
2. Non-adjacent destructors (`headList l ... tailList l` or `tailList l ... headList l`)
   separated by arbitrary intervening bindings `middle` whose binders do not
   shadow `l`, `b1`, or `b2`, do not occur free in `r2`, and do not capture or
   bind `b2`. Because `b1` already evaluates `HeadList l` or `TailList l`
   before `middle`, `l` is guaranteed non-empty whenever `middle` is reached,
   so hoisting `b2` into `Case (.Var l) [.Lam h (.Lam t (.Let (middle ++ tailRest) body)), .Error]`
   preserves values, errors, divergence, and traces unconditionally.
-/

mutual
  /-- Returns `true` when `target` never appears as a binder inside `expression`. -/
  def binderFree (target : VarId) : Expr → Bool
    | .Var _ | .Lit _ | .Builtin _ | .Error => true
    | .Lam binder body | .Fix binder body => (binder != target) && binderFree target body
    | .App function argument => binderFree target function && binderFree target argument
    | .Force body | .Delay body => binderFree target body
    | .Constr _ fields => binderFreeList target fields
    | .Case scrutinee alternatives => binderFree target scrutinee && binderFreeList target alternatives
    | .Let bindings body => binderFreeBinds target bindings && binderFree target body
  termination_by e => sizeOf e

  def binderFreeList (target : VarId) : List Expr → Bool
    | [] => true
    | expression :: rest => binderFree target expression && binderFreeList target rest
  termination_by es => sizeOf es

  def binderFreeBinds (target : VarId) : List (VarId × Expr × Bool) → Bool
    | [] => true
    | (binder, rhs, _) :: rest =>
      (binder != target) && binderFree target rhs && binderFreeBinds target rest
  termination_by bs => sizeOf bs
end

/-- Recognize `HeadList (.Var l)` (`some (true, l)`) or `TailList (.Var l)`
    (`some (false, l)`) through `resolveHead 64 environment`. -/
def isListDestructor (environment : List (VarId × Expr)) (rhs : Expr) :
    Option (Bool × VarId) :=
  match resolveHead 64 environment rhs with
  | .App (.Force (.Builtin .HeadList)) (.Var listBinder) => some (true, listBinder)
  | .App (.Force (.Builtin .TailList)) (.Var listBinder) => some (false, listBinder)
  | _ => none

def isPartnerBinding (wantHead : Bool) (listBinder b1 : VarId) (r1 : Expr)
    (envOrig : List (VarId × Expr)) (accRev : List (VarId × Expr × Bool))
    (b2 : VarId) (r2 : Expr) : Bool :=
  match isListDestructor envOrig r2 with
  | some (isHead2, other) =>
    (isHead2 == wantHead) &&
    (listBinder == other) &&
    (b1 != b2) &&
    (b2 != listBinder) &&
    !(freeVars r2).contains b1 &&
    !(freeVars r1).contains b2 &&
    accRev.all (fun m =>
      (m.1 != b2) &&
      !(freeVars m.2.1).contains b2 &&
      binderFree b2 m.2.1 &&
      !(freeVars r2).contains m.1)
  | none => false

/-- Search `rest` for the first binding `(b2, r2, er2)` computing the
    complementary destructor (`wantHead = true` for `HeadList`, `false`
    for `TailList`) on `listBinder`, skipping intervening bindings whose
    binders do not shadow `listBinder` or `b1` (and checked against `b2`
    by `isPartnerBinding`). -/
def findFusionPartner (wantHead : Bool) (listBinder b1 : VarId) (r1 : Expr)
    (envOrig : List (VarId × Expr)) (accRev : List (VarId × Expr × Bool)) :
    List (VarId × Expr × Bool) →
    Option (List (VarId × Expr × Bool) × (VarId × Expr × Bool) × List (VarId × Expr × Bool))
  | [] => none
  | (b2, r2, er2) :: tailRest =>
    if isPartnerBinding wantHead listBinder b1 r1 envOrig accRev b2 r2 then
      some (accRev.reverse, (b2, r2, er2), tailRest)
    else
      if (b2 != listBinder) && (b2 != b1) then
        findFusionPartner wantHead listBinder b1 r1 envOrig ((b2, r2, er2) :: accRev) tailRest
      else
        none

theorem exprSizeBinds_reverse (xs : List (VarId × Expr × Bool)) :
    exprSizeBinds xs.reverse = exprSizeBinds xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨b, r, er⟩ := hd
    rw [List.reverse_cons, exprSizeBinds_append, ih]
    simp [exprSizeBinds]
    omega

theorem exprSizeBinds_findFusionPartner {wantHead : Bool} {listBinder b1 : VarId} {r1 : Expr}
    {envOrig : List (VarId × Expr)}
    {accRev rest middle tailRest : List (VarId × Expr × Bool)} {partner : VarId × Expr × Bool}
    (h : findFusionPartner wantHead listBinder b1 r1 envOrig accRev rest =
      some (middle, partner, tailRest)) :
    exprSizeBinds middle + exprSizeBinds tailRest < exprSizeBinds accRev + exprSizeBinds rest := by
  induction rest generalizing accRev with
  | nil => simp [findFusionPartner] at h
  | cons hd tl ih =>
    obtain ⟨b2, r2, er2⟩ := hd
    unfold findFusionPartner at h
    split at h
    · cases h
      rw [exprSizeBinds_reverse]
      simp only [exprSizeBinds]
      have := exprSize_pos r2
      omega
    · split at h
      · have ih' := ih h
        simp only [exprSizeBinds] at ih' ⊢
        omega
      · cases h

theorem findFusionPartner_spec {wantHead : Bool} {listBinder b1 : VarId} {r1 : Expr}
    {envOrig : List (VarId × Expr)} :
    ∀ {accRev rest middle tailRest : List (VarId × Expr × Bool)} {b2 : VarId} {r2 : Expr} {er2 : Bool},
      findFusionPartner wantHead listBinder b1 r1 envOrig accRev rest =
        some (middle, (b2, r2, er2), tailRest) →
      (∀ m ∈ accRev,
        (m.1 != listBinder) = true ∧ (m.1 != b1) = true) →
      ∃ pre, middle = accRev.reverse ++ pre ∧
        rest = pre ++ (b2, r2, er2) :: tailRest ∧
        (∃ isHead2 other,
          isListDestructor envOrig r2 = some (isHead2, other) ∧
          isHead2 = wantHead ∧ (listBinder == other) = true) ∧
        (b1 != b2) = true ∧ (b2 != listBinder) = true ∧
        !(freeVars r2).contains b1 ∧ !(freeVars r1).contains b2 ∧
        (∀ m ∈ middle,
          (m.1 != listBinder) = true ∧ (m.1 != b1) = true ∧ (m.1 != b2) = true ∧
          !(freeVars m.2.1).contains b2 ∧
          binderFree b2 m.2.1 = true ∧ !(freeVars r2).contains m.1)
  | accRev, [], middle, tailRest, b2, r2, er2, h, _ => by
    simp [findFusionPartner] at h
  | accRev, (x, rx, erx) :: tl, middle, tailRest, b2, r2, er2, h, hacc => by
    unfold findFusionPartner at h
    split at h
    · rename_i hpartner
      cases h
      unfold isPartnerBinding at hpartner
      cases hd : isListDestructor envOrig rx with
      | none => simp [hd] at hpartner
      | some p =>
        obtain ⟨isHead2, other⟩ := p
        simp only [hd, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpartner
        obtain ⟨⟨⟨⟨⟨⟨hhead, hother⟩, hb12⟩, hb2l⟩, hfr2⟩, hfr1⟩, hall⟩ := hpartner
        refine ⟨[], by simp, rfl, ⟨isHead2, other, rfl, hhead, hother⟩, hb12, hb2l, hfr2, hfr1, ?_⟩
        intro m hm
        rw [List.mem_reverse] at hm
        have h1 := hacc m hm
        have ha := hall m hm
        exact ⟨h1.1, h1.2, ha.1.1.1, ha.1.1.2, ha.1.2, ha.2⟩
    · split at h
      · rename_i hstep
        simp only [Bool.and_eq_true] at hstep
        have hacc' : ∀ m ∈ ((x, rx, erx) :: accRev),
            (m.1 != listBinder) = true ∧ (m.1 != b1) = true := by
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨hstep.1, hstep.2⟩
          · exact hacc m hm
        obtain ⟨pre, hmid, hrest, hdest, hb12, hb2l, hfr2, hfr1, hms⟩ :=
          findFusionPartner_spec h hacc'
        refine ⟨(x, rx, erx) :: pre, ?_, ?_, hdest, hb12, hb2l, hfr2, hfr1, hms⟩
        · rw [hmid, List.reverse_cons, List.append_assoc, List.singleton_append]
        · rw [hrest, List.cons_append]
      · cases h

set_option linter.unusedVariables false in
def generalListWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Let bindings body =>
    match flattening : flattenBindings bindings body with
    | ((b1, r1, er1) :: b2 :: rest, inner) =>
      let fallback := fun () =>
        .Let [(b1, generalListWalk environment r1, er1)]
          (generalListWalk ((b1, r1) :: environment) (.Let (b2 :: rest) inner))
      match hdest : isListDestructor environment r1 with
      | some (isHead1, listBinder) =>
        if knownList 64 environment (.Var listBinder) && (b1 != listBinder) then
          match hfind : findFusionPartner (!isHead1) listBinder b1 r1 environment [] (b2 :: rest) with
          | some (middle, (b2', r2', er2'), tailRest) =>
            let (headBinder, headRhs, tailBinder, tailRhs) :=
              if isHead1 then (b1, r1, b2', r2') else (b2', r2', b1, r1)
            .Case (.Var listBinder) [.Lam headBinder (.Lam tailBinder
              (generalListWalk ((tailBinder, tailRhs) :: (headBinder, headRhs) :: environment)
                (.Let (middle ++ tailRest) inner))), .Error]
          | none => fallback ()
        else
          fallback ()
      | none => fallback ()
    | ([(binder, rhs, erased)], inner) =>
      .Let [(binder, generalListWalk environment rhs, erased)]
        (generalListWalk ((binder, rhs) :: environment) inner)
    | ([], inner) => generalListWalk environment inner
  | .Lam binder body => .Lam binder (generalListWalk environment body)
  | .Fix binder body => .Fix binder (generalListWalk environment body)
  | .App function argument =>
    .App (generalListWalk environment function) (generalListWalk environment argument)
  | .Force body => .Force (generalListWalk environment body)
  | .Delay body => .Delay (generalListWalk environment body)
  | .Constr tag fields =>
    .Constr tag (fields.attach.map fun ⟨field, _⟩ => generalListWalk environment field)
  | .Case scrutinee alternatives =>
    .Case (generalListWalk environment scrutinee)
      (alternatives.attach.map fun ⟨alternative, _⟩ => generalListWalk environment alternative)
  | .Var _ | .Lit _ | .Builtin _ | .Error => expression
termination_by exprSize expression
decreasing_by
  all_goals first
    | (have bound := exprSize_flattenBindings bindings body
       rw [flattening] at bound
       have hsz := exprSizeBinds_findFusionPartner hfind
       simp only [exprSize, exprSizeBinds] at bound hsz ⊢
       rw [exprSizeBinds_append]
       have := exprSize_pos r1
       have := exprSize_pos b2.2.1
       omega)
    | (have bound := exprSize_flattenBindings bindings body
       rw [flattening] at bound
       simp only [exprSize, exprSizeBinds] at bound ⊢
       have := exprSize_pos r1
       have := exprSize_pos b2.2.1
       omega)
    | (have bound := exprSize_flattenBindings bindings body
       rw [flattening] at bound
       simp only [exprSize, exprSizeBinds] at bound ⊢
       omega)
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

/-- Pass 11: Non-adjacent & swapped `HeadList`/`TailList` destructor fusion. -/
def generalListFusion (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then generalListWalk [] unique else unique

end Moist.MIR.Advanced
