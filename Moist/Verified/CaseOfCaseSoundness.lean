import Moist.MIR.Optimize.Advanced.CaseOfCase
import Moist.Verified.RecordsSoundness
import Moist.Verified.ShapesSoundness.Simplify

/-! # Soundness of General Case-of-Case (Pass 10)

Proves `caseOfCase_refines : ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (caseOfCase e)`.

At `.Case (.Case s innerAlts) outerAlts`, `tryPlanCaseOfCase` ensures that:
1. For every non-`.Error` reachable inner alternative `i`, the runtime scrutinee
   kind (`knownBoolean`, `knownInteger`, `knownList` with `≤ 2` alts,
   `constructorPair` with `≤ 1` alt, or `shapeOf` `.fields`) determines the
   exact number `k` of fields passed by `Case`, and `stripLams k alt` peels
   exact `k` lambdas `(binders, body)`.
2. `binders` are disjoint from `freeVarsList outerAlts` and fresh for `outerAlts`,
   so pushing `outerAlts` under `lambdas binders` lowers identically to shifting
   `touter` past `binders` and preserves `freshIn`.
3. `obsRefines_caseScrutinee_bind_unused` + `obsRefines_of_continuation` relate
   evaluating `body` with `.caseScrutinee touter ρ` on the stack to evaluating
   `.Case body outerAlts` under `extendAll ρ fields`.
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines

/-! ## Pure freshness and lowering helpers -/

mutual
  theorem freshInExpr_eq_freshIn (avoid : List VarId) (e : Expr) :
      freshInExpr avoid e = freshIn avoid e := by
    match e with
    | .Var _ => simp [freshInExpr, freshIn]
    | .Lit _ => simp [freshInExpr, freshIn]
    | .Builtin _ => simp [freshInExpr, freshIn]
    | .Error => simp [freshInExpr, freshIn]
    | .Lam x body =>
      simp only [freshInExpr, freshIn, freshInExpr_eq_freshIn (x :: avoid) body]
    | .Fix x body =>
      simp only [freshInExpr, freshIn, freshInExpr_eq_freshIn (x :: avoid) body]
    | .App f a =>
      simp only [freshInExpr, freshIn, freshInExpr_eq_freshIn avoid f,
        freshInExpr_eq_freshIn avoid a]
    | .Force inner => simp only [freshInExpr, freshIn, freshInExpr_eq_freshIn avoid inner]
    | .Delay inner => simp only [freshInExpr, freshIn, freshInExpr_eq_freshIn avoid inner]
    | .Constr _ es => simp only [freshInExpr, freshIn, freshInExprList_eq_freshInList avoid es]
    | .Case s alts =>
      simp only [freshInExpr, freshIn, freshInExpr_eq_freshIn avoid s,
        freshInExprList_eq_freshInList avoid alts]
    | .Let bs body =>
      simp only [freshInExpr, freshIn, freshInExprLet_eq_freshInLet avoid bs body]
  termination_by sizeOf e

  theorem freshInExprList_eq_freshInList (avoid : List VarId) (es : List Expr) :
      freshInExprList avoid es = freshInList avoid es := by
    match es with
    | [] => simp [freshInExprList, freshInList]
    | e :: rest =>
      simp only [freshInExprList, freshInList, freshInExpr_eq_freshIn avoid e,
        freshInExprList_eq_freshInList avoid rest]
  termination_by sizeOf es

  theorem freshInExprLet_eq_freshInLet (avoid : List VarId) (bs : List (VarId × Expr × Bool))
      (body : Expr) : freshInExprLet avoid bs body = freshInLet avoid bs body := by
    match bs with
    | [] => simp only [freshInExprLet, freshInLet, freshInExpr_eq_freshIn avoid body]
    | (x, rhs, _) :: rest =>
      simp only [freshInExprLet, freshInLet, freshInExpr_eq_freshIn avoid rhs,
        freshInExprLet_eq_freshInLet (x :: avoid) rest body]
  termination_by sizeOf bs + sizeOf body
end

section PureHelpers

variable [sv : Moist.CEK.SemVariant]

omit sv in
theorem avoids_drop_cons (x : VarId) (avoid : List VarId) (bound : Nat) :
    Avoids (x :: avoid) avoid bound := by
  intro y hy
  left
  rw [envLookupT_cons]
  split
  · simp
  · simp only [Option.isSome_map]; exact hy

theorem freshIn_drop_cons {x : VarId} {avoid : List VarId} {e : Expr}
    (h : freshIn (x :: avoid) e = true) : freshIn avoid e = true :=
  freshIn_avoids e h (avoids_drop_cons x avoid (maxUidExpr e))

theorem freshInList_drop_cons {x : VarId} {avoid : List VarId} {es : List Expr}
    (h : freshInList (x :: avoid) es = true) : freshInList avoid es = true :=
  freshInList_avoids es h (avoids_drop_cons x avoid (maxUidExprList es))

omit sv in
theorem envLookupT_append_none {a b : List VarId} {x : VarId}
    (ha : (envLookupT a x).isNone = true) (hb : (envLookupT b x).isNone = true) :
    (envLookupT (a ++ b) x).isNone = true := by
  rw [envLookupT_append_of_none (Option.isNone_iff_eq_none.mp ha)]
  rw [Option.isNone_iff_eq_none.mp hb]
  rfl

set_option linter.unusedSectionVars false in
mutual
  theorem freshIn_append : ∀ (e : Expr) {a b : List VarId},
      freshIn a e = true → freshIn b e = true → freshIn (a ++ b) e = true
    | .Var _, _, _, _, _ | .Lit _, _, _, _, _ | .Builtin _, _, _, _, _
    | .Error, _, _, _, _ => by simp [freshIn]
    | .Lam x body, a, b, ha, hb => by
      simp only [freshIn, Bool.and_eq_true] at ha hb ⊢
      refine ⟨envLookupT_append_none ha.1 hb.1, ?_⟩
      exact freshIn_append body ha.2 (freshIn_drop_cons hb.2)
    | .Fix x body, a, b, ha, hb => by
      simp only [freshIn, Bool.and_eq_true] at ha hb ⊢
      refine ⟨envLookupT_append_none ha.1 hb.1, ?_⟩
      exact freshIn_append body ha.2 (freshIn_drop_cons hb.2)
    | .App f arg, a, b, ha, hb => by
      simp only [freshIn, Bool.and_eq_true] at ha hb ⊢
      exact ⟨freshIn_append f ha.1 hb.1, freshIn_append arg ha.2 hb.2⟩
    | .Force e, a, b, ha, hb => by
      simp only [freshIn] at ha hb ⊢
      exact freshIn_append e ha hb
    | .Delay e, a, b, ha, hb => by
      simp only [freshIn] at ha hb ⊢
      exact freshIn_append e ha hb
    | .Constr _ es, a, b, ha, hb => by
      simp only [freshIn] at ha hb ⊢
      exact freshInList_append es ha hb
    | .Case s alts, a, b, ha, hb => by
      simp only [freshIn, Bool.and_eq_true] at ha hb ⊢
      exact ⟨freshIn_append s ha.1 hb.1, freshInList_append alts ha.2 hb.2⟩
    | .Let bs body, a, b, ha, hb => by
      simp only [freshIn] at ha hb ⊢
      exact freshInLet_append bs body ha hb
  termination_by e => sizeOf e

  theorem freshInList_append : ∀ (es : List Expr) {a b : List VarId},
      freshInList a es = true → freshInList b es = true → freshInList (a ++ b) es = true
    | [], _, _, _, _ => by simp [freshInList]
    | e :: es, a, b, ha, hb => by
      simp only [freshInList, Bool.and_eq_true] at ha hb ⊢
      exact ⟨freshIn_append e ha.1 hb.1, freshInList_append es ha.2 hb.2⟩
  termination_by es => sizeOf es

  theorem freshInLet_append : ∀ (bs : List (VarId × Expr × Bool)) (body : Expr) {a b : List VarId},
      freshInLet a bs body = true → freshInLet b bs body = true →
      freshInLet (a ++ b) bs body = true
    | [], body, a, b, ha, hb => by
      simp only [freshInLet] at ha hb ⊢
      exact freshIn_append body ha hb
    | (x, rhs, er) :: rest, body, a, b, ha, hb => by
      simp only [freshInLet, Bool.and_eq_true] at ha hb ⊢
      refine ⟨⟨freshIn_append rhs ha.1.1 hb.1.1, envLookupT_append_none ha.1.2 hb.1.2⟩, ?_⟩
      exact freshInLet_append rest body ha.2
        (freshInLet_avoids rest body hb.2 (avoids_drop_cons x b (max (maxUidExprBinds rest) (maxUidExpr body))))
  termination_by bs body => sizeOf bs + sizeOf body
end

omit sv in
theorem freshIn_lambdas_with {binders : List VarId} {body body' : Expr} {env : List VarId}
    (h : freshIn env (lambdas binders body) = true)
    (hb : freshIn (binders.reverse ++ env) body' = true) :
    freshIn env (lambdas binders body') = true :=
  (freshIn_lambdas binders body' env).mpr ⟨((freshIn_lambdas binders body env).mp h).1, hb⟩

omit sv in
theorem freeVars_mem_of_freeVarsList {y : VarId} :
    ∀ {es : List Expr}, (freeVarsList es).contains y = false → ∀ e ∈ es, (freeVars e).contains y = false
  | [], _, _, hmem => by cases hmem
  | e :: es, h, e', hmem => by
    simp only [freeVarsList] at h
    rcases List.mem_cons.mp hmem with rfl | hmem
    · cases he : (freeVars e').contains y with
      | false => rfl
      | true => rw [VarSet.contains_union_left _ _ y he] at h; cases h
    · cases hes : (freeVarsList es).contains y with
      | false => exact freeVars_mem_of_freeVarsList hes e' hmem
      | true => rw [VarSet.contains_union_right _ _ y hes] at h; cases h

omit sv in
theorem lowerTotalExprList_append_unused {es : List Expr} :
    ∀ (names : List VarId) {env : List VarId} {ts : List Term},
      MIR.lowerTotalExprList env es = some ts →
      (∀ y ∈ names, (freeVarsList es).contains y = false) →
      ∃ ts', MIR.lowerTotalExprList (names.reverse ++ env) es = some ts'
  | [], _, ts, ht, _ => ⟨ts, by simpa using ht⟩
  | y :: ys, env, ts, ht, h => by
    have ht1 : MIR.lowerTotalExprList (y :: env) es = some (renameTermList (shiftRename 1) ts) := by
      rw [MIR.lowerTotalExprList_prepend_unused env y es (freeVars_mem_of_freeVarsList (h y (.head _))), ht]
      rfl
    obtain ⟨ts', hts'⟩ := lowerTotalExprList_append_unused ys ht1 fun z hz => h z (.tail _ hz)
    exact ⟨ts', by simpa [List.reverse_cons, List.append_assoc] using hts'⟩

end PureHelpers

/-! ## Pure planning helpers -/

/-- The single-step Case-of-Case alternative produced from an `AltAction`. -/
def actionExpr (outerAlts : List Expr) : AltAction → Expr
  | .error => .Error
  | .keep alt => alt
  | .resolve _ res => res
  | .push binders body _ => lambdas binders (.Case body outerAlts)

theorem tryPlanCaseOfCase_some {Γ : List (VarId × Expr)} {s : Expr} {innerAlts outerAlts : List Expr}
    {actions : List AltAction} (h : tryPlanCaseOfCase Γ s innerAlts outerAlts = some actions) :
    planAlts Γ s (classifyScrutinee Γ s) outerAlts 0 innerAlts = some actions := by
  unfold tryPlanCaseOfCase at h
  dsimp only at h
  have hdo : ∀ (c : Bool) (k : ScrutineeKind),
      (if (!c) = true then none
       else do
         let acts ← planAlts Γ s k outerAlts 0 innerAlts
         if profitableActions outerAlts acts = true then some acts else none) = some actions →
      planAlts Γ s k outerAlts 0 innerAlts = some actions := by
    intro c k hc
    cases c
    · simp at hc
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at hc
      cases hpa : planAlts Γ s k outerAlts 0 innerAlts with
      | none => rw [hpa] at hc; cases hc
      | some acts =>
        simp only [hpa, Option.bind_some] at hc
        split at hc
        · cases hc; rfl
        · cases hc
  exact hdo _ _ h

theorem resolveConstOuterAlt_mem {outerAlts : List Expr} {alt : Expr} {j : Nat} {res : Expr}
    (h : resolveConstOuterAlt outerAlts alt = some (j, res)) :
    outerAlts[j]? = some res := by
  unfold resolveConstOuterAlt at h
  split at h
  · rename_i b
    cases b <;> dsimp only at h <;> split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, rfl, rfl⟩ := h
      exact hr
    · cases h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, rfl, rfl⟩ := h
      exact hr
    · cases h
  · split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, rfl, rfl⟩ := h
      exact hr
    · cases h
  · split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, rfl, rfl⟩ := h
      exact hr
    · cases h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, hr, rfl, rfl⟩ := h
    exact hr
  · cases h

theorem classifyScrutinee_eq_boolean {Γ : List (VarId × Expr)} {s : Expr}
    (h : classifyScrutinee Γ s = .boolean) : knownBoolean 64 Γ s = true := by
  unfold classifyScrutinee at h
  cases hb : knownBoolean 64 Γ s
  · cases hi : knownInteger 64 Γ s <;> cases hl : knownList 64 Γ s <;>
      cases hp : constructorPair 64 Γ s <;> simp [hb, hi, hl, hp] at h
  · rfl

theorem classifyScrutinee_eq_integer {Γ : List (VarId × Expr)} {s : Expr}
    (h : classifyScrutinee Γ s = .integer) : knownInteger 64 Γ s = true := by
  unfold classifyScrutinee at h
  by_cases hb : knownBoolean 64 Γ s = true
  · simp [hb] at h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hi : knownInteger 64 Γ s = true
    · exact hi
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hl : knownList 64 Γ s = true
      · simp [hl] at h
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hp : constructorPair 64 Γ s = true <;> simp [hp] at h

theorem classifyScrutinee_eq_list {Γ : List (VarId × Expr)} {s : Expr}
    (h : classifyScrutinee Γ s = .list) : knownList 64 Γ s = true := by
  unfold classifyScrutinee at h
  by_cases hb : knownBoolean 64 Γ s = true
  · simp [hb] at h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hi : knownInteger 64 Γ s = true
    · simp [hi] at h
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hl : knownList 64 Γ s = true
      · exact hl
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hp : constructorPair 64 Γ s = true <;> simp [hp] at h

theorem classifyScrutinee_eq_pair {Γ : List (VarId × Expr)} {s : Expr}
    (h : classifyScrutinee Γ s = .pair) : constructorPair 64 Γ s = true := by
  unfold classifyScrutinee at h
  by_cases hb : knownBoolean 64 Γ s = true
  · simp [hb] at h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hi : knownInteger 64 Γ s = true
    · simp [hi] at h
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hl : knownList 64 Γ s = true
      · simp [hl] at h
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hp : constructorPair 64 Γ s = true
        · exact hp
        · simp [hp] at h

theorem classifyScrutinee_eq_shape {Γ : List (VarId × Expr)} {s : Expr} {sh : Shape}
    (h : classifyScrutinee Γ s = .shape sh) : sh = shapeOf recordFuel recordDepth Γ s := by
  unfold classifyScrutinee at h
  by_cases hb : knownBoolean 64 Γ s = true
  · simp [hb] at h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hi : knownInteger 64 Γ s = true
    · simp [hi] at h
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hl : knownList 64 Γ s = true
      · simp [hl] at h
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hp : constructorPair 64 Γ s = true
        · simp [hp] at h
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          cases h; rfl

theorem planAlts_length : ∀ {Γ : List (VarId × Expr)} {s : Expr} {kind : ScrutineeKind}
    {outerAlts : List Expr} {tag : Nat} {alts : List Expr} {actions : List AltAction},
    planAlts Γ s kind outerAlts tag alts = some actions → actions.length = alts.length
  | _, _, _, _, _, [], actions, h => by simp [planAlts] at h; subst h; rfl
  | Γ, s, kind, outerAlts, tag, alt :: rest, actions, h => by
    simp only [planAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨action, _, restActions, hrest, hsome⟩ := h
    cases hsome
    simp [planAlts_length hrest]

theorem planAlts_getElem? : ∀ {Γ : List (VarId × Expr)} {s : Expr} {kind : ScrutineeKind}
    {outerAlts : List Expr} {base : Nat} {alts : List Expr} {actions : List AltAction},
    planAlts Γ s kind outerAlts base alts = some actions →
    ∀ j alt action, alts[j]? = some alt → actions[j]? = some action →
      planAlt Γ s kind outerAlts (base + j) alt = some action
  | _, _, _, _, _, [], _, _, j, _, _, ha, _ => by simp at ha
  | Γ, s, kind, outerAlts, base, a :: rest, actions, h, 0, alt, action, ha, hact => by
    simp only [planAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨act0, hp0, restAct, _, hsome⟩ := h
    cases hsome
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hact
    subst ha hact
    simpa using hp0
  | Γ, s, kind, outerAlts, base, a :: rest, actions, h, j + 1, alt, action, ha, hact => by
    simp only [planAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, restAct, hrest, hsome⟩ := h
    cases hsome
    have := planAlts_getElem? hrest j alt action (by simpa using ha) (by simpa using hact)
    rwa [show base + 1 + j = base + (j + 1) by omega] at this

section FreshHelpers

variable [sv : Moist.CEK.SemVariant]
set_option linter.unusedSectionVars false

theorem resolveConstOuterAlt_fresh {outerAlts : List Expr} {alt : Expr} {j : Nat} {res : Expr}
    {env : List VarId} (h : resolveConstOuterAlt outerAlts alt = some (j, res))
    (houter : freshInList env outerAlts = true) : freshIn env res = true :=
  freshInList_iff.mp houter res (List.mem_of_getElem? (resolveConstOuterAlt_mem h))

theorem resolveConstOuterAlt_lower {outerAlts : List Expr} {alt : Expr} {j : Nat} {res : Expr}
    {env : List VarId} {touter : List Term} (h : resolveConstOuterAlt outerAlts alt = some (j, res))
    (houter : MIR.lowerTotalExprList env outerAlts = some touter) :
    ∃ tres, lowerTotalExpr env res = some tres ∧ touter[j]? = some tres := by
  have hmem := resolveConstOuterAlt_mem h
  obtain ⟨tlen, hidx⟩ := lowerTotalExprList_index houter
  obtain ⟨tres, htres⟩ : ∃ tres, touter[j]? = some tres := by
    cases hget : touter[j]? with
    | some x => exact ⟨x, rfl⟩
    | none =>
      rw [List.getElem?_eq_none_iff] at hget
      have := (List.getElem?_eq_some_iff.mp hmem).1
      omega
  exact ⟨tres, hidx j res tres hmem htres, htres⟩

theorem planAlt_fresh {Γ : List (VarId × Expr)} {s : Expr} {kind : ScrutineeKind}
    {outerAlts : List Expr} {tag : Nat} {alt : Expr} {action : AltAction} {env : List VarId}
    (hp : planAlt Γ s kind outerAlts tag alt = some action)
    (halt : freshIn env alt = true) (houter : freshInList env outerAlts = true) :
    freshIn env (actionExpr outerAlts action) = true := by
  unfold planAlt at hp
  split at hp
  · cases hp; simp [actionExpr, freshIn]
  · cases kind with
    | boolean | integer =>
      dsimp only at hp
      cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr =>
        rw [hres] at hp; cases hp
        exact resolveConstOuterAlt_fresh hres houter
      | none =>
        rw [hres] at hp; cases hp
        simpa [actionExpr, lambdas, freshIn, Bool.and_eq_true] using ⟨halt, houter⟩
    | list =>
      dsimp only at hp
      split at hp
      · split at hp
        · rename_i binders body hstrip
          split at hp
          · rename_i hcond
            cases hp
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
            refine freshIn_lambdas_with halt ?_
            simp only [freshIn, Bool.and_eq_true]
            refine ⟨((freshIn_lambdas binders body env).mp halt).2, ?_⟩
            have hf1 : freshInList binders.reverse outerAlts = true := by
              simpa [freshInExprList_eq_freshInList] using hcond.2
            exact freshInList_append outerAlts hf1 houter
          · cases hp
        · cases hp
      · cases hres : resolveConstOuterAlt outerAlts alt with
        | some pr =>
          rw [hres] at hp; cases hp
          exact resolveConstOuterAlt_fresh hres houter
        | none =>
          rw [hres] at hp; cases hp
          simpa [actionExpr, lambdas, freshIn, Bool.and_eq_true] using ⟨halt, houter⟩
    | pair =>
      dsimp only at hp
      split at hp
      · rename_i binders body hstrip
        split at hp
        · rename_i hcond
          cases hp
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
          refine freshIn_lambdas_with halt ?_
          simp only [freshIn, Bool.and_eq_true]
          refine ⟨((freshIn_lambdas binders body env).mp halt).2, ?_⟩
          have hf1 : freshInList binders.reverse outerAlts = true := by
            simpa [freshInExprList_eq_freshInList] using hcond.2
          exact freshInList_append outerAlts hf1 houter
        · cases hp
      · cases hp
    | shape sh =>
      dsimp only at hp
      cases hat : sh.atTag tag <;> rw [hat] at hp
      · cases hp
      · cases hp; simpa [actionExpr] using halt
      · rename_i shapes
        dsimp only at hp
        split at hp
        · cases hres : resolveConstOuterAlt outerAlts alt with
          | some pr =>
            rw [hres] at hp; cases hp
            exact resolveConstOuterAlt_fresh hres houter
          | none =>
            rw [hres] at hp; cases hp
            simpa [actionExpr, lambdas, freshIn, Bool.and_eq_true] using ⟨halt, houter⟩
        · split at hp
          · rename_i binders body hstrip
            split at hp
            · rename_i hcond
              cases hp
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
              refine freshIn_lambdas_with halt ?_
              simp only [freshIn, Bool.and_eq_true]
              refine ⟨((freshIn_lambdas binders body env).mp halt).2, ?_⟩
              have hf1 : freshInList binders.reverse outerAlts = true := by
                simpa [freshInExprList_eq_freshInList] using hcond.2
              exact freshInList_append outerAlts hf1 houter
            · cases hp
          · cases hp

theorem planAlts_fresh {Γ : List (VarId × Expr)} {s : Expr} {kind : ScrutineeKind}
    {outerAlts : List Expr} {env : List VarId} (houter : freshInList env outerAlts = true) :
    ∀ {base : Nat} {alts : List Expr} {actions : List AltAction},
      planAlts Γ s kind outerAlts base alts = some actions →
      freshInList env alts = true →
      freshInList env (actions.map (actionExpr outerAlts)) = true
  | _, [], actions, hp, _ => by
    simp [planAlts] at hp; subst hp; simp [freshInList]
  | base, alt :: rest, actions, hp, halt => by
    simp only [planAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨action, hact, restActions, hrest, hsome⟩ := hp
    cases hsome
    simp only [freshInList, Bool.and_eq_true] at halt
    simp only [List.map_cons, freshInList, Bool.and_eq_true]
    exact ⟨planAlt_fresh hact halt.1 houter, planAlts_fresh houter hrest halt.2⟩

theorem planAlt_lower {Γ : List (VarId × Expr)} {s : Expr} {kind : ScrutineeKind}
    {outerAlts : List Expr} {tag : Nat} {alt : Expr} {action : AltAction}
    {env : List VarId} {talt : Term} {touter : List Term}
    (hp : planAlt Γ s kind outerAlts tag alt = some action)
    (halt : lowerTotalExpr env alt = some talt)
    (houter : MIR.lowerTotalExprList env outerAlts = some touter) :
    ∃ tnew, lowerTotalExpr env (actionExpr outerAlts action) = some tnew := by
  unfold planAlt at hp
  split at hp
  · cases hp; exact ⟨.Error, lowerTotalExpr_error env⟩
  · cases kind with
    | boolean | integer =>
      dsimp only at hp
      cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr =>
        rw [hres] at hp; cases hp
        obtain ⟨tres, htres, _⟩ := resolveConstOuterAlt_lower hres houter
        exact ⟨tres, htres⟩
      | none =>
        rw [hres] at hp; cases hp
        refine ⟨.Case talt touter, ?_⟩
        simp only [actionExpr, lambdas]
        rw [MIR.lowerTotalExpr_case_of_list, halt, houter]; rfl
    | list =>
      dsimp only at hp
      split at hp
      · split at hp
        · rename_i binders body hstrip
          split at hp
          · rename_i hcond
            cases hp
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
            obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
            obtain ⟨tb, htb, rfl⟩ := lower_lambdas halt
            obtain ⟨touter', htouter'⟩ := lowerTotalExprList_append_unused binders houter hcond.1
            refine ⟨lamsT binders.length (.Case tb touter'), ?_⟩
            simp only [actionExpr]
            rw [lowerTotalExpr_lambdas, MIR.lowerTotalExpr_case_of_list, htb, htouter']; rfl
          · cases hp
        · cases hp
      · cases hres : resolveConstOuterAlt outerAlts alt with
        | some pr =>
          rw [hres] at hp; cases hp
          obtain ⟨tres, htres, _⟩ := resolveConstOuterAlt_lower hres houter
          exact ⟨tres, htres⟩
        | none =>
          rw [hres] at hp; cases hp
          refine ⟨.Case talt touter, ?_⟩
          simp only [actionExpr, lambdas]
          rw [MIR.lowerTotalExpr_case_of_list, halt, houter]; rfl
    | pair =>
      dsimp only at hp
      split at hp
      · rename_i binders body hstrip
        split at hp
        · rename_i hcond
          cases hp
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
          obtain ⟨tb, htb, rfl⟩ := lower_lambdas halt
          obtain ⟨touter', htouter'⟩ := lowerTotalExprList_append_unused binders houter hcond.1
          refine ⟨lamsT binders.length (.Case tb touter'), ?_⟩
          simp only [actionExpr]
          rw [lowerTotalExpr_lambdas, MIR.lowerTotalExpr_case_of_list, htb, htouter']; rfl
        · cases hp
      · cases hp
    | shape sh =>
      dsimp only at hp
      cases hat : sh.atTag tag <;> rw [hat] at hp
      · cases hp
      · cases hp; exact ⟨talt, halt⟩
      · rename_i shapes
        dsimp only at hp
        split at hp
        · cases hres : resolveConstOuterAlt outerAlts alt with
          | some pr =>
            rw [hres] at hp; cases hp
            obtain ⟨tres, htres, _⟩ := resolveConstOuterAlt_lower hres houter
            exact ⟨tres, htres⟩
          | none =>
            rw [hres] at hp; cases hp
            refine ⟨.Case talt touter, ?_⟩
            simp only [actionExpr, lambdas]
            rw [MIR.lowerTotalExpr_case_of_list, halt, houter]; rfl
        · split at hp
          · rename_i binders body hstrip
            split at hp
            · rename_i hcond
              cases hp
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
              obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
              obtain ⟨tb, htb, rfl⟩ := lower_lambdas halt
              obtain ⟨touter', htouter'⟩ := lowerTotalExprList_append_unused binders houter hcond.1
              refine ⟨lamsT binders.length (.Case tb touter'), ?_⟩
              simp only [actionExpr]
              rw [lowerTotalExpr_lambdas, MIR.lowerTotalExpr_case_of_list, htb, htouter']; rfl
            · cases hp
          · cases hp

theorem planAlts_lower {Γ : List (VarId × Expr)} {s : Expr} {kind : ScrutineeKind}
    {outerAlts : List Expr} {env : List VarId} {touter : List Term}
    (houter : MIR.lowerTotalExprList env outerAlts = some touter) :
    ∀ {base : Nat} {alts : List Expr} {actions : List AltAction} {talts : List Term},
      planAlts Γ s kind outerAlts base alts = some actions →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ tnew, MIR.lowerTotalExprList env (actions.map (actionExpr outerAlts)) = some tnew
  | _, [], actions, talts, hp, htalts => by
    simp [planAlts] at hp; subst hp
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    exact ⟨[], MIR.lowerTotalExprList_nil env⟩
  | base, alt :: rest, actions, talts, hp, htalts => by
    simp only [planAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨action, hact, restActions, hrest, hsome⟩ := hp
    cases hsome
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases ha : lowerTotalExpr env alt with
    | none => rw [ha] at htalts; cases htalts
    | some talt =>
      cases htr : MIR.lowerTotalExprList env rest with
      | none => rw [ha, htr] at htalts; cases htalts
      | some trest =>
        rw [ha, htr] at htalts; cases htalts
        obtain ⟨tnew0, hnew0⟩ := planAlt_lower hact ha houter
        obtain ⟨tnewRest, hnewRest⟩ := planAlts_lower houter hrest htr
        refine ⟨tnew0 :: tnewRest, ?_⟩
        rw [List.map_cons, MIR.lowerTotalExprList_cons, hnew0, hnewRest]; rfl

def actionFactsOk (Γ : List (VarId × Expr)) (s : Expr) (tag : Nat) : AltAction → Prop
  | .push binders _ Γ' =>
    Γ' = Γ ∨ (∃ shapes, (shapeOf recordFuel recordDepth Γ s).atTag tag = .fields shapes ∧
      binders.length = shapes.length ∧ Γ' = alternativeFacts s tag binders ++ Γ)
  | _ => True

omit sv in
theorem planAlt_facts_spec {Γ : List (VarId × Expr)} {s : Expr} {kind : ScrutineeKind}
    {outerAlts : List Expr} {tag : Nat} {alt : Expr} {action : AltAction}
    (hkind : classifyScrutinee Γ s = kind)
    (hp : planAlt Γ s kind outerAlts tag alt = some action) :
    actionFactsOk Γ s tag action := by
  unfold planAlt at hp
  split at hp
  · cases hp; trivial
  · cases kind with
    | boolean | integer =>
      dsimp only at hp
      cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr => rw [hres] at hp; cases hp; trivial
      | none => rw [hres] at hp; cases hp; exact .inl rfl
    | list =>
      dsimp only at hp
      split at hp
      · split at hp
        · split at hp
          · cases hp; exact .inl rfl
          · cases hp
        · cases hp
      · cases hres : resolveConstOuterAlt outerAlts alt with
        | some pr => rw [hres] at hp; cases hp; trivial
        | none => rw [hres] at hp; cases hp; exact .inl rfl
    | pair =>
      dsimp only at hp
      split at hp
      · split at hp
        · cases hp; exact .inl rfl
        · cases hp
      · cases hp
    | shape sh =>
      have hsh_eq := classifyScrutinee_eq_shape hkind
      subst hsh_eq
      dsimp only at hp
      cases hat : (shapeOf recordFuel recordDepth Γ s).atTag tag <;> rw [hat] at hp
      · cases hp
      · cases hp; trivial
      · rename_i shapes
        dsimp only at hp
        split at hp
        · cases hres : resolveConstOuterAlt outerAlts alt with
          | some pr => rw [hres] at hp; cases hp; trivial
          | none => rw [hres] at hp; cases hp; exact .inl rfl
        · split at hp
          · rename_i binders body hstrip
            split at hp
            · by_cases hpos : 0 < shapes.length
              · simp only [hpos, ↓reduceIte] at hp
                cases hp
                obtain ⟨_, hblen⟩ := stripLams_spec _ _ _ _ hstrip
                exact .inr ⟨shapes, hat, hblen, rfl⟩
              · simp only [hpos, ↓reduceIte] at hp
                cases hp
                exact .inl rfl
            · cases hp
          · cases hp

theorem pushOuterCase_fresh :
    ∀ (fuel : Nat) (Γ : List (VarId × Expr)) (expr : Expr) (outerAlts : List Expr)
      (env : List VarId),
      freshIn env (.Case expr outerAlts) = true →
      freshIn env (pushOuterCase fuel Γ expr outerAlts) = true
  | 0, _, _, _, _, h => by simpa [pushOuterCase] using h
  | fuel + 1, Γ, expr, outerAlts, env, h => by
    cases expr with
    | Case s innerAlts =>
      dsimp only [pushOuterCase]
      cases hplan : tryPlanCaseOfCase Γ s innerAlts outerAlts with
      | none => exact h
      | some actions =>
        have hpa := tryPlanCaseOfCase_some hplan
        simp only [freshIn, Bool.and_eq_true] at h ⊢
        obtain ⟨⟨hfs, hfinner⟩, hfouter⟩ := h
        refine ⟨hfs, ?_⟩
        rw [freshInList_iff]
        have hact_fresh : ∀ {base : Nat} {alts : List Expr} {acts : List AltAction},
            planAlts Γ s (classifyScrutinee Γ s) outerAlts base alts = some acts →
            freshInList env alts = true →
            ∀ a ∈ acts, freshIn env (match a with
              | .error => .Error
              | .keep alt => alt
              | .resolve _ res => res
              | .push binders body Γ' => lambdas binders (pushOuterCase fuel Γ' body outerAlts)) = true := by
          intro base alts acts hpa' hfa a ha
          induction alts generalizing base acts a with
          | nil => simp [planAlts] at hpa'; subst hpa'; cases ha
          | cons alt rest ih =>
            simp only [planAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hpa'
            obtain ⟨act0, hp0, restActs, hrest, hsome⟩ := hpa'
            cases hsome
            simp only [freshInList, Bool.and_eq_true] at hfa
            rcases List.mem_cons.mp ha with rfl | ha
            · have hstep := planAlt_fresh hp0 hfa.1 hfouter
              cases a with
              | error => simpa [actionExpr] using hstep
              | keep k => simpa [actionExpr] using hstep
              | resolve idx res => simpa [actionExpr] using hstep
              | push binders body Γ' =>
                simp only [actionExpr] at hstep
                obtain ⟨hpre, hbody⟩ := (freshIn_lambdas binders (.Case body outerAlts) env).mp hstep
                exact (freshIn_lambdas binders _ env).mpr ⟨hpre, pushOuterCase_fresh fuel Γ' body outerAlts _ hbody⟩
            · exact ih hrest hfa.2 a ha
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact hact_fresh hpa hfinner a ha
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Let _ _ => exact h

theorem caseOfCaseBinds_fresh_aux (body : Expr)
    (hb : ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
      freshIn env' body = true → freshIn env' (caseOfCaseWalk Γ' body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
        freshIn env' b.2.1 = true → freshIn env' (caseOfCaseWalk Γ' b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (caseOfCaseBinds Γ bindings).1
          (caseOfCaseWalk (caseOfCaseBinds Γ bindings).2 body)) = true
  | [], _, Γ, env, h => by
    rw [caseOfCaseBinds.eq_1]
    rw [freshIn_let_nil] at h ⊢
    exact hb Γ env h
  | (binder, rhs, erased) :: rest, hr, Γ, env, h => by
    rw [caseOfCaseBinds.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hfr, hxb⟩, hrest⟩ := h
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxb⟩,
      caseOfCaseBinds_fresh_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((binder, caseOfCaseWalk Γ rhs) :: Γ) (binder :: env) hrest⟩

set_option linter.unusedVariables false in
mutual
  theorem caseOfCaseWalk_fresh :
      ∀ (expr : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env expr = true → freshIn env (caseOfCaseWalk Γ expr) = true
    | .Var _, _, _, h => by rw [caseOfCaseWalk.eq_1]; exact h
    | .Lit _, _, _, h => by rw [caseOfCaseWalk.eq_2]; exact h
    | .Builtin _, _, _, h => by rw [caseOfCaseWalk.eq_3]; exact h
    | .Error, _, _, h => by rw [caseOfCaseWalk.eq_4]; exact h
    | .Lam binder body, Γ, env, h => by
      rw [caseOfCaseWalk.eq_5]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, caseOfCaseWalk_fresh body Γ (binder :: env) h.2⟩
    | .Fix binder body, Γ, env, h => by
      rw [caseOfCaseWalk.eq_6]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, caseOfCaseWalk_fresh body Γ (binder :: env) h.2⟩
    | .App f a, Γ, env, h => by
      rw [caseOfCaseWalk.eq_7]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨caseOfCaseWalk_fresh f Γ env h.1, caseOfCaseWalk_fresh a Γ env h.2⟩
    | .Force body, Γ, env, h => by
      rw [caseOfCaseWalk.eq_8]
      simp only [freshIn] at h ⊢
      exact caseOfCaseWalk_fresh body Γ env h
    | .Delay body, Γ, env, h => by
      rw [caseOfCaseWalk.eq_9]
      simp only [freshIn] at h ⊢
      exact caseOfCaseWalk_fresh body Γ env h
    | .Constr tag fields, Γ, env, h => by
      rw [caseOfCaseWalk.eq_10]
      simp only [freshIn] at h ⊢
      rw [freshInList_iff] at h ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact caseOfCaseWalk_fresh c Γ env (h c hc)
    | .Let bindings body, Γ, env, h => by
      rw [caseOfCaseWalk.eq_11]
      exact caseOfCaseBinds_fresh_aux body
        (fun Γ' env' hf' => caseOfCaseWalk_fresh body Γ' env' hf')
        bindings (fun b hb Γ' env' hf' => caseOfCaseWalk_fresh b.2.1 Γ' env' hf')
        Γ env h
    | .Case scrutinee alternatives, Γ, env, h => by
      rw [caseOfCaseWalk.eq_12]
      simp only [freshIn, Bool.and_eq_true] at h
      refine pushOuterCase_fresh 32 Γ _ _ env ?_
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨caseOfCaseWalk_fresh scrutinee Γ env h.1,
        caseOfCaseAlts_fresh alternatives Γ scrutinee (shapeOf recordFuel recordDepth Γ scrutinee) 0 env h.2⟩
  termination_by expr => (exprSize expr, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (apply Prod.Lex.left; have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem caseOfCaseAlts_fresh :
      ∀ (alternatives : List Expr) (Γ : List (VarId × Expr)) (scrutinee : Expr)
        (shape : Shape) (tag : Nat) (env : List VarId),
        freshInList env alternatives = true →
        freshInList env (caseOfCaseAlts Γ scrutinee shape tag alternatives) = true
    | [], _, _, _, _, _, _ => by rw [caseOfCaseAlts.eq_1]; simp [freshInList]
    | alt :: rest, Γ, scrutinee, shape, tag, env, h => by
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      rw [caseOfCaseAlts.eq_2]
      simp only [freshInList, Bool.and_eq_true] at h ⊢
      exact ⟨caseOfCaseAlt_fresh alt Γ scrutinee shape tag env h.1,
        caseOfCaseAlts_fresh rest Γ scrutinee shape (tag + 1) env h.2⟩
  termination_by alternatives => (exprSizeList alternatives, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem caseOfCaseAlt_fresh :
      ∀ (alternative : Expr) (Γ : List (VarId × Expr)) (scrutinee : Expr)
        (shape : Shape) (tag : Nat) (env : List VarId),
        freshIn env alternative = true →
        freshIn env (caseOfCaseAlt Γ scrutinee shape tag alternative) = true
    | alternative, Γ, scrutinee, shape, tag, env, h => by
      rw [caseOfCaseAlt.eq_1]
      cases hat : shape.atTag tag with
      | unknown => exact caseOfCaseWalk_fresh alternative Γ env h
      | unreachable => exact caseOfCaseWalk_fresh alternative Γ env h
      | fields shapes =>
        dsimp only
        cases hstrip : stripLams shapes.length alternative with
        | none => exact caseOfCaseWalk_fresh alternative Γ env h
        | some pr =>
          rcases pr with ⟨binders, body⟩
          dsimp only
          split
          · rename_i hpos
            have ⟨heq_alt, _⟩ := stripLams_spec _ _ _ _ hstrip
            have halts : freshIn env (lambdas binders body) = true := heq_alt ▸ h
            exact freshIn_lambdas_with halts
              (caseOfCaseWalk_fresh body _ _ ((freshIn_lambdas binders body env).mp halts).2)
          · exact caseOfCaseWalk_fresh alternative Γ env h
  termination_by alternative => (exprSize alternative, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left
         have := (stripLams_size _ _ _ _ hstrip).2
         omega)
      | exact Prod.Lex.right _ (by omega)
end

end FreshHelpers

/-! ## Soundness under `SemVariant` -/

section Soundness

variable [sv : Moist.CEK.SemVariant]

theorem obsRefines_caseScrutinee_bind_unused :
    ∀ (names : List VarId) (fields : List CekValue) {env : List VarId}
      {ρ : CekEnv} {π : Stack} {outer : List Expr} {touter touter' : List Term} {w : CekValue},
      fields.length = names.length → (∀ y ∈ names, (freeVarsList outer).contains y = false) →
      MIR.lowerTotalExprList env outer = some touter →
      MIR.lowerTotalExprList (names.reverse ++ env) outer = some touter' →
      EnvWellFormed env.length ρ → env.length ≤ ρ.length → ValueListWellFormed fields →
      StackWellFormed π → ValueWellFormed w →
      ObsRefines (.ret (.caseScrutinee touter ρ :: π) w)
        (.ret (.caseScrutinee touter' (extendAll ρ fields) :: π) w)
  | [], [], env, ρ, π, outer, touter, touter', w, _, _, ht, ht', _, _, _, _, _ => by
    simp only [List.reverse_nil, List.nil_append] at ht'
    rw [ht] at ht'; cases ht'
    exact obsRefines_refl _
  | y :: ys, f :: fs, env, ρ, π, outer, touter, touter', w, hlen, hfree, ht, ht',
      henv, hlenv, .cons hf hfs, hπ, hw => by
    have hy := freeVars_mem_of_freeVarsList (hfree y (.head _))
    have hty : MIR.lowerTotalExprList (y :: env) outer =
        some (renameTermList (shiftRename 1) touter) := by
      rw [MIR.lowerTotalExprList_prepend_unused _ y outer hy, ht]; rfl
    have closedOuter := lowerTotalExprList_closedAtList ht
    have hbisim : ShiftBisimState (.ret (.caseScrutinee touter ρ :: π) w)
        (.ret (.caseScrutinee (renameTermList (shiftRename 1) touter) (ρ.extend f) :: π) w) :=
      .ret (shiftBisimValue_refl_id w hw)
        (.cons (.caseScrutinee (FundamentalRefines.is0preserving_shiftRename (by omega))
          (shiftBisimEnv_shift f henv) closedOuter) (shiftBisimStack_refl hπ))
    refine obsRefines_trans (obsRefines_of_shiftBisim hbisim).1 ?_
    simp only [extendAll]
    exact obsRefines_caseScrutinee_bind_unused ys fs (env := y :: env) (by simpa using hlen)
      (fun z hz => hfree z (.tail _ hz)) hty (by simpa using ht')
      (envWellFormed_extend env.length henv hlenv hf) (by simp [CekEnv.extend, CekEnv.length]; omega)
      hfs hπ hw
  | [], _ :: _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen

/-- Core telescope bridge: given `alt = lambdas binders body` with `fields.length = binders.length`
    and `binders` disjoint from `freeVarsList outerAlts`, running `talt` on `fields` followed by
    `.caseScrutinee touter ρ` refines running `lambdas binders (.Case body outerAlts)` on `fields`. -/
theorem caseOfCase_telescope_refines {env : List VarId} {ρ : CekEnv} {π : Stack}
    {binders : List VarId} {body : Expr} {outerAlts : List Expr}
    {fields : List CekValue} {talt tnew : Term} {touter : List Term}
    (hlen : fields.length = binders.length)
    (hfree : ∀ y ∈ binders, (freeVarsList outerAlts).contains y = false)
    (heqAlt : ∃ tb, lowerTotalExpr (binders.reverse ++ env) body = some tb ∧
      talt = lamsT binders.length tb ∧
      ∃ touter', MIR.lowerTotalExprList (binders.reverse ++ env) outerAlts = some touter' ∧
        tnew = lamsT binders.length (.Case tb touter'))
    (houter : MIR.lowerTotalExprList env outerAlts = some touter)
    (henv : EnvWellFormed env.length ρ) (hlenv : env.length ≤ ρ.length)
    (hfields : ValueListWellFormed fields) (hπ : StackWellFormed π) :
    ObsRefines (.compute (fields.map Frame.applyArg ++ .caseScrutinee touter ρ :: π) ρ talt)
      (.compute (fields.map Frame.applyArg ++ π) ρ tnew) := by
  obtain ⟨tb, htb, rfl, touter', htouter', rfl⟩ := heqAlt
  have hL : Reaches
      (.compute (fields.map Frame.applyArg ++ .caseScrutinee touter ρ :: π) ρ (lamsT binders.length tb))
      (.compute (.caseScrutinee touter ρ :: π) (extendAll ρ fields) tb) := by
    rw [← hlen]; exact reaches_telescope fields _ ρ tb
  have hR : Reaches
      (.compute (fields.map Frame.applyArg ++ π) ρ (lamsT binders.length (.Case tb touter')))
      (.compute (.caseScrutinee touter' (extendAll ρ fields) :: π) (extendAll ρ fields) tb) := by
    refine reaches_trans (s₂ := .compute π (extendAll ρ fields) (.Case tb touter')) ?_ ⟨1, rfl⟩
    rw [← hlen]; exact reaches_telescope fields π ρ (.Case tb touter')
  refine obsRefines_of_reaches hL hR ?_
  apply obsRefines_of_continuation
  intro w hw
  have henv' := envWellFormed_extendAll env.length fields henv hlenv hfields
  have hlen' : (env.length + fields.length) ≤ (extendAll ρ fields).length := by
    rw [extendAll_length]; omega
  have hclosed : closedAt (env.length + fields.length) tb = true := by
    have := MIR.lowerTotalExpr_closedAt htb
    simpa [List.length_append, List.length_reverse, ← hlen, Nat.add_comm] using this
  have hwwf := halts_wellFormed henv' hlen' hclosed hw
  exact obsRefines_caseScrutinee_bind_unused binders fields hlen hfree houter htouter'
    henv hlenv hfields hπ hwwf

theorem resolveConstOuterAlt_steps {env : List VarId} {ρ : CekEnv} {π : Stack}
    {outerAlts : List Expr} {alt : Expr} {j : Nat} {res : Expr}
    {talt tnew : Term} {touter : List Term}
    (hres : resolveConstOuterAlt outerAlts alt = some (j, res))
    (halt : lowerTotalExpr env alt = some talt)
    (hnew : lowerTotalExpr env res = some tnew)
    (houter : MIR.lowerTotalExprList env outerAlts = some touter) :
    ObsRefines (.compute (.caseScrutinee touter ρ :: π) ρ talt) (.compute π ρ tnew) := by
  obtain ⟨tres, htres, hget⟩ := resolveConstOuterAlt_lower hres houter
  rw [hnew] at htres; cases htres
  obtain ⟨tlen, _⟩ := lowerTotalExprList_index houter
  unfold resolveConstOuterAlt at hres
  split at hres
  · rename_i b
    cases b <;> dsimp only at hres <;> split at hres
    · rename_i hlen
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hres
      obtain ⟨r, _, rfl, _⟩ := hres
      simp only [Bool.false_eq_true, ↓reduceIte] at hget
      rw [lowerTotalExpr_lit] at halt; cases halt
      have hnot : ¬ (2 < touter.length) := by omega
      have h2 : steps 2 (.compute (.caseScrutinee touter ρ :: π) ρ (.Constant (.Bool false, .AtomicType .TypeBool))) =
          .compute π ρ tnew := by
        simp [steps, step, constToTagAndFields, hnot, hget]
      exact obsRefines_of_reaches (reaches_of_steps 2 h2) (reaches_refl _) (obsRefines_refl _)
    · cases hres
    · rename_i hlen
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hres
      obtain ⟨r, _, rfl, _⟩ := hres
      simp only [↓reduceIte] at hget
      rw [lowerTotalExpr_lit] at halt; cases halt
      have hnot : ¬ (2 < touter.length) := by omega
      have h2 : steps 2 (.compute (.caseScrutinee touter ρ :: π) ρ (.Constant (.Bool true, .AtomicType .TypeBool))) =
          .compute π ρ tnew := by
        simp [steps, step, constToTagAndFields, hnot, hget]
      exact obsRefines_of_reaches (reaches_of_steps 2 h2) (reaches_refl _) (obsRefines_refl _)
    · cases hres
  · split at hres
    · rename_i hlen
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hres
      obtain ⟨r, _, rfl, _⟩ := hres
      rw [lowerTotalExpr_lit] at halt; cases halt
      have hnot : ¬ (1 < touter.length) := by omega
      have h2 : steps 2 (.compute (.caseScrutinee touter ρ :: π) ρ (.Constant (.Unit, .AtomicType .TypeUnit))) =
          .compute π ρ tnew := by
        simp [steps, step, constToTagAndFields, hnot, hget]
      exact obsRefines_of_reaches (reaches_of_steps 2 h2) (reaches_refl _) (obsRefines_refl _)
    · cases hres
  · rename_i ty _
    split at hres
    · rename_i hlen
      simp only [beq_iff_eq] at hlen
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hres
      obtain ⟨r, _, rfl, _⟩ := hres
      rw [lowerTotalExpr_lit] at halt; cases halt
      have hnot : ¬ (2 < touter.length) := by omega
      have h2 : steps 2 (.compute (.caseScrutinee touter ρ :: π) ρ
            (.Constant (.ConstList ty [], .TypeOperator (.TypeList ty)))) =
          .compute π ρ tnew := by
        simp [steps, step, constToTagAndFields, hnot, hget]
      exact obsRefines_of_reaches (reaches_of_steps 2 h2) (reaches_refl _) (obsRefines_refl _)
    · cases hres
  · rename_i tag
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hres
    obtain ⟨r, _, rfl, _⟩ := hres
    rw [MIR.lowerTotalExpr_constr_of_list, MIR.lowerTotalExprList_nil] at halt
    simp only [Option.map_some, Option.some.injEq] at halt
    cases halt
    have h2 : steps 2 (.compute (.caseScrutinee touter ρ :: π) ρ (.Constr tag [])) =
        .compute π ρ tnew := by
      simp [steps, step, hget]
    exact obsRefines_of_reaches (reaches_of_steps 2 h2) (reaches_refl _) (obsRefines_refl _)
  · cases hres

/-- Soundness of `planAlt` on a matching tag and runtime scrutinee value `w`. -/
theorem planAlt_dispatch {Γ : List (VarId × Expr)} {s : Expr} {kind : ScrutineeKind}
    {outerAlts : List Expr} {tag : Nat} {alt : Expr} {action : AltAction}
    {env : List VarId} {ρ : CekEnv} {π : Stack} {ts talt tnew : Term} {touter : List Term}
    {w : CekValue} {fields : List CekValue}
    (hkind : classifyScrutinee Γ s = kind)
    (hp : planAlt Γ s kind outerAlts tag alt = some action)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (hfs : freshIn env s = true)
    (hts : lowerTotalExpr env s = some ts) (hw : Halts ρ ts w)
    (hcf : CaseFields w tag fields)
    (halt : lowerTotalExpr env alt = some talt)
    (hnew : lowerTotalExpr env (actionExpr outerAlts action) = some tnew)
    (houter : MIR.lowerTotalExprList env outerAlts = some touter)
    (henv : EnvWellFormed env.length ρ) (hlenv : env.length ≤ ρ.length)
    (hfields : ValueListWellFormed fields) (hπ : StackWellFormed π) :
    ObsRefines (.compute (fields.map Frame.applyArg ++ .caseScrutinee touter ρ :: π) ρ talt)
      (.compute (fields.map Frame.applyArg ++ π) ρ tnew) := by
  unfold planAlt at hp
  split at hp
  · rename_i herr
    have halterr : alt = .Error := by
      cases alt <;> cases herr
      rfl
    subst halterr
    cases hp
    rw [lowerTotalExpr_error] at halt
    simp only [actionExpr, lowerTotalExpr_error] at hnew
    cases halt; cases hnew
    exact obsRefines_of_steps 1 1 (obsRefines_refl _)
  · cases kind with
    | boolean =>
      have hb := classifyScrutinee_eq_boolean hkind
      obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ s hb hF hd hfs hts hw
      have hfl : fields.length = 0 := by
        rcases hcf with h | ⟨c, _, h, hc⟩
        · cases h
        · cases h; cases b <;> simp [constToTagAndFields] at hc <;> obtain ⟨_, _, rfl⟩ := hc <;> rfl
      have hnil : fields = [] := List.eq_nil_of_length_eq_zero hfl
      subst hnil
      dsimp only at hp
      cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr =>
        rw [hres] at hp; cases hp
        exact resolveConstOuterAlt_steps hres halt hnew houter
      | none =>
        rw [hres] at hp; cases hp
        simp only [actionExpr, lambdas] at hnew
        rw [MIR.lowerTotalExpr_case_of_list, halt, houter] at hnew
        cases hnew
        exact obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl) (obsRefines_refl _)
    | integer =>
      have hint := classifyScrutinee_eq_integer hkind
      obtain ⟨n, rfl⟩ := knownInteger_sound PF_produces 64 Γ s hint hF hd hts hw
      have hfl : fields.length = 0 := by
        rcases hcf with h | ⟨c, _, h, hc⟩
        · cases h
        · cases h; simp [constToTagAndFields] at hc
          obtain ⟨_, _, _, rfl⟩ := hc; rfl
      have hnil : fields = [] := List.eq_nil_of_length_eq_zero hfl
      subst hnil
      dsimp only at hp
      cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr =>
        rw [hres] at hp; cases hp
        exact resolveConstOuterAlt_steps hres halt hnew houter
      | none =>
        rw [hres] at hp; cases hp
        simp only [actionExpr, lambdas] at hnew
        rw [MIR.lowerTotalExpr_case_of_list, halt, houter] at hnew
        cases hnew
        exact obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl) (obsRefines_refl _)
    | list =>
      have hlist := classifyScrutinee_eq_list hkind
      have hlv := knownList_sound PF_produces 64 Γ s hlist hF hd hts hw
      obtain ⟨c, numCtors, rfl, hc⟩ : ∃ c numCtors, w = .VCon c ∧
          constToTagAndFields c = some (tag, numCtors, fields) := by
        rcases hcf with rfl | hcon
        · simp [ListShape.ListValue] at hlv
        · exact hcon
      have hfl : fields.length = (if tag == 0 then 2 else 0) := by
        cases c <;> simp [ListShape.ListValue] at hlv <;>
          simp [constToTagAndFields] at hc
        all_goals
          rename_i l
          cases l <;> simp at hc <;> obtain ⟨rfl, rfl, rfl⟩ := hc <;> rfl
      dsimp only at hp
      by_cases htag : tag = 0
      · simp only [htag, beq_self_eq_true, ↓reduceIte] at hp hfl
        split at hp
        · rename_i binders body hstrip
          split at hp
          · rename_i hcond
            cases hp
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
            obtain ⟨rfl, hblen⟩ := stripLams_spec _ _ _ _ hstrip
            obtain ⟨tb, htb, rfl⟩ := lower_lambdas halt
            simp only [actionExpr] at hnew
            rw [lowerTotalExpr_lambdas, MIR.lowerTotalExpr_case_of_list, htb] at hnew
            cases htouter' : MIR.lowerTotalExprList (binders.reverse ++ env) outerAlts with
            | none => rw [htouter'] at hnew; cases hnew
            | some touter' =>
              rw [htouter'] at hnew; cases hnew
              exact caseOfCase_telescope_refines (by omega) hcond.1
                ⟨tb, htb, rfl, touter', htouter', rfl⟩ houter henv hlenv hfields hπ
          · cases hp
        · cases hp
      · have htag_beq : (tag == 0) = false := beq_false_of_ne htag
        simp only [htag_beq, Bool.false_eq_true, ↓reduceIte] at hp hfl
        have hnil : fields = [] := List.eq_nil_of_length_eq_zero hfl
        subst hnil
        cases hres : resolveConstOuterAlt outerAlts alt with
        | some pr =>
          rw [hres] at hp; cases hp
          exact resolveConstOuterAlt_steps hres halt hnew houter
        | none =>
          rw [hres] at hp; cases hp
          simp only [actionExpr, lambdas] at hnew
          rw [MIR.lowerTotalExpr_case_of_list, halt, houter] at hnew
          cases hnew
          exact obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl) (obsRefines_refl _)
    | pair =>
      dsimp only at hp
      split at hp
      · rename_i binders body hstrip
        split at hp
        · rename_i hcond
          cases hp
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
          have hpair := classifyScrutinee_eq_pair hkind
          obtain ⟨i, fs, rfl⟩ := constructorPair_sound PF_produces 64 Γ s hpair hF hd hts hw
          have hfl : fields.length = 2 := by
            rcases hcf with h | ⟨c, numCtors, h, hc⟩
            · cases h
            · cases h; simp [constToTagAndFields] at hc
              obtain ⟨_, _, rfl⟩ := hc; rfl
          obtain ⟨rfl, hblen⟩ := stripLams_spec _ _ _ _ hstrip
          obtain ⟨tb, htb, rfl⟩ := lower_lambdas halt
          simp only [actionExpr] at hnew
          rw [lowerTotalExpr_lambdas, MIR.lowerTotalExpr_case_of_list, htb] at hnew
          cases htouter' : MIR.lowerTotalExprList (binders.reverse ++ env) outerAlts with
          | none => rw [htouter'] at hnew; cases hnew
          | some touter' =>
            rw [htouter'] at hnew; cases hnew
            exact caseOfCase_telescope_refines (by omega) hcond.1
              ⟨tb, htb, rfl, touter', htouter', rfl⟩ houter henv hlenv hfields hπ
        · cases hp
      · cases hp
    | shape sh =>
      have hsh_eq := classifyScrutinee_eq_shape hkind
      subst hsh_eq
      have hshape := shapeOf_sound PF_hP PF_push recordFuel recordDepth Γ s hF hd hfs hts hw
      dsimp only at hp
      cases hat : (shapeOf recordFuel recordDepth Γ s).atTag tag <;> rw [hat] at hp
      · cases hp
      · exfalso
        rcases hcf with rfl | ⟨c, numCtors, rfl, _⟩
        · rcases atTag_constr _ hshape with hu | ⟨_, hs', _⟩
          · rw [hu] at hat; cases hat
          · rw [hs'] at hat; cases hat
        · rw [atTag_other _ hshape (fun _ _ h => by cases h) tag] at hat; cases hat
      · rename_i shapes
        have hfl : fields.length = shapes.length := by
          rcases hcf with rfl | ⟨c, numCtors, rfl, _⟩
          · rcases atTag_constr _ hshape with hu | ⟨shapes', hs', hf⟩
            · rw [hu] at hat; cases hat
            · rw [hs'] at hat; cases hat
              exact (fieldsHold_length hf).symm
          · rw [atTag_other _ hshape (fun _ _ h => by cases h) tag] at hat; cases hat
        dsimp only at hp
        by_cases hempty : shapes.isEmpty = true
        · simp only [hempty, ↓reduceIte] at hp
          have hnil : fields = [] := by
            have h0 : shapes.length = 0 := List.isEmpty_iff_length_eq_zero.mp hempty
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hnil
          cases hres : resolveConstOuterAlt outerAlts alt with
          | some pr =>
            rw [hres] at hp; cases hp
            exact resolveConstOuterAlt_steps hres halt hnew houter
          | none =>
            rw [hres] at hp; cases hp
            simp only [actionExpr, lambdas] at hnew
            rw [MIR.lowerTotalExpr_case_of_list, halt, houter] at hnew
            cases hnew
            exact obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl) (obsRefines_refl _)
        · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hp
          split at hp
          · rename_i binders body hstrip
            split at hp
            · rename_i hcond
              cases hp
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
              obtain ⟨rfl, hblen⟩ := stripLams_spec _ _ _ _ hstrip
              obtain ⟨tb, htb, rfl⟩ := lower_lambdas halt
              simp only [actionExpr] at hnew
              rw [lowerTotalExpr_lambdas, MIR.lowerTotalExpr_case_of_list, htb] at hnew
              cases htouter' : MIR.lowerTotalExprList (binders.reverse ++ env) outerAlts with
              | none => rw [htouter'] at hnew; cases hnew
              | some touter' =>
                rw [htouter'] at hnew; cases hnew
                exact caseOfCase_telescope_refines (by omega) hcond.1
                  ⟨tb, htb, rfl, touter', htouter', rfl⟩ houter henv hlenv hfields hπ
            · cases hp
          · cases hp

/-- Single-step Case-of-Case rewrite soundness under `FactRel`. -/
theorem caseOfCase_step_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s : Expr} {innerAlts outerAlts : List Expr} {actions : List AltAction}
    (hplan : tryPlanCaseOfCase Γ s innerAlts outerAlts = some actions) :
    FactRel G PF Γ (.Case (.Case s innerAlts) outerAlts)
      (.Case s (actions.map (actionExpr outerAlts))) := by
  have hpa := tryPlanCaseOfCase_some hplan
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfs, hfinner⟩, hfouter⟩ := hfresh
  obtain ⟨tc, touter, htc, houter, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts, tinner, hts, htinner, rfl⟩ := lowerTotalExpr_case_some htc
  obtain ⟨tnewInner, htnewInner⟩ := planAlts_lower houter hpa htinner
  refine ⟨.Case ts tnewInner, by rw [MIR.lowerTotalExpr_case_of_list, hts, htnewInner]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_steps 2 1 ?_
  apply obsRefines_of_continuation
  intro w hw
  have hwwf := halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt hts) hw
  have hlen_tinner : tnewInner.length = tinner.length := by
    obtain ⟨l₁, _⟩ := lowerTotalExprList_index htinner
    obtain ⟨l₂, _⟩ := lowerTotalExprList_index htnewInner
    have l₃ := planAlts_length hpa
    rw [l₁, l₂, List.length_map, l₃]
  have dispatch : ∀ (tag : Nat) (fields : List CekValue),
      CaseFields w tag fields → ValueListWellFormed fields →
      ObsRefines
        (match tinner[tag]? with
          | some alt => State.compute (fields.map Frame.applyArg ++ .caseScrutinee touter ρ :: π) ρ alt
          | none => .error)
        (match tnewInner[tag]? with
          | some alt => State.compute (fields.map Frame.applyArg ++ π) ρ alt
          | none => .error) := by
    intro tag fields hcf hfields
    cases hti : tinner[tag]? with
    | none =>
      have hni : tnewInner[tag]? = none := by
        rw [List.getElem?_eq_none_iff] at hti ⊢; omega
      rw [hni]
      exact obsRefines_refl _
    | some talt =>
      obtain ⟨tnewAlt, htni⟩ : ∃ tnewAlt, tnewInner[tag]? = some tnewAlt := by
        cases h : tnewInner[tag]? with
        | some x => exact ⟨x, rfl⟩
        | none =>
          rw [List.getElem?_eq_none_iff] at h
          have := (List.getElem?_eq_some_iff.mp hti).1; omega
      rw [htni]
      obtain ⟨lt₁, hidx₁⟩ := lowerTotalExprList_index htinner
      obtain ⟨lt₂, hidx₂⟩ := lowerTotalExprList_index htnewInner
      obtain ⟨alt, halt_get⟩ : ∃ alt, innerAlts[tag]? = some alt := by
        cases h : innerAlts[tag]? with
        | some x => exact ⟨x, rfl⟩
        | none => rw [List.getElem?_eq_none_iff] at h; have := (List.getElem?_eq_some_iff.mp hti).1; omega
      obtain ⟨action, hact_get⟩ : ∃ action, actions[tag]? = some action := by
        cases h : actions[tag]? with
        | some x => exact ⟨x, rfl⟩
        | none =>
          rw [List.getElem?_eq_none_iff] at h
          have := (List.getElem?_eq_some_iff.mp htni).1
          rw [List.length_map] at lt₂; omega
      have hnew_get : (actions.map (actionExpr outerAlts))[tag]? = some (actionExpr outerAlts action) := by
        rw [List.getElem?_map, hact_get]; rfl
      have hp_tag := planAlts_getElem? hpa tag alt action halt_get hact_get
      rw [Nat.zero_add] at hp_tag
      exact planAlt_dispatch rfl hp_tag hF hd hfs hts hw hcf
        (hidx₁ tag alt talt halt_get hti) (hidx₂ tag _ tnewAlt hnew_get htni)
        houter henv hlen hfields hπ
  apply obsRefines_of_step
  cases w with
  | VConstr tag fields =>
    cases hwwf with
    | vconstr _ hfields => exact dispatch tag fields (.inl rfl) hfields
  | VCon c =>
    simp only [step]
    cases hc : constToTagAndFields c with
    | none => exact obsRefines_refl _
    | some r =>
      obtain ⟨tag, numCtors, fields⟩ := r
      simp only [hlen_tinner]
      split
      · exact obsRefines_refl _
      · have hvcon := constToTagAndFields_fields_vcon c
        rw [hc] at hvcon
        exact dispatch tag fields (.inr ⟨c, numCtors, rfl, hc⟩) (valueListWellFormed_map_vcon hvcon)
  | VLam _ _ | VDelay _ _ | VBuiltin _ _ _ => exact obsRefines_refl _

/-! ## Multi-level pushing (`pushOuterCase`) -/

theorem FactRel.lambdas {G : VarId → Prop} {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} :
    ∀ (binders : List VarId) {b b' : Expr}, (∀ x ∈ binders, G x) → FactRel G P Γ b b' →
      FactRel G P Γ (lambdas binders b) (lambdas binders b')
  | [], _, _, _, h => h
  | x :: xs, b, b', hG, h => by
    rw [Advanced.lambdas, Advanced.lambdas]
    exact (FactRel.lambdas xs (fun y hy => hG y (.tail _ hy)) h).lam (hG x (.head _))

theorem pushOuterCase_alts_rel {fuel : Nat} {Γ : List (VarId × Expr)} {s : Expr}
    {outerAlts : List Expr}
    (ih : ∀ Γ' body, FactRel (fun _ => True) PF Γ' (.Case body outerAlts) (pushOuterCase fuel Γ' body outerAlts)) :
    ∀ {base : Nat} {acts : List AltAction},
      (∀ (j : Nat) (a : AltAction), acts[j]? = some a → actionFactsOk Γ s (base + j) a) →
      AltsRel (fun _ => True) PF Γ s base
        (acts.map (actionExpr outerAlts))
        (acts.map fun a => match a with
          | .error => .Error
          | .keep alt => alt
          | .resolve _ res => res
          | .push binders body Γ' => lambdas binders (pushOuterCase fuel Γ' body outerAlts))
  | _, [], _ => trivial
  | base, a :: rest, h => by
    have hrest := pushOuterCase_alts_rel ih (base := base + 1) (acts := rest) fun j b hj => by
      have := h (j + 1) b (by simpa using hj)
      rwa [show base + 1 + j = base + (j + 1) by omega]
    refine ⟨?_, hrest⟩
    have h0 := h 0 a rfl
    cases a with
    | error => exact .inl (FactRel.refl _ _ _ _)
    | keep alt => exact .inl (FactRel.refl _ _ _ _)
    | resolve idx res => exact .inl (FactRel.refl _ _ _ _)
    | push binders body Γ' =>
      rcases h0 with hΓ' | ⟨shapes, hat, hblen, hΓ'⟩
      · rw [hΓ']
        exact .inl (FactRel.lambdas binders (fun _ _ => trivial) (ih Γ body))
      · rw [hΓ']
        right
        exact ⟨shapes, binders, .Case body outerAlts,
          pushOuterCase fuel (alternativeFacts s (base + 0) binders ++ Γ) body outerAlts,
          by simpa using hat, hblen, rfl, rfl, fun _ _ => trivial, by simpa using ih _ body⟩

theorem pushOuterCase_factRel :
    ∀ (fuel : Nat) (Γ : List (VarId × Expr)) (expr : Expr) (outerAlts : List Expr),
      FactRel (fun _ => True) PF Γ (.Case expr outerAlts) (pushOuterCase fuel Γ expr outerAlts)
  | 0, Γ, expr, outerAlts => by simpa [pushOuterCase] using FactRel.refl _ _ _ _
  | fuel + 1, Γ, expr, outerAlts => by
    cases expr with
    | Case s innerAlts =>
      dsimp only [pushOuterCase]
      cases hplan : tryPlanCaseOfCase Γ s innerAlts outerAlts with
      | none => exact FactRel.refl _ _ _ _
      | some actions =>
        have hpa := tryPlanCaseOfCase_some hplan
        have hstep := caseOfCase_step_factRel (G := fun _ => True) hplan
        have hfresh : ∀ env, (∀ y ∈ env, True) →
            freshIn env (.Case (.Case s innerAlts) outerAlts) = true →
            freshIn env (.Case s (actions.map (actionExpr outerAlts))) = true := by
          intro env _ hf
          simp only [freshIn, Bool.and_eq_true] at hf ⊢
          exact ⟨hf.1.1, planAlts_fresh hf.2 hpa hf.1.2⟩
        refine hstep.trans ?_ hfresh
        refine FactRel.case_alternatives PF_hP PF_push (FactRel.refl _ _ _ s) ?_
        refine pushOuterCase_alts_rel (fun Γ' body => pushOuterCase_factRel fuel Γ' body outerAlts) ?_
        intro j a hj
        obtain ⟨alt, halt⟩ : ∃ alt, innerAlts[j]? = some alt := by
          cases h : innerAlts[j]? with
          | some alt => exact ⟨alt, rfl⟩
          | none =>
            rw [List.getElem?_eq_none_iff] at h
            have := (List.getElem?_eq_some_iff.mp hj).1
            rw [planAlts_length hpa] at this; omega
        have hp := planAlts_getElem? hpa j alt a halt hj
        rw [Nat.zero_add] at hp
        simp only [Nat.zero_add]
        exact planAlt_facts_spec rfl hp
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Let _ _ => exact FactRel.refl _ _ _ _

/-! ## Walk soundness -/

theorem caseOfCaseBinds_factRel_aux (body : Expr)
    (hb : ∀ Γ' : List (VarId × Expr), FactRel (fun _ => True) PF Γ' body (caseOfCaseWalk Γ' body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ' : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ' b.2.1 (caseOfCaseWalk Γ' b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (caseOfCaseBinds Γ bindings).1
            (caseOfCaseWalk (caseOfCaseBinds Γ bindings).2 body))
  | [], _, Γ => by
    rw [caseOfCaseBinds.eq_1]
    exact ((hb Γ).congr_left
      (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (binder, rhs, erased) :: rest, hr, Γ => by
    rw [caseOfCaseBinds.eq_2]
    simp only []
    have ih := caseOfCaseBinds_factRel_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((binder, caseOfCaseWalk Γ rhs) :: Γ)
    have hkeep := FactRel.let_single (er := erased) (caseOfCaseWalk Γ rhs) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, caseOfCaseWalk_fresh rhs Γ env hfr⟩)
    exact (hkeep.congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

set_option linter.unusedVariables false in
mutual
  theorem caseOfCaseWalk_factRel :
      ∀ (expr : Expr) (Γ : List (VarId × Expr)),
        FactRel (fun _ => True) PF Γ expr (caseOfCaseWalk Γ expr)
    | .Var _, _ => by rw [caseOfCaseWalk.eq_1]; exact FactRel.refl _ _ _ _
    | .Lit _, _ => by rw [caseOfCaseWalk.eq_2]; exact FactRel.refl _ _ _ _
    | .Builtin _, _ => by rw [caseOfCaseWalk.eq_3]; exact FactRel.refl _ _ _ _
    | .Error, _ => by rw [caseOfCaseWalk.eq_4]; exact FactRel.refl _ _ _ _
    | .Lam binder body, Γ => by
      rw [caseOfCaseWalk.eq_5]
      exact (caseOfCaseWalk_factRel body Γ).lam trivial
    | .Fix binder body, Γ => by
      rw [caseOfCaseWalk.eq_6]
      cases body with
      | Lam x inner =>
        rw [caseOfCaseWalk.eq_5]
        exact (caseOfCaseWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
      | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ =>
        intro env t _ _ _ _ _ hlow
        rw [MIR.lowerTotalExpr_fix_nonlam_none env binder _ (by intros; simp)] at hlow
        cases hlow
    | .App f a, Γ => by
      rw [caseOfCaseWalk.eq_7]
      exact (caseOfCaseWalk_factRel f Γ).app (caseOfCaseWalk_factRel a Γ)
    | .Force body, Γ => by
      rw [caseOfCaseWalk.eq_8]
      exact (caseOfCaseWalk_factRel body Γ).force
    | .Delay body, Γ => by
      rw [caseOfCaseWalk.eq_9]
      exact (caseOfCaseWalk_factRel body Γ).delay
    | .Constr tag fields, Γ => by
      rw [caseOfCaseWalk.eq_10]
      exact FactRel.constr (listRel_attach_map fields _ fun c _ => caseOfCaseWalk_factRel c Γ)
    | .Let bindings body, Γ => by
      rw [caseOfCaseWalk.eq_11]
      exact caseOfCaseBinds_factRel_aux body (fun Γ' => caseOfCaseWalk_factRel body Γ')
        bindings (fun b hb Γ' => caseOfCaseWalk_factRel b.2.1 Γ') Γ
    | .Case scrutinee alternatives, Γ => by
      rw [caseOfCaseWalk.eq_12]
      have hs := caseOfCaseWalk_factRel scrutinee Γ
      have halts := caseOfCaseAlts_rel alternatives Γ scrutinee
        (shapeOf recordFuel recordDepth Γ scrutinee) rfl 0
      refine (FactRel.case_alternatives PF_hP PF_push hs halts).trans
        (pushOuterCase_factRel 32 Γ _ _) ?_
      intro env _ hf
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨caseOfCaseWalk_fresh scrutinee Γ env hf.1,
        caseOfCaseAlts_fresh alternatives Γ scrutinee (shapeOf recordFuel recordDepth Γ scrutinee) 0 env hf.2⟩
  termination_by expr => (exprSize expr, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (apply Prod.Lex.left; have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem caseOfCaseAlts_rel :
      ∀ (alternatives : List Expr) (Γ : List (VarId × Expr)) (scrutinee : Expr)
        (shape : Shape), shape = shapeOf recordFuel recordDepth Γ scrutinee → ∀ (tag : Nat),
        AltsRel (fun _ => True) PF Γ scrutinee tag alternatives
          (caseOfCaseAlts Γ scrutinee shape tag alternatives)
    | [], _, _, _, _, _ => by rw [caseOfCaseAlts.eq_1]; trivial
    | alt :: rest, Γ, scrutinee, shape, hshape, tag => by
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      rw [caseOfCaseAlts.eq_2]
      exact ⟨caseOfCaseAlt_rel alt Γ scrutinee shape hshape tag,
        caseOfCaseAlts_rel rest Γ scrutinee shape hshape (tag + 1)⟩
  termination_by alternatives => (exprSizeList alternatives, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem caseOfCaseAlt_rel :
      ∀ (alternative : Expr) (Γ : List (VarId × Expr)) (scrutinee : Expr)
        (shape : Shape), shape = shapeOf recordFuel recordDepth Γ scrutinee → ∀ (tag : Nat),
        AltRel (fun _ => True) PF Γ scrutinee tag alternative
          (caseOfCaseAlt Γ scrutinee shape tag alternative)
    | alternative, Γ, scrutinee, shape, hshape, tag => by
      rw [caseOfCaseAlt.eq_1]
      cases hat : shape.atTag tag with
      | unknown => exact .inl (caseOfCaseWalk_factRel alternative Γ)
      | unreachable => exact .inl (caseOfCaseWalk_factRel alternative Γ)
      | fields shapes =>
        dsimp only
        cases hstrip : stripLams shapes.length alternative with
        | none => exact .inl (caseOfCaseWalk_factRel alternative Γ)
        | some pr =>
          rcases pr with ⟨binders, body⟩
          dsimp only
          split
          · rename_i hpos
            right
            have ⟨heq_alt, hblen⟩ := stripLams_spec _ _ _ _ hstrip
            exact ⟨shapes, binders, body, caseOfCaseWalk (alternativeFacts scrutinee tag binders ++ Γ) body,
              hshape ▸ hat, hblen, heq_alt, rfl, fun _ _ => trivial, caseOfCaseWalk_factRel body _⟩
          · exact .inl (caseOfCaseWalk_factRel alternative Γ)
  termination_by alternative => (exprSize alternative, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left
         have := (stripLams_size _ _ _ _ hstrip).2
         omega)
      | exact Prod.Lex.right _ (by omega)
end

end Soundness

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts

/-- **Pass 10 (`caseOfCase`) refines its input under every `SemVariant`.** -/
theorem caseOfCase_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    MIRCtxRefines e (caseOfCase e) := by
  unfold caseOfCase
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (caseOfCaseWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
