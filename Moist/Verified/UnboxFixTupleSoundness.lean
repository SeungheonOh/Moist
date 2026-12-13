import Moist.MIR.Optimize.Advanced.UnboxFixTuple
import Moist.Verified.UnboxFixTuple.Semantics
import Moist.Verified.AdvancedTraversal
import Moist.Verified.StaticArgumentsSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Recursive Tuple-Unboxing (`unboxFixTuple`)

Verifies `unboxFixTuple_refines` for every `SemVariant`, reducing the three
tuple-unboxing rewrites (3-arg nested pair, 2-arg continuation, 2-arg direct)
to `UnboxFixTuple.openRefines_unbox2` and `UnboxFixTuple.openRefines_unbox3`.
-/

namespace Moist.Verified.MIR

open Moist.CEK
open Moist.Plutus.Term
open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.UnboxFixTuple
open Moist.Verified (closedAt closedAtList)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual
open Moist.Verified.Contextual.SoundnessRefines
open Moist.Verified.UnboxFixTuple

namespace UnboxFixTupleSound

private theorem not_bne {a b : VarId} (h : (a != b) = true) : (a == b) = false := by
  simp only [bne, Bool.not_eq_true'] at h; exact h

private theorem beq_symm_false {a b : VarId} (h : (a == b) = false) : (b == a) = false := by
  rw [VarId.beq_false_iff] at h ⊢
  cases h with
  | inl h => exact Or.inl h.symm
  | inr h => exact Or.inr h.symm

private theorem beq_symm_true {a b : VarId} (h : (a == b) = true) : (b == a) = true := by
  rw [VarId.beq_true_iff] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩

private theorem beq_trans_false_left {a b c : VarId}
    (hab : (a == b) = false) (hcb : (c == b) = true) : (a == c) = false := by
  rw [VarId.beq_true_iff] at hcb
  rw [VarId.beq_false_iff] at hab ⊢
  cases hab with
  | inl h => exact Or.inl (fun ha => h (ha.trans hcb.1))
  | inr h => exact Or.inr (by omega)

private theorem beq_trans_false_right {a b c : VarId}
    (hab : (a == b) = false) (hca : (c == a) = true) : (c == b) = false := by
  rw [VarId.beq_true_iff] at hca
  rw [VarId.beq_false_iff] at hab ⊢
  cases hab with
  | inl h => exact Or.inl (fun hc => h (hca.1.symm.trans hc))
  | inr h => exact Or.inr (by omega)

private theorem any_beq_eq_of_beq {bs : List VarId} {u v : VarId} (huv : (u == v) = true) :
    bs.any (· == u) = bs.any (· == v) := by
  rw [VarId.beq_true_iff] at huv
  induction bs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.any_cons, ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [VarId.beq_true_iff, huv]

private theorem envLookupT_cons_ne {y x : VarId} {env : List VarId} (hne : (y == x) = false) :
    envLookupT (y :: env) x = (envLookupT env x).map (· + 1) := by
  unfold envLookupT
  rw [envLookupT.go]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact envLookupT.go_shift x env 0 1

private theorem envLookupT_cons_eq {y x : VarId} {env : List VarId} (heq : (y == x) = true) :
    envLookupT (y :: env) x = some 0 := by
  unfold envLookupT envLookupT.go; simp [heq]

private theorem any_false_of_lookup_none {bs : List VarId} {x : VarId}
    (h : envLookupT bs x = none) : bs.any (· == x) = false := by
  induction bs with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : (y == x) = true
    · rw [envLookupT_cons_eq hy] at h; contradiction
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      rw [envLookupT_cons_ne hyf] at h
      cases hys : envLookupT ys x with
      | some i => rw [hys] at h; simp at h
      | none => simp [List.any_cons, hyf, ih hys]

private theorem unused_cons {bs : List VarId} {y u : VarId} {b : Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.Lam y b)).contains u = false) :
    (y :: bs).any (· == u) = true ∨ (freeVars b).contains u = false := by
  rcases h with h | h
  · left; simp [List.any_cons, h]
  · rw [freeVars] at h
    cases VarSet.erase_not_contains_imp' _ y u h with
    | inl hb => exact Or.inr hb
    | inr hyu => exact Or.inl (by simp [List.any_cons, hyu])

private theorem unused_app {bs : List VarId} {u : VarId} {f a : Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.App f a)).contains u = false) :
    (bs.any (· == u) = true ∨ (freeVars f).contains u = false) ∧
    (bs.any (· == u) = true ∨ (freeVars a).contains u = false) := by
  rcases h with h | h
  · exact ⟨Or.inl h, Or.inl h⟩
  · rw [freeVars] at h
    have ⟨hf, ha⟩ := VarSet.union_not_contains' _ _ _ h
    exact ⟨Or.inr hf, Or.inr ha⟩

private theorem unused_force {bs : List VarId} {u : VarId} {t : Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.Force t)).contains u = false) :
    bs.any (· == u) = true ∨ (freeVars t).contains u = false := by
  rcases h with h | h
  · exact Or.inl h
  · rw [freeVars] at h; exact Or.inr h

private theorem unused_delay {bs : List VarId} {u : VarId} {t : Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.Delay t)).contains u = false) :
    bs.any (· == u) = true ∨ (freeVars t).contains u = false := by
  rcases h with h | h
  · exact Or.inl h
  · rw [freeVars] at h; exact Or.inr h

private theorem unused_constr {bs : List VarId} {u : VarId} {tag : Nat} {es : List Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.Constr tag es)).contains u = false) :
    bs.any (· == u) = true ∨ (freeVarsList es).contains u = false := by
  rcases h with h | h
  · exact Or.inl h
  · rw [freeVars] at h; exact Or.inr h

private theorem unused_case {bs : List VarId} {u : VarId} {s : Expr} {alts : List Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.Case s alts)).contains u = false) :
    (bs.any (· == u) = true ∨ (freeVars s).contains u = false) ∧
    (bs.any (· == u) = true ∨ (freeVarsList alts).contains u = false) := by
  rcases h with h | h
  · exact ⟨Or.inl h, Or.inl h⟩
  · rw [freeVars] at h
    have ⟨hs, ha⟩ := VarSet.union_not_contains' _ _ _ h
    exact ⟨Or.inr hs, Or.inr ha⟩

private theorem unused_list_cons {bs : List VarId} {u : VarId} {e : Expr} {es : List Expr}
    (h : bs.any (· == u) = true ∨ (freeVarsList (e :: es)).contains u = false) :
    (bs.any (· == u) = true ∨ (freeVars e).contains u = false) ∧
    (bs.any (· == u) = true ∨ (freeVarsList es).contains u = false) := by
  rcases h with h | h
  · exact ⟨Or.inl h, Or.inl h⟩
  · rw [freeVarsList] at h
    have ⟨he, hes⟩ := VarSet.union_not_contains' _ _ _ h
    exact ⟨Or.inr he, Or.inr hes⟩

private theorem unused_let_cons {bs : List VarId} {x u : VarId} {rhs : Expr} {er : Bool}
    {rest : List (VarId × Expr × Bool)} {body : Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.Let ((x, rhs, er) :: rest) body)).contains u = false) :
    (bs.any (· == u) = true ∨ (freeVars rhs).contains u = false) ∧
    ((x :: bs).any (· == u) = true ∨ (freeVars (.Let rest body)).contains u = false) := by
  rcases h with h | h
  · exact ⟨Or.inl h, Or.inl (by simp [List.any_cons, h])⟩
  · rw [freeVars, freeVarsLet] at h
    have ⟨hrhs, hrest⟩ := VarSet.union_not_contains' _ _ _ h
    refine ⟨Or.inr hrhs, ?_⟩
    cases VarSet.erase_not_contains_imp' _ x u hrest with
    | inl hb => exact Or.inr (by rw [freeVars]; exact hb)
    | inr hxu => exact Or.inl (by simp [List.any_cons, hxu])

private theorem unused_let_nil {bs : List VarId} {u : VarId} {body : Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.Let [] body)).contains u = false) :
    bs.any (· == u) = true ∨ (freeVars body).contains u = false := by
  rcases h with h | h
  · exact Or.inl h
  · rw [freeVars, freeVarsLet] at h; exact Or.inr h

private theorem unused_fix_lam {bs : List VarId} {y z s u : VarId} {e : Expr}
    (h : bs.any (· == u) = true ∨ (freeVars (.Fix z (.Lam y e))).contains u = false) :
    (y :: z :: s :: bs).any (· == u) = true ∨ (freeVars e).contains u = false := by
  rcases h with h | h
  · left; simp [List.any_cons, h]
  · rw [freeVars, freeVars] at h
    rcases erase_erase_decompose _ y z u h with hb | hyu | hzu
    · exact Or.inr hb
    · left; simp [List.any_cons, hyu]
    · left; simp [List.any_cons, hzu]

private theorem ne_of_unused_var {bs : List VarId} {v u : VarId}
    (hno : bs.any (· == v) = false)
    (hu : bs.any (· == u) = true ∨ (freeVars (.Var v)).contains u = false) :
    (u == v) = false := by
  rcases hu with h | h
  · by_cases huv : (u == v) = true
    · rw [any_beq_eq_of_beq huv, hno] at h
      exact absurd h Bool.false_ne_true
    · exact Bool.eq_false_iff.mpr huv
  · rw [freeVars, VarSet.singleton_contains'] at h
    exact beq_symm_false h

private theorem notBound_app_parts {f a : Expr} {t : VarId}
    (h : notBound t (.App f a) = true) : notBound t f = true ∧ notBound t a = true := by
  simp only [notBound, Bool.and_eq_true] at h; exact h

private theorem rel2_wrap {cont : Bool} {e d : Nat} {B₁ B₂ : Term}
    (h : Rel2 cont e (d + 3) B₁ B₂) :
    Rel2 cont e d (fixLamWrapUplc B₁) (fixLamWrapUplc B₂) :=
  .apply (.lam (.apply (.varLow (by omega)) (.varLow (by omega))))
    (.lam (.apply (.lam (.lam h)) (.lam (.apply (.apply (.varLow (by omega)) (.varLow (by omega))) (.varLow (by omega))))))

private theorem rel3_wrap {e d : Nat} {B₁ B₂ : Term}
    (h : Rel3 e (d + 3) B₁ B₂) :
    Rel3 e d (fixLamWrapUplc B₁) (fixLamWrapUplc B₂) :=
  .apply (.lam (.apply (.varLow (by omega)) (.varLow (by omega))))
    (.lam (.apply (.lam (.lam h)) (.lam (.apply (.apply (.varLow (by omega)) (.varLow (by omega))) (.varLow (by omega))))))

private theorem app_not_pair_call {fn arg : Expr} {f handle : VarId}
    (hnot : ¬(∃ v e1 e2, fn = .Var v ∧ arg = .Constr 0 [e1, e2] ∧ (v == handle) = true)) :
    rewritePairCalls f handle (.App fn arg) =
      .App (rewritePairCalls f handle fn) (rewritePairCalls f handle arg) := by
  cases fn with
  | Var v =>
    cases arg with
    | Constr tag args =>
      cases tag with
      | zero =>
        rcases args with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩
        · simp [rewritePairCalls, rewritePairCallsList]
        · simp [rewritePairCalls, rewritePairCallsList]
        · by_cases hv : (v == handle) = true
          · exact absurd ⟨v, e1, e2, rfl, rfl, hv⟩ hnot
          · have hvf : (v == handle) = false := Bool.eq_false_iff.mpr hv
            simp [rewritePairCalls, rewritePairCallsList, hvf]
        · simp [rewritePairCalls, rewritePairCallsList]
      | succ _ => simp [rewritePairCalls]
    | _ => simp [rewritePairCalls]
  | _ => simp [rewritePairCalls]

private theorem onlyPairCalls_app_parts {fn arg : Expr} {handle : VarId}
    (h : onlyPairCalls handle (.App fn arg) = true)
    (hnot : ¬(∃ v e1 e2, fn = .Var v ∧ arg = .Constr 0 [e1, e2] ∧ (v == handle) = true)) :
    onlyPairCalls handle fn = true ∧ onlyPairCalls handle arg = true := by
  cases fn with
  | Var v =>
    unfold onlyPairCalls at h
    by_cases hv : (v == handle) = true
    · simp only [hv, ↓reduceIte] at h
      cases arg with
      | Constr tag args =>
        cases tag with
        | zero =>
          rcases args with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩
          · contradiction
          · contradiction
          · exact absurd ⟨v, e1, e2, rfl, rfl, hv⟩ hnot
          · contradiction
        | succ _ => contradiction
      | _ => contradiction
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      have hvf : (v == handle) = false := Bool.eq_false_iff.mpr hv
      exact ⟨by simp [onlyPairCalls, bne, hvf], h⟩
  | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ | Let _ _ =>
    simp only [onlyPairCalls, Bool.and_eq_true] at h ⊢; exact h

private theorem app_not_nested_pair_call {fn arg : Expr} {f handle : VarId}
    (hnot : ¬(∃ v e1 e2 e3, fn = .Var v ∧ arg = .Constr 0 [e1, .Constr 0 [e2, e3]] ∧ (v == handle) = true)) :
    rewriteNestedPairCalls f handle (.App fn arg) =
      .App (rewriteNestedPairCalls f handle fn) (rewriteNestedPairCalls f handle arg) := by
  cases fn with
  | Var v =>
    cases arg with
    | Constr tag args =>
      cases tag with
      | zero =>
        rcases args with _ | ⟨e1, _ | ⟨a2, _ | _⟩⟩
        · simp [rewriteNestedPairCalls, rewriteNestedPairCallsList]
        · simp [rewriteNestedPairCalls, rewriteNestedPairCallsList]
        · cases a2 with
          | Constr t2 as2 =>
            cases t2 with
            | zero =>
              rcases as2 with _ | ⟨e2, _ | ⟨e3, _ | _⟩⟩
              · simp [rewriteNestedPairCalls, rewriteNestedPairCallsList]
              · simp [rewriteNestedPairCalls, rewriteNestedPairCallsList]
              · by_cases hv : (v == handle) = true
                · exact absurd ⟨v, e1, e2, e3, rfl, rfl, hv⟩ hnot
                · have hvf : (v == handle) = false := Bool.eq_false_iff.mpr hv
                  simp [rewriteNestedPairCalls, rewriteNestedPairCallsList, hvf]
              · simp [rewriteNestedPairCalls, rewriteNestedPairCallsList]
            | succ _ => simp [rewriteNestedPairCalls, rewriteNestedPairCallsList]
          | _ => simp [rewriteNestedPairCalls, rewriteNestedPairCallsList]
        · simp [rewriteNestedPairCalls, rewriteNestedPairCallsList]
      | succ _ => simp [rewriteNestedPairCalls]
    | _ => simp [rewriteNestedPairCalls]
  | _ => simp [rewriteNestedPairCalls]

private theorem onlyNestedPairCalls_app_parts {fn arg : Expr} {handle : VarId}
    (h : onlyNestedPairCalls handle (.App fn arg) = true)
    (hnot : ¬(∃ v e1 e2 e3, fn = .Var v ∧ arg = .Constr 0 [e1, .Constr 0 [e2, e3]] ∧ (v == handle) = true)) :
    onlyNestedPairCalls handle fn = true ∧ onlyNestedPairCalls handle arg = true := by
  cases fn with
  | Var v =>
    unfold onlyNestedPairCalls at h
    by_cases hv : (v == handle) = true
    · simp only [hv, ↓reduceIte] at h
      cases arg with
      | Constr tag args =>
        cases tag with
        | zero =>
          rcases args with _ | ⟨e1, _ | ⟨a2, _ | _⟩⟩
          · simp only at h; contradiction
          · simp only at h; contradiction
          · cases a2 with
            | Constr t2 as2 =>
              cases t2 with
              | zero =>
                rcases as2 with _ | ⟨e2, _ | ⟨e3, _ | _⟩⟩
                · simp only at h; contradiction
                · simp only at h; contradiction
                · exact absurd ⟨v, e1, e2, e3, rfl, rfl, hv⟩ hnot
                · simp only at h; contradiction
              | succ _ => simp only at h; contradiction
            | _ => simp only at h; contradiction
          · simp only at h; contradiction
        | succ _ => simp only at h; contradiction
      | _ => simp only at h; contradiction
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      have hvf : (v == handle) = false := Bool.eq_false_iff.mpr hv
      exact ⟨by simp [onlyNestedPairCalls, bne, hvf], h⟩
  | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ | Let _ _ =>
    simp only [onlyNestedPairCalls, Bool.and_eq_true] at h ⊢; exact h

/-! ## Lowering relation for 2-arg unboxing -/

section Lower2

private theorem lower_var2 (cont : Bool) (r x2 x1 p f σ : VarId) (env bs : List VarId)
    (x : VarId) (idx1 : Nat)
    (hx1x2 : (x1 == x2) = false)
    (hx2r : (x2 == r) = false) (hx1r : (x1 == r) = false)
    (hx2f : (x2 == f) = false) (hx1f : (x1 == f) = false)
    (hx2p : (x2 == p) = false) (hx1p : (x1 == p) = false)
    (hx2σ : (x2 == σ) = false) (hx1σ : (x1 == σ) = false)
    (hxr : (x == (if cont then r else f)) = false)
    (hxp : bs.any (· == p) = true ∨ (freeVars (.Var x)).contains p = false)
    (hxf : cont = false ∨ bs.any (· == f) = true ∨ (freeVars (.Var x)).contains f = false)
    (hxσ : bs.any (· == σ) = true ∨ (freeVars (.Var x)).contains σ = false)
    (hlow : envLookupT (bs ++ ((if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env)) x =
      some idx1) :
    ∃ idx2, envLookupT (bs ++ ([x2, x1, f, σ] ++ env)) x = some idx2 ∧
      Rel2 cont env.length bs.length (.Var (idx1 + 1)) (.Var (idx2 + 1)) := by
  let suf1 := (if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env
  let suf2 := [x2, x1, f, σ] ++ env
  rw [StaticArguments.envLookupT_append] at hlow ⊢
  cases hbs : envLookupT bs x with
  | some i =>
    rw [hbs] at hlow; injection hlow with hidx1
    have hlt := envLookupT_bound bs x i hbs
    refine ⟨i, rfl, ?_⟩
    subst hidx1
    exact .varLow (by omega)
  | none =>
    rw [hbs] at hlow
    have hnone_any : bs.any (· == x) = false := any_false_of_lookup_none hbs
    have hpx : (p == x) = false := ne_of_unused_var hnone_any hxp
    have hσx : (σ == x) = false := ne_of_unused_var hnone_any hxσ
    by_cases hx2x : (x2 == x) = true
    · have hx1x : (x1 == x) = false := beq_trans_false_left hx1x2 (beq_symm_true hx2x)
      have hrx : (r == x) = false := beq_trans_false_left (beq_symm_false hx2r) (beq_symm_true hx2x)
      have hsuf2 : envLookupT suf2 x = some 0 := envLookupT_cons_eq hx2x
      cases cont <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlow ⊢
      · have hsuf1 : envLookupT ([x2, x1, p, f, σ] ++ env) x = some 0 := envLookupT_cons_eq hx2x
        rw [hsuf1] at hlow; injection hlow with hidx1; subst hidx1
        rw [hsuf2]; refine ⟨0 + bs.length, rfl, ?_⟩
        simpa [src2X2Idx] using (Rel2.varX2 (cont := false) (e := env.length) (d := bs.length))
      · have hsuf1 : envLookupT ([r, x2, x1, p, f, σ] ++ env) x = some 1 := by
          change envLookupT (r :: x2 :: x1 :: p :: f :: σ :: env) x = some 1
          rw [envLookupT_cons_ne hrx, envLookupT_cons_eq hx2x]; rfl
        rw [hsuf1] at hlow; injection hlow with hidx1; subst hidx1
        rw [hsuf2]; refine ⟨0 + bs.length, rfl, ?_⟩
        rw [show 1 + bs.length + 1 = src2X2Idx true bs.length by simp [src2X2Idx]; omega,
          show 0 + bs.length + 1 = bs.length + 1 by omega]
        exact Rel2.varX2
    · have hx2xf : (x2 == x) = false := Bool.eq_false_iff.mpr hx2x
      by_cases hx1x : (x1 == x) = true
      · have hrx : (r == x) = false := beq_trans_false_left (beq_symm_false hx1r) (beq_symm_true hx1x)
        have hsuf2 : envLookupT suf2 x = some 1 := by
          change envLookupT (x2 :: x1 :: f :: σ :: env) x = some 1
          rw [envLookupT_cons_ne hx2xf, envLookupT_cons_eq hx1x]; rfl
        cases cont <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlow ⊢
        · have hsuf1 : envLookupT ([x2, x1, p, f, σ] ++ env) x = some 1 := by
            change envLookupT (x2 :: x1 :: p :: f :: σ :: env) x = some 1
            rw [envLookupT_cons_ne hx2xf, envLookupT_cons_eq hx1x]; rfl
          rw [hsuf1] at hlow; injection hlow with hidx1; subst hidx1
          rw [hsuf2]; refine ⟨1 + bs.length, rfl, ?_⟩
          rw [show 1 + bs.length + 1 = bs.length + 2 by omega]
          simpa [src2X1Idx] using (Rel2.varX1 (cont := false) (e := env.length) (d := bs.length))
        · have hsuf1 : envLookupT ([r, x2, x1, p, f, σ] ++ env) x = some 2 := by
            change envLookupT (r :: x2 :: x1 :: p :: f :: σ :: env) x = some 2
            rw [envLookupT_cons_ne hrx, envLookupT_cons_ne hx2xf, envLookupT_cons_eq hx1x]; rfl
          rw [hsuf1] at hlow; injection hlow with hidx1; subst hidx1
          rw [hsuf2]; refine ⟨1 + bs.length, rfl, ?_⟩
          rw [show 2 + bs.length + 1 = src2X1Idx true bs.length by simp [src2X1Idx]; omega,
            show 1 + bs.length + 1 = bs.length + 2 by omega]
          exact Rel2.varX1
      · have hx1xf : (x1 == x) = false := Bool.eq_false_iff.mpr hx1x
        cases cont <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxr hxf hlow ⊢
        · have hfx : (f == x) = false := beq_symm_false hxr
          have hsuf1 : envLookupT ([x2, x1, p, f, σ] ++ env) x = (envLookupT env x).map (· + 5) := by
            change envLookupT (x2 :: x1 :: p :: f :: σ :: env) x = _
            rw [envLookupT_cons_ne hx2xf, envLookupT_cons_ne hx1xf, envLookupT_cons_ne hpx,
              envLookupT_cons_ne hfx, envLookupT_cons_ne hσx]
            cases envLookupT env x <;> simp [Nat.add_assoc]
          have hsuf2 : envLookupT suf2 x = (envLookupT env x).map (· + 4) := by
            change envLookupT (x2 :: x1 :: f :: σ :: env) x = _
            rw [envLookupT_cons_ne hx2xf, envLookupT_cons_ne hx1xf,
              envLookupT_cons_ne hfx, envLookupT_cons_ne hσx]
            cases envLookupT env x <;> simp [Nat.add_assoc]
          rw [hsuf1] at hlow
          cases henv : envLookupT env x with
          | none => rw [henv] at hlow; simp at hlow
          | some j =>
            rw [henv] at hlow; simp only [Option.map_some, Option.some.injEq] at hlow
            have hjlt := envLookupT_bound env x j henv
            subst hlow
            rw [hsuf2, henv]
            refine ⟨j + 4 + bs.length, rfl, ?_⟩
            rw [show j + 4 + bs.length + 1 = (j + 5 + bs.length + 1) - src2Shift false by
              simp [src2Shift]; omega]
            exact .varHigh (by simp [src2Offset]; omega) (by simp [src2Offset]; omega)
        · have hrx : (r == x) = false := beq_symm_false hxr
          have hfx : (f == x) = false := by
            rcases hxf with h | h
            · cases h
            · exact ne_of_unused_var hnone_any h
          have hsuf1 : envLookupT ([r, x2, x1, p, f, σ] ++ env) x = (envLookupT env x).map (· + 6) := by
            change envLookupT (r :: x2 :: x1 :: p :: f :: σ :: env) x = _
            rw [envLookupT_cons_ne hrx, envLookupT_cons_ne hx2xf, envLookupT_cons_ne hx1xf,
              envLookupT_cons_ne hpx, envLookupT_cons_ne hfx, envLookupT_cons_ne hσx]
            cases envLookupT env x <;> simp [Nat.add_assoc]
          have hsuf2 : envLookupT suf2 x = (envLookupT env x).map (· + 4) := by
            change envLookupT (x2 :: x1 :: f :: σ :: env) x = _
            rw [envLookupT_cons_ne hx2xf, envLookupT_cons_ne hx1xf,
              envLookupT_cons_ne hfx, envLookupT_cons_ne hσx]
            cases envLookupT env x <;> simp [Nat.add_assoc]
          rw [hsuf1] at hlow
          cases henv : envLookupT env x with
          | none => rw [henv] at hlow; simp at hlow
          | some j =>
            rw [henv] at hlow; simp only [Option.map_some, Option.some.injEq] at hlow
            have hjlt := envLookupT_bound env x j henv
            subst hlow
            rw [hsuf2, henv]
            refine ⟨j + 4 + bs.length, rfl, ?_⟩
            rw [show j + 4 + bs.length + 1 = (j + 6 + bs.length + 1) - src2Shift true by
              simp [src2Shift]; omega]
            exact .varHigh (by simp [src2Offset]; omega) (by simp [src2Offset]; omega)

mutual
  theorem lower2_rel (cont : Bool) (r x2 x1 p f σ : VarId) (env : List VarId)
      (hx1x2 : (x1 == x2) = false)
      (hx2r : (x2 == r) = false) (hx1r : (x1 == r) = false)
      (hx2f : (x2 == f) = false) (hx1f : (x1 == f) = false)
      (hx2p : (x2 == p) = false) (hx1p : (x1 == p) = false)
      (hx2σ : (x2 == σ) = false) (hx1σ : (x1 == σ) = false)
      (hfr : cont = false ∨ (f == r) = false)
      (hpf : (p == f) = false) (hpσ : (p == σ) = false) (hfσ : (f == σ) = false) (hrσ : (r == σ) = false)
      (e : Expr) (bs : List VarId) (ts : Term)
      (honly : onlyPairCalls (if cont then r else f) e = true)
      (hbs : ∀ y ∈ bs, (y == (if cont then r else f)) = false)
      (hnbf : cont = false ∨ notBound f e = true)
      (hbsf : cont = false ∨ ∀ y ∈ bs, (y == f) = false)
      (hxp : bs.any (· == p) = true ∨ (freeVars e).contains p = false)
      (hxf : cont = false ∨ bs.any (· == f) = true ∨ (freeVars e).contains f = false)
      (hxσ : bs.any (· == σ) = true ∨ (freeVars e).contains σ = false)
      (hlow : lowerTotalExpr (bs ++ ((if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env)) e = some ts) :
      ∃ tt, lowerTotalExpr (bs ++ ([x2, x1, f, σ] ++ env)) (rewritePairCalls f (if cont then r else f) e) = some tt ∧
        Rel2 cont env.length bs.length ts tt := by
    let handle := if cont then r else f
    let suf1 := (if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env
    let suf2 := [x2, x1, f, σ] ++ env
    match e with
    | .Var x =>
      simp only [onlyPairCalls, bne, Bool.not_eq_true'] at honly
      simp only [lowerTotalExpr, expandFix, lowerTotal] at hlow
      cases hidx : envLookupT (bs ++ ((if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env)) x with
      | none => rw [hidx] at hlow; injection hlow
      | some idx =>
        rw [hidx] at hlow; injection hlow with hts; rcases hts with rfl
        obtain ⟨idx2, hidx2, hrel⟩ := lower_var2 cont r x2 x1 p f σ env bs x idx
          hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p hx2σ hx1σ honly hxp hxf hxσ hidx
        refine ⟨.Var (idx2 + 1), ?_, hrel⟩
        simp only [rewritePairCalls, lowerTotalExpr, expandFix, lowerTotal]
        rw [hidx2]
    | .Lit ⟨c, ty⟩ =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      subst hlow
      exact ⟨_, by simp only [rewritePairCalls, lowerTotalExpr, expandFix, lowerTotal], .constant⟩
    | .Builtin b =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      rcases hlow with rfl
      exact ⟨_, by simp only [rewritePairCalls, lowerTotalExpr, expandFix, lowerTotal], .builtin⟩
    | .Error =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      rcases hlow with rfl
      exact ⟨_, by simp only [rewritePairCalls, lowerTotalExpr, expandFix, lowerTotal], .error⟩
    | .Lam y b =>
      simp only [onlyPairCalls, Bool.and_eq_true, bne, Bool.not_eq_true'] at honly
      rw [lowerTotalExpr_lam] at hlow
      obtain ⟨bS, hbS, rfl⟩ := Option.map_eq_some_iff.mp hlow
      have hyb : ∀ z ∈ y :: bs, (z == handle) = false := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact honly.1
        · exact hbs z hz'
      have hnbf' : cont = false ∨ notBound f b = true := by
        rcases hnbf with rfl | h
        · exact Or.inl rfl
        · simp only [notBound, Bool.and_eq_true] at h; exact Or.inr h.2
      have hbsf' : cont = false ∨ ∀ z ∈ y :: bs, (z == f) = false := by
        rcases hnbf with rfl | h
        · exact Or.inl rfl
        · rcases hbsf with hcf | h'
          · exact Or.inl hcf
          · simp only [notBound, Bool.and_eq_true, bne, Bool.not_eq_true'] at h
            exact Or.inr fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact h.1
              · exact h' z hz'
      have hxf' : cont = false ∨ (y :: bs).any (· == f) = true ∨ (freeVars b).contains f = false := by
        rcases hxf with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (unused_cons h)
      obtain ⟨bT, hbT, hrel⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ b (y :: bs) bS honly.2 hyb hnbf' hbsf'
        (unused_cons hxp) hxf' (unused_cons hxσ) hbS
      refine ⟨.Lam 0 bT, ?_, .lam hrel⟩
      simp only [rewritePairCalls]
      rw [lowerTotalExpr_lam]
      have hbT' : lowerTotalExpr (y :: (bs ++ suf2)) (rewritePairCalls f handle b) = some bT := hbT
      dsimp only [suf2] at hbT'
      rw [hbT']; rfl
    | .Fix z b =>
      rcases expandFix_nonlam_fix_unfold z b with hnon | ⟨y, inner, rfl⟩
      · simp only [lowerTotalExpr, hnon, lowerTotal] at hlow; injection hlow
      · simp only [onlyPairCalls, Bool.and_eq_true, bne, Bool.not_eq_true'] at honly
        let inner' := rewritePairCalls f handle inner
        let s_pick : VarId := ⟨maxUidExpr (expandFix inner) + maxUidExpr (expandFix inner') +
          maxUidExpr inner + z.uid + y.uid + f.uid + p.uid + x1.uid + x2.uid + r.uid + σ.uid + 1, .gen, "s"⟩
        have hs1 : (freeVars (expandFix inner)).contains s_pick = false :=
          maxUidExpr_fresh _ s_pick (by simp [s_pick]; omega)
        have hs2 : (freeVars (expandFix inner')).contains s_pick = false :=
          maxUidExpr_fresh _ s_pick (by simp [s_pick]; omega)
        have hs_h : (s_pick == handle) = false := by
          rw [VarId.beq_false_iff]; right; cases cont <;> simp [handle, s_pick] <;> omega
        have hs_f : (s_pick == f) = false := by
          rw [VarId.beq_false_iff]; right; simp [s_pick]; omega
        rw [lowerTotalExpr_fix_lam_with_fresh (bs ++ suf1) z y inner s_pick hs1] at hlow
        obtain ⟨bS, hbS, rfl⟩ := Option.map_eq_some_iff.mp hlow
        have hbs' : ∀ w ∈ y :: z :: s_pick :: bs, (w == handle) = false := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact honly.2.1
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact honly.1
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact hs_h
              · exact hbs w hw
        have hnbf' : cont = false ∨ notBound f inner = true := by
          rcases hnbf with rfl | h
          · exact Or.inl rfl
          · simp only [notBound, Bool.and_eq_true] at h; exact Or.inr h.2.2
        have hbsf' : cont = false ∨ ∀ w ∈ y :: z :: s_pick :: bs, (w == f) = false := by
          rcases hnbf with rfl | h
          · exact Or.inl rfl
          · rcases hbsf with hcf | h'
            · exact Or.inl hcf
            · simp only [notBound, Bool.and_eq_true, bne, Bool.not_eq_true'] at h
              exact Or.inr fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact h.2.1
                · rcases List.mem_cons.mp hw with rfl | hw
                  · exact h.1
                  · rcases List.mem_cons.mp hw with rfl | hw
                    · exact hs_f
                    · exact h' w hw
        have hxp' := unused_fix_lam (s := s_pick) hxp
        have hxf' : cont = false ∨ (y :: z :: s_pick :: bs).any (· == f) = true ∨ (freeVars inner).contains f = false := by
          rcases hxf with rfl | h; exact Or.inl rfl; exact Or.inr (unused_fix_lam (s := s_pick) h)
        have hxσ' := unused_fix_lam (s := s_pick) hxσ
        have hbS' : lowerTotalExpr ((y :: z :: s_pick :: bs) ++ suf1) inner = some bS := hbS
        obtain ⟨bT, hbT, hrel⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
          hx2σ hx1σ hfr hpf hpσ hfσ hrσ inner (y :: z :: s_pick :: bs) bS honly.2.2 hbs' hnbf' hbsf'
          hxp' hxf' hxσ' hbS'
        refine ⟨fixLamWrapUplc bT, ?_, ?_⟩
        · simp only [rewritePairCalls]
          rw [lowerTotalExpr_fix_lam_with_fresh (bs ++ suf2) z y inner' s_pick hs2]
          have hbT' : lowerTotal (y :: z :: s_pick :: (bs ++ suf2)) (expandFix inner') = some bT := hbT
          rw [hbT']; rfl
        · simpa only [List.length_cons] using rel2_wrap hrel
    | .App fn arg =>
      by_cases hcall : ∃ v e1 e2, fn = .Var v ∧ arg = .Constr 0 [e1, e2] ∧ (v == handle) = true
      · rcases hcall with ⟨v, e1, e2, rfl, rfl, hv⟩
        have hv' : (v == (if cont then r else f)) = true := hv
        simp only [onlyPairCalls, hv', ↓reduceIte, Bool.and_eq_true] at honly
        rw [lowerTotalExpr_app] at hlow
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
        obtain ⟨fnS, hfnS, argS, hargS, rfl⟩ := hlow
        simp only [lowerTotalExpr, expandFix, lowerTotal] at hfnS
        have hnone_v : envLookupT bs v = none := StaticArguments.lookup_none_of_avoid hbs hv'
        have hidx_lhs : envLookupT (bs ++ suf1) v = some (if cont then bs.length else bs.length + 3) := by
          rw [StaticArguments.envLookupT_append, hnone_v]
          cases cont <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv' ⊢
          · have hfx2' : (x2 == v) = false := beq_trans_false_left hx2f hv'
            have hfx1' : (x1 == v) = false := beq_trans_false_left hx1f hv'
            have hfp' : (p == v) = false := beq_trans_false_left hpf hv'
            have hff' : (f == v) = true := beq_symm_true hv'
            have hsuf : envLookupT suf1 v = some 3 := by
              change envLookupT (x2 :: x1 :: p :: f :: σ :: env) v = some 3
              rw [envLookupT_cons_ne hfx2', envLookupT_cons_ne hfx1', envLookupT_cons_ne hfp',
                envLookupT_cons_eq hff']; rfl
            rw [hsuf]; simp [Nat.add_comm]
          · have hrv : (r == v) = true := beq_symm_true hv'
            have hsuf : envLookupT suf1 v = some 0 := envLookupT_cons_eq hrv
            rw [hsuf]; simp
        have hfnS_eq : fnS = .Var (src2CallIdx cont bs.length) := by
          change (match envLookupT (bs ++ suf1) v with | some n => some (Term.Var (n + 1)) | none => none) = some fnS at hfnS
          rw [hidx_lhs] at hfnS; injection hfnS with hfnS'
          rw [← hfnS']; cases cont <;> simp [src2CallIdx] <;> omega
        subst hfnS_eq
        rw [lowerTotalExpr_constr_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at hargS
        cases ht1 : lowerTotalExpr (bs ++ suf1) e1 with
        | none => rw [ht1] at hargS; simp at hargS
        | some t1 =>
          cases ht2 : lowerTotalExpr (bs ++ suf1) e2 with
          | none => rw [ht1, ht2] at hargS; simp at hargS
          | some t2 =>
            rw [ht1, ht2] at hargS
            simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq] at hargS
            subst hargS
            have ⟨hnbf1, hnbf2⟩ : (cont = false ∨ notBound f e1 = true) ∧ (cont = false ∨ notBound f e2 = true) := by
              rcases hnbf with rfl | h
              · exact ⟨Or.inl rfl, Or.inl rfl⟩
              · have hna := (notBound_app_parts h).2
                simp only [notBound, notBoundList, Bool.and_eq_true, Bool.and_true] at hna
                exact ⟨Or.inr hna.1, Or.inr hna.2⟩
            have hxpa := (unused_app hxp).2
            have ⟨hxpe1, hxpe2⟩ := unused_list_cons (unused_constr hxpa)
            have hxp1 : bs.any (· == p) = true ∨ (freeVars e1).contains p = false := hxpe1
            have hxp2 : bs.any (· == p) = true ∨ (freeVars e2).contains p = false := (unused_list_cons hxpe2).1
            have hxfa := match hxf with | Or.inl h => Or.inl h | Or.inr h => Or.inr (unused_app h).2
            have hxf1 : cont = false ∨ bs.any (· == f) = true ∨ (freeVars e1).contains f = false :=
              match hxfa with | Or.inl h => Or.inl h | Or.inr h => Or.inr (unused_list_cons (unused_constr h)).1
            have hxf2 : cont = false ∨ bs.any (· == f) = true ∨ (freeVars e2).contains f = false :=
              match hxfa with | Or.inl h => Or.inl h | Or.inr h => Or.inr (unused_list_cons (unused_list_cons (unused_constr h)).2).1
            have hxσa := (unused_app hxσ).2
            have ⟨hxσe1, hxσe2⟩ := unused_list_cons (unused_constr hxσa)
            have hxσ1 : bs.any (· == σ) = true ∨ (freeVars e1).contains σ = false := hxσe1
            have hxσ2 : bs.any (· == σ) = true ∨ (freeVars e2).contains σ = false := (unused_list_cons hxσe2).1
            obtain ⟨e1', he1', rel1⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
              hx2σ hx1σ hfr hpf hpσ hfσ hrσ e1 bs t1 honly.1 hbs hnbf1 hbsf hxp1 hxf1 hxσ1 ht1
            obtain ⟨e2', he2', rel2⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
              hx2σ hx1σ hfr hpf hpσ hfσ hrσ e2 bs t2 honly.2 hbs hnbf2 hbsf hxp2 hxf2 hxσ2 ht2
            have hf_none : envLookupT bs f = none := by
              cases cont
              · exact StaticArguments.lookup_none_of_avoid hbs (by simp [VarId.beq_true_iff])
              · rcases hbsf with hcf | hbf
                · cases hcf
                · exact StaticArguments.lookup_none_of_avoid hbf (by simp [VarId.beq_true_iff])
            have hf_suf2 : envLookupT suf2 f = some 2 := by
              change envLookupT (x2 :: x1 :: f :: σ :: env) f = some 2
              rw [envLookupT_cons_ne hx2f, envLookupT_cons_ne hx1f,
                envLookupT_cons_eq (by simp [VarId.beq_true_iff])]; rfl
            have hf_lookup : envLookupT (bs ++ suf2) f = some (bs.length + 2) := by
              rw [StaticArguments.envLookupT_append, hf_none, hf_suf2]; simp [Nat.add_comm]
            have hrew : rewritePairCalls f handle (.App (.Var v) (.Constr 0 [e1, e2])) =
                .App (.App (.Var f) (rewritePairCalls f handle e1)) (rewritePairCalls f handle e2) := by
              simp [rewritePairCalls, handle, hv]
            refine ⟨.Apply (.Apply (.Var (bs.length + 3)) e1') e2', ?_, .call rel1 rel2⟩
            rw [hrew, lowerTotalExpr_app, lowerTotalExpr_app]
            have hf_term : lowerTotalExpr (bs ++ suf2) (.Var f) = some (.Var (bs.length + 3)) := by
              simp only [lowerTotalExpr, expandFix, lowerTotal]
              change (match envLookupT (bs ++ suf2) f with | some n => some (Term.Var (n + 1)) | none => none) = _
              rw [hf_lookup, show bs.length + 2 + 1 = bs.length + 3 by omega]
            rw [hf_term, he1', he2']; rfl
      · have ⟨ho1, ho2⟩ := onlyPairCalls_app_parts honly hcall
        have hrew := app_not_pair_call (f := f) hcall
        rw [lowerTotalExpr_app] at hlow
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
        obtain ⟨fnS, hfnS, argS, hargS, rfl⟩ := hlow
        have ⟨hnbf1, hnbf2⟩ : (cont = false ∨ notBound f fn = true) ∧ (cont = false ∨ notBound f arg = true) := by
          rcases hnbf with rfl | h
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · have hp := notBound_app_parts h; exact ⟨Or.inr hp.1, Or.inr hp.2⟩
        have ⟨hxp1, hxp2⟩ := unused_app hxp
        have ⟨hxf1, hxf2⟩ := match hxf with
          | Or.inl h => (⟨Or.inl h, Or.inl h⟩ : (cont = false ∨ _) ∧ (cont = false ∨ _))
          | Or.inr h => let ⟨a, b⟩ := unused_app h; ⟨Or.inr a, Or.inr b⟩
        have ⟨hxσ1, hxσ2⟩ := unused_app hxσ
        obtain ⟨fnT, hfnT, relfn⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
          hx2σ hx1σ hfr hpf hpσ hfσ hrσ fn bs fnS ho1 hbs hnbf1 hbsf hxp1 hxf1 hxσ1 hfnS
        obtain ⟨argT, hargT, relarg⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
          hx2σ hx1σ hfr hpf hpσ hfσ hrσ arg bs argS ho2 hbs hnbf2 hbsf hxp2 hxf2 hxσ2 hargS
        refine ⟨.Apply fnT argT, ?_, .apply relfn relarg⟩
        rw [hrew, lowerTotalExpr_app, hfnT, hargT]; rfl
    | .Force t =>
      simp only [onlyPairCalls] at honly
      rw [lowerTotalExpr_force] at hlow
      obtain ⟨tS, htS, rfl⟩ := Option.map_eq_some_iff.mp hlow
      have hnbf' : cont = false ∨ notBound f t = true := by simpa only [notBound] using hnbf
      have hxf' : cont = false ∨ bs.any (· == f) = true ∨ (freeVars t).contains f = false := by
        rcases hxf with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (unused_force h)
      obtain ⟨tT, htT, hrel⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ t bs tS honly hbs hnbf' hbsf (unused_force hxp) hxf' (unused_force hxσ) htS
      refine ⟨.Force tT, ?_, .force hrel⟩
      simp only [rewritePairCalls]; rw [lowerTotalExpr_force, htT]; rfl
    | .Delay t =>
      simp only [onlyPairCalls] at honly
      rw [lowerTotalExpr_delay] at hlow
      obtain ⟨tS, htS, rfl⟩ := Option.map_eq_some_iff.mp hlow
      have hnbf' : cont = false ∨ notBound f t = true := by simpa only [notBound] using hnbf
      have hxf' : cont = false ∨ bs.any (· == f) = true ∨ (freeVars t).contains f = false := by
        rcases hxf with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (unused_delay h)
      obtain ⟨tT, htT, hrel⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ t bs tS honly hbs hnbf' hbsf (unused_delay hxp) hxf' (unused_delay hxσ) htS
      refine ⟨.Delay tT, ?_, .delay hrel⟩
      simp only [rewritePairCalls]; rw [lowerTotalExpr_delay, htT]; rfl
    | .Constr tag es =>
      simp only [onlyPairCalls] at honly
      rw [lowerTotalExpr_constr] at hlow
      obtain ⟨tsS, htsS, rfl⟩ := Option.map_eq_some_iff.mp hlow
      have hnbf' : cont = false ∨ notBoundList f es = true := by simpa only [notBound] using hnbf
      have hxf' : cont = false ∨ bs.any (· == f) = true ∨ (freeVarsList es).contains f = false := by
        rcases hxf with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (unused_constr h)
      have htsS' : lowerTotalExprList (bs ++ suf1) es = some tsS := htsS
      obtain ⟨tsT, htsT, hrels⟩ := lower2List_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ es bs tsS honly hbs hnbf' hbsf (unused_constr hxp) hxf' (unused_constr hxσ) htsS'
      refine ⟨.Constr tag tsT, ?_, .constr hrels⟩
      simp only [rewritePairCalls]; rw [lowerTotalExpr_constr]
      have htsT' : lowerTotalList (bs ++ suf2) (expandFixList (rewritePairCallsList f handle es)) = some tsT := htsT
      rw [htsT']; rfl
    | .Case scrut alts =>
      simp only [onlyPairCalls, Bool.and_eq_true] at honly
      rw [lowerTotalExpr_case] at hlow
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
      obtain ⟨sS, hsS, aS, haS, rfl⟩ := hlow
      have ⟨hnbfs, hnbfa⟩ : (cont = false ∨ notBound f scrut = true) ∧ (cont = false ∨ notBoundList f alts = true) := by
        rcases hnbf with rfl | h
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · simp only [notBound, Bool.and_eq_true] at h; exact ⟨Or.inr h.1, Or.inr h.2⟩
      have ⟨hxps, hxpa⟩ := unused_case hxp
      have ⟨hxfs, hxfa⟩ : (cont = false ∨ bs.any (· == f) = true ∨ (freeVars scrut).contains f = false) ∧
          (cont = false ∨ bs.any (· == f) = true ∨ (freeVarsList alts).contains f = false) := by
        rcases hxf with rfl | h
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · have ⟨a, b⟩ := unused_case h; exact ⟨Or.inr a, Or.inr b⟩
      have ⟨hxσs, hxσa⟩ := unused_case hxσ
      obtain ⟨sT, hsT, hrels⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ scrut bs sS honly.1 hbs hnbfs hbsf hxps hxfs hxσs hsS
      have haS' : lowerTotalExprList (bs ++ suf1) alts = some aS := haS
      obtain ⟨aT, haT, hrela⟩ := lower2List_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ alts bs aS honly.2 hbs hnbfa hbsf hxpa hxfa hxσa haS'
      refine ⟨.Case sT aT, ?_, .case hrels hrela⟩
      simp only [rewritePairCalls]; rw [lowerTotalExpr_case, hsT]
      have haT' : lowerTotalList (bs ++ suf2) (expandFixList (rewritePairCallsList f handle alts)) = some aT := haT
      rw [haT']; rfl
    | .Let binds body =>
      simp only [onlyPairCalls, Bool.and_eq_true] at honly
      rw [lowerTotalExpr_let] at hlow
      have ⟨hnbfb, hnbf_body⟩ : (cont = false ∨ notBoundBinds f binds = true) ∧ (cont = false ∨ notBound f body = true) := by
        rcases hnbf with rfl | h
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · simp only [notBound, Bool.and_eq_true] at h; exact ⟨Or.inr h.1, Or.inr h.2⟩
      obtain ⟨bT, hbT, hrel⟩ := lower2Let_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ binds body bs ts honly.1 honly.2 hbs hnbfb hnbf_body hbsf hxp hxf hxσ hlow
      refine ⟨bT, ?_, hrel⟩
      simp only [rewritePairCalls]; rw [lowerTotalExpr_let]; exact hbT
  termination_by sizeOf e

  theorem lower2List_rel (cont : Bool) (r x2 x1 p f σ : VarId) (env : List VarId)
      (hx1x2 : (x1 == x2) = false)
      (hx2r : (x2 == r) = false) (hx1r : (x1 == r) = false)
      (hx2f : (x2 == f) = false) (hx1f : (x1 == f) = false)
      (hx2p : (x2 == p) = false) (hx1p : (x1 == p) = false)
      (hx2σ : (x2 == σ) = false) (hx1σ : (x1 == σ) = false)
      (hfr : cont = false ∨ (f == r) = false)
      (hpf : (p == f) = false) (hpσ : (p == σ) = false) (hfσ : (f == σ) = false) (hrσ : (r == σ) = false)
      (es : List Expr) (bs : List VarId) (ts : List Term)
      (honly : onlyPairCallsList (if cont then r else f) es = true)
      (hbs : ∀ y ∈ bs, (y == (if cont then r else f)) = false)
      (hnbf : cont = false ∨ notBoundList f es = true)
      (hbsf : cont = false ∨ ∀ y ∈ bs, (y == f) = false)
      (hxp : bs.any (· == p) = true ∨ (freeVarsList es).contains p = false)
      (hxf : cont = false ∨ bs.any (· == f) = true ∨ (freeVarsList es).contains f = false)
      (hxσ : bs.any (· == σ) = true ∨ (freeVarsList es).contains σ = false)
      (hlow : lowerTotalExprList (bs ++ ((if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env)) es = some ts) :
      ∃ tt, lowerTotalExprList (bs ++ ([x2, x1, f, σ] ++ env)) (rewritePairCallsList f (if cont then r else f) es) = some tt ∧
        Rel2List cont env.length bs.length ts tt := by
    let suf1 := (if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env
    let suf2 := [x2, x1, f, σ] ++ env
    match es with
    | [] =>
      rw [lowerTotalExprList_nil] at hlow; cases hlow
      exact ⟨[], by simp only [rewritePairCallsList, lowerTotalExprList_nil], .nil⟩
    | e :: rest =>
      simp only [onlyPairCallsList, Bool.and_eq_true] at honly
      rw [lowerTotalExprList_cons] at hlow
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
      obtain ⟨t₁, ht₁, ts₁, hts₁, rfl⟩ := hlow
      have ⟨hnbf1, hnbf2⟩ : (cont = false ∨ notBound f e = true) ∧ (cont = false ∨ notBoundList f rest = true) := by
        rcases hnbf with rfl | h
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · simp only [notBoundList, Bool.and_eq_true] at h; exact ⟨Or.inr h.1, Or.inr h.2⟩
      have ⟨hxp1, hxp2⟩ := unused_list_cons hxp
      have ⟨hxf1, hxf2⟩ := match hxf with
        | Or.inl h => (⟨Or.inl h, Or.inl h⟩ : (cont = false ∨ _) ∧ (cont = false ∨ _))
        | Or.inr h => let ⟨a, b⟩ := unused_list_cons h; ⟨Or.inr a, Or.inr b⟩
      have ⟨hxσ1, hxσ2⟩ := unused_list_cons hxσ
      obtain ⟨tt, htt, hrel⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ e bs t₁ honly.1 hbs hnbf1 hbsf hxp1 hxf1 hxσ1 ht₁
      obtain ⟨tts, htts, hrels⟩ := lower2List_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ rest bs ts₁ honly.2 hbs hnbf2 hbsf hxp2 hxf2 hxσ2 hts₁
      refine ⟨tt :: tts, ?_, .cons hrel hrels⟩
      simp only [rewritePairCallsList]; rw [lowerTotalExprList_cons, htt, htts]; rfl
  termination_by sizeOf es

  theorem lower2Let_rel (cont : Bool) (r x2 x1 p f σ : VarId) (env : List VarId)
      (hx1x2 : (x1 == x2) = false)
      (hx2r : (x2 == r) = false) (hx1r : (x1 == r) = false)
      (hx2f : (x2 == f) = false) (hx1f : (x1 == f) = false)
      (hx2p : (x2 == p) = false) (hx1p : (x1 == p) = false)
      (hx2σ : (x2 == σ) = false) (hx1σ : (x1 == σ) = false)
      (hfr : cont = false ∨ (f == r) = false)
      (hpf : (p == f) = false) (hpσ : (p == σ) = false) (hfσ : (f == σ) = false) (hrσ : (r == σ) = false)
      (binds : List (VarId × Expr × Bool)) (body : Expr) (bs : List VarId) (ts : Term)
      (honly_b : onlyPairCallsBinds (if cont then r else f) binds = true)
      (honly_body : onlyPairCalls (if cont then r else f) body = true)
      (hbs : ∀ y ∈ bs, (y == (if cont then r else f)) = false)
      (hnbf_b : cont = false ∨ notBoundBinds f binds = true)
      (hnbf_body : cont = false ∨ notBound f body = true)
      (hbsf : cont = false ∨ ∀ y ∈ bs, (y == f) = false)
      (hxp : bs.any (· == p) = true ∨ (freeVars (.Let binds body)).contains p = false)
      (hxf : cont = false ∨ bs.any (· == f) = true ∨ (freeVars (.Let binds body)).contains f = false)
      (hxσ : bs.any (· == σ) = true ∨ (freeVars (.Let binds body)).contains σ = false)
      (hlow : lowerTotalLet (bs ++ ((if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env))
        (expandFixBinds binds) (expandFix body) = some ts) :
      ∃ tt, lowerTotalLet (bs ++ ([x2, x1, f, σ] ++ env))
        (expandFixBinds (rewritePairCallsBinds f (if cont then r else f) binds))
        (expandFix (rewritePairCalls f (if cont then r else f) body)) = some tt ∧
        Rel2 cont env.length bs.length ts tt := by
    let suf1 := (if cont then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env
    let suf2 := [x2, x1, f, σ] ++ env
    match binds with
    | [] =>
      simp only [expandFixBinds, lowerTotalLet] at hlow
      have hxp' := unused_let_nil hxp
      have hxf' := match hxf with | Or.inl h => Or.inl h | Or.inr h => Or.inr (unused_let_nil h)
      have hxσ' := unused_let_nil hxσ
      obtain ⟨tt, htt, hrel⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ body bs ts honly_body hbs hnbf_body hbsf hxp' hxf' hxσ' hlow
      exact ⟨tt, by simpa only [rewritePairCallsBinds, expandFixBinds, lowerTotalLet] using htt, hrel⟩
    | (x, rhs, er) :: rest =>
      simp only [onlyPairCallsBinds, Bool.and_eq_true, bne, Bool.not_eq_true'] at honly_b
      simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hlow
      obtain ⟨r₁, hr₁, rest₁, hrest₁, rfl⟩ := hlow
      have ⟨hnbf_r, hnbf_rest, hxf_n⟩ :
          (cont = false ∨ notBound f rhs = true) ∧
          (cont = false ∨ notBoundBinds f rest = true) ∧
          (cont = false ∨ ∀ y ∈ x :: bs, (y == f) = false) := by
        rcases hnbf_b with rfl | hb
        · exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
        · simp only [notBoundBinds, Bool.and_eq_true, bne, Bool.not_eq_true'] at hb
          refine ⟨Or.inr hb.1.2, Or.inr hb.2, ?_⟩
          rcases hbsf with hcf | hbf
          · exact Or.inl hcf
          · exact Or.inr fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hb.1.1
              · exact hbf y hy'
      have hbs' : ∀ y ∈ x :: bs, (y == (if cont then r else f)) = false := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact honly_b.1.1
        · exact hbs y hy'
      have ⟨hxp1, hxp2⟩ := unused_let_cons hxp
      have hxf1 : cont = false ∨ bs.any (· == f) = true ∨ (freeVars rhs).contains f = false :=
        match hxf with | Or.inl h => Or.inl h | Or.inr h => Or.inr (unused_let_cons h).1
      have hxf2 : cont = false ∨ (x :: bs).any (· == f) = true ∨ (freeVars (.Let rest body)).contains f = false :=
        match hxf with | Or.inl h => Or.inl h | Or.inr h => Or.inr (unused_let_cons h).2
      have ⟨hxσ1, hxσ2⟩ := unused_let_cons hxσ
      obtain ⟨tr, htr, hrr⟩ := lower2_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ rhs bs r₁ honly_b.1.2 hbs hnbf_r hbsf hxp1 hxf1 hxσ1 hr₁
      obtain ⟨trest, htrest, hrrest⟩ := lower2Let_rel cont r x2 x1 p f σ env hx1x2 hx2r hx1r hx2f hx1f hx2p hx1p
        hx2σ hx1σ hfr hpf hpσ hfσ hrσ rest body (x :: bs) rest₁ honly_b.2 honly_body hbs' hnbf_rest
        hnbf_body hxf_n hxp2 hxf2 hxσ2 hrest₁
      refine ⟨.Apply (.Lam 0 trest) tr, ?_, .apply (.lam hrrest) hrr⟩
      simp only [rewritePairCallsBinds, expandFixBinds, lowerTotalLet]
      rw [List.cons_append] at htrest
      have htr' : lowerTotal (bs ++ suf2) (expandFix (rewritePairCalls f (if cont then r else f) rhs)) = some tr := htr
      have htrest' : lowerTotalLet (x :: (bs ++ suf2))
          (expandFixBinds (rewritePairCallsBinds f (if cont then r else f) rest))
          (expandFix (rewritePairCalls f (if cont then r else f) body)) = some trest := htrest
      dsimp only [suf2] at htr' htrest'
      rw [htr', htrest']; rfl
  termination_by sizeOf binds + sizeOf body
end

end Lower2

/-! ## Lowering relation for 3-arg nested-pair unboxing -/

section Lower3

private structure Distinct3 (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) : Prop where
  hx3x2 : (x3 == x2) = false
  hx3x1 : (x3 == x1) = false
  hx2x1 : (x2 == x1) = false
  hx3r2 : (x3 == r2) = false
  hx2r2 : (x2 == r2) = false
  hx1r2 : (x1 == r2) = false
  hx3r1 : (x3 == r1) = false
  hx2r1 : (x2 == r1) = false
  hx1r1 : (x1 == r1) = false
  hx3p2 : (x3 == p2) = false
  hx2p2 : (x2 == p2) = false
  hx1p2 : (x1 == p2) = false
  hx3p1 : (x3 == p1) = false
  hx2p1 : (x2 == p1) = false
  hx1p1 : (x1 == p1) = false
  hx3f : (x3 == f) = false
  hx2f : (x2 == f) = false
  hx1f : (x1 == f) = false
  hx3σ : (x3 == σ) = false
  hx2σ : (x2 == σ) = false
  hx1σ : (x1 == σ) = false

private theorem lower_var3 (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env bs : List VarId)
    (x : VarId) (idx1 : Nat)
    (hxr2 : (x == r2) = false)
    (hxr1 : bs.any (· == r1) = true ∨ (freeVars (.Var x)).contains r1 = false)
    (hxp2 : bs.any (· == p2) = true ∨ (freeVars (.Var x)).contains p2 = false)
    (hxp1 : bs.any (· == p1) = true ∨ (freeVars (.Var x)).contains p1 = false)
    (hxf : bs.any (· == f) = true ∨ (freeVars (.Var x)).contains f = false)
    (hxσ : bs.any (· == σ) = true ∨ (freeVars (.Var x)).contains σ = false)
    (hlow : envLookupT (bs ++ ([r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env)) x = some idx1) :
    ∃ idx2, envLookupT (bs ++ ([x3, x2, x1, f, σ] ++ env)) x = some idx2 ∧
      Rel3 env.length bs.length (.Var (idx1 + 1)) (.Var (idx2 + 1)) := by
  let suf1 := [r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env
  let suf2 := [x3, x2, x1, f, σ] ++ env
  rw [StaticArguments.envLookupT_append] at hlow ⊢
  cases hbs : envLookupT bs x with
  | some i =>
    rw [hbs] at hlow; injection hlow with hidx1
    have hlt := envLookupT_bound bs x i hbs
    refine ⟨i, rfl, ?_⟩; subst hidx1; exact .varLow (by omega)
  | none =>
    rw [hbs] at hlow
    have hnone_any : bs.any (· == x) = false := any_false_of_lookup_none hbs
    have hr1x : (r1 == x) = false := ne_of_unused_var hnone_any hxr1
    have hp2x : (p2 == x) = false := ne_of_unused_var hnone_any hxp2
    have hp1x : (p1 == x) = false := ne_of_unused_var hnone_any hxp1
    have hfx : (f == x) = false := ne_of_unused_var hnone_any hxf
    have hσx : (σ == x) = false := ne_of_unused_var hnone_any hxσ
    have hr2x : (r2 == x) = false := beq_symm_false hxr2
    by_cases hx3x : (x3 == x) = true
    · have hsuf1 : envLookupT suf1 x = some 1 := by
        change envLookupT (r2 :: x3 :: x2 :: r1 :: p2 :: x1 :: p1 :: f :: σ :: env) x = some 1
        rw [envLookupT_cons_ne hr2x, envLookupT_cons_eq hx3x]; rfl
      have hsuf2 : envLookupT suf2 x = some 0 := envLookupT_cons_eq hx3x
      rw [hsuf1] at hlow; injection hlow with hidx1; subst hidx1
      rw [hsuf2]; refine ⟨0 + bs.length, rfl, ?_⟩
      rw [show 1 + bs.length + 1 = bs.length + 2 by omega, show 0 + bs.length + 1 = bs.length + 1 by omega]
      exact .varX3
    · have hx3xf : (x3 == x) = false := Bool.eq_false_iff.mpr hx3x
      by_cases hx2x : (x2 == x) = true
      · have hsuf1 : envLookupT suf1 x = some 2 := by
          change envLookupT (r2 :: x3 :: x2 :: r1 :: p2 :: x1 :: p1 :: f :: σ :: env) x = some 2
          rw [envLookupT_cons_ne hr2x, envLookupT_cons_ne hx3xf, envLookupT_cons_eq hx2x]; rfl
        have hsuf2 : envLookupT suf2 x = some 1 := by
          change envLookupT (x3 :: x2 :: x1 :: f :: σ :: env) x = some 1
          rw [envLookupT_cons_ne hx3xf, envLookupT_cons_eq hx2x]; rfl
        rw [hsuf1] at hlow; injection hlow with hidx1; subst hidx1
        rw [hsuf2]; refine ⟨1 + bs.length, rfl, ?_⟩
        rw [show 2 + bs.length + 1 = bs.length + 3 by omega, show 1 + bs.length + 1 = bs.length + 2 by omega]
        exact .varX2
      · have hx2xf : (x2 == x) = false := Bool.eq_false_iff.mpr hx2x
        by_cases hx1x : (x1 == x) = true
        · have hsuf1 : envLookupT suf1 x = some 5 := by
            change envLookupT (r2 :: x3 :: x2 :: r1 :: p2 :: x1 :: p1 :: f :: σ :: env) x = some 5
            rw [envLookupT_cons_ne hr2x, envLookupT_cons_ne hx3xf, envLookupT_cons_ne hx2xf,
              envLookupT_cons_ne hr1x, envLookupT_cons_ne hp2x, envLookupT_cons_eq hx1x]; rfl
          have hsuf2 : envLookupT suf2 x = some 2 := by
            change envLookupT (x3 :: x2 :: x1 :: f :: σ :: env) x = some 2
            rw [envLookupT_cons_ne hx3xf, envLookupT_cons_ne hx2xf, envLookupT_cons_eq hx1x]; rfl
          rw [hsuf1] at hlow; injection hlow with hidx1; subst hidx1
          rw [hsuf2]; refine ⟨2 + bs.length, rfl, ?_⟩
          rw [show 5 + bs.length + 1 = bs.length + 6 by omega, show 2 + bs.length + 1 = bs.length + 3 by omega]
          exact .varX1
        · have hx1xf : (x1 == x) = false := Bool.eq_false_iff.mpr hx1x
          have hsuf1 : envLookupT suf1 x = (envLookupT env x).map (· + 9) := by
            change envLookupT (r2 :: x3 :: x2 :: r1 :: p2 :: x1 :: p1 :: f :: σ :: env) x = _
            rw [envLookupT_cons_ne hr2x, envLookupT_cons_ne hx3xf, envLookupT_cons_ne hx2xf,
              envLookupT_cons_ne hr1x, envLookupT_cons_ne hp2x, envLookupT_cons_ne hx1xf,
              envLookupT_cons_ne hp1x, envLookupT_cons_ne hfx, envLookupT_cons_ne hσx]
            cases envLookupT env x <;> simp [Nat.add_assoc]
          have hsuf2 : envLookupT suf2 x = (envLookupT env x).map (· + 5) := by
            change envLookupT (x3 :: x2 :: x1 :: f :: σ :: env) x = _
            rw [envLookupT_cons_ne hx3xf, envLookupT_cons_ne hx2xf, envLookupT_cons_ne hx1xf,
              envLookupT_cons_ne hfx, envLookupT_cons_ne hσx]
            cases envLookupT env x <;> simp [Nat.add_assoc]
          rw [hsuf1] at hlow
          cases henv : envLookupT env x with
          | none => rw [henv] at hlow; simp at hlow
          | some j =>
            rw [henv] at hlow; simp only [Option.map_some, Option.some.injEq] at hlow
            have hjlt := envLookupT_bound env x j henv
            subst hlow; rw [hsuf2, henv]
            refine ⟨j + 5 + bs.length, rfl, ?_⟩
            rw [show j + 5 + bs.length + 1 = (j + 9 + bs.length + 1) - 4 by omega]
            exact .varHigh (by omega) (by omega)

private abbrev Lower3Prop (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId) (e : Expr) : Prop :=
  ∀ (bs : List VarId) (ts : Term),
    onlyNestedPairCalls r2 e = true →
    (∀ y ∈ bs, (y == r2) = false) →
    notBound f e = true →
    (∀ y ∈ bs, (y == f) = false) →
    (bs.any (· == r1) = true ∨ (freeVars e).contains r1 = false) →
    (bs.any (· == p2) = true ∨ (freeVars e).contains p2 = false) →
    (bs.any (· == p1) = true ∨ (freeVars e).contains p1 = false) →
    (bs.any (· == f) = true ∨ (freeVars e).contains f = false) →
    (bs.any (· == σ) = true ∨ (freeVars e).contains σ = false) →
    lowerTotalExpr (bs ++ ([r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env)) e = some ts →
    ∃ tt, lowerTotalExpr (bs ++ ([x3, x2, x1, f, σ] ++ env)) (rewriteNestedPairCalls f r2 e) = some tt ∧
      Rel3 env.length bs.length ts tt

private abbrev Lower3ListProp (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId) (es : List Expr) : Prop :=
  ∀ (bs : List VarId) (ts : List Term),
    onlyNestedPairCallsList r2 es = true →
    (∀ y ∈ bs, (y == r2) = false) →
    notBoundList f es = true →
    (∀ y ∈ bs, (y == f) = false) →
    (bs.any (· == r1) = true ∨ (freeVarsList es).contains r1 = false) →
    (bs.any (· == p2) = true ∨ (freeVarsList es).contains p2 = false) →
    (bs.any (· == p1) = true ∨ (freeVarsList es).contains p1 = false) →
    (bs.any (· == f) = true ∨ (freeVarsList es).contains f = false) →
    (bs.any (· == σ) = true ∨ (freeVarsList es).contains σ = false) →
    lowerTotalExprList (bs ++ ([r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env)) es = some ts →
    ∃ tt, lowerTotalExprList (bs ++ ([x3, x2, x1, f, σ] ++ env)) (rewriteNestedPairCallsList f r2 es) = some tt ∧
      Rel3List env.length bs.length ts tt

private abbrev Lower3LetProp (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId)
    (binds : List (VarId × Expr × Bool)) (body : Expr) : Prop :=
  ∀ (bs : List VarId) (ts : Term),
    onlyNestedPairCallsBinds r2 binds = true →
    onlyNestedPairCalls r2 body = true →
    (∀ y ∈ bs, (y == r2) = false) →
    notBoundBinds f binds = true →
    notBound f body = true →
    (∀ y ∈ bs, (y == f) = false) →
    (bs.any (· == r1) = true ∨ (freeVars (.Let binds body)).contains r1 = false) →
    (bs.any (· == p2) = true ∨ (freeVars (.Let binds body)).contains p2 = false) →
    (bs.any (· == p1) = true ∨ (freeVars (.Let binds body)).contains p1 = false) →
    (bs.any (· == f) = true ∨ (freeVars (.Let binds body)).contains f = false) →
    (bs.any (· == σ) = true ∨ (freeVars (.Let binds body)).contains σ = false) →
    lowerTotalLet (bs ++ ([r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env))
      (expandFixBinds binds) (expandFix body) = some ts →
    ∃ tt, lowerTotalLet (bs ++ ([x3, x2, x1, f, σ] ++ env))
      (expandFixBinds (rewriteNestedPairCallsBinds f r2 binds))
      (expandFix (rewriteNestedPairCalls f r2 body)) = some tt ∧
      Rel3 env.length bs.length ts tt

private theorem lower3_step_app (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId)
    (hd : Distinct3 r2 x3 x2 r1 p2 x1 p1 f σ) (fn arg : Expr)
    (ih_e : ∀ e', sizeOf e' < sizeOf (Expr.App fn arg) → Lower3Prop r2 x3 x2 r1 p2 x1 p1 f σ env e') :
    Lower3Prop r2 x3 x2 r1 p2 x1 p1 f σ env (.App fn arg) := by
  intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
  let suf1 := [r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env
  let suf2 := [x3, x2, x1, f, σ] ++ env
  by_cases hcall : ∃ v e1 e2 e3, fn = .Var v ∧ arg = .Constr 0 [e1, .Constr 0 [e2, e3]] ∧ (v == r2) = true
  · rcases hcall with ⟨v, e1, e2, e3, rfl, rfl, hv⟩
    simp only [onlyNestedPairCalls, hv, ↓reduceIte, Bool.and_eq_true] at honly
    rw [lowerTotalExpr_app] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨fnS, hfnS, argS, hargS, rfl⟩ := hlow
    simp only [lowerTotalExpr, expandFix, lowerTotal] at hfnS
    have hnone_v : envLookupT bs v = none :=
      StaticArguments.lookup_none_of_avoid hbs hv
    have hr2v : (r2 == v) = true := beq_symm_true hv
    have hidx_lhs : envLookupT (bs ++ suf1) v = some bs.length := by
      rw [StaticArguments.envLookupT_append, hnone_v]
      dsimp only [suf1]; rw [List.cons_append, envLookupT_cons_eq hr2v]; simp
    have hfnS_eq : fnS = .Var (bs.length + 1) := by
      change (match envLookupT (bs ++ suf1) v with | some n => some (Term.Var (n + 1)) | none => none) = some fnS at hfnS
      rw [hidx_lhs] at hfnS; injection hfnS with hfnS'; exact hfnS'.symm
    subst hfnS_eq
    rw [lowerTotalExpr_constr_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at hargS
    cases ht1 : lowerTotalExpr (bs ++ suf1) e1 with
    | none => rw [ht1] at hargS; simp at hargS
    | some t1 =>
      cases ht23 : lowerTotalExpr (bs ++ suf1) (.Constr 0 [e2, e3]) with
      | none => rw [ht1, ht23] at hargS; simp at hargS
      | some t23 =>
        rw [ht1, ht23] at hargS
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq] at hargS
        subst hargS
        have ht23' : lowerTotalExpr (bs ++ suf1) (.Constr 0 [e2, e3]) = some t23 := ht23
        rw [lowerTotalExpr_constr_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at ht23'
        cases ht2 : lowerTotalExpr (bs ++ suf1) e2 with
        | none => rw [ht2] at ht23'; simp at ht23'
        | some t2 =>
          cases ht3 : lowerTotalExpr (bs ++ suf1) e3 with
          | none => rw [ht2, ht3] at ht23'; simp at ht23'
          | some t3 =>
            rw [ht2, ht3] at ht23'
            simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq] at ht23'
            subst ht23'
            have hna := (notBound_app_parts hnbf).2
            simp only [notBound, notBoundList, Bool.and_eq_true, Bool.and_true] at hna
            have hnbf1 : notBound f e1 = true := hna.1
            have hnbf2 : notBound f e2 = true := hna.2.1
            have hnbf3 : notBound f e3 = true := hna.2.2
            have split_unused {u : VarId} (hu : bs.any (· == u) = true ∨ (freeVars (.App (.Var v) (.Constr 0 [e1, .Constr 0 [e2, e3]]))).contains u = false) :
                (bs.any (· == u) = true ∨ (freeVars e1).contains u = false) ∧
                (bs.any (· == u) = true ∨ (freeVars e2).contains u = false) ∧
                (bs.any (· == u) = true ∨ (freeVars e3).contains u = false) := by
              have ⟨h1, h23⟩ := unused_list_cons (unused_constr (unused_app hu).2)
              have h23' := unused_list_cons (unused_constr (unused_list_cons h23).1)
              exact ⟨h1, h23'.1, (unused_list_cons h23'.2).1⟩
            have ⟨hxr1_1, hxr1_2, hxr1_3⟩ := split_unused hxr1
            have ⟨hxp2_1, hxp2_2, hxp2_3⟩ := split_unused hxp2
            have ⟨hxp1_1, hxp1_2, hxp1_3⟩ := split_unused hxp1
            have ⟨hxf_1, hxf_2, hxf_3⟩ := split_unused hxf
            have ⟨hxσ_1, hxσ_2, hxσ_3⟩ := split_unused hxσ
            obtain ⟨e1', he1', rel1⟩ := ih_e e1 (by simp; omega) bs t1
              honly.1.1 hbs hnbf1 hbsf hxr1_1 hxp2_1 hxp1_1 hxf_1 hxσ_1 ht1
            obtain ⟨e2', he2', rel2⟩ := ih_e e2 (by simp; omega) bs t2
              honly.1.2 hbs hnbf2 hbsf hxr1_2 hxp2_2 hxp1_2 hxf_2 hxσ_2 ht2
            obtain ⟨e3', he3', rel3⟩ := ih_e e3 (by simp; omega) bs t3
              honly.2 hbs hnbf3 hbsf hxr1_3 hxp2_3 hxp1_3 hxf_3 hxσ_3 ht3
            have hf_none : envLookupT bs f = none :=
              StaticArguments.lookup_none_of_avoid hbsf (by simp [VarId.beq_true_iff])
            have hf_suf2 : envLookupT suf2 f = some 3 := by
              change envLookupT (x3 :: x2 :: x1 :: f :: σ :: env) f = some 3
              rw [envLookupT_cons_ne hd.hx3f, envLookupT_cons_ne hd.hx2f, envLookupT_cons_ne hd.hx1f,
                envLookupT_cons_eq (by simp [VarId.beq_true_iff])]; rfl
            have hf_lookup : envLookupT (bs ++ suf2) f = some (bs.length + 3) := by
              rw [StaticArguments.envLookupT_append, hf_none, hf_suf2]; simp [Nat.add_comm]
            have hrew : rewriteNestedPairCalls f r2 (.App (.Var v) (.Constr 0 [e1, .Constr 0 [e2, e3]])) =
                .App (.App (.App (.Var f) (rewriteNestedPairCalls f r2 e1))
                  (rewriteNestedPairCalls f r2 e2)) (rewriteNestedPairCalls f r2 e3) := by
              simp [rewriteNestedPairCalls, hv]
            refine ⟨.Apply (.Apply (.Apply (.Var (bs.length + 4)) e1') e2') e3', ?_, .call rel1 rel2 rel3⟩
            rw [hrew, lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app]
            have hf_term : lowerTotalExpr (bs ++ suf2) (.Var f) = some (.Var (bs.length + 4)) := by
              simp only [lowerTotalExpr, expandFix, lowerTotal]
              change (match envLookupT (bs ++ suf2) f with | some n => some (Term.Var (n + 1)) | none => none) = _
              rw [hf_lookup, show bs.length + 3 + 1 = bs.length + 4 by omega]
            dsimp only [suf2] at hf_term he1' he2' he3' ⊢
            rw [hf_term, he1', he2', he3']; rfl
  · have ⟨ho1, ho2⟩ := onlyNestedPairCalls_app_parts honly hcall
    have hrew := app_not_nested_pair_call (f := f) hcall
    rw [lowerTotalExpr_app] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨fnS, hfnS, argS, hargS, rfl⟩ := hlow
    have hnp := notBound_app_parts hnbf
    have ⟨hxr1_1, hxr1_2⟩ := unused_app hxr1
    have ⟨hxp2_1, hxp2_2⟩ := unused_app hxp2
    have ⟨hxp1_1, hxp1_2⟩ := unused_app hxp1
    have ⟨hxf_1, hxf_2⟩ := unused_app hxf
    have ⟨hxσ_1, hxσ_2⟩ := unused_app hxσ
    obtain ⟨fnT, hfnT, relfn⟩ := ih_e fn (by simp; omega) bs fnS
      ho1 hbs hnp.1 hbsf hxr1_1 hxp2_1 hxp1_1 hxf_1 hxσ_1 hfnS
    obtain ⟨argT, hargT, relarg⟩ := ih_e arg (by simp; omega) bs argS
      ho2 hbs hnp.2 hbsf hxr1_2 hxp2_2 hxp1_2 hxf_2 hxσ_2 hargS
    refine ⟨.Apply fnT argT, ?_, .apply relfn relarg⟩
    rw [hrew, lowerTotalExpr_app]
    rw [hfnT, hargT]; rfl

private theorem lower3_step_expr (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId)
    (hd : Distinct3 r2 x3 x2 r1 p2 x1 p1 f σ) (e : Expr)
    (ih_e : ∀ e', sizeOf e' < sizeOf e → Lower3Prop r2 x3 x2 r1 p2 x1 p1 f σ env e')
    (ih_l : ∀ es, sizeOf es < sizeOf e → Lower3ListProp r2 x3 x2 r1 p2 x1 p1 f σ env es)
    (ih_let : ∀ binds body, sizeOf binds + sizeOf body < sizeOf e →
      Lower3LetProp r2 x3 x2 r1 p2 x1 p1 f σ env binds body) :
    Lower3Prop r2 x3 x2 r1 p2 x1 p1 f σ env e := by
  match e with
  | .App fn arg => exact lower3_step_app r2 x3 x2 r1 p2 x1 p1 f σ env hd fn arg ih_e
  | .Var x =>
    intro bs ts honly _ _ _ hxr1 hxp2 hxp1 hxf hxσ hlow
    simp only [onlyNestedPairCalls, bne, Bool.not_eq_true'] at honly
    simp only [lowerTotalExpr, expandFix, lowerTotal] at hlow
    cases hidx : envLookupT (bs ++ ([r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env)) x with
    | none => rw [hidx] at hlow; injection hlow
    | some idx =>
      rw [hidx] at hlow; injection hlow with hts; rcases hts with rfl
      obtain ⟨idx2, hidx2, hrel⟩ := lower_var3 r2 x3 x2 r1 p2 x1 p1 f σ env bs x idx
        honly hxr1 hxp2 hxp1 hxf hxσ hidx
      refine ⟨.Var (idx2 + 1), ?_, hrel⟩
      simp only [rewriteNestedPairCalls, lowerTotalExpr, expandFix, lowerTotal]
      rw [hidx2]
  | .Lit ⟨c, ty⟩ =>
    intro bs ts _ _ _ _ _ _ _ _ _ hlow
    simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
    subst hlow
    exact ⟨_, by simp only [rewriteNestedPairCalls, lowerTotalExpr, expandFix, lowerTotal], .constant⟩
  | .Builtin b =>
    intro bs ts _ _ _ _ _ _ _ _ _ hlow
    simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
    rcases hlow with rfl
    exact ⟨_, by simp only [rewriteNestedPairCalls, lowerTotalExpr, expandFix, lowerTotal], .builtin⟩
  | .Error =>
    intro bs ts _ _ _ _ _ _ _ _ _ hlow
    simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
    rcases hlow with rfl
    exact ⟨_, by simp only [rewriteNestedPairCalls, lowerTotalExpr, expandFix, lowerTotal], .error⟩
  | .Lam y b =>
    intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
    let suf2 := [x3, x2, x1, f, σ] ++ env
    simp only [onlyNestedPairCalls, Bool.and_eq_true, bne, Bool.not_eq_true'] at honly
    simp only [notBound, Bool.and_eq_true, bne, Bool.not_eq_true'] at hnbf
    rw [lowerTotalExpr_lam] at hlow
    obtain ⟨bS, hbS, rfl⟩ := Option.map_eq_some_iff.mp hlow
    have hyb : ∀ z ∈ y :: bs, (z == r2) = false := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'; exact honly.1; exact hbs z hz'
    have hyf : ∀ z ∈ y :: bs, (z == f) = false := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'; exact hnbf.1; exact hbsf z hz'
    obtain ⟨bT, hbT, hrel⟩ := ih_e b (by simp; omega) (y :: bs) bS
      honly.2 hyb hnbf.2 hyf (unused_cons hxr1) (unused_cons hxp2) (unused_cons hxp1)
      (unused_cons hxf) (unused_cons hxσ) hbS
    refine ⟨.Lam 0 bT, ?_, .lam hrel⟩
    simp only [rewriteNestedPairCalls]; rw [lowerTotalExpr_lam]
    have hbT' : lowerTotalExpr (y :: (bs ++ suf2)) (rewriteNestedPairCalls f r2 b) = some bT := hbT
    dsimp only [suf2] at hbT'
    rw [hbT']; rfl
  | .Fix z b =>
    intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
    let suf1 := [r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env
    let suf2 := [x3, x2, x1, f, σ] ++ env
    rcases expandFix_nonlam_fix_unfold z b with hnon | ⟨y, inner, rfl⟩
    · simp only [lowerTotalExpr, hnon, lowerTotal] at hlow; injection hlow
    · simp only [onlyNestedPairCalls, Bool.and_eq_true, bne, Bool.not_eq_true'] at honly
      simp only [notBound, Bool.and_eq_true, bne, Bool.not_eq_true'] at hnbf
      let inner' := rewriteNestedPairCalls f r2 inner
      let s_pick : VarId := ⟨maxUidExpr (expandFix inner) + maxUidExpr (expandFix inner') +
        maxUidExpr inner + z.uid + y.uid + f.uid + p1.uid + p2.uid + x1.uid + x2.uid + x3.uid +
        r1.uid + r2.uid + σ.uid + 1, .gen, "s"⟩
      have hs1 : (freeVars (expandFix inner)).contains s_pick = false :=
        maxUidExpr_fresh _ s_pick (by simp [s_pick]; omega)
      have hs2 : (freeVars (expandFix inner')).contains s_pick = false :=
        maxUidExpr_fresh _ s_pick (by simp [s_pick]; omega)
      have hs_r2 : (s_pick == r2) = false := by rw [VarId.beq_false_iff]; right; simp [s_pick]; omega
      have hs_f : (s_pick == f) = false := by rw [VarId.beq_false_iff]; right; simp [s_pick]; omega
      rw [lowerTotalExpr_fix_lam_with_fresh (bs ++ suf1) z y inner s_pick hs1] at hlow
      obtain ⟨bS, hbS, rfl⟩ := Option.map_eq_some_iff.mp hlow
      have hbs' : ∀ w ∈ y :: z :: s_pick :: bs, (w == r2) = false := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw; exact honly.2.1
        rcases List.mem_cons.mp hw with rfl | hw; exact honly.1
        rcases List.mem_cons.mp hw with rfl | hw; exact hs_r2
        exact hbs w hw
      have hbsf' : ∀ w ∈ y :: z :: s_pick :: bs, (w == f) = false := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw; exact hnbf.2.1
        rcases List.mem_cons.mp hw with rfl | hw; exact hnbf.1
        rcases List.mem_cons.mp hw with rfl | hw; exact hs_f
        exact hbsf w hw
      have hbS' : lowerTotalExpr ((y :: z :: s_pick :: bs) ++ suf1) inner = some bS := hbS
      obtain ⟨bT, hbT, hrel⟩ := ih_e inner (by simp; omega)
        (y :: z :: s_pick :: bs) bS
        honly.2.2 hbs' hnbf.2.2 hbsf'
        (unused_fix_lam (s := s_pick) hxr1) (unused_fix_lam (s := s_pick) hxp2)
        (unused_fix_lam (s := s_pick) hxp1) (unused_fix_lam (s := s_pick) hxf)
        (unused_fix_lam (s := s_pick) hxσ) hbS'
      refine ⟨fixLamWrapUplc bT, ?_, ?_⟩
      · simp only [rewriteNestedPairCalls]
        rw [lowerTotalExpr_fix_lam_with_fresh (bs ++ suf2) z y inner' s_pick hs2]
        have hbT' : lowerTotal (y :: z :: s_pick :: (bs ++ suf2)) (expandFix inner') = some bT := hbT
        dsimp only [suf2] at hbT'
        rw [hbT']; rfl
      · simpa only [List.length_cons] using rel3_wrap hrel
  | .Force t =>
    intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
    simp only [onlyNestedPairCalls] at honly
    simp only [notBound] at hnbf
    rw [lowerTotalExpr_force] at hlow
    obtain ⟨tS, htS, rfl⟩ := Option.map_eq_some_iff.mp hlow
    obtain ⟨tT, htT, hrel⟩ := ih_e t (by simp) bs tS
      honly hbs hnbf hbsf (unused_force hxr1) (unused_force hxp2) (unused_force hxp1)
      (unused_force hxf) (unused_force hxσ) htS
    refine ⟨.Force tT, ?_, .force hrel⟩
    simp only [rewriteNestedPairCalls]; rw [lowerTotalExpr_force, htT]; rfl
  | .Delay t =>
    intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
    simp only [onlyNestedPairCalls] at honly
    simp only [notBound] at hnbf
    rw [lowerTotalExpr_delay] at hlow
    obtain ⟨tS, htS, rfl⟩ := Option.map_eq_some_iff.mp hlow
    obtain ⟨tT, htT, hrel⟩ := ih_e t (by simp) bs tS
      honly hbs hnbf hbsf (unused_delay hxr1) (unused_delay hxp2) (unused_delay hxp1)
      (unused_delay hxf) (unused_delay hxσ) htS
    refine ⟨.Delay tT, ?_, .delay hrel⟩
    simp only [rewriteNestedPairCalls]; rw [lowerTotalExpr_delay, htT]; rfl
  | .Constr tag es =>
    intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
    let suf1 := [r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env
    let suf2 := [x3, x2, x1, f, σ] ++ env
    simp only [onlyNestedPairCalls] at honly
    simp only [notBound] at hnbf
    rw [lowerTotalExpr_constr] at hlow
    obtain ⟨tsS, htsS, rfl⟩ := Option.map_eq_some_iff.mp hlow
    have htsS' : lowerTotalExprList (bs ++ suf1) es = some tsS := htsS
    obtain ⟨tsT, htsT, hrels⟩ := ih_l es (by simp; omega) bs tsS
      honly hbs hnbf hbsf (unused_constr hxr1) (unused_constr hxp2) (unused_constr hxp1)
      (unused_constr hxf) (unused_constr hxσ) htsS'
    refine ⟨.Constr tag tsT, ?_, .constr hrels⟩
    simp only [rewriteNestedPairCalls]; rw [lowerTotalExpr_constr]
    have htsT' : lowerTotalList (bs ++ suf2) (expandFixList (rewriteNestedPairCallsList f r2 es)) = some tsT := htsT
    dsimp only [suf2] at htsT'
    rw [htsT']; rfl
  | .Case scrut alts =>
    intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
    let suf1 := [r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env
    let suf2 := [x3, x2, x1, f, σ] ++ env
    simp only [onlyNestedPairCalls, Bool.and_eq_true] at honly
    simp only [notBound, Bool.and_eq_true] at hnbf
    rw [lowerTotalExpr_case] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨sS, hsS, aS, haS, rfl⟩ := hlow
    have ⟨hxr1_1, hxr1_2⟩ := unused_case hxr1
    have ⟨hxp2_1, hxp2_2⟩ := unused_case hxp2
    have ⟨hxp1_1, hxp1_2⟩ := unused_case hxp1
    have ⟨hxf_1, hxf_2⟩ := unused_case hxf
    have ⟨hxσ_1, hxσ_2⟩ := unused_case hxσ
    obtain ⟨sT, hsT, hrels⟩ := ih_e scrut (by simp; omega) bs sS
      honly.1 hbs hnbf.1 hbsf hxr1_1 hxp2_1 hxp1_1 hxf_1 hxσ_1 hsS
    have haS' : lowerTotalExprList (bs ++ suf1) alts = some aS := haS
    obtain ⟨aT, haT, hrela⟩ := ih_l alts (by simp; omega) bs aS
      honly.2 hbs hnbf.2 hbsf hxr1_2 hxp2_2 hxp1_2 hxf_2 hxσ_2 haS'
    refine ⟨.Case sT aT, ?_, .case hrels hrela⟩
    simp only [rewriteNestedPairCalls]; rw [lowerTotalExpr_case]
    have haT' : lowerTotalList (bs ++ suf2) (expandFixList (rewriteNestedPairCallsList f r2 alts)) = some aT := haT
    dsimp only [suf2] at hsT haT'
    rw [hsT, haT']; rfl
  | .Let binds body =>
    intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
    simp only [onlyNestedPairCalls, Bool.and_eq_true] at honly
    simp only [notBound, Bool.and_eq_true] at hnbf
    rw [lowerTotalExpr_let] at hlow
    obtain ⟨bT, hbT, hrel⟩ := ih_let binds body (by simp) bs ts
      honly.1 honly.2 hbs hnbf.1 hnbf.2 hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
    refine ⟨bT, ?_, hrel⟩
    simp only [rewriteNestedPairCalls]; rw [lowerTotalExpr_let]; exact hbT

private theorem lower3_step_list (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId)
    (es : List Expr)
    (ih_e : ∀ e, sizeOf e < sizeOf es → Lower3Prop r2 x3 x2 r1 p2 x1 p1 f σ env e)
    (ih_l : ∀ es', sizeOf es' < sizeOf es → Lower3ListProp r2 x3 x2 r1 p2 x1 p1 f σ env es') :
    Lower3ListProp r2 x3 x2 r1 p2 x1 p1 f σ env es := by
  intro bs ts honly hbs hnbf hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
  match es with
  | [] =>
    rw [lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], by simp only [rewriteNestedPairCallsList, lowerTotalExprList_nil], .nil⟩
  | e :: rest =>
    simp only [onlyNestedPairCallsList, Bool.and_eq_true] at honly
    simp only [notBoundList, Bool.and_eq_true] at hnbf
    rw [lowerTotalExprList_cons] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨t₁, ht₁, ts₁, hts₁, rfl⟩ := hlow
    have ⟨hxr1_1, hxr1_2⟩ := unused_list_cons hxr1
    have ⟨hxp2_1, hxp2_2⟩ := unused_list_cons hxp2
    have ⟨hxp1_1, hxp1_2⟩ := unused_list_cons hxp1
    have ⟨hxf_1, hxf_2⟩ := unused_list_cons hxf
    have ⟨hxσ_1, hxσ_2⟩ := unused_list_cons hxσ
    obtain ⟨tt, htt, hrel⟩ := ih_e e (by simp; omega) bs t₁
      honly.1 hbs hnbf.1 hbsf hxr1_1 hxp2_1 hxp1_1 hxf_1 hxσ_1 ht₁
    obtain ⟨tts, htts, hrels⟩ := ih_l rest (by simp; omega) bs ts₁
      honly.2 hbs hnbf.2 hbsf hxr1_2 hxp2_2 hxp1_2 hxf_2 hxσ_2 hts₁
    refine ⟨tt :: tts, ?_, .cons hrel hrels⟩
    simp only [rewriteNestedPairCallsList]; rw [lowerTotalExprList_cons, htt, htts]; rfl

private theorem lower3_step_let (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId)
    (binds : List (VarId × Expr × Bool)) (body : Expr)
    (ih_e : ∀ e, sizeOf e < sizeOf binds + sizeOf body → Lower3Prop r2 x3 x2 r1 p2 x1 p1 f σ env e)
    (ih_let : ∀ binds' body', sizeOf binds' + sizeOf body' < sizeOf binds + sizeOf body →
      Lower3LetProp r2 x3 x2 r1 p2 x1 p1 f σ env binds' body') :
    Lower3LetProp r2 x3 x2 r1 p2 x1 p1 f σ env binds body := by
  intro bs ts honly_b honly_body hbs hnbf_b hnbf_body hbsf hxr1 hxp2 hxp1 hxf hxσ hlow
  let suf2 := [x3, x2, x1, f, σ] ++ env
  match binds with
  | [] =>
    simp only [expandFixBinds, lowerTotalLet] at hlow
    obtain ⟨tt, htt, hrel⟩ := ih_e body (by simp) bs ts
      honly_body hbs hnbf_body hbsf (unused_let_nil hxr1) (unused_let_nil hxp2)
      (unused_let_nil hxp1) (unused_let_nil hxf) (unused_let_nil hxσ) hlow
    exact ⟨tt, by simpa only [rewriteNestedPairCallsBinds, expandFixBinds, lowerTotalLet] using htt, hrel⟩
  | (x, rhs, er) :: rest =>
    simp only [onlyNestedPairCallsBinds, Bool.and_eq_true, bne, Bool.not_eq_true'] at honly_b
    simp only [notBoundBinds, Bool.and_eq_true, bne, Bool.not_eq_true'] at hnbf_b
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hlow
    obtain ⟨r₁, hr₁, rest₁, hrest₁, rfl⟩ := hlow
    have hbs' : ∀ y ∈ x :: bs, (y == r2) = false := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact honly_b.1.1
      · exact hbs y hy'
    have hbsf' : ∀ y ∈ x :: bs, (y == f) = false := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hnbf_b.1.1
      · exact hbsf y hy'
    have ⟨hxr1_1, hxr1_2⟩ := unused_let_cons hxr1
    have ⟨hxp2_1, hxp2_2⟩ := unused_let_cons hxp2
    have ⟨hxp1_1, hxp1_2⟩ := unused_let_cons hxp1
    have ⟨hxf_1, hxf_2⟩ := unused_let_cons hxf
    have ⟨hxσ_1, hxσ_2⟩ := unused_let_cons hxσ
    obtain ⟨tr, htr, hrr⟩ := ih_e rhs (by simp; omega) bs r₁
      honly_b.1.2 hbs hnbf_b.1.2 hbsf hxr1_1 hxp2_1 hxp1_1 hxf_1 hxσ_1 hr₁
    obtain ⟨trest, htrest, hrrest⟩ := ih_let rest body (by simp; omega)
      (x :: bs) rest₁
      honly_b.2 honly_body hbs' hnbf_b.2 hnbf_body hbsf' hxr1_2 hxp2_2 hxp1_2 hxf_2 hxσ_2 hrest₁
    refine ⟨.Apply (.Lam 0 trest) tr, ?_, .apply (.lam hrrest) hrr⟩
    simp only [rewriteNestedPairCallsBinds, expandFixBinds, lowerTotalLet]
    rw [List.cons_append] at htrest
    have htr' : lowerTotal (bs ++ suf2) (expandFix (rewriteNestedPairCalls f r2 rhs)) = some tr := htr
    have htrest' : lowerTotalLet (x :: (bs ++ suf2))
        (expandFixBinds (rewriteNestedPairCallsBinds f r2 rest))
        (expandFix (rewriteNestedPairCalls f r2 body)) = some trest := htrest
    dsimp only [suf2] at htr' htrest'
    rw [htr', htrest']; rfl

private theorem lower3_all (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId)
    (hd : Distinct3 r2 x3 x2 r1 p2 x1 p1 f σ) :
    ∀ n : Nat,
      (∀ e, sizeOf e ≤ n → Lower3Prop r2 x3 x2 r1 p2 x1 p1 f σ env e) ∧
      (∀ es, sizeOf es ≤ n → Lower3ListProp r2 x3 x2 r1 p2 x1 p1 f σ env es) ∧
      (∀ binds body, sizeOf binds + sizeOf body ≤ n → Lower3LetProp r2 x3 x2 r1 p2 x1 p1 f σ env binds body)
  | 0 =>
    ⟨fun e h => by cases e <;> simp at h <;> omega,
     fun es h => by cases es <;> simp at h <;> omega,
     fun binds body h => by cases body <;> simp at h <;> omega⟩
  | n + 1 =>
    let ih := lower3_all r2 x3 x2 r1 p2 x1 p1 f σ env hd n
    ⟨fun e he => lower3_step_expr r2 x3 x2 r1 p2 x1 p1 f σ env hd e
       (fun e' h => ih.1 e' (by omega))
       (fun es h => ih.2.1 es (by omega))
       (fun binds body h => ih.2.2 binds body (by omega)),
     fun es hes => lower3_step_list r2 x3 x2 r1 p2 x1 p1 f σ env es
       (fun e h => ih.1 e (by omega))
       (fun es' h => ih.2.1 es' (by omega)),
     fun binds body hb => lower3_step_let r2 x3 x2 r1 p2 x1 p1 f σ env binds body
       (fun e h => ih.1 e (by omega))
       (fun binds' body' h => ih.2.2 binds' body' (by omega))⟩

theorem lower3_rel (r2 x3 x2 r1 p2 x1 p1 f σ : VarId) (env : List VarId)
    (hd : Distinct3 r2 x3 x2 r1 p2 x1 p1 f σ) (e : Expr) :
    Lower3Prop r2 x3 x2 r1 p2 x1 p1 f σ env e :=
  (lower3_all r2 x3 x2 r1 p2 x1 p1 f σ env hd (sizeOf e)).1 e (Nat.le_refl _)

end Lower3

/-! ## Local soundness theorems for the 3 unboxFixTupleRoot arms -/

private theorem distinctBinders_head {v a : VarId} {rest : List VarId}
    (h : UnboxFixTuple.distinctBinders (v :: rest) = true) (ha : a ∈ rest) : (a == v) = false := by
  simp only [UnboxFixTuple.distinctBinders, Bool.and_eq_true, List.all_eq_true] at h
  exact not_bne (h.1 a ha)

omit sv in
private theorem distinctBinders_tail {v : VarId} {rest : List VarId}
    (h : UnboxFixTuple.distinctBinders (v :: rest) = true) : UnboxFixTuple.distinctBinders rest = true := by
  simp only [UnboxFixTuple.distinctBinders, Bool.and_eq_true] at h; exact h.2

private theorem unbox2_cont_local (f p p' x1 x2 r f' : VarId) (body a0 b0 : Expr)
    (hp' : (p' == p) = true) (hf' : (f' == f) = true)
    (hdist : UnboxFixTuple.distinctBinders [f, p, x1, x2, r] = true)
    (hp : (freeVars body).contains p = false)
    (hf : (freeVars body).contains f = false)
    (hnbf : notBound f body = true)
    (honly : onlyPairCalls r body = true) :
    MIRCtxRefines
      (.App (.Fix f (.Lam p (.App (.Case (.Var p') [.Lam x1 (.Lam x2 (.Lam r body))]) (.Var f'))))
        (.Constr 0 [a0, b0]))
      (.App (.App (.Fix f (.Lam x1 (.Lam x2 (rewritePairCalls f r body)))) a0) b0) := by
  intro env
  let srcWrapper := Expr.App (.Case (.Var p') [.Lam x1 (.Lam x2 (.Lam r body))]) (.Var f')
  let tgtBody := rewritePairCalls f r body
  let σ : VarId := ⟨maxUidExpr (expandFix srcWrapper) + maxUidExpr (expandFix (.Lam x2 tgtBody)) +
    maxUidExpr body + f.uid + p.uid + x1.uid + x2.uid + r.uid + 1, .gen, "s"⟩
  have hσ_src : (freeVars (expandFix srcWrapper)).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hσ_tgt : (freeVars (expandFix (.Lam x2 tgtBody))).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hσ_body : (freeVars body).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hd1 := distinctBinders_tail hdist
  have hd2 := distinctBinders_tail hd1
  have hd3 := distinctBinders_tail hd2
  have hf_p : (f == p) = false := beq_symm_false (distinctBinders_head hdist (by simp))
  have hf_x1 : (f == x1) = false := beq_symm_false (distinctBinders_head hdist (by simp))
  have hf_x2 : (f == x2) = false := beq_symm_false (distinctBinders_head hdist (by simp))
  have hf_r : (f == r) = false := beq_symm_false (distinctBinders_head hdist (by simp))
  have hp_x1 : (p == x1) = false := beq_symm_false (distinctBinders_head hd1 (by simp))
  have hp_x2 : (p == x2) = false := beq_symm_false (distinctBinders_head hd1 (by simp))
  have hp_r : (p == r) = false := beq_symm_false (distinctBinders_head hd1 (by simp))
  have hx1_x2 : (x1 == x2) = false := beq_symm_false (distinctBinders_head hd2 (by simp))
  have hx1_r : (x1 == r) = false := beq_symm_false (distinctBinders_head hd2 (by simp))
  have hx2_r : (x2 == r) = false := beq_symm_false (distinctBinders_head hd3 (by simp))
  have hpf' : (p == f') = false := beq_trans_false_left (beq_symm_false hf_p) hf'
  have hsrc : lowerTotalExpr env (.App (.Fix f (.Lam p srcWrapper)) (.Constr 0 [a0, b0])) =
      (do
        let bS ← lowerTotalExpr (r :: x2 :: x1 :: p :: f :: σ :: env) body
        let a0' ← lowerTotalExpr env a0
        let b0' ← lowerTotalExpr env b0
        some (.Apply (fixLamWrapUplc (src2Body true bS)) (.Constr 0 [a0', b0']))) := by
    rw [lowerTotalExpr_app, lowerTotalExpr_fix_lam_with_fresh env f p srcWrapper σ hσ_src,
      lowerTotalExpr_constr_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil]
    simp only [srcWrapper, expandFix, expandFixList, lowerTotal, lowerTotalList,
      Option.bind_eq_bind, Option.bind_some]
    rw [envLookupT_cons_eq (beq_symm_true hp'),
      envLookupT_cons_ne hpf',
      envLookupT_cons_eq (beq_symm_true hf')]
    simp only [Option.bind_some]
    cases hb : lowerTotal (r :: x2 :: x1 :: p :: f :: σ :: env) (expandFix body) <;>
      cases ha : lowerTotalExpr env a0 <;>
      cases hbc : lowerTotalExpr env b0 <;>
      simp [hb, ha, hbc, Option.bind_eq_bind, lowerTotalExpr, src2Body]
  have htgt : lowerTotalExpr env (.App (.App (.Fix f (.Lam x1 (.Lam x2 tgtBody))) a0) b0) =
      (do
        let bT ← lowerTotalExpr (x2 :: x1 :: f :: σ :: env) tgtBody
        let a0' ← lowerTotalExpr env a0
        let b0' ← lowerTotalExpr env b0
        some (.Apply (.Apply (fixLamWrapUplc (.Lam 0 bT)) a0') b0')) := by
    rw [lowerTotalExpr_app, lowerTotalExpr_app,
      lowerTotalExpr_fix_lam_with_fresh env f x1 (.Lam x2 tgtBody) σ hσ_tgt]
    simp only [expandFix, lowerTotal, Option.bind_eq_bind]
    cases hb : lowerTotal (x2 :: x1 :: f :: σ :: env) (expandFix tgtBody) <;>
      cases ha : lowerTotalExpr env a0 <;>
      cases hbc : lowerTotalExpr env b0 <;>
      simp [hb, ha, hbc, Option.bind_eq_bind, lowerTotalExpr]
  rw [hsrc, htgt]
  cases hbS : lowerTotalExpr (r :: x2 :: x1 :: p :: f :: σ :: env) body with
  | none => exact ⟨fun h => absurd h (by simp), trivial⟩
  | some bS =>
    cases ha0 : lowerTotalExpr env a0 with
    | none => exact ⟨fun h => absurd h (by simp [hbS]), trivial⟩
    | some a0' =>
      cases hb0 : lowerTotalExpr env b0 with
      | none => exact ⟨fun h => absurd h (by simp [hbS, ha0]), trivial⟩
      | some b0' =>
        have hbodyS' : lowerTotalExpr ([] ++ ((if true then [r, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env)) body = some bS := hbS
        obtain ⟨bT, hbT, hrel⟩ := lower2_rel true r x2 x1 p f σ env
          hx1_x2 hx2_r hx1_r
          (beq_symm_false hf_x2) (beq_symm_false hf_x1)
          (beq_symm_false hp_x2) (beq_symm_false hp_x1)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          (Or.inr hf_r) (beq_symm_false hf_p)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          body [] bS honly (fun _ hm => absurd hm List.not_mem_nil)
          (Or.inr hnbf) (Or.inr fun _ hm => absurd hm List.not_mem_nil)
          (Or.inr hp) (Or.inr (Or.inr hf)) (Or.inr hσ_body) hbodyS'
        have hbT' : lowerTotalExpr (x2 :: x1 :: f :: σ :: env) tgtBody = some bT := hbT
        simp only [hbS, ha0, hb0, hbT', Option.bind_eq_bind, Option.bind_some, Option.isSome_some]
        refine ⟨fun _ => trivial, ?_⟩
        refine ctxRefines_of_openRefines (fun k hk => ?_)
          (openRefines_unbox2 hrel (lowerTotalExpr_closedAt ha0) (lowerTotalExpr_closedAt hb0))
        simp only [fixLamWrapUplc, src2Body, Bool.true_eq_false, ↓reduceIte,
          closedAt, closedAtList, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hk ⊢
        have hb_closed := hrel.closedAt k (by
          rw [show ([] : List VarId).length + src2Offset true + k = k + 1 + 1 + 1 + 1 + 1 + 1 by
            simp [src2Offset]; omega]
          exact hk.1.2.1.1.2)
        refine ⟨⟨⟨hk.1.1, ?_, hk.1.2.2⟩, hk.2.1⟩, hk.2.2⟩
        rw [show k + 1 + 1 + 1 + 1 = 0 + 4 + k by omega]
        exact hb_closed

private theorem unbox2_direct_local (f p p' x1 x2 : VarId) (body a0 b0 : Expr)
    (hp' : (p' == p) = true)
    (hdist : UnboxFixTuple.distinctBinders [f, p, x1, x2] = true)
    (hp : (freeVars body).contains p = false)
    (honly : onlyPairCalls f body = true) :
    MIRCtxRefines
      (.App (.Fix f (.Lam p (.Case (.Var p') [.Lam x1 (.Lam x2 body)]))) (.Constr 0 [a0, b0]))
      (.App (.App (.Fix f (.Lam x1 (.Lam x2 (rewritePairCalls f f body)))) a0) b0) := by
  intro env
  let srcWrapper := Expr.Case (.Var p') [.Lam x1 (.Lam x2 body)]
  let tgtBody := rewritePairCalls f f body
  let σ : VarId := ⟨maxUidExpr (expandFix srcWrapper) + maxUidExpr (expandFix (.Lam x2 tgtBody)) +
    maxUidExpr body + f.uid + p.uid + x1.uid + x2.uid + 1, .gen, "s"⟩
  have hσ_src : (freeVars (expandFix srcWrapper)).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hσ_tgt : (freeVars (expandFix (.Lam x2 tgtBody))).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hσ_body : (freeVars body).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hd1 := distinctBinders_tail hdist
  have hd2 := distinctBinders_tail hd1
  have hf_p : (f == p) = false := beq_symm_false (distinctBinders_head hdist (by simp))
  have hf_x1 : (f == x1) = false := beq_symm_false (distinctBinders_head hdist (by simp))
  have hf_x2 : (f == x2) = false := beq_symm_false (distinctBinders_head hdist (by simp))
  have hp_x1 : (p == x1) = false := beq_symm_false (distinctBinders_head hd1 (by simp))
  have hp_x2 : (p == x2) = false := beq_symm_false (distinctBinders_head hd1 (by simp))
  have hx1_x2 : (x1 == x2) = false := beq_symm_false (distinctBinders_head hd2 (by simp))
  have hsrc : lowerTotalExpr env (.App (.Fix f (.Lam p srcWrapper)) (.Constr 0 [a0, b0])) =
      (do
        let bS ← lowerTotalExpr (x2 :: x1 :: p :: f :: σ :: env) body
        let a0' ← lowerTotalExpr env a0
        let b0' ← lowerTotalExpr env b0
        some (.Apply (fixLamWrapUplc (src2Body false bS)) (.Constr 0 [a0', b0']))) := by
    rw [lowerTotalExpr_app, lowerTotalExpr_fix_lam_with_fresh env f p srcWrapper σ hσ_src,
      lowerTotalExpr_constr_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil]
    simp only [srcWrapper, expandFix, expandFixList, lowerTotal, lowerTotalList,
      Option.bind_eq_bind, Option.bind_some]
    rw [envLookupT_cons_eq (beq_symm_true hp')]
    simp only [Option.bind_some]
    cases hb : lowerTotal (x2 :: x1 :: p :: f :: σ :: env) (expandFix body) <;>
      cases ha : lowerTotalExpr env a0 <;>
      cases hbc : lowerTotalExpr env b0 <;>
      simp [hb, ha, hbc, Option.bind_eq_bind, lowerTotalExpr, src2Body]
  have htgt : lowerTotalExpr env (.App (.App (.Fix f (.Lam x1 (.Lam x2 tgtBody))) a0) b0) =
      (do
        let bT ← lowerTotalExpr (x2 :: x1 :: f :: σ :: env) tgtBody
        let a0' ← lowerTotalExpr env a0
        let b0' ← lowerTotalExpr env b0
        some (.Apply (.Apply (fixLamWrapUplc (.Lam 0 bT)) a0') b0')) := by
    rw [lowerTotalExpr_app, lowerTotalExpr_app,
      lowerTotalExpr_fix_lam_with_fresh env f x1 (.Lam x2 tgtBody) σ hσ_tgt]
    simp only [expandFix, lowerTotal, Option.bind_eq_bind]
    cases hb : lowerTotal (x2 :: x1 :: f :: σ :: env) (expandFix tgtBody) <;>
      cases ha : lowerTotalExpr env a0 <;>
      cases hbc : lowerTotalExpr env b0 <;>
      simp [hb, ha, hbc, Option.bind_eq_bind, lowerTotalExpr]
  rw [hsrc, htgt]
  cases hbS : lowerTotalExpr (x2 :: x1 :: p :: f :: σ :: env) body with
  | none => exact ⟨fun h => absurd h (by simp), trivial⟩
  | some bS =>
    cases ha0 : lowerTotalExpr env a0 with
    | none => exact ⟨fun h => absurd h (by simp [hbS]), trivial⟩
    | some a0' =>
      cases hb0 : lowerTotalExpr env b0 with
      | none => exact ⟨fun h => absurd h (by simp [hbS, ha0]), trivial⟩
      | some b0' =>
        have hbodyS' : lowerTotalExpr ([] ++ ((if false then [f, x2, x1, p, f, σ] else [x2, x1, p, f, σ]) ++ env)) body = some bS := hbS
        obtain ⟨bT, hbT, hrel⟩ := lower2_rel false f x2 x1 p f σ env
          hx1_x2 (beq_symm_false hf_x2) (beq_symm_false hf_x1)
          (beq_symm_false hf_x2) (beq_symm_false hf_x1)
          (beq_symm_false hp_x2) (beq_symm_false hp_x1)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          (Or.inl rfl) (beq_symm_false hf_p)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          (by rw [VarId.beq_false_iff]; right; simp [σ]; omega)
          body [] bS honly (fun _ hm => absurd hm List.not_mem_nil)
          (Or.inl rfl) (Or.inl rfl) (Or.inr hp) (Or.inl rfl) (Or.inr hσ_body) hbodyS'
        have hbT' : lowerTotalExpr (x2 :: x1 :: f :: σ :: env) tgtBody = some bT := hbT
        simp only [hbS, ha0, hb0, hbT', Option.bind_eq_bind, Option.bind_some, Option.isSome_some]
        refine ⟨fun _ => trivial, ?_⟩
        refine ctxRefines_of_openRefines (fun k hk => ?_)
          (openRefines_unbox2 hrel (lowerTotalExpr_closedAt ha0) (lowerTotalExpr_closedAt hb0))
        simp only [fixLamWrapUplc, src2Body, Bool.false_eq_true, ↓reduceIte,
          closedAt, closedAtList, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hk ⊢
        have hb_closed := hrel.closedAt k (by
          rw [show ([] : List VarId).length + src2Offset false + k = k + 1 + 1 + 1 + 1 + 1 by
            simp [src2Offset]; omega]
          exact hk.1.2.1.2)
        refine ⟨⟨⟨hk.1.1, ?_, hk.1.2.2⟩, hk.2.1⟩, hk.2.2⟩
        rw [show k + 1 + 1 + 1 + 1 = 0 + 4 + k by omega]
        exact hb_closed

private theorem unbox3_local (f p1 p1' x1 p2 r1 p2' x2 x3 r2 r1' f' : VarId) (body a0 b0 c0 : Expr)
    (hp1' : (p1' == p1) = true) (hp2' : (p2' == p2) = true)
    (hr1' : (r1' == r1) = true) (hf' : (f' == f) = true)
    (hdist : UnboxFixTuple.distinctBinders [f, p1, x1, p2, r1, x2, x3, r2] = true)
    (hp1 : (freeVars body).contains p1 = false)
    (hp2 : (freeVars body).contains p2 = false)
    (hr1 : (freeVars body).contains r1 = false)
    (hf : (freeVars body).contains f = false)
    (hnbf : notBound f body = true)
    (honly : onlyNestedPairCalls r2 body = true) :
    MIRCtxRefines
      (.App (.Fix f (.Lam p1 (.App (.Case (.Var p1') [.Lam x1 (.Lam p2 (.Lam r1
        (.App (.Case (.Var p2') [.Lam x2 (.Lam x3 (.Lam r2 body))]) (.Var r1'))))]) (.Var f'))))
        (.Constr 0 [a0, .Constr 0 [b0, c0]]))
      (.App (.App (.App (.Fix f (.Lam x1 (.Lam x2 (.Lam x3 (rewriteNestedPairCalls f r2 body)))))
        a0) b0) c0) := by
  intro env
  let srcWrapper := Expr.App (.Case (.Var p1') [.Lam x1 (.Lam p2 (.Lam r1
    (.App (.Case (.Var p2') [.Lam x2 (.Lam x3 (.Lam r2 body))]) (.Var r1'))))]) (.Var f')
  let tgtBody := rewriteNestedPairCalls f r2 body
  let σ : VarId := ⟨maxUidExpr (expandFix srcWrapper) + maxUidExpr (expandFix (.Lam x2 (.Lam x3 tgtBody))) +
    maxUidExpr body + f.uid + p1.uid + x1.uid + p2.uid + r1.uid + x2.uid + x3.uid + r2.uid + 1, .gen, "s"⟩
  have hσ_src : (freeVars (expandFix srcWrapper)).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hσ_tgt : (freeVars (expandFix (.Lam x2 (.Lam x3 tgtBody)))).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hσ_body : (freeVars body).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp [σ]; omega)
  have hd1 := distinctBinders_tail hdist
  have hd2 := distinctBinders_tail hd1
  have hd3 := distinctBinders_tail hd2
  have hd4 := distinctBinders_tail hd3
  have hd5 := distinctBinders_tail hd4
  have hd6 := distinctBinders_tail hd5
  have hσ_ne : ∀ u ∈ [f, p1, x1, p2, r1, x2, x3, r2], (u == σ) = false := fun u hu => by
    rw [VarId.beq_false_iff]; right
    rcases List.mem_cons.mp hu with rfl | hu; simp [σ]; omega
    rcases List.mem_cons.mp hu with rfl | hu; simp [σ]; omega
    rcases List.mem_cons.mp hu with rfl | hu; simp [σ]; omega
    rcases List.mem_cons.mp hu with rfl | hu; simp [σ]; omega
    rcases List.mem_cons.mp hu with rfl | hu; simp [σ]; omega
    rcases List.mem_cons.mp hu with rfl | hu; simp [σ]; omega
    rcases List.mem_cons.mp hu with rfl | hu; simp [σ]; omega
    rcases List.mem_cons.mp hu with rfl | hu; simp [σ]; omega
    contradiction
  have hp1f : (p1 == f) = false := distinctBinders_head hdist (by simp)
  have hp1f' : (p1 == f') = false := beq_trans_false_left hp1f hf'
  have hr1p2 : (r1 == p2) = false := distinctBinders_head hd3 (by simp)
  have hr1p2' : (r1 == p2') = false := beq_trans_false_left hr1p2 hp2'
  have hsrc : lowerTotalExpr env (.App (.Fix f (.Lam p1 srcWrapper))
      (.Constr 0 [a0, .Constr 0 [b0, c0]])) =
      (do
        let bS ← lowerTotalExpr (r2 :: x3 :: x2 :: r1 :: p2 :: x1 :: p1 :: f :: σ :: env) body
        let a0' ← lowerTotalExpr env a0
        let b0' ← lowerTotalExpr env b0
        let c0' ← lowerTotalExpr env c0
        some (.Apply (fixLamWrapUplc (src3Body bS)) (.Constr 0 [a0', .Constr 0 [b0', c0']]))) := by
    rw [lowerTotalExpr_app, lowerTotalExpr_fix_lam_with_fresh env f p1 srcWrapper σ hσ_src,
      lowerTotalExpr_constr_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil,
      lowerTotalExpr_constr_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil]
    simp only [srcWrapper, expandFix, expandFixList, lowerTotal, lowerTotalList,
      Option.bind_eq_bind, Option.bind_some]
    rw [envLookupT_cons_eq (beq_symm_true hp1'),
      envLookupT_cons_ne hr1p2',
      envLookupT_cons_eq (beq_symm_true hp2'),
      envLookupT_cons_eq (beq_symm_true hr1'),
      envLookupT_cons_ne hp1f',
      envLookupT_cons_eq (beq_symm_true hf')]
    simp only [Option.bind_some]
    cases hb : lowerTotal (r2 :: x3 :: x2 :: r1 :: p2 :: x1 :: p1 :: f :: σ :: env) (expandFix body) <;>
      cases ha : lowerTotalExpr env a0 <;>
      cases hbb : lowerTotalExpr env b0 <;>
      cases hcc : lowerTotalExpr env c0 <;>
      simp [hb, ha, hbb, hcc, Option.bind_eq_bind, lowerTotalExpr, src3Body, src3InnerBody]
  have htgt : lowerTotalExpr env (.App (.App (.App (.Fix f (.Lam x1 (.Lam x2 (.Lam x3 tgtBody))))
      a0) b0) c0) =
      (do
        let bT ← lowerTotalExpr (x3 :: x2 :: x1 :: f :: σ :: env) tgtBody
        let a0' ← lowerTotalExpr env a0
        let b0' ← lowerTotalExpr env b0
        let c0' ← lowerTotalExpr env c0
        some (.Apply (.Apply (.Apply (fixLamWrapUplc (.Lam 0 (.Lam 0 bT))) a0') b0') c0')) := by
    rw [lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app,
      lowerTotalExpr_fix_lam_with_fresh env f x1 (.Lam x2 (.Lam x3 tgtBody)) σ hσ_tgt]
    simp only [expandFix, lowerTotal, Option.bind_eq_bind]
    cases hb : lowerTotal (x3 :: x2 :: x1 :: f :: σ :: env) (expandFix tgtBody) <;>
      cases ha : lowerTotalExpr env a0 <;>
      cases hbb : lowerTotalExpr env b0 <;>
      cases hcc : lowerTotalExpr env c0 <;>
      simp [hb, ha, hbb, hcc, Option.bind_eq_bind, lowerTotalExpr]
  rw [hsrc, htgt]
  cases hbS : lowerTotalExpr (r2 :: x3 :: x2 :: r1 :: p2 :: x1 :: p1 :: f :: σ :: env) body with
  | none => exact ⟨fun h => absurd h (by simp), trivial⟩
  | some bS =>
    cases ha0 : lowerTotalExpr env a0 with
    | none => exact ⟨fun h => absurd h (by simp [hbS]), trivial⟩
    | some a0' =>
      cases hb0 : lowerTotalExpr env b0 with
      | none => exact ⟨fun h => absurd h (by simp [hbS, ha0]), trivial⟩
      | some b0' =>
        cases hc0 : lowerTotalExpr env c0 with
        | none => exact ⟨fun h => absurd h (by simp [hbS, ha0, hb0]), trivial⟩
        | some c0' =>
          have hbodyS' : lowerTotalExpr ([] ++ ([r2, x3, x2, r1, p2, x1, p1, f, σ] ++ env)) body = some bS := hbS
          obtain ⟨bT, hbT, hrel⟩ := lower3_rel r2 x3 x2 r1 p2 x1 p1 f σ env
            ⟨distinctBinders_head hd5 (by simp),
             distinctBinders_head hd2 (by simp),
             distinctBinders_head hd2 (by simp),
             beq_symm_false (distinctBinders_head hd6 (by simp)),
             beq_symm_false (distinctBinders_head hd5 (by simp)),
             beq_symm_false (distinctBinders_head hd2 (by simp)),
             distinctBinders_head hd4 (by simp),
             distinctBinders_head hd4 (by simp),
             beq_symm_false (distinctBinders_head hd2 (by simp)),
             distinctBinders_head hd3 (by simp),
             distinctBinders_head hd3 (by simp),
             beq_symm_false (distinctBinders_head hd2 (by simp)),
             distinctBinders_head hd1 (by simp),
             distinctBinders_head hd1 (by simp),
             distinctBinders_head hd1 (by simp),
             distinctBinders_head hdist (by simp),
             distinctBinders_head hdist (by simp),
             distinctBinders_head hdist (by simp),
             hσ_ne x3 (by simp), hσ_ne x2 (by simp), hσ_ne x1 (by simp)⟩
            body [] bS honly (fun _ hm => absurd hm List.not_mem_nil)
            hnbf (fun _ hm => absurd hm List.not_mem_nil)
            (Or.inr hr1) (Or.inr hp2) (Or.inr hp1) (Or.inr hf) (Or.inr hσ_body) hbodyS'
          have hbT' : lowerTotalExpr (x3 :: x2 :: x1 :: f :: σ :: env) tgtBody = some bT := hbT
          simp only [hbS, ha0, hb0, hc0, hbT', Option.bind_eq_bind, Option.bind_some, Option.isSome_some]
          refine ⟨fun _ => trivial, ?_⟩
          refine ctxRefines_of_openRefines (fun k hk => ?_)
            (openRefines_unbox3 hrel (lowerTotalExpr_closedAt ha0)
              (lowerTotalExpr_closedAt hb0) (lowerTotalExpr_closedAt hc0))
          simp only [fixLamWrapUplc, src3Body, src3InnerBody,
            closedAt, closedAtList, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hk ⊢
          have hb_closed := hrel.closedAt k (by
            rw [show ([] : List VarId).length + 9 + k = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by simp; omega]
            exact hk.1.2.1.1.2.1.2)
          refine ⟨⟨⟨⟨hk.1.1, ?_, hk.1.2.2⟩, hk.2.1⟩, hk.2.2.1⟩, hk.2.2.2⟩
          rw [show k + 1 + 1 + 1 + 1 + 1 = 0 + 5 + k by omega]
          exact hb_closed

end UnboxFixTupleSound

open UnboxFixTupleSound

/-! ## Public refinement certificates -/

private theorem unbox3Root_refines (expression : Expr) :
    MIRCtxRefines expression (unbox3Root expression) := by
  unfold unbox3Root
  split
  · rename_i f p1 p1' x1 p2 r1 p2' x2 x3 r2 body r1' f' a0 b0 c0
    split
    · rename_i hguard
      simp only [Bool.and_eq_true] at hguard
      rcases hguard with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1', hp2'⟩, hr1'⟩, hf'⟩, hdist⟩, hnp1⟩, hnp2⟩, hnr1⟩, hnf⟩, hnbf⟩, honly⟩
      simp only [Bool.not_eq_true'] at hnp1 hnp2 hnr1 hnf
      exact unbox3_local f p1 p1' x1 p2 r1 p2' x2 x3 r2 r1' f' body a0 b0 c0 hp1' hp2' hr1' hf' hdist hnp1 hnp2 hnr1 hnf hnbf honly
    · exact mirCtxRefines_refl _
  · exact mirCtxRefines_refl _

private theorem unbox2ContRoot_refines (expression : Expr) :
    MIRCtxRefines expression (unbox2ContRoot expression) := by
  unfold unbox2ContRoot
  split
  · rename_i f p p' x1 x2 r body f' a0 b0
    split
    · rename_i hguard
      simp only [Bool.and_eq_true] at hguard
      rcases hguard with ⟨⟨⟨⟨⟨⟨hp', hf'⟩, hdist⟩, hnp⟩, hnf⟩, hnbf⟩, honly⟩
      simp only [Bool.not_eq_true'] at hnp hnf
      exact unbox2_cont_local f p p' x1 x2 r f' body a0 b0 hp' hf' hdist hnp hnf hnbf honly
    · exact mirCtxRefines_refl _
  · exact mirCtxRefines_refl _

private theorem unbox2DirectRoot_refines (expression : Expr) :
    MIRCtxRefines expression (unbox2DirectRoot expression) := by
  unfold unbox2DirectRoot
  split
  · rename_i f p p' x1 x2 body a0 b0
    split
    · rename_i hguard
      simp only [Bool.and_eq_true] at hguard
      rcases hguard with ⟨⟨⟨hp', hdist⟩, hnp⟩, honly⟩
      simp only [Bool.not_eq_true'] at hnp
      exact unbox2_direct_local f p p' x1 x2 body a0 b0 hp' hdist hnp honly
    · exact mirCtxRefines_refl _
  · exact mirCtxRefines_refl _

theorem unboxFixTupleRoot_refines (expression : Expr) :
    MIRCtxRefines expression (unboxFixTupleRoot expression) :=
  mirCtxRefines_trans (unbox3Root_refines expression)
    (mirCtxRefines_trans (unbox2ContRoot_refines _) (unbox2DirectRoot_refines _))



theorem unboxFixTupleCore_refines (expression : Expr) :
    MIRCtxRefines expression (unboxFixTupleCore expression) := by
  unfold unboxFixTupleCore
  exact rewriteBottomUp_refines unboxFixTupleRoot unboxFixTupleRoot_refines (fun _ _ => rfl) _ _

/-- Whole-pass certificate for recursive tuple-unboxing. -/
theorem unboxFixTuple_refines (expression : Expr) :
    MIRCtxRefines expression (unboxFixTuple expression) :=
  mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines expression)
    (unboxFixTupleCore_refines _)

end Moist.Verified.MIR

