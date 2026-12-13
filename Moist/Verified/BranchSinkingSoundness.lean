import Moist.MIR.Optimize.Advanced.BranchSinking
import Moist.Verified.ShapesSoundness.Simplify
import Moist.Verified.ShapeFacts.Results
import Moist.Verified.GuardsSoundness.BlockSwap

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of `sinkBranchLets` (Pass 15)

Proves `sinkBranchLets_refines [sv : Moist.CEK.SemVariant] (e : Expr) : MIRCtxRefines e (sinkBranchLets e)`
for both semantics variants (`C` and `E`).
-/

namespace Moist.Verified.BranchSinking

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.Guards (blockSwap is0preserving_blockSwap shiftBisimEnv_blockSwap
  lookupShift_blockSwap shiftN lower_prepend_all closedAt_shiftN extendAll_wf obsEq_shiftN)
open Moist.Verified.FloatOut (LookupShift lowerTotalExpr_lookupShift)

section PureHelpers
set_option linter.unusedSectionVars false

omit sv in
mutual
  theorem sinkFreshIn_eq_freshIn (avoid : List VarId) (e : Expr) :
      sinkFreshIn avoid e = freshIn avoid e := by
    match e with
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      simp only [sinkFreshIn, freshIn]
    | .Lam x body =>
      simp only [sinkFreshIn, freshIn, sinkFreshIn_eq_freshIn (x :: avoid) body]
    | .Fix x body =>
      simp only [sinkFreshIn, freshIn, sinkFreshIn_eq_freshIn (x :: avoid) body]
    | .App f a =>
      simp only [sinkFreshIn, freshIn, sinkFreshIn_eq_freshIn avoid f, sinkFreshIn_eq_freshIn avoid a]
    | .Force inner =>
      simp only [sinkFreshIn, freshIn, sinkFreshIn_eq_freshIn avoid inner]
    | .Delay inner =>
      simp only [sinkFreshIn, freshIn, sinkFreshIn_eq_freshIn avoid inner]
    | .Constr _ es =>
      simp only [sinkFreshIn, freshIn, sinkFreshInList_eq_freshInList avoid es]
    | .Case s alts =>
      simp only [sinkFreshIn, freshIn, sinkFreshIn_eq_freshIn avoid s,
        sinkFreshInList_eq_freshInList avoid alts]
    | .Let bs body =>
      simp only [sinkFreshIn, freshIn, sinkFreshInLet_eq_freshInLet avoid bs body]
  termination_by sizeOf e

  theorem sinkFreshInList_eq_freshInList (avoid : List VarId) (es : List Expr) :
      sinkFreshInList avoid es = freshInList avoid es := by
    match es with
    | [] => simp only [sinkFreshInList, freshInList]
    | e :: rest =>
      simp only [sinkFreshInList, freshInList, sinkFreshIn_eq_freshIn avoid e,
        sinkFreshInList_eq_freshInList avoid rest]
  termination_by sizeOf es

  theorem sinkFreshInLet_eq_freshInLet (avoid : List VarId) (bs : List (VarId × Expr × Bool))
      (body : Expr) : sinkFreshInLet avoid bs body = freshInLet avoid bs body := by
    match bs with
    | [] => simp only [sinkFreshInLet, freshInLet, sinkFreshIn_eq_freshIn avoid body]
    | (x, rhs, _) :: rest =>
      simp only [sinkFreshInLet, freshInLet, sinkFreshIn_eq_freshIn avoid rhs,
        sinkFreshInLet_eq_freshInLet (x :: avoid) rest body]
  termination_by sizeOf bs + sizeOf body
end

omit sv in
private theorem envLookupT_append_none {a₁ a₂ : List VarId} {z : VarId}
    (h1 : (envLookupT a₁ z).isNone = true) (h2 : (envLookupT a₂ z).isNone = true) :
    (envLookupT (a₁ ++ a₂) z).isNone = true := by
  rw [Guards.envLookupT_append a₁ a₂ z]
  cases h : envLookupT a₁ z with
  | some _ => rw [h] at h1; simp at h1
  | none => cases h' : envLookupT a₂ z with
    | some _ => rw [h'] at h2; simp at h2
    | none => rfl

mutual
  theorem freshIn_append : ∀ (e : Expr) {a₁ a₂ : List VarId},
      freshIn a₁ e = true → freshIn a₂ e = true → freshIn (a₁ ++ a₂) e = true
    | .Var _, _, _, _, _ => by simp [freshIn]
    | .Lit _, _, _, _, _ => by simp [freshIn]
    | .Builtin _, _, _, _, _ => by simp [freshIn]
    | .Error, _, _, _, _ => by simp [freshIn]
    | .Lam x body, _, _, h1, h2 => by
      simp only [freshIn, Bool.and_eq_true] at h1 h2 ⊢
      have h2b := freshIn_avoids body h2.2 (avoids_drop_head x _ _)
      exact ⟨envLookupT_append_none h1.1 h2.1,
        freshIn_append body h1.2 h2b⟩
    | .Fix x body, _, _, h1, h2 => by
      simp only [freshIn, Bool.and_eq_true] at h1 h2 ⊢
      have h2b := freshIn_avoids body h2.2 (avoids_drop_head x _ _)
      exact ⟨envLookupT_append_none h1.1 h2.1,
        freshIn_append body h1.2 h2b⟩
    | .App f a, _, _, h1, h2 => by
      simp only [freshIn, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨freshIn_append f h1.1 h2.1, freshIn_append a h1.2 h2.2⟩
    | .Force inner, _, _, h1, h2 => by
      simp only [freshIn] at h1 h2 ⊢
      exact freshIn_append inner h1 h2
    | .Delay inner, _, _, h1, h2 => by
      simp only [freshIn] at h1 h2 ⊢
      exact freshIn_append inner h1 h2
    | .Constr _ es, _, _, h1, h2 => by
      simp only [freshIn] at h1 h2 ⊢
      exact freshInList_append_both es h1 h2
    | .Case s alts, _, _, h1, h2 => by
      simp only [freshIn, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨freshIn_append s h1.1 h2.1, freshInList_append_both alts h1.2 h2.2⟩
    | .Let bs body, _, _, h1, h2 => by
      simp only [freshIn] at h1 h2 ⊢
      exact freshInLet_append_both bs body h1 h2
  termination_by e => sizeOf e

  theorem freshInList_append_both : ∀ (es : List Expr) {a₁ a₂ : List VarId},
      freshInList a₁ es = true → freshInList a₂ es = true → freshInList (a₁ ++ a₂) es = true
    | [], _, _, _, _ => by simp [freshInList]
    | e :: rest, _, _, h1, h2 => by
      simp only [freshInList, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨freshIn_append e h1.1 h2.1, freshInList_append_both rest h1.2 h2.2⟩
  termination_by es => sizeOf es

  theorem freshInLet_append_both : ∀ (bs : List (VarId × Expr × Bool)) (body : Expr)
      {a₁ a₂ : List VarId},
      freshInLet a₁ bs body = true → freshInLet a₂ bs body = true →
      freshInLet (a₁ ++ a₂) bs body = true
    | [], body, _, _, h1, h2 => by
      simp only [freshInLet] at h1 h2 ⊢
      exact freshIn_append body h1 h2
    | (x, rhs, _) :: rest, body, a₁, a₂, h1, h2 => by
      simp only [freshInLet, Bool.and_eq_true] at h1 h2 ⊢
      have h2r := freshInLet_avoids rest body h2.2 (avoids_drop_head x a₂ _)
      exact ⟨⟨freshIn_append rhs h1.1.1 h2.1.1, envLookupT_append_none h1.1.2 h2.1.2⟩,
        freshInLet_append_both rest body (a₁ := x :: a₁) (a₂ := a₂) h1.2 h2r⟩
  termination_by bs body => sizeOf bs + sizeOf body
end

end PureHelpers

/-! ## Totality invariant -/

def TotalIn (Γ : List (VarId × Expr)) (rhs : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env rhs = true →
    KeysBound Γ env → FactsScoped Γ env →
    lowerTotalExpr env rhs = some t →
    ∀ ρ, EnvWellFormed env.length ρ → env.length ≤ ρ.length → FactsHold PF Γ env ρ →
      ∃ v, Halts ρ t v

theorem totalIn_of_totalWithFacts {Γ : List (VarId × Expr)} {rhs : Expr}
    (htotal : totalWithFacts 64 Γ rhs = true) : TotalIn Γ rhs := by
  intro env t hd hfresh _ _ hlow ρ henv _ hF
  exact totalWithFacts_sound PF_hP 64 Γ rhs htotal hF hd hfresh
    (wellSized_of_wellFormed henv) hlow

theorem totalIn_of_isPure {Γ : List (VarId × Expr)} {rhs : Expr}
    (hpure : isPure rhs = true) : TotalIn Γ rhs := by
  intro env t _ _ _ _ hlow ρ henv _ _
  exact Purity.isPure_halts (expandFix rhs) t env ρ
    (Purity.isPure_expandFix rhs hpure) hlow (wellSized_of_wellFormed henv)

theorem TotalIn.cons_of_none {Γ : List (VarId × Expr)} {rhs m_rhs : Expr} {y : VarId}
    (htotal : TotalIn Γ rhs) (hy : Γ.find? (fun e => e.1 == y) = none) :
    TotalIn ((y, m_rhs) :: Γ) rhs := by
  intro env t hd hfresh hk hsc hlow ρ henv hlen hF
  have hk' : KeysBound Γ env := fun entry hmem => hk entry (.tail _ hmem)
  have hneq : ∀ z entry, Γ.find? (fun e => e.1 == z) = some entry → (y == z) = false := by
    intro z entry hf
    cases hyz : (y == z) with
    | false => rfl
    | true =>
      have hsame : Γ.find? (fun e => e.1 == y) = Γ.find? (fun e => e.1 == z) := by
        congr 1; funext e
        have h1 := (VarId.beq_true_iff y z).mp hyz
        show (e.1.origin == y.origin && e.1.uid == y.uid) = (e.1.origin == z.origin && e.1.uid == z.uid)
        rw [h1.1, h1.2]
      rw [hsame, hf] at hy; cases hy
  have hsc' : FactsScoped Γ env := by
    intro z entry i hf hl
    have := hneq z entry hf
    exact hsc z entry i (by simpa [List.find?_cons, this] using hf) hl
  have hF' : FactsHold PF Γ env ρ := by
    intro z entry i hf hl
    have := hneq z entry hf
    exact hF z entry i (by simpa [List.find?_cons, this] using hf) hl
  exact htotal env t hd hfresh hk' hsc' hlow ρ henv hlen hF'

/-! ## Dead binding elimination -/

theorem dead_let_totalIn_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : VarId} {rhs body : Expr} {er : Bool}
    (htotal : TotalIn Γ rhs) (hunused : (freeVars body).contains x = false) :
    FactRel G PF Γ (.Let [(x, rhs, er)] body) body := by
  intro env t hG hd hfresh hk hsc hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, _⟩, _⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  rw [MIR.lowerTotalExpr_prepend_unused env x body hunused] at htb
  cases hB : lowerTotalExpr env body with
  | none => rw [hB] at htb; cases htb
  | some tB =>
    rw [hB] at htb; cases htb
    refine ⟨tB, rfl, ?_⟩
    exact factRefines_dead_let 0 (MIR.lowerTotalExpr_closedAt hB)
      (fun ρ hF henv hlen => htotal env tr hd hfr hk hsc htr ρ henv hlen hF)

/-! ## Lowering & bisimulation helpers -/

omit sv in
theorem prependLet_lowerTotalExpr (env : List VarId) (x : VarId) (rhs : Expr) (er : Bool) (body : Expr) :
    lowerTotalExpr env (prependLet x rhs er body) = lowerTotalExpr env (.Let [(x, rhs, er)] body) := by
  cases body with
  | Let bindings inner =>
    simp only [prependLet]
    rw [lowerTotalExpr_let_cons]
  | _ => rfl

omit sv in
theorem prependLet_freshIn (avoid : List VarId) (x : VarId) (rhs : Expr) (er : Bool) (body : Expr) :
    freshIn avoid (prependLet x rhs er body) = freshIn avoid (.Let [(x, rhs, er)] body) := by
  cases body with
  | Let bindings inner =>
    simp only [prependLet]
    rw [freshIn_let_cons]
  | _ => rfl

omit sv in
theorem wrapLams_eq_lams : ∀ (binders : List VarId) (body : Expr),
    wrapLams binders body = ShapeFacts.lams binders body
  | [], _ => rfl
  | _ :: bs, body => by simp [wrapLams, ShapeFacts.lams, wrapLams_eq_lams bs body]

omit sv in
theorem freshInList_append (env : List VarId) :
    ∀ (xs ys : List Expr), freshInList env (xs ++ ys) = (freshInList env xs && freshInList env ys)
  | [], _ => by simp [freshInList]
  | x :: xs, ys => by simp [freshInList, freshInList_append env xs ys, Bool.and_assoc]

theorem shiftBisimState_terminal_equiv {s₁ s₂ : State} (h : ShiftBisimState s₁ s₂) :
    (Reaches s₁ .error ↔ Reaches s₂ .error) ∧
    (∀ v₁, Reaches s₁ (.halt v₁) → ∃ v₂, Reaches s₂ (.halt v₂) ∧ ShiftBisimValue v₁ v₂) ∧
    (∀ v₂, Reaches s₂ (.halt v₂) → ∃ v₁, Reaches s₁ (.halt v₁) ∧ ShiftBisimValue v₁ v₂) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have := shiftBisimState_steps_preserves n h
    rw [hn] at this
    generalize hst : steps n s₂ = r at this
    cases this
    exact ⟨n, hst⟩
  · rintro ⟨n, hn⟩
    have := shiftBisimState_steps_preserves n h
    rw [hn] at this
    generalize hst : steps n s₁ = r at this
    cases this
    exact ⟨n, hst⟩
  · rintro v₁ ⟨n, hn⟩
    have := shiftBisimState_steps_preserves n h
    rw [hn] at this
    generalize hst : steps n s₂ = r at this
    cases this with
    | halt hv => exact ⟨_, ⟨n, hst⟩, hv⟩
  · rintro v₂ ⟨n, hn⟩
    have := shiftBisimState_steps_preserves n h
    rw [hn] at this
    generalize hst : steps n s₁ = r at this
    cases this with
    | halt hv => exact ⟨_, ⟨n, hst⟩, hv⟩

theorem halts_shift1_inv {d : Nat} {ρ : CekEnv} {t : Term} {w v' : CekValue}
    (henv : EnvWellFormed d ρ) (hc : closedAt d t = true)
    (h : Halts (ρ.extend w) (renameTerm (shiftRename 1) t) v') :
    ∃ v, Halts ρ t v ∧ ShiftBisimValue v v' := by
  have hbis : ShiftBisimState (.compute [] ρ t) (.compute [] (ρ.extend w) (renameTerm (shiftRename 1) t)) :=
    .compute (FundamentalRefines.is0preserving_shiftRename (by omega))
      (shiftBisimEnv_shift w henv) hc .nil
  exact (shiftBisimState_terminal_equiv hbis).2.2 v' h

theorem errs_shift1_iff {d : Nat} {ρ : CekEnv} {t : Term} {w : CekValue}
    (henv : EnvWellFormed d ρ) (hc : closedAt d t = true) :
    Errs ρ t ↔ Errs (ρ.extend w) (renameTerm (shiftRename 1) t) := by
  have hbis : ShiftBisimState (.compute [] ρ t) (.compute [] (ρ.extend w) (renameTerm (shiftRename 1) t)) :=
    .compute (FundamentalRefines.is0preserving_shiftRename (by omega))
      (shiftBisimEnv_shift w henv) hc .nil
  exact (shiftBisimState_terminal_equiv hbis).1

/-! ## Swapping a total binding past another binding -/

theorem let_swap_total_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x y : VarId} {rhs m_rhs suffix : Expr} {er m_er : Bool}
    (htotal : TotalIn Γ rhs)
    (hm : (freeVars m_rhs).contains x = false)
    (hyx : (y == x) = false)
    (hr : (freeVars rhs).contains y = false) :
    FactRel G PF Γ (.Let [(x, rhs, er)] (.Let [(y, m_rhs, m_er)] suffix))
      (.Let [(y, m_rhs, m_er)] (.Let [(x, rhs, er)] suffix)) := by
  intro env t hG hd hfresh hk hsc hlow
  rw [freshIn_let_single, freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, ⟨hfm, hy⟩, hfs⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tm, tsuf, htm, htsuf, rfl⟩ := lowerTotalExpr_let_single_some htb
  rw [MIR.lowerTotalExpr_prepend_unused env x m_rhs hm] at htm
  cases hm0 : lowerTotalExpr env m_rhs with
  | none => rw [hm0] at htm; cases htm
  | some tm0 =>
    rw [hm0] at htm; cases htm
    have htr_y : lowerTotalExpr (y :: env) rhs = some (renameTerm (shiftRename 1) tr) := by
      rw [MIR.lowerTotalExpr_prepend_unused env y rhs hr, htr]; rfl
    have hswap : LookupShift (blockSwap 1 1) ([y] ++ [x] ++ env) ([x] ++ [y] ++ env) :=
      lookupShift_blockSwap (bA := [x]) (bB := [y]) env (fun a ha b hb => by
        simp only [List.mem_singleton] at ha hb; subst ha hb
        rw [InlineSoundness.Rename.beq_comm]; exact hyx)
    have htsuf' : lowerTotalExpr (x :: y :: env) suffix = some (renameTerm (blockSwap 1 1) tsuf) := by
      have := lowerTotalExpr_lookupShift suffix hswap
      simpa [htsuf] using this
    refine ⟨.Apply (.Lam 0 (.Apply (.Lam 0 (renameTerm (blockSwap 1 1) tsuf))
        (renameTerm (shiftRename 1) tr))) tm0, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, hm0, lowerTotalExpr_let_single, htr_y, htsuf']; rfl
    · intro ρ π henv hlen hπ hF
      have closedR := MIR.lowerTotalExpr_closedAt htr
      have closedM := MIR.lowerTotalExpr_closedAt hm0
      have closedS := MIR.lowerTotalExpr_closedAt htsuf
      simp only [List.length_cons] at closedS
      obtain ⟨vx, hvx⟩ := htotal env tr hd hfr hk hsc htr ρ henv hlen hF
      have hvx_wf := halts_wellFormed henv hlen closedR hvx
      have henv_x := envWellFormed_extend env.length henv hlen hvx_wf
      have hsrc : Reaches (.compute π ρ (.Apply (.Lam 0 (.Apply (.Lam 0 tsuf) (renameTerm (shiftRename 1) tm0))) tr))
          (.compute (.funV (.VLam tsuf (ρ.extend vx)) :: π) (ρ.extend vx) (renameTerm (shiftRename 1) tm0)) :=
        reaches_trans (reaches_of_steps 3 rfl) (reaches_trans (halts_on_stack hvx _) (reaches_of_steps 4 rfl))
      have htgt : Reaches (.compute π ρ (.Apply (.Lam 0 (.Apply (.Lam 0 (renameTerm (blockSwap 1 1) tsuf))
            (renameTerm (shiftRename 1) tr))) tm0))
          (.compute (.funV (.VLam (.Apply (.Lam 0 (renameTerm (blockSwap 1 1) tsuf))
            (renameTerm (shiftRename 1) tr)) ρ) :: π) ρ tm0) := reaches_of_steps 3 rfl
      have hshiftedM : ObsRefines (.compute (.funV (.VLam tsuf (ρ.extend vx)) :: π) (ρ.extend vx)
            (renameTerm (shiftRename 1) tm0))
          (.compute (.funV (.VLam tsuf (ρ.extend vx)) :: π) ρ tm0) := by
        have hst : StackWellFormed (.funV (.VLam tsuf (ρ.extend vx)) :: π) :=
          .cons (.funV (.vlam henv_x (by simp [CekEnv.extend, CekEnv.length]; omega) closedS)) hπ
        exact (obsEq_shift vx henv hst closedM).2
      have hbody : ∀ vy, ValueWellFormed vy →
          ObsRefines (.compute π ((ρ.extend vx).extend vy) tsuf)
            (.compute π ((ρ.extend vy).extend vx) (renameTerm (blockSwap 1 1) tsuf)) := by
        intro vy hvy
        have hbis := shiftBisimEnv_blockSwap henv hlen (.cons hvx_wf .nil) (.cons hvy .nil)
        exact (obsRefines_of_shiftBisim (.compute (is0preserving_blockSwap 1 1) hbis
          (by simpa [Nat.add_assoc] using closedS) (shiftBisimStack_refl hπ))).1
      have hclosed_swap : closedAt (env.length + 1 + 1) (renameTerm (blockSwap 1 1) tsuf) = true := by
        refine closedAt_rename _ tsuf (env.length + 1 + 1) (env.length + 1 + 1) closedS fun n hn => ?_
        unfold blockSwap; split <;> (try split) <;> (try split) <;> omega
      have hafterM : ∀ vy, ValueWellFormed vy →
          ObsRefines (.compute π ((ρ.extend vy).extend vx) (renameTerm (blockSwap 1 1) tsuf))
            (.compute π (ρ.extend vy) (.Apply (.Lam 0 (renameTerm (blockSwap 1 1) tsuf))
              (renameTerm (shiftRename 1) tr))) := by
        intro vy hvy
        have henv_y := envWellFormed_extend env.length henv hlen hvy
        have hstR : StackWellFormed (.funV (.VLam (renameTerm (blockSwap 1 1) tsuf) (ρ.extend vy)) :: π) :=
          .cons (.funV (.vlam henv_y (by simp [CekEnv.extend, CekEnv.length]; omega) hclosed_swap)) hπ
        have hshR := (obsEq_shift vy henv hstR closedR).1
        have hret1 : Reaches (.ret (.funV (.VLam (renameTerm (blockSwap 1 1) tsuf) (ρ.extend vy)) :: π) vx)
            (.compute π ((ρ.extend vy).extend vx) (renameTerm (blockSwap 1 1) tsuf)) :=
          reaches_of_steps 1 rfl
        constructor
        · rintro ⟨u, hu⟩
          have h1 : Reaches (.compute (.funV (.VLam (renameTerm (blockSwap 1 1) tsuf) (ρ.extend vy)) :: π) ρ tr)
              (.halt u) :=
            reaches_trans (halts_on_stack hvx _) (reaches_trans hret1 hu)
          obtain ⟨u', hu'⟩ := hshR.halt ⟨u, h1⟩
          exact ⟨u', reaches_trans (reaches_of_steps 3 rfl) hu'⟩
        · intro he
          have h1 : Reaches (.compute (.funV (.VLam (renameTerm (blockSwap 1 1) tsuf) (ρ.extend vy)) :: π) ρ tr)
              .error :=
            reaches_trans (halts_on_stack hvx _) (reaches_trans hret1 he)
          exact reaches_trans (reaches_of_steps 3 rfl) (hshR.error h1)
      constructor
      · rintro ⟨v, hv⟩
        have hv1 := reaches_terminal_after (.inr ⟨v, rfl⟩) hsrc hv
        obtain ⟨v', hv2⟩ := hshiftedM.halt ⟨v, hv1⟩
        rcases sequence (.inr ⟨v', rfl⟩) hv2 with ⟨_, h⟩ | ⟨vy, hvy, hv3⟩
        · cases h
        have hvy_wf := halts_wellFormed henv hlen closedM hvy
        have hv4 := reaches_terminal_after (.inr ⟨v', rfl⟩) (reaches_of_steps 1 rfl) hv3
        obtain ⟨u, hu⟩ := (hbody vy hvy_wf).halt ⟨v', hv4⟩
        obtain ⟨u', hu'⟩ := (hafterM vy hvy_wf).halt ⟨u, hu⟩
        exact ⟨u', reaches_trans htgt (reaches_trans (halts_on_stack hvy _)
          (reaches_trans (reaches_of_steps 1 rfl) hu'))⟩
      · intro he
        have he1 := reaches_terminal_after (.inl rfl) hsrc he
        have he2 := hshiftedM.error he1
        rcases sequence (.inl rfl) he2 with ⟨hMe, _⟩ | ⟨vy, hvy, he3⟩
        · exact reaches_trans htgt (errs_on_stack hMe _)
        have hvy_wf := halts_wellFormed henv hlen closedM hvy
        have he4 := reaches_terminal_after (.inl rfl) (reaches_of_steps 1 rfl) he3
        have he5 := (hbody vy hvy_wf).error he4
        have he6 := (hafterM vy hvy_wf).error he5
        exact reaches_trans htgt (reaches_trans (halts_on_stack hvy _)
          (reaches_trans (reaches_of_steps 1 rfl) he6))

/-! ## Sinking into `IfThenElse` delayed branches -/

private def iteExpr (cond t f : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) cond) (.Delay t)) (.Delay f))

private def iteTerm (tc tt tf : Term) : Term :=
  .Force (.Apply (.Apply (.Apply (.Force (.Builtin .IfThenElse)) tc) (.Delay tt)) (.Delay tf))

private def iteStateV : CekValue :=
  .VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))

omit sv in
private theorem lowerTotalExpr_ite_some {env : List VarId} {cond t f : Expr} {term : Term}
    (h : lowerTotalExpr env (iteExpr cond t f) = some term) :
    ∃ tc tt tf, lowerTotalExpr env cond = some tc ∧ lowerTotalExpr env t = some tt ∧
      lowerTotalExpr env f = some tf ∧ term = iteTerm tc tt tf := by
  obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some h
  obtain ⟨t2, tdf, ht2, htdf, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tdt, ht3, htdt, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tc, ht4, htc, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, ht5, rfl⟩ := lowerTotalExpr_force_some ht4
  simp only [lowerTotalExpr, expandFix, lowerTotal] at ht5
  cases ht5
  obtain ⟨tt, htt, rfl⟩ := lowerTotalExpr_delay_some htdt
  obtain ⟨tf, htf, rfl⟩ := lowerTotalExpr_delay_some htdf
  exact ⟨tc, tt, tf, htc, htt, htf, rfl⟩

omit sv in
private theorem lowerTotalExpr_ite_eq (env : List VarId) (cond t f : Expr) :
    lowerTotalExpr env (iteExpr cond t f) =
      (do let tc ← lowerTotalExpr env cond
          let tt ← lowerTotalExpr env t
          let tf ← lowerTotalExpr env f
          some (iteTerm tc tt tf)) := by
  simp only [iteExpr, iteTerm]
  rw [MIR.lowerTotalExpr_force, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app,
    MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force]
  have hb : lowerTotalExpr env (.Builtin .IfThenElse) = some (.Builtin .IfThenElse) := by
    simp only [lowerTotalExpr, expandFix, lowerTotal]
  rw [hb]
  simp only [Option.bind_eq_bind]
  cases lowerTotalExpr env cond with
  | none => simp
  | some tc =>
    simp only [Option.bind_some]
    rw [MIR.lowerTotalExpr_delay]
    cases lowerTotalExpr env t with
    | none => simp
    | some tt =>
      simp only [Option.bind_some]
      rw [MIR.lowerTotalExpr_delay]
      cases lowerTotalExpr env f <;> rfl

private theorem ite_run (π : Stack) (ρ : CekEnv) (tc tt tf : Term) :
    Reaches (.compute π ρ (iteTerm tc tt tf))
      (.compute (.funV iteStateV :: .arg (.Delay tt) ρ :: .arg (.Delay tf) ρ :: .force :: π) ρ tc) :=
  reaches_of_steps 8 rfl

private theorem ite_true_steps (π : Stack) (ρ : CekEnv) (tt tf : Term) :
    Reaches (.ret (.funV iteStateV :: .arg (.Delay tt) ρ :: .arg (.Delay tf) ρ :: .force :: π)
        (.VCon (.Bool true)))
      (.compute π ρ tt) :=
  reaches_of_steps 8 rfl

private theorem ite_false_steps (π : Stack) (ρ : CekEnv) (tt tf : Term) :
    Reaches (.ret (.funV iteStateV :: .arg (.Delay tt) ρ :: .arg (.Delay tf) ρ :: .force :: π)
        (.VCon (.Bool false)))
      (.compute π ρ tf) :=
  reaches_of_steps 8 rfl

private theorem ite_bad_steps (π : Stack) (ρ : CekEnv) (tt tf : Term) {v : CekValue}
    (hnot : ∀ b : Bool, v ≠ .VCon (.Bool b)) :
    Reaches (.ret (.funV iteStateV :: .arg (.Delay tt) ρ :: .arg (.Delay tf) ρ :: .force :: π) v)
      .error := by
  cases v with
  | VCon c =>
    cases c with
    | Bool b => exact absurd rfl (hnot b)
    | _ => exact reaches_of_steps 7 rfl
  | _ => exact reaches_of_steps 7 rfl

theorem ite_sink_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : VarId} {rhs cond t f : Expr} {er : Bool}
    (htotal : TotalIn Γ rhs)
    (hcond : (freeVars cond).contains x = false)
    (hf : (freeVars f).contains x = false) :
    FactRel G PF Γ (.Let [(x, rhs, er)] (iteExpr cond t f))
      (iteExpr cond (.Let [(x, rhs, er)] t) f) := by
  intro env term hG hd hfresh hk hsc hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfi⟩ := hfresh
  obtain ⟨tr, tite, htr, htite, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tc', tt, tf', htc', htt, htf', rfl⟩ := lowerTotalExpr_ite_some htite
  rw [MIR.lowerTotalExpr_prepend_unused env x cond hcond] at htc'
  rw [MIR.lowerTotalExpr_prepend_unused env x f hf] at htf'
  cases htc : lowerTotalExpr env cond with
  | none => rw [htc] at htc'; cases htc'
  | some tc =>
    cases htf : lowerTotalExpr env f with
    | none => rw [htf] at htf'; cases htf'
    | some tf =>
      rw [htc] at htc'; cases htc'
      rw [htf] at htf'; cases htf'
      refine ⟨iteTerm tc (.Apply (.Lam 0 tt) tr) tf, ?_, ?_⟩
      · rw [lowerTotalExpr_ite_eq, htc, lowerTotalExpr_let_single, htr, htt, htf]; rfl
      · intro ρ π henv hlen hπ hF
        have closedR := MIR.lowerTotalExpr_closedAt htr
        have closedC := MIR.lowerTotalExpr_closedAt htc
        have closedF := MIR.lowerTotalExpr_closedAt htf
        obtain ⟨wx, hwx⟩ := htotal env tr hd hfr hk hsc htr ρ henv hlen hF
        have hlet1 : Reaches (.compute π ρ (.Apply (.Lam 0 (iteTerm (renameTerm (shiftRename 1) tc) tt
              (renameTerm (shiftRename 1) tf))) tr))
            (.compute (.funV (.VLam (iteTerm (renameTerm (shiftRename 1) tc) tt
              (renameTerm (shiftRename 1) tf)) ρ) :: π) ρ tr) :=
          reaches_of_steps 3 rfl
        have hsrc := reaches_trans hlet1
          (reaches_trans (halts_on_stack hwx _)
            (reaches_trans (reaches_of_steps 1 rfl)
              (ite_run π (ρ.extend wx) (renameTerm (shiftRename 1) tc) tt (renameTerm (shiftRename 1) tf))))
        have htgt := ite_run π ρ tc (.Apply (.Lam 0 tt) tr) tf
        have hbranch : ∀ v₁ v₂, ShiftBisimValue v₁ v₂ →
            ObsRefines
              (.ret (.funV iteStateV :: .arg (.Delay tt) (ρ.extend wx) ::
                  .arg (.Delay (renameTerm (shiftRename 1) tf)) (ρ.extend wx) :: .force :: π) v₂)
              (.ret (.funV iteStateV :: .arg (.Delay (.Apply (.Lam 0 tt) tr)) ρ ::
                  .arg (.Delay tf) ρ :: .force :: π) v₁) := by
          intro v₁ v₂ hbv
          cases hbv with
          | vcon c =>
            cases c with
            | Bool b =>
              cases b
              · refine obsRefines_of_reaches (ite_false_steps π (ρ.extend wx) tt _)
                  (ite_false_steps π ρ _ tf) ?_
                exact (obsEq_shift wx henv hπ closedF).2
              · refine obsRefines_of_reaches (ite_true_steps π (ρ.extend wx) tt _)
                  (reaches_trans (ite_true_steps π ρ _ tf)
                    (reaches_trans (reaches_of_steps 3 rfl)
                      (reaches_trans (halts_on_stack hwx _) (reaches_of_steps 1 rfl))))
                  (obsRefines_refl _)
            | _ =>
              exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) tt _ (by intro b h; cases h))
                (ite_bad_steps π ρ _ tf (by intro b h; cases h)) (obsRefines_refl _)
          | vlam _ _ _ =>
            exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) tt _ (by intro b h; cases h))
              (ite_bad_steps π ρ _ tf (by intro b h; cases h)) (obsRefines_refl _)
          | vdelay _ _ _ =>
            exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) tt _ (by intro b h; cases h))
              (ite_bad_steps π ρ _ tf (by intro b h; cases h)) (obsRefines_refl _)
          | vconstr _ _ =>
            exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) tt _ (by intro b h; cases h))
              (ite_bad_steps π ρ _ tf (by intro b h; cases h)) (obsRefines_refl _)
          | vbuiltin _ _ _ =>
            exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) tt _ (by intro b h; cases h))
              (ite_bad_steps π ρ _ tf (by intro b h; cases h)) (obsRefines_refl _)
        constructor
        · rintro ⟨v, hv⟩
          have hv1 := reaches_terminal_after (.inr ⟨v, rfl⟩) hsrc hv
          rcases sequence (.inr ⟨v, rfl⟩) hv1 with ⟨_, h⟩ | ⟨v₂, hv₂, hv3⟩
          · cases h
          obtain ⟨v₁, hv₁, hbv⟩ := halts_shift1_inv henv closedC hv₂
          obtain ⟨u, hu⟩ := (hbranch v₁ v₂ hbv).halt ⟨v, hv3⟩
          exact ⟨u, reaches_trans htgt (reaches_trans (halts_on_stack hv₁ _) hu)⟩
        · intro he
          have he1 := reaches_terminal_after (.inl rfl) hsrc he
          rcases sequence (.inl rfl) he1 with ⟨he2, _⟩ | ⟨v₂, hv₂, he3⟩
          · have he2' := (errs_shift1_iff henv closedC).mpr he2
            exact reaches_trans htgt (errs_on_stack he2' _)
          obtain ⟨v₁, hv₁, hbv⟩ := halts_shift1_inv henv closedC hv₂
          exact reaches_trans htgt (reaches_trans (halts_on_stack hv₁ _) ((hbranch v₁ v₂ hbv).error he3))

theorem ite_sink_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : VarId} {rhs cond t f : Expr} {er : Bool}
    (htotal : TotalIn Γ rhs)
    (hcond : (freeVars cond).contains x = false)
    (ht : (freeVars t).contains x = false) :
    FactRel G PF Γ (.Let [(x, rhs, er)] (iteExpr cond t f))
      (iteExpr cond t (.Let [(x, rhs, er)] f)) := by
  intro env term hG hd hfresh hk hsc hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfi⟩ := hfresh
  obtain ⟨tr, tite, htr, htite, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tc', tt', tf, htc', htt', htf, rfl⟩ := lowerTotalExpr_ite_some htite
  rw [MIR.lowerTotalExpr_prepend_unused env x cond hcond] at htc'
  rw [MIR.lowerTotalExpr_prepend_unused env x t ht] at htt'
  cases htc : lowerTotalExpr env cond with
  | none => rw [htc] at htc'; cases htc'
  | some tc =>
    cases htt : lowerTotalExpr env t with
    | none => rw [htt] at htt'; cases htt'
    | some tt =>
      rw [htc] at htc'; cases htc'
      rw [htt] at htt'; cases htt'
      refine ⟨iteTerm tc tt (.Apply (.Lam 0 tf) tr), ?_, ?_⟩
      · rw [lowerTotalExpr_ite_eq, htc, htt, lowerTotalExpr_let_single, htr, htf]; rfl
      · intro ρ π henv hlen hπ hF
        have closedR := MIR.lowerTotalExpr_closedAt htr
        have closedC := MIR.lowerTotalExpr_closedAt htc
        have closedT := MIR.lowerTotalExpr_closedAt htt
        obtain ⟨wx, hwx⟩ := htotal env tr hd hfr hk hsc htr ρ henv hlen hF
        have hlet1 : Reaches (.compute π ρ (.Apply (.Lam 0 (iteTerm (renameTerm (shiftRename 1) tc)
              (renameTerm (shiftRename 1) tt) tf)) tr))
            (.compute (.funV (.VLam (iteTerm (renameTerm (shiftRename 1) tc)
              (renameTerm (shiftRename 1) tt) tf) ρ) :: π) ρ tr) :=
          reaches_of_steps 3 rfl
        have hsrc := reaches_trans hlet1
          (reaches_trans (halts_on_stack hwx _)
            (reaches_trans (reaches_of_steps 1 rfl)
              (ite_run π (ρ.extend wx) (renameTerm (shiftRename 1) tc) (renameTerm (shiftRename 1) tt) tf)))
        have htgt := ite_run π ρ tc tt (.Apply (.Lam 0 tf) tr)
        have hbranch : ∀ v₁ v₂, ShiftBisimValue v₁ v₂ →
            ObsRefines
              (.ret (.funV iteStateV :: .arg (.Delay (renameTerm (shiftRename 1) tt)) (ρ.extend wx) ::
                  .arg (.Delay tf) (ρ.extend wx) :: .force :: π) v₂)
              (.ret (.funV iteStateV :: .arg (.Delay tt) ρ ::
                  .arg (.Delay (.Apply (.Lam 0 tf) tr)) ρ :: .force :: π) v₁) := by
          intro v₁ v₂ hbv
          cases hbv with
          | vcon c =>
            cases c with
            | Bool b =>
              cases b
              · refine obsRefines_of_reaches (ite_false_steps π (ρ.extend wx) _ tf)
                  (reaches_trans (ite_false_steps π ρ tt _)
                    (reaches_trans (reaches_of_steps 3 rfl)
                      (reaches_trans (halts_on_stack hwx _) (reaches_of_steps 1 rfl))))
                  (obsRefines_refl _)
              · refine obsRefines_of_reaches (ite_true_steps π (ρ.extend wx) _ tf)
                  (ite_true_steps π ρ tt _) ?_
                exact (obsEq_shift wx henv hπ closedT).2
            | _ =>
              exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) _ tf (by intro b h; cases h))
                (ite_bad_steps π ρ tt _ (by intro b h; cases h)) (obsRefines_refl _)
          | vlam _ _ _ =>
            exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) _ tf (by intro b h; cases h))
              (ite_bad_steps π ρ tt _ (by intro b h; cases h)) (obsRefines_refl _)
          | vdelay _ _ _ =>
            exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) _ tf (by intro b h; cases h))
              (ite_bad_steps π ρ tt _ (by intro b h; cases h)) (obsRefines_refl _)
          | vconstr _ _ =>
            exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) _ tf (by intro b h; cases h))
              (ite_bad_steps π ρ tt _ (by intro b h; cases h)) (obsRefines_refl _)
          | vbuiltin _ _ _ =>
            exact obsRefines_of_reaches (ite_bad_steps π (ρ.extend wx) _ tf (by intro b h; cases h))
              (ite_bad_steps π ρ tt _ (by intro b h; cases h)) (obsRefines_refl _)
        constructor
        · rintro ⟨v, hv⟩
          have hv1 := reaches_terminal_after (.inr ⟨v, rfl⟩) hsrc hv
          rcases sequence (.inr ⟨v, rfl⟩) hv1 with ⟨_, h⟩ | ⟨v₂, hv₂, hv3⟩
          · cases h
          obtain ⟨v₁, hv₁, hbv⟩ := halts_shift1_inv henv closedC hv₂
          obtain ⟨u, hu⟩ := (hbranch v₁ v₂ hbv).halt ⟨v, hv3⟩
          exact ⟨u, reaches_trans htgt (reaches_trans (halts_on_stack hv₁ _) hu)⟩
        · intro he
          have he1 := reaches_terminal_after (.inl rfl) hsrc he
          rcases sequence (.inl rfl) he1 with ⟨he2, _⟩ | ⟨v₂, hv₂, he3⟩
          · have he2' := (errs_shift1_iff henv closedC).mpr he2
            exact reaches_trans htgt (errs_on_stack he2' _)
          obtain ⟨v₁, hv₁, hbv⟩ := halts_shift1_inv henv closedC hv₂
          exact reaches_trans htgt (reaches_trans (halts_on_stack hv₁ _) ((hbranch v₁ v₂ hbv).error he3))

/-! ## Sinking into `Case` alternatives -/

omit sv in
private theorem lower_lams_intro : ∀ (ps : List VarId) (body : Expr) (env : List VarId) (tb : Term),
    lowerTotalExpr (ps.reverse ++ env) body = some tb →
    lowerTotalExpr env (ShapeFacts.lams ps body) = some (lamsT ps.length tb)
  | [], body, env, tb, h => by simpa [ShapeFacts.lams, lamsT] using h
  | p :: ps, body, env, tb, h => by
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have ih := lower_lams_intro ps body (p :: env) tb h
    simp only [ShapeFacts.lams, lamsT, List.length_cons]
    rw [MIR.lowerTotalExpr_lam, ih]; rfl

omit sv in
private theorem lowerTotalExprList_prepend_unused_list (env : List VarId) (x : VarId) :
    ∀ (es : List Expr), (∀ e ∈ es, (freeVars e).contains x = false) →
      MIR.lowerTotalExprList (x :: env) es = (MIR.lowerTotalExprList env es).map (renameTermList (shiftRename 1))
  | [], _ => by simp [MIR.lowerTotalExprList_nil, renameTermList]
  | e :: es, h => by
    rw [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_cons,
      MIR.lowerTotalExpr_prepend_unused env x e (h e (.head _)),
      lowerTotalExprList_prepend_unused_list env x es (fun e' he' => h e' (.tail _ he'))]
    cases lowerTotalExpr env e <;> cases MIR.lowerTotalExprList env es <;> rfl

omit sv in
private theorem isNone_of_cons_isNone' {p : VarId} {env : List VarId} {b : VarId}
    (h : (envLookupT (p :: env) b).isNone = true) : (envLookupT env b).isNone = true := by
  rw [envLookupT_cons] at h
  split at h
  · simp at h
  · simpa using h

omit sv in
private theorem fresh_lams_binders : ∀ (ps : List VarId) (body : Expr) (env : List VarId),
    freshIn env (ShapeFacts.lams ps body) = true → ∀ b ∈ ps, (envLookupT env b).isNone = true
  | [], _, _, _, _, hm => by cases hm
  | p :: ps, body, env, hf, b, hm => by
    simp only [ShapeFacts.lams, freshIn, Bool.and_eq_true] at hf
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hf.1
    · exact isNone_of_cons_isNone' (fresh_lams_binders ps body (p :: env) hf.2 b hm)

private theorem lamsT_prefix_steps : ∀ (n : Nat) (tb : Term) (first rest : List CekValue)
    (ρ : CekEnv) (π : Stack), first.length = n →
    Reaches (.compute ((first ++ rest).map Frame.applyArg ++ π) ρ (lamsT n tb))
      (.compute (rest.map Frame.applyArg ++ π) (extendAll ρ first) tb)
  | 0, _, [], _, _, _, _ => reaches_refl _
  | _ + 1, tb, f :: fs, rest, ρ, π, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, List.map_cons, lamsT]
    exact reaches_trans (reaches_of_steps 2 rfl)
      (lamsT_prefix_steps _ tb fs rest (ρ.extend f) π h)
  | 0, _, _ :: _, _, _, _, h | _ + 1, _, [], _, _, _, h => by simp at h

omit sv in
private theorem shiftBisimValueList_length : ∀ {fs₁ fs₂ : List CekValue},
    ShiftBisimValueList fs₁ fs₂ → fs₁.length = fs₂.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [shiftBisimValueList_length h]

omit sv in
private theorem shiftBisimValueList_take : ∀ (n : Nat) {fs₁ fs₂ : List CekValue},
    ShiftBisimValueList fs₁ fs₂ → ShiftBisimValueList (fs₁.take n) (fs₂.take n)
  | 0, _, _, _ => .nil
  | _ + 1, [], [], _ => .nil
  | n + 1, _ :: _, _ :: _, .cons hv hvs => .cons hv (shiftBisimValueList_take n hvs)

omit sv in
private theorem shiftBisimValueList_drop : ∀ (n : Nat) {fs₁ fs₂ : List CekValue},
    ShiftBisimValueList fs₁ fs₂ → ShiftBisimValueList (fs₁.drop n) (fs₂.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => .nil
  | n + 1, _ :: _, _ :: _, .cons _ hvs => shiftBisimValueList_drop n hvs

omit sv in
private theorem shiftBisimStack_applyArgs : ∀ {fs₁ fs₂ : List CekValue} {π : Stack},
    ShiftBisimValueList fs₁ fs₂ → ShiftBisimStack π π →
    ShiftBisimStack (fs₁.map Frame.applyArg ++ π) (fs₂.map Frame.applyArg ++ π)
  | [], [], _, _, hπ => hπ
  | _ :: _, _ :: _, _, .cons hv hvs, hπ => .cons (.applyArg hv) (shiftBisimStack_applyArgs hvs hπ)

omit sv in
private theorem shiftBisimValueList_getElem? : ∀ {fs₁ fs₂ : List CekValue} (i : Nat) {v₁ v₂ : CekValue},
    ShiftBisimValueList fs₁ fs₂ → fs₁[i]? = some v₁ → fs₂[i]? = some v₂ →
      ShiftBisimValue v₁ v₂
  | [], [], _, _, _, _, h1, _ => by simp at h1
  | _ :: _, _ :: _, 0, _, _, .cons hv _, h1, h2 => by simp at h1 h2; subst h1 h2; exact hv
  | _ :: _, _ :: _, i + 1, v₁, v₂, .cons _ hvs, h1, h2 =>
    shiftBisimValueList_getElem? i hvs (by simpa using h1) (by simpa using h2)

omit sv in
private theorem closedAtList_getElem? {d : Nat} : ∀ {ts : List Term} {i : Nat} {t : Term},
    closedAtList d ts = true → ts[i]? = some t → closedAt d t = true
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, hc, h => by
    simp only [closedAtList, Bool.and_eq_true] at hc
    simp at h; subst h; exact hc.1
  | _ :: ts, i + 1, t, hc, h => by
    simp only [closedAtList, Bool.and_eq_true] at hc
    exact closedAtList_getElem? hc.2 (by simpa using h)

omit sv in
private theorem getElem?_renameTermList (σ : Nat → Nat) : ∀ (ts : List Term) (i : Nat),
    (renameTermList σ ts)[i]? = ts[i]?.map (renameTerm σ)
  | [], _ => by simp [renameTermList]
  | _ :: _, 0 => by simp [renameTermList]
  | _ :: ts, i + 1 => by simpa [renameTermList] using getElem?_renameTermList σ ts i

omit sv in
private theorem valueListWellFormed_take : ∀ (n : Nat) {fs : List CekValue},
    ValueListWellFormed fs → ValueListWellFormed (fs.take n)
  | 0, _, _ => .nil
  | _ + 1, [], _ => .nil
  | n + 1, _ :: _, .cons hf hfs => .cons hf (valueListWellFormed_take n hfs)

omit sv in
private theorem valueListWellFormed_drop : ∀ (n : Nat) {fs : List CekValue},
    ValueListWellFormed fs → ValueListWellFormed (fs.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => .nil
  | n + 1, _ :: _, .cons _ hfs => valueListWellFormed_drop n hfs

omit sv in
private theorem shape_eq_guards_extendAll : ∀ (ρ : CekEnv) (fs : List CekValue),
    extendAll ρ fs = Guards.extendAll ρ fs
  | _, [] => rfl
  | ρ, f :: fs => shape_eq_guards_extendAll (ρ.extend f) fs

omit sv in
private theorem shiftBisimEnv_extendAll_id {d : Nat} {ρ : CekEnv} (henv : EnvWellFormed d ρ)
    {fs₁ fs₂ : List CekValue} (hfs : ShiftBisimValueList fs₁ fs₂) :
    ShiftBisimEnv id (d + fs₁.length) (extendAll ρ fs₁) (extendAll ρ fs₂) := by
  have hlenEq := shiftBisimValueList_length hfs
  have hlook : ∀ (k : Nat), 0 < k → k ≤ d + fs₁.length →
      ∃ v₁ v₂, (extendAll ρ fs₁).lookup k = some v₁ ∧ (extendAll ρ fs₂).lookup k = some v₂ ∧
        ShiftBisimValue v₁ v₂ := by
    intro k hk hkD
    rw [shape_eq_guards_extendAll, shape_eq_guards_extendAll]
    by_cases hkf : k ≤ fs₁.length
    · have h1 := Guards.extendAll_lookup_low' ρ fs₁ k hk hkf
      have h2 := Guards.extendAll_lookup_low' ρ fs₂ k hk (by omega)
      have hlt : fs₁.length - k < fs₁.length := by omega
      obtain ⟨v₁, hv₁⟩ := Guards.getElem?_some_of_lt hlt
      obtain ⟨v₂, hv₂⟩ := Guards.getElem?_some_of_lt (fs := fs₂) (i := fs₂.length - k) (by omega)
      rw [h1, hv₁, h2, show fs₂.length - k = fs₁.length - k by omega]
      rw [show fs₂.length - k = fs₁.length - k by omega] at hv₂
      rw [hv₂]
      exact ⟨v₁, v₂, rfl, rfl, shiftBisimValueList_getElem? (fs₁.length - k) hfs hv₁ hv₂⟩
    · have h1 := Guards.extendAll_lookup_high' ρ fs₁ k (by omega)
      have h2 := Guards.extendAll_lookup_high' ρ fs₂ k (by omega)
      obtain ⟨v, hv, hvwf⟩ := envWellFormed_lookup d henv (n := k - fs₁.length) (by omega) (by omega)
      rw [h1, hv, h2, ← hlenEq, hv]
      exact ⟨v, v, rfl, rfl, shiftBisimValue_refl_id v hvwf⟩
  suffices ∀ D, D ≤ d + fs₁.length → ShiftBisimEnv id D (extendAll ρ fs₁) (extendAll ρ fs₂) from
    this (d + fs₁.length) (Nat.le_refl _)
  intro D hD
  induction D with
  | zero => exact .zero
  | succ D ih =>
    obtain ⟨v₁, v₂, h1, h2, hbv⟩ := hlook (D + 1) (by omega) hD
    exact .succ (ih (by omega)) h1 h2 hbv

private theorem case_ret_rel_aux {ρ₁ ρ₂ : CekEnv} {π : Stack} {talts₁ talts₂ : List Term}
    (hlength : talts₁.length = talts₂.length)
    {w₁ w₂ : CekValue} (hw₁ : ValueWellFormed w₁) (hbv : ShiftBisimValue w₁ w₂)
    (haltRel : ∀ tag a₁ a₂ fs₁ fs₂, talts₁[tag]? = some a₁ → talts₂[tag]? = some a₂ →
      CaseView w₁ tag fs₁ → ValueListWellFormed fs₁ → ShiftBisimValueList fs₁ fs₂ →
      ObsRefines (.compute (fs₂.map Frame.applyArg ++ π) ρ₂ a₂)
        (.compute (fs₁.map Frame.applyArg ++ π) ρ₁ a₁)) :
    ObsRefines (.ret (.caseScrutinee talts₂ ρ₂ :: π) w₂)
      (.ret (.caseScrutinee talts₁ ρ₁ :: π) w₁) := by
  have dispatch_branch : ∀ tag fs₁ fs₂, CaseView w₁ tag fs₁ → ValueListWellFormed fs₁ →
      ShiftBisimValueList fs₁ fs₂ →
      ObsRefines
        (match talts₂[tag]? with
          | some alt => State.compute (fs₂.map Frame.applyArg ++ π) ρ₂ alt | none => .error)
        (match talts₁[tag]? with
          | some alt => State.compute (fs₁.map Frame.applyArg ++ π) ρ₁ alt | none => .error) := by
    intro tag fs₁ fs₂ hview hfs₁ hfs
    cases h₁ : talts₁[tag]? with
    | none =>
      have h₂ : talts₂[tag]? = none := by rw [List.getElem?_eq_none_iff] at h₁ ⊢; omega
      simp only [h₂]; exact obsRefines_refl _
    | some a₁ =>
      obtain ⟨a₂, h₂⟩ : ∃ a₂, talts₂[tag]? = some a₂ := by
        cases h : talts₂[tag]? with
        | some a₂ => exact ⟨a₂, rfl⟩
        | none =>
          rw [List.getElem?_eq_none_iff] at h
          obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h₁
          omega
      simp only [h₂]
      exact haltRel tag a₁ a₂ fs₁ fs₂ h₁ h₂ hview hfs₁ hfs
  apply obsRefines_of_step
  cases hbv with
  | vcon c =>
    simp only [step]
    cases hc : constToTagAndFields c with
    | none => exact obsRefines_refl _
    | some r =>
      obtain ⟨tag, numCtors, fs⟩ := r
      simp only [hlength]
      split
      · exact obsRefines_refl _
      · have hvcon := constToTagAndFields_fields_vcon c
        rw [hc] at hvcon
        have hwf_fs := valueListWellFormed_map_vcon hvcon
        exact dispatch_branch tag fs fs (.inr ⟨c, numCtors, rfl, hc⟩) hwf_fs
          (shiftBisimValueList_refl_id_aux hwf_fs)
  | vconstr tag hfs =>
    cases hw₁ with
    | vconstr _ hfs₁ => exact dispatch_branch tag _ _ (.inl rfl) hfs₁ hfs
  | vlam _ _ _ => exact obsRefines_refl _
  | vdelay _ _ _ => exact obsRefines_refl _
  | vbuiltin _ _ _ => exact obsRefines_refl _

theorem case_sink_lams_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : VarId} {rhs : Expr} {er : Bool} {scrut : Expr} {pre post : List Expr}
    {binders : List VarId} {inner : Expr}
    (htotal : TotalIn Γ rhs)
    (hcount : binders.length ≤ (scrutineeFieldCounts 64 Γ scrut).getD pre.length 0)
    (hscrut : (freeVars scrut).contains x = false)
    (hpre : ∀ a ∈ pre, (freeVars a).contains x = false)
    (hpost : ∀ a ∈ post, (freeVars a).contains x = false)
    (hbind : binders.any (fun b => b == x || (freeVars rhs).contains b) = false) :
    FactRel G PF Γ (.Let [(x, rhs, er)] (.Case scrut (pre ++ ShapeFacts.lams binders inner :: post)))
      (.Case scrut (pre ++ ShapeFacts.lams binders (.Let [(x, rhs, er)] inner) :: post)) := by
  intro env t hG hd hfresh hk hsc hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfc⟩ := hfresh
  simp only [freshIn, Bool.and_eq_true] at hfc
  obtain ⟨hfs_x, hfalts_x⟩ := hfc
  rw [freshInList_append] at hfalts_x
  simp only [freshInList, Bool.and_eq_true] at hfalts_x
  obtain ⟨hfpre_x, hflams_x, hfpost_x⟩ := hfalts_x
  have hflams_env : freshIn env (ShapeFacts.lams binders inner) = true :=
    freshIn_avoids (ShapeFacts.lams binders inner) hflams_x (avoids_drop_head x env _)
  have hbind_env : ∀ b ∈ binders, (envLookupT env b).isNone = true :=
    fresh_lams_binders binders inner env hflams_env
  have hbind_not_rhs : ∀ b ∈ binders, (freeVars rhs).contains b = false := by
    intro b hb
    simp only [List.any_eq_false, Bool.or_eq_true, not_or, Bool.not_eq_true] at hbind
    exact (hbind b hb).2
  have hbind_neq_x : ∀ b ∈ binders, (x == b) = false := by
    intro b hb
    simp only [List.any_eq_false, Bool.or_eq_true, not_or, Bool.not_eq_true] at hbind
    rw [InlineSoundness.Rename.beq_comm]
    exact (hbind b hb).1
  obtain ⟨tr, tCase, htr, htCase, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨ts', talts', hts', htalts', rfl⟩ := lowerTotalExpr_case_some htCase
  rw [MIR.lowerTotalExpr_prepend_unused env x scrut hscrut] at hts'
  rw [MIR.lowerTotalExprList_append, MIR.lowerTotalExprList_cons] at htalts'
  rw [lowerTotalExprList_prepend_unused_list env x pre hpre,
    lowerTotalExprList_prepend_unused_list env x post hpost] at htalts'
  cases hts : lowerTotalExpr env scrut with
  | none => rw [hts] at hts'; cases hts'
  | some ts =>
    rw [hts] at hts'; cases hts'
    cases htpre : MIR.lowerTotalExprList env pre with
    | none => rw [htpre] at htalts'; cases htalts'
    | some tpre =>
      cases htpost : MIR.lowerTotalExprList env post with
      | none => rw [htpre, htpost] at htalts'; simp at htalts'
      | some tpost =>
        rw [htpre, htpost] at htalts'
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at htalts'
        cases htalt : lowerTotalExpr (x :: env) (ShapeFacts.lams binders inner) with
        | none => rw [htalt] at htalts'; cases htalts'
        | some talt =>
          rw [htalt] at htalts'
          simp only [Option.map, Option.bind_some, Option.some.injEq] at htalts'
          subst htalts'
          obtain ⟨t_inner, ht_inner, rfl⟩ := lower_lams binders inner (x :: env) talt htalt
          have htr_n : lowerTotalExpr (binders.reverse ++ env) rhs = some (shiftN binders.length tr) := by
            rw [lower_prepend_all binders env rhs hbind_not_rhs, htr]; rfl
          have hswap : LookupShift (blockSwap 1 binders.length)
              (binders.reverse ++ [x] ++ env) ([x] ++ binders.reverse ++ env) :=
            lookupShift_blockSwap (bA := [x]) (bB := binders) env (fun a ha b hb => by
              simp only [List.mem_singleton] at ha; subst ha
              exact hbind_neq_x b hb)
          have ht_inner_swap : lowerTotalExpr (x :: (binders.reverse ++ env)) inner =
              some (renameTerm (blockSwap 1 binders.length) t_inner) := by
            have := lowerTotalExpr_lookupShift inner hswap
            simpa [ht_inner] using this
          have htgt_let : lowerTotalExpr (binders.reverse ++ env) (.Let [(x, rhs, er)] inner) =
              some (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                (shiftN binders.length tr)) := by
            rw [lowerTotalExpr_let_single, htr_n, ht_inner_swap]; rfl
          have htgt_lams : lowerTotalExpr env (ShapeFacts.lams binders (.Let [(x, rhs, er)] inner)) =
              some (lamsT binders.length
                (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                  (shiftN binders.length tr))) :=
            lower_lams_intro binders (.Let [(x, rhs, er)] inner) env _ htgt_let
          refine ⟨.Case ts (tpre ++ lamsT binders.length
              (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                (shiftN binders.length tr)) :: tpost), ?_, ?_⟩
          · rw [MIR.lowerTotalExpr_case_of_list, hts, MIR.lowerTotalExprList_append,
              MIR.lowerTotalExprList_cons, htpre, htgt_lams, htpost]; rfl
          · intro ρ π henv hlen hπ hF
            have closedR := MIR.lowerTotalExpr_closedAt htr
            have closedS := MIR.lowerTotalExpr_closedAt hts
            have closedPre := lowerTotalExprList_closedAtList htpre
            have closedPost := lowerTotalExprList_closedAtList htpost
            have closedInner := MIR.lowerTotalExpr_closedAt ht_inner
            simp only [List.length_append, List.length_reverse, List.length_cons] at closedInner
            have closedInner' : closedAt (env.length + 1 + binders.length) t_inner = true := by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using closedInner
            have closedInnerSwap : closedAt (env.length + binders.length + 1)
                (renameTerm (blockSwap 1 binders.length) t_inner) = true := by
              refine closedAt_rename _ t_inner (env.length + 1 + binders.length)
                (env.length + binders.length + 1) closedInner' fun m hm => ?_
              unfold blockSwap; split <;> (try split) <;> (try split) <;> omega
            obtain ⟨wx, hwx⟩ := htotal env tr hd hfr hk hsc htr ρ henv hlen hF
            have hwx_wf := halts_wellFormed henv hlen closedR hwx
            have henv_x := envWellFormed_extend env.length henv hlen hwx_wf
            have hlen_x : env.length + 1 ≤ (ρ.extend wx).length := by
              simp [CekEnv.extend, CekEnv.length]; omega
            have hlet1 : Reaches (.compute π ρ (.Apply (.Lam 0 (.Case (renameTerm (shiftRename 1) ts)
                  (renameTermList (shiftRename 1) tpre ++ lamsT binders.length t_inner ::
                    renameTermList (shiftRename 1) tpost))) tr))
                (.compute (.funV (.VLam (.Case (renameTerm (shiftRename 1) ts)
                  (renameTermList (shiftRename 1) tpre ++ lamsT binders.length t_inner ::
                    renameTermList (shiftRename 1) tpost)) ρ) :: π) ρ tr) :=
              reaches_of_steps 3 rfl
            have hsrc := reaches_trans hlet1
              (reaches_trans (halts_on_stack hwx _) (reaches_of_steps 2 rfl))
            have htgt : Reaches (.compute π ρ (.Case ts (tpre ++ lamsT binders.length
                  (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                    (shiftN binders.length tr)) :: tpost)))
                (.compute (.caseScrutinee (tpre ++ lamsT binders.length
                  (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                    (shiftN binders.length tr)) :: tpost) ρ :: π) ρ ts) :=
              reaches_of_steps 1 rfl
            have hlenAlts : (tpre ++ lamsT binders.length
                  (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                    (shiftN binders.length tr)) :: tpost).length =
                (renameTermList (shiftRename 1) tpre ++ lamsT binders.length t_inner ::
                  renameTermList (shiftRename 1) tpost).length := by
              simp [renameTermList_length]
            have haltRel : ∀ tag a₁ a₂ fs₁ fs₂,
                (tpre ++ lamsT binders.length (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                  (shiftN binders.length tr)) :: tpost)[tag]? = some a₁ →
                (renameTermList (shiftRename 1) tpre ++ lamsT binders.length t_inner ::
                  renameTermList (shiftRename 1) tpost)[tag]? = some a₂ →
                ∀ {w₁}, Halts ρ ts w₁ → CaseView w₁ tag fs₁ →
                  ValueListWellFormed fs₁ → ShiftBisimValueList fs₁ fs₂ →
                ObsRefines (.compute (fs₂.map Frame.applyArg ++ π) (ρ.extend wx) a₂)
                  (.compute (fs₁.map Frame.applyArg ++ π) ρ a₁) := by
              intro tag a₁ a₂ fs₁ fs₂ h₁ h₂ w₁ hw₁ hview hfs₁ hfs
              by_cases hlt : tag < tpre.length
              · rw [List.getElem?_append_left hlt] at h₁
                rw [List.getElem?_append_left (by simp [renameTermList_length]; exact hlt)] at h₂
                rw [getElem?_renameTermList] at h₂
                have ha2 : a₂ = renameTerm (shiftRename 1) a₁ := by
                  rw [h₁] at h₂; simp at h₂; exact h₂.symm
                subst ha2
                have hc_a1 : closedAt env.length a₁ = true :=
                  closedAtList_getElem? closedPre h₁
                have hbis : ShiftBisimState
                    (.compute (fs₁.map Frame.applyArg ++ π) ρ a₁)
                    (.compute (fs₂.map Frame.applyArg ++ π) (ρ.extend wx) (renameTerm (shiftRename 1) a₁)) :=
                  .compute (FundamentalRefines.is0preserving_shiftRename (by omega))
                    (shiftBisimEnv_shift wx henv) hc_a1
                    (shiftBisimStack_applyArgs hfs (shiftBisimStack_refl hπ))
                exact (obsRefines_of_shiftBisim hbis).2
              · by_cases heq : tag = tpre.length
                · subst heq
                  rw [List.getElem?_append_right (Nat.le_refl _)] at h₁
                  rw [List.getElem?_append_right (by simp [renameTermList_length])] at h₂
                  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h₁
                  simp only [renameTermList_length, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h₂
                  subst h₁ h₂
                  have hpreLen : tpre.length = pre.length := (lowerTotalExprList_index htpre).1
                  have hle : binders.length ≤ fs₁.length := by
                    have hsc := scrutineeFieldCounts_sound PF_produces 64 Γ scrut hF hd hts hw₁ hview
                    rw [hpreLen] at hsc; exact Nat.le_trans hcount hsc
                  have hfs₂len := shiftBisimValueList_length hfs
                  have hsplit₁ : fs₁ = fs₁.take binders.length ++ fs₁.drop binders.length :=
                    (List.take_append_drop _ _).symm
                  have hsplit₂ : fs₂ = fs₂.take binders.length ++ fs₂.drop binders.length :=
                    (List.take_append_drop _ _).symm
                  have htake1_len : (fs₁.take binders.length).length = binders.length := by simp [hle]
                  have htake2_len : (fs₂.take binders.length).length = binders.length := by
                    simp; omega
                  have hstep_src : Reaches
                      (.compute (fs₂.map Frame.applyArg ++ π) (ρ.extend wx) (lamsT binders.length t_inner))
                      (.compute ((fs₂.drop binders.length).map Frame.applyArg ++ π)
                        (extendAll (ρ.extend wx) (fs₂.take binders.length)) t_inner) := by
                    simpa [← hsplit₂] using
                      lamsT_prefix_steps binders.length t_inner (fs₂.take binders.length)
                        (fs₂.drop binders.length) (ρ.extend wx) π htake2_len
                  have hstep_tgt_lams : Reaches
                      (.compute (fs₁.map Frame.applyArg ++ π) ρ (lamsT binders.length
                        (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                          (shiftN binders.length tr))))
                      (.compute ((fs₁.drop binders.length).map Frame.applyArg ++ π)
                        (extendAll ρ (fs₁.take binders.length))
                        (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                          (shiftN binders.length tr))) := by
                    simpa [← hsplit₁] using
                      lamsT_prefix_steps binders.length _ (fs₁.take binders.length)
                        (fs₁.drop binders.length) ρ π htake1_len
                  have hwf_take1 : ValueListWellFormed (fs₁.take binders.length) :=
                    valueListWellFormed_take binders.length hfs₁
                  have hwf_drop1 : ValueListWellFormed (fs₁.drop binders.length) :=
                    valueListWellFormed_drop binders.length hfs₁
                  obtain ⟨henv_take, hlen_take⟩ := extendAll_wf (fs₁.take binders.length) henv hlen hwf_take1
                  rw [← shape_eq_guards_extendAll] at henv_take hlen_take
                  have hst_drop1 : StackWellFormed ((fs₁.drop binders.length).map Frame.applyArg ++ π) :=
                    stackWellFormed_applyArgs hwf_drop1 hπ
                  have hbis1 : ShiftBisimState
                      (.compute ((fs₁.drop binders.length).map Frame.applyArg ++ π)
                        (extendAll (ρ.extend wx) (fs₁.take binders.length)) t_inner)
                      (.compute ((fs₂.drop binders.length).map Frame.applyArg ++ π)
                        (extendAll (ρ.extend wx) (fs₂.take binders.length)) t_inner) := by
                    have h := ShiftBisimState.compute FundamentalRefines.is0preserving_id
                      (shiftBisimEnv_extendAll_id henv_x (shiftBisimValueList_take binders.length hfs))
                      (by simpa [htake1_len, Nat.add_assoc, Nat.add_comm 1 binders.length] using closedInner')
                      (shiftBisimStack_applyArgs (shiftBisimValueList_drop binders.length hfs)
                        (shiftBisimStack_refl hπ))
                    rwa [renameTerm_id] at h
                  have hbis2 : ShiftBisimState
                      (.compute ((fs₁.drop binders.length).map Frame.applyArg ++ π)
                        (extendAll (ρ.extend wx) (fs₁.take binders.length)) t_inner)
                      (.compute ((fs₁.drop binders.length).map Frame.applyArg ++ π)
                        ((extendAll ρ (fs₁.take binders.length)).extend wx)
                        (renameTerm (blockSwap 1 binders.length) t_inner)) := by
                    have hswap_env := shiftBisimEnv_blockSwap henv hlen (.cons hwx_wf .nil) hwf_take1
                    simp only [List.length_singleton, htake1_len] at hswap_env
                    have hswap_env' : ShiftBisimEnv (blockSwap 1 binders.length)
                        (env.length + 1 + binders.length)
                        (extendAll (ρ.extend wx) (fs₁.take binders.length))
                        ((extendAll ρ (fs₁.take binders.length)).extend wx) := by
                      simpa only [shape_eq_guards_extendAll, Guards.extendAll] using hswap_env
                    exact .compute (is0preserving_blockSwap 1 binders.length) hswap_env' closedInner'
                      (shiftBisimStack_refl hst_drop1)
                  have hafterR : ObsRefines
                      (.compute ((fs₁.drop binders.length).map Frame.applyArg ++ π)
                        ((extendAll ρ (fs₁.take binders.length)).extend wx)
                        (renameTerm (blockSwap 1 binders.length) t_inner))
                      (.compute ((fs₁.drop binders.length).map Frame.applyArg ++ π)
                        (extendAll ρ (fs₁.take binders.length))
                        (.Apply (.Lam 0 (renameTerm (blockSwap 1 binders.length) t_inner))
                          (shiftN binders.length tr))) := by
                    have hstR : StackWellFormed (.funV (.VLam (renameTerm (blockSwap 1 binders.length) t_inner)
                          (extendAll ρ (fs₁.take binders.length))) ::
                        ((fs₁.drop binders.length).map Frame.applyArg ++ π)) :=
                      .cons (.funV (.vlam henv_take (by simpa [htake1_len] using hlen_take)
                        (by simpa [htake1_len] using closedInnerSwap)))
                        hst_drop1
                    have hshR := (obsEq_shiftN (fs₁.take binders.length) henv hlen hwf_take1 hstR closedR).1
                    rw [htake1_len, ← shape_eq_guards_extendAll] at hshR
                    have hret1 : Reaches (.ret (.funV (.VLam (renameTerm (blockSwap 1 binders.length) t_inner)
                          (extendAll ρ (fs₁.take binders.length))) ::
                        ((fs₁.drop binders.length).map Frame.applyArg ++ π)) wx)
                        (.compute ((fs₁.drop binders.length).map Frame.applyArg ++ π)
                          ((extendAll ρ (fs₁.take binders.length)).extend wx)
                          (renameTerm (blockSwap 1 binders.length) t_inner)) :=
                      reaches_of_steps 1 rfl
                    constructor
                    · rintro ⟨u, hu⟩
                      have h1 : Reaches (.compute (.funV (.VLam (renameTerm (blockSwap 1 binders.length) t_inner)
                            (extendAll ρ (fs₁.take binders.length))) ::
                          ((fs₁.drop binders.length).map Frame.applyArg ++ π)) ρ tr) (.halt u) :=
                        reaches_trans (halts_on_stack hwx _) (reaches_trans hret1 hu)
                      obtain ⟨u', hu'⟩ := hshR.halt ⟨u, h1⟩
                      exact ⟨u', reaches_trans (reaches_of_steps 3 rfl) hu'⟩
                    · intro he
                      have h1 : Reaches (.compute (.funV (.VLam (renameTerm (blockSwap 1 binders.length) t_inner)
                            (extendAll ρ (fs₁.take binders.length))) ::
                          ((fs₁.drop binders.length).map Frame.applyArg ++ π)) ρ tr) .error :=
                        reaches_trans (halts_on_stack hwx _) (reaches_trans hret1 he)
                      exact reaches_trans (reaches_of_steps 3 rfl) (hshR.error h1)
                  exact obsRefines_of_reaches hstep_src hstep_tgt_lams
                    (obsRefines_trans (obsRefines_of_shiftBisim hbis1).2
                      (obsRefines_trans (obsRefines_of_shiftBisim hbis2).1 hafterR))
                · rw [List.getElem?_append_right (by omega),
                    show tag - tpre.length = (tag - tpre.length - 1) + 1 by omega,
                    List.getElem?_cons_succ] at h₁
                  rw [List.getElem?_append_right (by simp [renameTermList_length]; omega),
                    show tag - (renameTermList (shiftRename 1) tpre).length =
                      (tag - tpre.length - 1) + 1 by simp [renameTermList_length]; omega,
                    List.getElem?_cons_succ] at h₂
                  rw [getElem?_renameTermList] at h₂
                  have ha2 : a₂ = renameTerm (shiftRename 1) a₁ := by
                    rw [h₁] at h₂; simp at h₂; exact h₂.symm
                  subst ha2
                  have hc_a1 : closedAt env.length a₁ = true :=
                    closedAtList_getElem? closedPost h₁
                  have hbis : ShiftBisimState
                      (.compute (fs₁.map Frame.applyArg ++ π) ρ a₁)
                      (.compute (fs₂.map Frame.applyArg ++ π) (ρ.extend wx) (renameTerm (shiftRename 1) a₁)) :=
                    .compute (FundamentalRefines.is0preserving_shiftRename (by omega))
                      (shiftBisimEnv_shift wx henv) hc_a1
                      (shiftBisimStack_applyArgs hfs (shiftBisimStack_refl hπ))
                  exact (obsRefines_of_shiftBisim hbis).2
            constructor
            · rintro ⟨v, hv⟩
              have hv1 := reaches_terminal_after (.inr ⟨v, rfl⟩) hsrc hv
              rcases sequence (.inr ⟨v, rfl⟩) hv1 with ⟨_, h⟩ | ⟨w₂, hw₂, hv3⟩
              · cases h
              obtain ⟨w₁, hw₁, hbv⟩ := halts_shift1_inv henv closedS hw₂
              have hw₁_wf := halts_wellFormed henv hlen closedS hw₁
              have hdisp := case_ret_rel_aux hlenAlts hw₁_wf hbv
                (fun tag a₁ a₂ fs₁ fs₂ h₁ h₂ hview hfs₁ hfs =>
                  haltRel tag a₁ a₂ fs₁ fs₂ h₁ h₂ hw₁ hview hfs₁ hfs)
              obtain ⟨u, hu⟩ := hdisp.halt ⟨v, hv3⟩
              exact ⟨u, reaches_trans htgt (reaches_trans (halts_on_stack hw₁ _) hu)⟩
            · intro he
              have he1 := reaches_terminal_after (.inl rfl) hsrc he
              rcases sequence (.inl rfl) he1 with ⟨he2, _⟩ | ⟨w₂, hw₂, he3⟩
              · have he2' := (errs_shift1_iff henv closedS).mpr he2
                exact reaches_trans htgt (errs_on_stack he2' _)
              obtain ⟨w₁, hw₁, hbv⟩ := halts_shift1_inv henv closedS hw₂
              have hw₁_wf := halts_wellFormed henv hlen closedS hw₁
              have hdisp := case_ret_rel_aux hlenAlts hw₁_wf hbv
                (fun tag a₁ a₂ fs₁ fs₂ h₁ h₂ hview hfs₁ hfs =>
                  haltRel tag a₁ a₂ fs₁ fs₂ h₁ h₂ hw₁ hview hfs₁ hfs)
              exact reaches_trans htgt (reaches_trans (halts_on_stack hw₁ _) (hdisp.error he3))

theorem case_sink_plain_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : VarId} {rhs : Expr} {er : Bool} {scrut alt : Expr} {pre post : List Expr}
    (htotal : TotalIn Γ rhs)
    (hscrut : (freeVars scrut).contains x = false)
    (hpre : ∀ a ∈ pre, (freeVars a).contains x = false)
    (hpost : ∀ a ∈ post, (freeVars a).contains x = false) :
    FactRel G PF Γ (.Let [(x, rhs, er)] (.Case scrut (pre ++ alt :: post)))
      (.Case scrut (pre ++ .Let [(x, rhs, er)] alt :: post)) :=
  case_sink_lams_factRel (binders := []) htotal (Nat.zero_le _) hscrut hpre hpost rfl

/-! ## Freshness helpers for `trySinkOne` and `sinkBranchWalk` -/

omit sv in
private theorem envDistinct_append_mem_none : ∀ {xs ys : List VarId},
    EnvDistinct (xs ++ ys) → ∀ x ∈ xs, envLookupT ys x = none
  | [], _, _, _, hm => by cases hm
  | _ :: xs, ys, ⟨hz, hrest⟩, x, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · change envLookupT (xs ++ ys) x = none at hz
      rw [Guards.envLookupT_append xs ys x] at hz
      cases h1 : envLookupT xs x with
      | some _ => rw [h1] at hz; simp at hz
      | none => rw [h1] at hz; simpa using hz
    · exact envDistinct_append_mem_none hrest x hm

omit sv in
private theorem freshIn_lams_intro : ∀ (ps : List VarId) (body : Expr) (env : List VarId),
    (∀ b ∈ ps, (envLookupT env b).isNone = true) →
    freshIn (ps.reverse ++ env) body = true →
    EnvDistinct (ps.reverse ++ env) →
    freshIn env (ShapeFacts.lams ps body) = true
  | [], body, env, _, hf, _ => by simpa [ShapeFacts.lams] using hf
  | p :: ps, body, env, hb, hf, hd => by
    simp only [ShapeFacts.lams, freshIn, Bool.and_eq_true]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hf hd
    refine ⟨hb p (.head _), freshIn_lams_intro ps body (p :: env) (fun b hbm => ?_) hf hd⟩
    have hnone := envDistinct_append_mem_none hd b (List.mem_reverse.mpr hbm)
    simp [hnone]

omit sv in
private theorem envLookupT_isSome_mem : ∀ {ps : List VarId} {y : VarId},
    (envLookupT ps y).isSome = true → ∃ x ∈ ps, (x == y) = true
  | [], _, h => by simp [envLookupT, envLookupT.go] at h
  | z :: zs, y, h => by
    rw [envLookupT_cons] at h
    by_cases hzy : (z == y) = true
    · exact ⟨z, .head _, hzy⟩
    · simp only [hzy, Bool.false_eq_true, if_false, Option.isSome_map] at h
      obtain ⟨x, hx, hxy⟩ := envLookupT_isSome_mem h
      exact ⟨x, .tail _ hx, hxy⟩

omit sv in
private theorem envLookupT_isSome_of_mem : ∀ {ps : List VarId} {x y : VarId},
    x ∈ ps → (x == y) = true → (envLookupT ps y).isSome = true
  | [], _, _, h, _ => by cases h
  | z :: zs, x, y, hm, hxy => by
    rw [envLookupT_cons]
    by_cases hzy : (z == y) = true
    · simp [hzy]
    · rcases List.mem_cons.mp hm with rfl | hm
      · simp [hxy] at hzy
      · simp [hzy, envLookupT_isSome_of_mem hm hxy]

omit sv in
private theorem avoids_reverse (ps : List VarId) {n : Nat} : Avoids ps ps.reverse n := by
  intro y hy
  left
  obtain ⟨x, hx, hxy⟩ := envLookupT_isSome_mem hy
  exact envLookupT_isSome_of_mem (List.mem_reverse.mp hx) hxy

omit sv in
private theorem avoids_swap_head (a b : VarId) (env : List VarId) {n : Nat} :
    Avoids (a :: b :: env) (b :: a :: env) n := by
  intro y hy
  left
  obtain ⟨z, hz, hzy⟩ := envLookupT_isSome_mem hy
  have hz' : z ∈ a :: b :: env := by
    simp only [List.mem_cons] at hz ⊢
    rcases hz with rfl | rfl | hz
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr hz)
  exact envLookupT_isSome_of_mem hz' hzy

omit sv in
private theorem avoids_insert_mid (x : VarId) (ps env : List VarId) {n : Nat} :
    Avoids (ps ++ x :: env) (x :: (ps ++ env)) n := by
  intro y hy
  left
  obtain ⟨z, hz, hzy⟩ := envLookupT_isSome_mem hy
  have hz' : z ∈ ps ++ x :: env := by
    simp only [List.mem_cons, List.mem_append] at hz ⊢
    rcases hz with rfl | hps | henv
    · exact .inr (.inl rfl)
    · exact .inl hps
    · exact .inr (.inr henv)
  exact envLookupT_isSome_of_mem hz' hzy

omit sv in
private theorem envLookupT_append_none_of_mem {x : VarId} {ps env : List VarId}
    (hx : (envLookupT env x).isNone = true) (hp : ∀ b ∈ ps, (x == b) = false) :
    (envLookupT (ps.reverse ++ env) x).isNone = true := by
  have h1 : (envLookupT ps.reverse x).isNone = true := by
    rw [Option.isNone_iff_eq_none, envLookupT_none_iff]
    intro z hz
    rw [InlineSoundness.Rename.beq_comm]
    exact hp z (List.mem_reverse.mp hz)
  exact envLookupT_append_none h1 hx

omit sv in
private theorem filter_keysBound_list {Γ : List (VarId × Expr)} {env : List VarId}
    {binders : List VarId} (hk : KeysBound Γ env)
    (hnone : ∀ b ∈ binders, (envLookupT env b).isNone = true) :
    Γ.filter (fun entry => !binders.contains entry.1) = Γ := by
  induction Γ with
  | nil => rfl
  | cons entry rest ih =>
    have hmem : (envLookupT env entry.1).isSome = true := hk entry (.head _)
    have hkeep : (!binders.contains entry.1) = true := by
      cases hc : binders.contains entry.1 with
      | false => rfl
      | true =>
        obtain ⟨b, hb, hbe⟩ := List.contains_iff_exists_mem_beq.mp hc
        have hbn := hnone b hb
        rw [envLookupT_congr (InlineSoundness.Rename.beq_comm ▸ hbe)] at hbn
        simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at hmem hbn
        exact absurd hbn hmem
    rw [List.filter_cons_of_pos (by simpa using hkeep), ih (fun e he => hk e (.tail _ he))]

/-! ## `trySinkOne` freshness and soundness -/

omit sv in
private theorem trySinkOne_case_lam {Γ : List (VarId × Expr)} {x : VarId} {rhs : Expr}
    {er : Bool} {scrut : Expr} {alts pre post : List Expr} {alt : Expr}
    (hdead : (!(freeVars (.Case scrut alts)).contains x) = false)
    (hscrut : (!(freeVars scrut).contains x) = true)
    (hsplit : splitSingleFreeAlt x alts = some (pre, alt, post))
    {a : VarId} {b : Expr} (halt : alt = .Lam a b) :
    trySinkOne Γ x rhs er (.Case scrut alts) =
      let binders := (resultParameters alt).1
      let inner := (resultParameters alt).2
      let counts := scrutineeFieldCounts 64 Γ scrut
      if !rhs.isValue && binders.length ≤ counts.getD pre.length 0 &&
          !(binders.any (fun b => b == x || (freeVars rhs).contains b)) &&
          sinkFreshIn binders rhs then
        let innerEnv := Γ.filter fun entry => !binders.contains entry.1
        let inner' := (trySinkOne innerEnv x rhs er inner).getD (prependLet x rhs er inner)
        some (.Case scrut (pre ++ wrapLams binders inner' :: post))
      else
        some (.Case scrut (pre ++ prependLet x rhs er alt :: post)) := by
  conv => lhs; unfold trySinkOne
  simp only [hdead, Bool.false_eq_true, ↓reduceIte, hscrut]
  split
  · rename_i pre' alt' post' hsplit'
    rw [hsplit] at hsplit'
    cases hsplit'
    cases halt
    split
    · rfl
    · simp_all
  · rename_i hnone
    simp [hsplit] at hnone

omit sv in
private theorem trySinkOne_case_not_lam {Γ : List (VarId × Expr)} {x : VarId} {rhs : Expr}
    {er : Bool} {scrut : Expr} {alts pre post : List Expr} {alt : Expr}
    (hdead : (!(freeVars (.Case scrut alts)).contains x) = false)
    (hscrut : (!(freeVars scrut).contains x) = true)
    (hsplit : splitSingleFreeAlt x alts = some (pre, alt, post))
    (hnlam : ∀ a b, alt ≠ .Lam a b) :
    trySinkOne Γ x rhs er (.Case scrut alts) =
      some (.Case scrut (pre ++ (trySinkOne Γ x rhs er alt).getD (prependLet x rhs er alt) :: post)) := by
  conv => lhs; unfold trySinkOne
  simp only [hdead, Bool.false_eq_true, ↓reduceIte, hscrut]
  split
  · rename_i pre' alt' post' hsplit'
    rw [hsplit] at hsplit'
    cases hsplit'
    split
    · exfalso; simp_all
    · rfl
  · rename_i hnone
    simp [hsplit] at hnone

omit sv in
private theorem trySinkOne_case_none_scrut {Γ : List (VarId × Expr)} {x : VarId} {rhs : Expr}
    {er : Bool} {scrut : Expr} {alts : List Expr}
    (hdead : (!(freeVars (.Case scrut alts)).contains x) = false)
    (hscrut : (!(freeVars scrut).contains x) = false) :
    trySinkOne Γ x rhs er (.Case scrut alts) = none := by
  unfold trySinkOne
  simp [hdead, hscrut]

omit sv in
private theorem trySinkOne_case_none_split {Γ : List (VarId × Expr)} {x : VarId} {rhs : Expr}
    {er : Bool} {scrut : Expr} {alts : List Expr}
    (hdead : (!(freeVars (.Case scrut alts)).contains x) = false)
    (hscrut : (!(freeVars scrut).contains x) = true)
    (hsplit : splitSingleFreeAlt x alts = none) :
    trySinkOne Γ x rhs er (.Case scrut alts) = none := by
  unfold trySinkOne
  simp only [hdead, Bool.false_eq_true, ↓reduceIte, hscrut]
  split
  · rename_i _ _ _ hs; simp [hsplit] at hs
  · rfl

theorem trySinkOne_fresh :
    ∀ (body : Expr) (Γ : List (VarId × Expr)) (x : VarId) (rhs : Expr) (er : Bool) (body' : Expr)
      (env : List VarId),
      EnvDistinct env →
      freshIn env rhs = true →
      (envLookupT env x).isNone = true →
      freshIn (x :: env) body = true →
      trySinkOne Γ x rhs er body = some body' →
      freshIn env body' = true := by
  intro body
  refine WellFounded.induction (measure exprSize).wf (C := fun body =>
    ∀ (Γ : List (VarId × Expr)) (x : VarId) (rhs : Expr) (er : Bool) (body' : Expr)
      (env : List VarId),
      EnvDistinct env → freshIn env rhs = true → (envLookupT env x).isNone = true →
      freshIn (x :: env) body = true → trySinkOne Γ x rhs er body = some body' →
      freshIn env body' = true) body ?_
  intro body ih Γ x rhs er body' env hd hfr hx hfb hsink
  by_cases hdead : (!(freeVars body).contains x) = true
  · unfold trySinkOne at hsink
    simp only [hdead, ↓reduceIte, Option.some.injEq] at hsink
    subst hsink
    exact freshIn_avoids body hfb (avoids_drop_head x env _)
  · by_cases h_case : ∃ scrut alts, body = .Case scrut alts
    · obtain ⟨scrut, alts, rfl⟩ := h_case
      cases hscrut : (!(freeVars scrut).contains x) with
      | false =>
        rw [trySinkOne_case_none_scrut (by simpa using hdead) hscrut] at hsink
        cases hsink
      | true =>
        cases hsplit : splitSingleFreeAlt x alts with
        | none =>
          rw [trySinkOne_case_none_split (by simpa using hdead) hscrut hsplit] at hsink
          cases hsink
        | some res =>
          rcases res with ⟨pre, alt, post⟩
          obtain ⟨heq, _, _, _⟩ := splitSingleFreeAlt_eq hsplit
          have h_inner_size : exprSize (resultParameters alt).2 <
              exprSize (scrut.Case alts) :=
            exprSize_inner_lt_case_of_split (scrut := scrut) hsplit
          have h_alt_size : exprSize alt < exprSize (scrut.Case alts) :=
            exprSize_lt_case_of_split hsplit
          subst heq
          simp only [freshIn, Bool.and_eq_true] at hfb
          obtain ⟨hfs_x, hfalts_x⟩ := hfb
          rw [freshInList_append] at hfalts_x
          simp only [freshInList, Bool.and_eq_true] at hfalts_x
          obtain ⟨hfpre_x, hfalt_x, hfpost_x⟩ := hfalts_x
          have hfs : freshIn env scrut = true := freshIn_avoids scrut hfs_x (avoids_drop_head x env _)
          have hfpre : freshInList env pre = true :=
            freshInList_avoids pre hfpre_x (avoids_drop_head x env _)
          have hfpost : freshInList env post = true :=
            freshInList_avoids post hfpost_x (avoids_drop_head x env _)
          by_cases hlam : ∃ a b, alt = .Lam a b
          · obtain ⟨a, b, halt⟩ := hlam
            rw [trySinkOne_case_lam (by simpa using hdead) hscrut hsplit halt] at hsink
            dsimp only at hsink
            split at hsink
            · rename_i hcond
              cases hsink
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              obtain ⟨⟨_, hbind⟩, hfr_binders⟩ := hcond
              rw [sinkFreshIn_eq_freshIn] at hfr_binders
              simp only [List.any_eq_false, Bool.or_eq_true, not_or, Bool.not_eq_true] at hbind
              have h_lams : alt = ShapeFacts.lams (resultParameters alt).1 (resultParameters alt).2 :=
                (lams_resultParameters alt).symm
              have hfalt_env : freshIn env alt = true :=
                freshIn_avoids alt hfalt_x (avoids_drop_head x env _)
              have hf_lams_x : freshIn (x :: env)
                  (ShapeFacts.lams (resultParameters alt).1 (resultParameters alt).2) = true := by
                rw [← h_lams]; exact hfalt_x
              have hf_lams_env : freshIn env
                  (ShapeFacts.lams (resultParameters alt).1 (resultParameters alt).2) = true := by
                rw [← h_lams]; exact hfalt_env
              have hbind_env : ∀ b ∈ (resultParameters alt).1, (envLookupT env b).isNone = true :=
                fresh_lams_binders _ _ env hf_lams_env
              obtain ⟨hf_inner_x, _⟩ := fresh_lams _ _ (x :: env) hf_lams_x (hd.cons hx)
              obtain ⟨_, hd_rev⟩ := fresh_lams _ _ env hf_lams_env hd
              have hf_inner_swap : freshIn (x :: ((resultParameters alt).1.reverse ++ env))
                  (resultParameters alt).2 = true :=
                freshIn_avoids _ hf_inner_x (avoids_insert_mid x _ env)
              have hx_rev : (envLookupT ((resultParameters alt).1.reverse ++ env) x).isNone = true :=
                envLookupT_append_none_of_mem hx (fun b hb => by
                  rw [InlineSoundness.Rename.beq_comm]; exact (hbind b hb).1)
              have hfr_rev : freshIn ((resultParameters alt).1.reverse ++ env) rhs = true :=
                freshIn_append rhs (freshIn_avoids rhs hfr_binders (avoids_reverse _)) hfr
              let innerEnv := Γ.filter fun entry => !(resultParameters alt).1.contains entry.1
              have hf_inner' : freshIn ((resultParameters alt).1.reverse ++ env)
                  ((trySinkOne innerEnv x rhs er (resultParameters alt).2).getD
                    (prependLet x rhs er (resultParameters alt).2)) = true := by
                cases hs : trySinkOne innerEnv x rhs er (resultParameters alt).2 with
                | some inner' =>
                  exact ih _ h_inner_size innerEnv x rhs er inner'
                    ((resultParameters alt).1.reverse ++ env) hd_rev hfr_rev hx_rev hf_inner_swap hs
                | none =>
                  rw [Option.getD_none, prependLet_freshIn, freshIn_let_single]
                  simp [hfr_rev, hx_rev, hf_inner_swap]
              have hf_wrapped : freshIn env
                  (wrapLams (resultParameters alt).1
                    ((trySinkOne innerEnv x rhs er (resultParameters alt).2).getD
                      (prependLet x rhs er (resultParameters alt).2))) = true := by
                rw [wrapLams_eq_lams]
                exact freshIn_lams_intro _ _ env hbind_env hf_inner' hd_rev
              dsimp only [innerEnv] at hf_wrapped
              simp [freshIn, freshInList_append, freshInList, hfs, hfpre, hf_wrapped, hfpost]
            · cases hsink
              have hfalt' : freshIn env (prependLet x rhs er alt) = true := by
                rw [prependLet_freshIn, freshIn_let_single]
                simp [hfr, hx]
                exact hfalt_x
              simp [freshIn, freshInList_append, freshInList, hfs, hfpre, hfpost]
              exact hfalt'
          · -- alt is not Lam
            rw [trySinkOne_case_not_lam (by simpa using hdead) hscrut hsplit
              (fun a b h => hlam ⟨a, b, h⟩)] at hsink
            cases hsink
            have hf_alt' : freshIn env
                ((trySinkOne Γ x rhs er alt).getD (prependLet x rhs er alt)) = true := by
              cases hs : trySinkOne Γ x rhs er alt with
              | some alt' => exact ih alt h_alt_size Γ x rhs er alt' env hd hfr hx hfalt_x hs
              | none =>
                rw [Option.getD_none, prependLet_freshIn, freshIn_let_single]
                simp [hfr, hx, hfalt_x]
            simp [freshIn, freshInList_append, freshInList, hfs, hfpre, hf_alt', hfpost]
    · unfold trySinkOne at hsink
      simp only [hdead, Bool.false_eq_true, ↓reduceIte] at hsink
      split at hsink
      · rename_i scrut alts; exact absurd ⟨scrut, alts, rfl⟩ h_case
      · -- IfThenElse
        rename_i cond t f
        split at hsink
        · simp only [freshIn, Bool.and_eq_true] at hfb
          obtain ⟨⟨⟨_, hfc⟩, hft⟩, hff⟩ := hfb
          have hfc' : freshIn env cond = true := freshIn_avoids cond hfc (avoids_drop_head x env _)
          split at hsink
          · cases hsink
            have hff' : freshIn env f = true := freshIn_avoids f hff (avoids_drop_head x env _)
            have ht_size : exprSize t <
                exprSize (((((Expr.Builtin BuiltinFun.IfThenElse).Force.App cond).App t.Delay).App f.Delay).Force) := by
              simp only [exprSize]; omega
            have hft' : freshIn env ((trySinkOne Γ x rhs er t).getD (prependLet x rhs er t)) = true := by
              cases hs : trySinkOne Γ x rhs er t with
              | some t' => exact ih t ht_size Γ x rhs er t' env hd hfr hx hft hs
              | none => rw [Option.getD_none, prependLet_freshIn, freshIn_let_single]; simp [hfr, hx, hft]
            simp [freshIn, hfc', hft', hff']
          · split at hsink
            · cases hsink
              have hft' : freshIn env t = true := freshIn_avoids t hft (avoids_drop_head x env _)
              have hf_size : exprSize f <
                  exprSize (((((Expr.Builtin BuiltinFun.IfThenElse).Force.App cond).App t.Delay).App f.Delay).Force) := by
                simp only [exprSize]; omega
              have hff' : freshIn env ((trySinkOne Γ x rhs er f).getD (prependLet x rhs er f)) = true := by
                cases hs : trySinkOne Γ x rhs er f with
                | some f' => exact ih f hf_size Γ x rhs er f' env hd hfr hx hff hs
                | none => rw [Option.getD_none, prependLet_freshIn, freshIn_let_single]; simp [hfr, hx, hff]
              simp [freshIn, hfc', hft', hff']
            · cases hsink
        · cases hsink
      · -- Let [] inner
        rename_i inner
        rw [freshIn_let_nil] at hfb
        have h_in_size : exprSize inner < exprSize (.Let [] inner) := by
          simp only [exprSize, exprSizeBinds]; omega
        exact ih inner h_in_size Γ x rhs er body' env hd hfr hx hfb hsink
      · -- Let ((y, m_rhs, m_er) :: rest) inner
        rename_i y m_rhs m_er rest inner
        split at hsink
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨⟨⟨_, hyx⟩, _⟩, hfr_y⟩ := hcond
          rw [sinkFreshIn_eq_freshIn] at hfr_y
          rw [freshIn_let_cons, freshIn_let_single] at hfb
          simp only [Bool.and_eq_true] at hfb
          obtain ⟨⟨hfm_x, hy_x⟩, hfrest⟩ := hfb
          have hfm : freshIn env m_rhs = true := freshIn_avoids m_rhs hfm_x (avoids_drop_head x env _)
          have hy : (envLookupT env y).isNone = true := isNone_of_cons_isNone' hy_x
          have hfr' : freshIn (y :: env) rhs = true := freshIn_append rhs hfr_y hfr
          have hx' : (envLookupT (y :: env) x).isNone = true := by
            rw [envLookupT_cons_neq y x env hyx]; simpa using hx
          have hd' : EnvDistinct (y :: env) := hd.cons hy
          cases hs : trySinkOne ((y, m_rhs) :: Γ) x rhs er (if rest.isEmpty then inner else .Let rest inner) with
          | none => rw [hs] at hsink; cases hsink
          | some suffix' =>
            rw [hs] at hsink; cases hsink
            have h_suf_size : exprSize (if rest.isEmpty then inner else .Let rest inner) <
                exprSize (.Let ((y, m_rhs, m_er) :: rest) inner) := by
              simp only [exprSize, exprSizeBinds]
              split <;> ((try simp only [exprSize]); have := exprSize_pos m_rhs; omega)
            have hf_suf : freshIn (x :: y :: env) (if rest.isEmpty then inner else .Let rest inner) = true := by
              have hswap := freshIn_avoids (.Let rest inner) hfrest (avoids_swap_head y x env)
              split
              · rename_i hemp
                simp only [List.isEmpty_iff] at hemp; subst hemp
                rwa [freshIn_let_nil] at hswap
              · exact hswap
            have hfs' := ih _ h_suf_size ((y, m_rhs) :: Γ) x rhs er suffix' (y :: env) hd' hfr' hx' hf_suf hs
            rw [prependLet_freshIn, freshIn_let_single]
            simp [hfm, hy, hfs']
        · cases hsink
      · cases hsink

theorem FactRel_lams {G : VarId → Prop} {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} :
    ∀ (binders : List VarId), (∀ b ∈ binders, G b) →
      ∀ {b b' : Expr}, FactRel G P Γ b b' →
      FactRel G P Γ (ShapeFacts.lams binders b) (ShapeFacts.lams binders b')
  | [], _, _, _, h => h
  | x :: xs, hG, _, _, h =>
    (FactRel_lams xs (fun y hy => hG y (.tail _ hy)) h).lam (hG x (.head _))

theorem FactRel_ite_left {G : VarId → Prop} {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} (cond : Expr) {t t' : Expr} (f : Expr) (h : FactRel G P Γ t t') :
    FactRel G P Γ (iteExpr cond t f) (iteExpr cond t' f) :=
  ((FactRel.refl G P Γ _).app (FactRel.refl G P Γ _)
    |>.app (FactRel.delay h) |>.app (FactRel.refl G P Γ _)).force

theorem FactRel_ite_right {G : VarId → Prop} {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} (cond t : Expr) {f f' : Expr} (h : FactRel G P Γ f f') :
    FactRel G P Γ (iteExpr cond t f) (iteExpr cond t f') :=
  ((FactRel.refl G P Γ _).app (FactRel.refl G P Γ _)
    |>.app (FactRel.refl G P Γ _) |>.app (FactRel.delay h)).force

omit sv in
private theorem listRel_refl_list {α : Type} {R : α → α → Prop} (hrefl : ∀ x, R x x) :
    ∀ (xs : List α), ListRel R xs xs
  | [] => trivial
  | x :: xs => ⟨hrefl x, listRel_refl_list hrefl xs⟩

omit sv in
private theorem listRel_append {α : Type} {R : α → α → Prop} :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List α}, ListRel R xs₁ xs₂ → ListRel R ys₁ ys₂ →
      ListRel R (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, _, hy => hy
  | [], _ :: _, _, _, hx, _ => absurd hx id
  | _ :: _, [], _, _, hx, _ => absurd hx id
  | _ :: _, _ :: _, _, _, hx, hy => ⟨hx.1, listRel_append hx.2 hy⟩

omit sv in
private theorem maxUidExpr_lt_case_of_split {x : VarId} {scrut : Expr} {alts pre post : List Expr}
    {alt : Expr} (h : splitSingleFreeAlt x alts = some (pre, alt, post)) :
    maxUidExpr alt ≤ maxUidExpr (.Case scrut alts) := by
  have heq := (splitSingleFreeAlt_eq h).1
  have hmem : alt ∈ alts := by rw [heq]; simp
  have := maxUidExpr_le_maxUidExprList_of_mem hmem
  simp only [maxUidExpr]; omega

omit sv in
private theorem maxUidExpr_resultParameters (e : Expr) :
    maxUidExpr (resultParameters e).2 ≤ maxUidExpr e ∧
      ∀ b ∈ (resultParameters e).1, b.uid ≤ maxUidExpr e := by
  match e with
  | .Lam x body =>
    simp only [resultParameters, maxUidExpr]
    obtain ⟨h1, h2⟩ := maxUidExpr_resultParameters body
    refine ⟨by omega, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := h2 b hb; omega
  | .Var _ | .Lit _ | .Builtin _ | .Error | .Fix _ _ | .App _ _ | .Force _
  | .Delay _ | .Constr _ _ | .Case _ _ | .Let _ _ =>
    simp only [resultParameters, List.not_mem_nil, false_implies, implies_true, and_true, Nat.le_refl]

theorem trySinkOne_factRel (base : Nat) :
    ∀ (body : Expr) (Γ : List (VarId × Expr)) (x : VarId) (rhs : Expr) (er : Bool) (body' : Expr),
      maxUidExpr body < base →
      TotalIn Γ rhs →
      trySinkOne Γ x rhs er body = some body' →
      FactRel (GenSafe base) PF Γ (.Let [(x, rhs, er)] body) body' := by
  intro body
  refine WellFounded.induction (measure exprSize).wf (C := fun body =>
    ∀ (Γ : List (VarId × Expr)) (x : VarId) (rhs : Expr) (er : Bool) (body' : Expr),
      maxUidExpr body < base → TotalIn Γ rhs →
      trySinkOne Γ x rhs er body = some body' →
      FactRel (GenSafe base) PF Γ (.Let [(x, rhs, er)] body) body') body ?_
  intro body ih Γ x rhs er body' hmax htotal hsink
  by_cases hdead : (!(freeVars body).contains x) = true
  · unfold trySinkOne at hsink
    simp only [hdead, ↓reduceIte, Option.some.injEq] at hsink
    subst hsink
    exact dead_let_totalIn_factRel htotal (by simpa using hdead)
  · by_cases h_case : ∃ scrut alts, body = .Case scrut alts
    · obtain ⟨scrut, alts, rfl⟩ := h_case
      cases hscrut_b : (!(freeVars scrut).contains x) with
      | false =>
        rw [trySinkOne_case_none_scrut (by simpa using hdead) hscrut_b] at hsink
        cases hsink
      | true =>
        have hscrut : (freeVars scrut).contains x = false := by simpa using hscrut_b
        cases hsplit : splitSingleFreeAlt x alts with
        | none =>
          rw [trySinkOne_case_none_split (by simpa using hdead) hscrut_b hsplit] at hsink
          cases hsink
        | some res =>
          rcases res with ⟨pre, alt, post⟩
          obtain ⟨heq, _, hpre, hpost⟩ := splitSingleFreeAlt_eq hsplit
          have halt_max : maxUidExpr alt < base :=
            Nat.lt_of_le_of_lt (maxUidExpr_lt_case_of_split hsplit) hmax
          have h_inner_size : exprSize (resultParameters alt).2 < exprSize (scrut.Case alts) :=
            exprSize_inner_lt_case_of_split (scrut := scrut) hsplit
          have h_alt_size : exprSize alt < exprSize (scrut.Case alts) :=
            exprSize_lt_case_of_split hsplit
          subst heq
          by_cases hlam : ∃ a b, alt = .Lam a b
          · obtain ⟨a, b, halt⟩ := hlam
            rw [trySinkOne_case_lam (by simpa using hdead) hscrut_b hsplit halt] at hsink
            dsimp only at hsink
            split at hsink
            · rename_i hcond
              cases hsink
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              obtain ⟨⟨⟨_, hcount⟩, hbind⟩, hfr_binders⟩ := hcond
              have hbind_neg : (resultParameters alt).1.any (fun b => b == x || (freeVars rhs).contains b) = false :=
                hbind
              have hbind_all : ∀ b ∈ (resultParameters alt).1, (b == x) = false ∧ (freeVars rhs).contains b = false := by
                simpa [List.any_eq_false] using hbind
              have h_lams : alt = ShapeFacts.lams (resultParameters alt).1 (resultParameters alt).2 :=
                (lams_resultParameters alt).symm
              obtain ⟨h_inner_max, h_bind_max⟩ := maxUidExpr_resultParameters alt
              have h_inner_max' : maxUidExpr (resultParameters alt).2 < base := by omega
              have h_bindG : ∀ b ∈ (resultParameters alt).1, GenSafe base b :=
                fun b hb => .inl (by have := h_bind_max b hb; omega)
              intro env t hG hd hfresh hk hsc hlow
              have hfresh' := hfresh
              rw [freshIn_let_single] at hfresh'
              simp only [Bool.and_eq_true] at hfresh'
              obtain ⟨⟨hfr, hx⟩, hfc⟩ := hfresh'
              simp only [freshIn, Bool.and_eq_true] at hfc
              obtain ⟨hfs_x, hfalts_x⟩ := hfc
              rw [freshInList_append] at hfalts_x
              simp only [freshInList, Bool.and_eq_true] at hfalts_x
              have hfalt_env : freshIn env alt = true :=
                freshIn_avoids alt hfalts_x.2.1 (avoids_drop_head x env _)
              have hf_lams_env : freshIn env
                  (ShapeFacts.lams (resultParameters alt).1 (resultParameters alt).2) = true := by
                rw [← h_lams]; exact hfalt_env
              have hbind_env : ∀ b ∈ (resultParameters alt).1, (envLookupT env b).isNone = true :=
                fresh_lams_binders _ _ env hf_lams_env
              have hfilt : (Γ.filter fun entry => !(resultParameters alt).1.contains entry.1) = Γ :=
                filter_keysBound_list hk hbind_env
              let innerEnv := Γ.filter fun entry => !(resultParameters alt).1.contains entry.1
              have h_inner_rel : FactRel (GenSafe base) PF Γ
                  (.Let [(x, rhs, er)] (resultParameters alt).2)
                  ((trySinkOne innerEnv x rhs er (resultParameters alt).2).getD
                    (prependLet x rhs er (resultParameters alt).2)) := by
                show FactRel (GenSafe base) PF Γ (.Let [(x, rhs, er)] (resultParameters alt).2)
                  ((trySinkOne innerEnv x rhs er (resultParameters alt).2).getD
                    (prependLet x rhs er (resultParameters alt).2))
                dsimp only [innerEnv]; rw [hfilt]
                cases hs : trySinkOne Γ x rhs er (resultParameters alt).2 with
                | some inner' => exact ih _ h_inner_size Γ x rhs er inner' h_inner_max' htotal hs
                | none => exact FactRel.of_lowerEq (fun e => prependLet_lowerTotalExpr e x rhs er _)
              have h_step1 : FactRel (GenSafe base) PF Γ
                  (.Let [(x, rhs, er)] (.Case scrut (pre ++ alt :: post)))
                  (.Case scrut (pre ++ ShapeFacts.lams (resultParameters alt).1
                    (.Let [(x, rhs, er)] (resultParameters alt).2) :: post)) := by
                conv => lhs; rw [h_lams]
                exact case_sink_lams_factRel htotal (by simpa using hcount) hscrut hpre hpost hbind_neg
              have h_step2 : FactRel (GenSafe base) PF Γ
                  (.Case scrut (pre ++ ShapeFacts.lams (resultParameters alt).1
                    (.Let [(x, rhs, er)] (resultParameters alt).2) :: post))
                  (.Case scrut (pre ++ wrapLams (resultParameters alt).1
                    ((trySinkOne innerEnv x rhs er (resultParameters alt).2).getD
                      (prependLet x rhs er (resultParameters alt).2)) :: post)) := by
                rw [wrapLams_eq_lams]
                exact FactRel.case (FactRel.refl _ _ _ _)
                  (listRel_append (listRel_refl_list (FactRel.refl _ _ _) pre)
                    ⟨FactRel_lams (resultParameters alt).1 h_bindG h_inner_rel,
                      listRel_refl_list (FactRel.refl _ _ _) post⟩)
              have hfresh_mid : freshIn env (.Case scrut (pre ++ ShapeFacts.lams (resultParameters alt).1
                  (.Let [(x, rhs, er)] (resultParameters alt).2) :: post)) = true := by
                have hfs' := freshIn_avoids scrut hfs_x (avoids_drop_head x env _)
                have hfpre' := freshInList_avoids pre hfalts_x.1 (avoids_drop_head x env _)
                have hfpost' := freshInList_avoids post hfalts_x.2.2 (avoids_drop_head x env _)
                have hf_lams_x : freshIn (x :: env)
                    (ShapeFacts.lams (resultParameters alt).1 (resultParameters alt).2) = true := by
                  rw [← h_lams]; exact hfalts_x.2.1
                obtain ⟨hf_inner_x, _⟩ := fresh_lams _ _ (x :: env) hf_lams_x (hd.cons hx)
                obtain ⟨_, hd_rev⟩ := fresh_lams _ _ env hf_lams_env hd
                have hf_inner_swap : freshIn (x :: ((resultParameters alt).1.reverse ++ env))
                    (resultParameters alt).2 = true :=
                  freshIn_avoids _ hf_inner_x (avoids_insert_mid x _ env)
                have hx_rev : (envLookupT ((resultParameters alt).1.reverse ++ env) x).isNone = true :=
                  envLookupT_append_none_of_mem hx (fun b hb => by
                    rw [InlineSoundness.Rename.beq_comm]; exact (hbind_all b hb).1)
                rw [sinkFreshIn_eq_freshIn] at hfr_binders
                have hfr_rev : freshIn ((resultParameters alt).1.reverse ++ env) rhs = true :=
                  freshIn_append rhs (freshIn_avoids rhs hfr_binders (avoids_reverse _)) hfr
                have hf_let_rev : freshIn ((resultParameters alt).1.reverse ++ env)
                    (.Let [(x, rhs, er)] (resultParameters alt).2) = true := by
                  rw [freshIn_let_single]; simp [hfr_rev, hx_rev, hf_inner_swap]
                have hf_lams_let := freshIn_lams_intro _ _ env hbind_env hf_let_rev hd_rev
                simp [freshIn, freshInList_append, freshInList, hfs', hfpre', hf_lams_let, hfpost']
              obtain ⟨t1, ht1, hr1⟩ := h_step1 env t hG hd hfresh hk hsc hlow
              obtain ⟨t2, ht2, hr2⟩ := h_step2 env t1 hG hd hfresh_mid hk hsc ht1
              exact ⟨t2, ht2, hr1.trans hr2⟩
            · cases hsink
              exact (case_sink_plain_factRel htotal hscrut hpre hpost).congr_right (fun e => by
                rw [MIR.lowerTotalExpr_case_of_list, MIR.lowerTotalExpr_case_of_list,
                  MIR.lowerTotalExprList_append, MIR.lowerTotalExprList_append,
                  MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_cons,
                  prependLet_lowerTotalExpr])
          · -- alt is not Lam
            rw [trySinkOne_case_not_lam (by simpa using hdead) hscrut_b hsplit
              (fun a b h => hlam ⟨a, b, h⟩)] at hsink
            cases hsink
            have h_alt_rel : FactRel (GenSafe base) PF Γ (.Let [(x, rhs, er)] alt)
                ((trySinkOne Γ x rhs er alt).getD (prependLet x rhs er alt)) := by
              cases hs : trySinkOne Γ x rhs er alt with
              | some alt' => exact ih alt h_alt_size Γ x rhs er alt' halt_max htotal hs
              | none => exact FactRel.of_lowerEq (fun e => prependLet_lowerTotalExpr e x rhs er _)
            have h_step1 := case_sink_plain_factRel (G := GenSafe base) (er := er) (alt := alt) htotal hscrut hpre hpost
            have h_step2 : FactRel (GenSafe base) PF Γ
                (.Case scrut (pre ++ .Let [(x, rhs, er)] alt :: post))
                (.Case scrut (pre ++ ((trySinkOne Γ x rhs er alt).getD (prependLet x rhs er alt)) :: post)) :=
              FactRel.case (FactRel.refl _ _ _ _)
                (listRel_append (listRel_refl_list (FactRel.refl _ _ _) pre)
                  ⟨h_alt_rel, listRel_refl_list (FactRel.refl _ _ _) post⟩)
            exact h_step1.trans h_step2 (fun env hG hf => by
              rw [freshIn_let_single] at hf
              simp only [Bool.and_eq_true] at hf
              obtain ⟨⟨hfr, hx⟩, hfc⟩ := hf
              simp only [freshIn, Bool.and_eq_true] at hfc
              obtain ⟨hfs_x, hfalts_x⟩ := hfc
              rw [freshInList_append] at hfalts_x
              simp only [freshInList, Bool.and_eq_true] at hfalts_x
              simp [freshIn, freshInList_append, freshInList,
                freshIn_avoids scrut hfs_x (avoids_drop_head x env _),
                freshInList_avoids pre hfalts_x.1 (avoids_drop_head x env _),
                freshIn_let_single, hfr, hx, hfalts_x.2.1,
                freshInList_avoids post hfalts_x.2.2 (avoids_drop_head x env _)])
    · unfold trySinkOne at hsink
      simp only [hdead, Bool.false_eq_true, ↓reduceIte] at hsink
      split at hsink
      · rename_i scrut alts; exact absurd ⟨scrut, alts, rfl⟩ h_case
      · -- IfThenElse
        rename_i cond t f
        split at hsink
        · rename_i hcond
          simp only [Bool.not_eq_true'] at hcond
          split at hsink
          · rename_i hin
            cases hsink
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hin
            have ht_size : exprSize t <
                exprSize (((((Expr.Builtin BuiltinFun.IfThenElse).Force.App cond).App t.Delay).App f.Delay).Force) := by
              simp only [exprSize]; omega
            have ht_max : maxUidExpr t < base := by
              simp only [maxUidExpr] at hmax; omega
            have ht_rel : FactRel (GenSafe base) PF Γ (.Let [(x, rhs, er)] t)
                ((trySinkOne Γ x rhs er t).getD (prependLet x rhs er t)) := by
              cases hs : trySinkOne Γ x rhs er t with
              | some t' => exact ih t ht_size Γ x rhs er t' ht_max htotal hs
              | none => exact FactRel.of_lowerEq (fun e => prependLet_lowerTotalExpr e x rhs er _)
            exact (ite_sink_left_factRel htotal hcond hin.2).trans
              (FactRel_ite_left cond f ht_rel) (fun env _ hf => by
                rw [freshIn_let_single] at hf
                simp only [Bool.and_eq_true] at hf
                obtain ⟨⟨hfr, hx⟩, hfi⟩ := hf
                simp only [iteExpr, freshIn, Bool.and_eq_true] at hfi
                simp [iteExpr, freshIn, freshIn_let_single, hfr, hx, hfi.1.2,
                  freshIn_avoids cond hfi.1.1.2 (avoids_drop_head x env _),
                  freshIn_avoids f hfi.2 (avoids_drop_head x env _)])
          · split at hsink
            · rename_i hin
              cases hsink
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hin
              have hf_size : exprSize f <
                  exprSize (((((Expr.Builtin BuiltinFun.IfThenElse).Force.App cond).App t.Delay).App f.Delay).Force) := by
                simp only [exprSize]; omega
              have hf_max : maxUidExpr f < base := by
                simp only [maxUidExpr] at hmax; omega
              have hf_rel : FactRel (GenSafe base) PF Γ (.Let [(x, rhs, er)] f)
                  ((trySinkOne Γ x rhs er f).getD (prependLet x rhs er f)) := by
                cases hs : trySinkOne Γ x rhs er f with
                | some f' => exact ih f hf_size Γ x rhs er f' hf_max htotal hs
                | none => exact FactRel.of_lowerEq (fun e => prependLet_lowerTotalExpr e x rhs er _)
              exact (ite_sink_right_factRel htotal hcond hin.1).trans
                (FactRel_ite_right cond t hf_rel) (fun env _ hf => by
                  rw [freshIn_let_single] at hf
                  simp only [Bool.and_eq_true] at hf
                  obtain ⟨⟨hfr, hx⟩, hfi⟩ := hf
                  simp only [iteExpr, freshIn, Bool.and_eq_true] at hfi
                  simp [iteExpr, freshIn, freshIn_let_single, hfr, hx, hfi.2,
                    freshIn_avoids cond hfi.1.1.2 (avoids_drop_head x env _),
                    freshIn_avoids t hfi.1.2 (avoids_drop_head x env _)])
            · cases hsink
        · cases hsink
      · -- Let [] inner
        rename_i inner
        have h_in_size : exprSize inner < exprSize (.Let [] inner) := by
          simp only [exprSize, exprSizeBinds]; omega
        have h_in_max : maxUidExpr inner < base := by
          simp only [maxUidExpr, maxUidExprBinds] at hmax; omega
        exact (ih inner h_in_size Γ x rhs er body' h_in_max htotal hsink).congr_left
          (fun e => by rw [lowerTotalExpr_let_single, lowerTotalExpr_let_nil, lowerTotalExpr_let_single])
          (fun a => by rw [freshIn_let_single, freshIn_let_nil, freshIn_let_single])
      · -- Let ((y, m_rhs, m_er) :: rest) inner
        rename_i y m_rhs m_er rest inner
        split at hsink
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨⟨⟨hm, hyx⟩, hr⟩, hfr_y⟩ := hcond
          rw [sinkFreshIn_eq_freshIn] at hfr_y
          cases hs : trySinkOne ((y, m_rhs) :: Γ) x rhs er (if rest.isEmpty then inner else .Let rest inner) with
          | none => rw [hs] at hsink; cases hsink
          | some suffix' =>
            rw [hs] at hsink; cases hsink
            have h_suf_size : exprSize (if rest.isEmpty then inner else .Let rest inner) <
                exprSize (.Let ((y, m_rhs, m_er) :: rest) inner) := by
              simp only [exprSize, exprSizeBinds]
              split <;> ((try simp only [exprSize]); have := exprSize_pos m_rhs; omega)
            have h_suf_max : maxUidExpr (if rest.isEmpty then inner else .Let rest inner) < base := by
              simp only [maxUidExpr, maxUidExprBinds] at hmax
              split <;> ((try simp only [maxUidExpr]); omega)
            have hyG : GenSafe base y := by
              simp only [maxUidExpr, maxUidExprBinds] at hmax; exact .inl (by omega)
            intro env t hG hd hfresh hk hsc hlow
            have hfresh' := hfresh
            rw [freshIn_let_single, freshIn_let_cons, freshIn_let_single] at hfresh'
            simp only [Bool.and_eq_true] at hfresh'
            obtain ⟨⟨hfr, hx⟩, ⟨hfm_x, hy_x⟩, hfrest⟩ := hfresh'
            have hy_env : (envLookupT env y).isNone = true := isNone_of_cons_isNone' hy_x
            have hnone : Γ.find? (fun e => e.1 == y) = none := find?_none_of_unbound hk hy_env
            have htotal' : TotalIn ((y, m_rhs) :: Γ) rhs := htotal.cons_of_none hnone
            have h_ih := ih _ h_suf_size ((y, m_rhs) :: Γ) x rhs er suffix' h_suf_max htotal' hs
            have h_step1 := let_swap_total_factRel (G := GenSafe base) (er := er) (m_er := m_er)
              (suffix := if rest.isEmpty then inner else .Let rest inner) htotal hm hyx hr
            have h_step2 : FactRel (GenSafe base) PF Γ
                (.Let [(y, m_rhs, m_er)] (.Let [(x, rhs, er)] (if rest.isEmpty then inner else .Let rest inner)))
                (.Let [(y, m_rhs, m_er)] suffix') :=
              FactRel.let_single m_rhs hyG (.inl rfl) (FactRel.refl _ _ _ _) h_ih
                (fun _ _ _ _ _ hf hp => ⟨hp, hf⟩)
            have h_congr_src : FactRel (GenSafe base) PF Γ
                (.Let [(x, rhs, er)] (.Let ((y, m_rhs, m_er) :: rest) inner))
                (.Let [(x, rhs, er)] (.Let [(y, m_rhs, m_er)] (if rest.isEmpty then inner else .Let rest inner))) :=
              FactRel.of_lowerEq (fun e => by
                cases rest with
                | nil => rfl
                | cons r rs =>
                  simp only [lowerTotalExpr_let_single]
                  congr 1; funext tr
                  rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single]
                  rfl)
            have h_trans := ((h_congr_src.trans h_step1 (fun a _ hf => by
              rw [freshIn_let_single, freshIn_let_cons, freshIn_let_single] at hf
              rw [freshIn_let_single, freshIn_let_single]
              simp only [Bool.and_eq_true] at hf ⊢
              refine ⟨hf.1, hf.2.1, ?_⟩
              split
              · rename_i hemp; simp only [List.isEmpty_iff] at hemp; subst hemp
                simp only [freshIn_let_nil] at hf; exact hf.2.2
              · exact hf.2.2)).trans h_step2 (fun a _ hf => by
                rw [freshIn_let_single, freshIn_let_cons, freshIn_let_single] at hf
                rw [freshIn_let_single, freshIn_let_single]
                simp only [Bool.and_eq_true] at hf ⊢
                refine ⟨⟨freshIn_avoids m_rhs hf.2.1.1 (avoids_drop_head x a _),
                  isNone_of_cons_isNone' hf.2.1.2⟩, ⟨freshIn_append rhs hfr_y hf.1.1, ?_⟩, ?_⟩
                · rw [envLookupT_cons_neq y x a hyx]; simpa using hf.1.2
                · have hswap := freshIn_avoids (.Let rest inner) hf.2.2 (avoids_swap_head y x a)
                  split
                  · rename_i hemp; simp only [List.isEmpty_iff] at hemp; subst hemp
                    rwa [freshIn_let_nil] at hswap
                  · exact hswap)).congr_right (fun e => prependLet_lowerTotalExpr e y m_rhs m_er suffix')
            exact h_trans env t hG hd hfresh hk hsc hlow
        · cases hsink
      · cases hsink

/-! ## `maxUidExpr` bounds, freshness, and soundness of `sinkBranchWalk` -/

omit sv in
private theorem maxUidExpr_prependLet (x : VarId) (rhs : Expr) (er : Bool) (body : Expr) :
    maxUidExpr (prependLet x rhs er body) ≤ max x.uid (max (maxUidExpr rhs) (maxUidExpr body)) := by
  cases body with
  | Let bs inner =>
    simp only [prependLet, maxUidExpr, maxUidExprBinds]
    omega
  | _ =>
    simp only [prependLet, maxUidExpr, maxUidExprBinds]
    omega

omit sv in
private theorem maxUidExpr_lams_le :
    ∀ (bs : List VarId) (b c : Expr), (∀ x ∈ bs, x.uid ≤ maxUidExpr c) →
      maxUidExpr (ShapeFacts.lams bs b) ≤ max (maxUidExpr c) (maxUidExpr b)
  | [], _, _, _ => Nat.le_max_right _ _
  | x :: xs, b, c, hx => by
    simp only [ShapeFacts.lams, maxUidExpr]
    have h1 := hx x (.head _)
    have h2 := maxUidExpr_lams_le xs b c (fun y hy => hx y (.tail _ hy))
    omega

omit sv in
private theorem maxUidExprList_append : ∀ (xs ys : List Expr),
    maxUidExprList (xs ++ ys) = max (maxUidExprList xs) (maxUidExprList ys)
  | [], ys => by simp [maxUidExprList]
  | x :: xs, ys => by
    simp only [List.cons_append, maxUidExprList, maxUidExprList_append xs ys]
    omega

omit sv in
private theorem map_attach_eq {α β : Type _} (l : List α) (f : α → β) :
    (l.attach.map fun ⟨x, _⟩ => f x) = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1

omit sv in
private theorem maxUidExprList_map_le (f : Expr → Expr) (es : List Expr)
    (hf : ∀ e ∈ es, maxUidExpr (f e) ≤ maxUidExpr e) :
    maxUidExprList (es.map f) ≤ maxUidExprList es := by
  induction es with
  | nil => simp [maxUidExprList]
  | cons x xs ih =>
    simp only [List.map_cons, maxUidExprList]
    have h1 := hf x (.head _)
    have h2 := ih (fun e he => hf e (.tail _ he))
    omega

omit sv in
theorem maxUidExpr_trySinkOne_le :
    ∀ (body : Expr) (Γ : List (VarId × Expr)) (x : VarId) (rhs : Expr) (er : Bool) (body' : Expr),
      trySinkOne Γ x rhs er body = some body' →
      maxUidExpr body' ≤ max x.uid (max (maxUidExpr rhs) (maxUidExpr body)) := by
  intro body
  refine WellFounded.induction (measure exprSize).wf (C := fun body =>
    ∀ (Γ : List (VarId × Expr)) (x : VarId) (rhs : Expr) (er : Bool) (body' : Expr),
      trySinkOne Γ x rhs er body = some body' →
      maxUidExpr body' ≤ max x.uid (max (maxUidExpr rhs) (maxUidExpr body))) body ?_
  intro body ih Γ x rhs er body' hsink
  by_cases hdead : (!(freeVars body).contains x) = true
  · unfold trySinkOne at hsink
    simp only [hdead, ↓reduceIte, Option.some.injEq] at hsink
    subst hsink
    omega
  · by_cases h_case : ∃ scrut alts, body = .Case scrut alts
    · obtain ⟨scrut, alts, rfl⟩ := h_case
      cases hscrut : (!(freeVars scrut).contains x) with
      | false =>
        rw [trySinkOne_case_none_scrut (by simpa using hdead) hscrut] at hsink
        cases hsink
      | true =>
        cases hsplit : splitSingleFreeAlt x alts with
        | none =>
          rw [trySinkOne_case_none_split (by simpa using hdead) hscrut hsplit] at hsink
          cases hsink
        | some res =>
          rcases res with ⟨pre, alt, post⟩
          obtain ⟨heq, _, _, _⟩ := splitSingleFreeAlt_eq hsplit
          have h_inner_size : exprSize (resultParameters alt).2 < exprSize (scrut.Case alts) :=
            exprSize_inner_lt_case_of_split (scrut := scrut) hsplit
          have h_alt_size : exprSize alt < exprSize (scrut.Case alts) :=
            exprSize_lt_case_of_split hsplit
          subst heq
          by_cases hlam : ∃ a b, alt = .Lam a b
          · obtain ⟨a, b, halt⟩ := hlam
            rw [trySinkOne_case_lam (by simpa using hdead) hscrut hsplit halt] at hsink
            dsimp only at hsink
            split at hsink
            · cases hsink
              obtain ⟨h_in_max, h_b_max⟩ := maxUidExpr_resultParameters alt
              let innerEnv := Γ.filter fun entry => !(resultParameters alt).1.contains entry.1
              have h_in' : maxUidExpr ((trySinkOne innerEnv x rhs er (resultParameters alt).2).getD
                  (prependLet x rhs er (resultParameters alt).2)) ≤
                  max x.uid (max (maxUidExpr rhs) (maxUidExpr alt)) := by
                cases hs : trySinkOne innerEnv x rhs er (resultParameters alt).2 with
                | some inner' =>
                  rw [Option.getD_some]
                  have := ih _ h_inner_size innerEnv x rhs er inner' hs
                  omega
                | none =>
                  rw [Option.getD_none]
                  have := maxUidExpr_prependLet x rhs er (resultParameters alt).2
                  omega
              have h_wrap : maxUidExpr (wrapLams (resultParameters alt).1
                  ((trySinkOne innerEnv x rhs er (resultParameters alt).2).getD
                    (prependLet x rhs er (resultParameters alt).2))) ≤
                  max x.uid (max (maxUidExpr rhs) (maxUidExpr alt)) := by
                rw [wrapLams_eq_lams]
                have := maxUidExpr_lams_le (resultParameters alt).1
                  ((trySinkOne innerEnv x rhs er (resultParameters alt).2).getD
                    (prependLet x rhs er (resultParameters alt).2)) alt (fun z hz => h_b_max z hz)
                omega
              dsimp only [innerEnv] at h_wrap
              simp only [maxUidExpr, maxUidExprList_append, maxUidExprList] at h_wrap ⊢
              omega
            · cases hsink
              have := maxUidExpr_prependLet x rhs er alt
              simp only [maxUidExpr, maxUidExprList_append, maxUidExprList]
              omega
          · rw [trySinkOne_case_not_lam (by simpa using hdead) hscrut hsplit
              (fun a b h => hlam ⟨a, b, h⟩)] at hsink
            cases hsink
            have h_alt' : maxUidExpr ((trySinkOne Γ x rhs er alt).getD (prependLet x rhs er alt)) ≤
                max x.uid (max (maxUidExpr rhs) (maxUidExpr alt)) := by
              cases hs : trySinkOne Γ x rhs er alt with
              | some alt' => exact ih alt h_alt_size Γ x rhs er alt' hs
              | none =>
                rw [Option.getD_none]
                exact maxUidExpr_prependLet x rhs er alt
            simp only [maxUidExpr, maxUidExprList_append, maxUidExprList]
            omega
    · unfold trySinkOne at hsink
      simp only [hdead, Bool.false_eq_true, ↓reduceIte] at hsink
      split at hsink
      · rename_i scrut alts; exact absurd ⟨scrut, alts, rfl⟩ h_case
      · -- IfThenElse
        rename_i cond t f
        split at hsink
        · split at hsink
          · cases hsink
            have ht_size : exprSize t <
                exprSize (((((Expr.Builtin BuiltinFun.IfThenElse).Force.App cond).App t.Delay).App f.Delay).Force) := by
              simp only [exprSize]; omega
            have h_t' : maxUidExpr ((trySinkOne Γ x rhs er t).getD (prependLet x rhs er t)) ≤
                max x.uid (max (maxUidExpr rhs) (maxUidExpr t)) := by
              cases hs : trySinkOne Γ x rhs er t with
              | some t' => exact ih t ht_size Γ x rhs er t' hs
              | none => rw [Option.getD_none]; exact maxUidExpr_prependLet x rhs er t
            simp only [maxUidExpr] at h_t' ⊢
            omega
          · split at hsink
            · cases hsink
              have hf_size : exprSize f <
                  exprSize (((((Expr.Builtin BuiltinFun.IfThenElse).Force.App cond).App t.Delay).App f.Delay).Force) := by
                simp only [exprSize]; omega
              have h_f' : maxUidExpr ((trySinkOne Γ x rhs er f).getD (prependLet x rhs er f)) ≤
                  max x.uid (max (maxUidExpr rhs) (maxUidExpr f)) := by
                cases hs : trySinkOne Γ x rhs er f with
                | some f' => exact ih f hf_size Γ x rhs er f' hs
                | none => rw [Option.getD_none]; exact maxUidExpr_prependLet x rhs er f
              simp only [maxUidExpr] at h_f' ⊢
              omega
            · cases hsink
        · cases hsink
      · -- Let [] inner
        rename_i inner
        have h_in_size : exprSize inner < exprSize (.Let [] inner) := by
          simp only [exprSize, exprSizeBinds]; omega
        have := ih inner h_in_size Γ x rhs er body' hsink
        simp only [maxUidExpr, maxUidExprBinds]
        omega
      · -- Let ((y, m_rhs, m_er) :: rest) inner
        rename_i y m_rhs m_er rest inner
        split at hsink
        · cases hs : trySinkOne ((y, m_rhs) :: Γ) x rhs er (if rest.isEmpty then inner else .Let rest inner) with
          | none => rw [hs] at hsink; cases hsink
          | some suffix' =>
            rw [hs] at hsink; cases hsink
            have h_suf_size : exprSize (if rest.isEmpty then inner else .Let rest inner) <
                exprSize (.Let ((y, m_rhs, m_er) :: rest) inner) := by
              simp only [exprSize, exprSizeBinds]
              split <;> ((try simp only [exprSize]); have := exprSize_pos m_rhs; omega)
            have h_suf' := ih _ h_suf_size ((y, m_rhs) :: Γ) x rhs er suffix' hs
            have h_suf_le : maxUidExpr (if rest.isEmpty then inner else .Let rest inner) ≤
                maxUidExpr (.Let rest inner) := by
              split <;> ((try simp only [maxUidExpr]); omega)
            have h_prep := maxUidExpr_prependLet y m_rhs m_er suffix'
            simp only [maxUidExpr, maxUidExprBinds] at h_suf' h_suf_le h_prep ⊢
            omega
        · cases hsink
      · cases hsink

omit sv in
private theorem sinkLetBinding_maxUid_le (Γ : List (VarId × Expr)) (x : VarId) (rhs : Expr)
    (er : Bool) (body : Expr) :
    maxUidExpr (sinkLetBinding Γ x rhs er body) ≤ max x.uid (max (maxUidExpr rhs) (maxUidExpr body)) := by
  unfold sinkLetBinding
  split
  · cases hs : trySinkOne Γ x rhs er body with
    | some body' =>
      rw [Option.getD_some]
      exact maxUidExpr_trySinkOne_le body Γ x rhs er body' hs
    | none =>
      rw [Option.getD_none]
      exact maxUidExpr_prependLet x rhs er body
  · exact maxUidExpr_prependLet x rhs er body

omit sv in
theorem maxUidExpr_sinkBranchWalk_le :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr (sinkBranchWalk Γ e) ≤ maxUidExpr e := by
  intro e
  refine WellFounded.induction (measure exprSize).wf
    (C := fun e => ∀ Γ : List (VarId × Expr), maxUidExpr (sinkBranchWalk Γ e) ≤ maxUidExpr e) e ?_
  intro e ih Γ
  cases e with
  | Var _ | Lit _ | Builtin _ | Error =>
    simp [sinkBranchWalk]
  | Lam b body =>
    rw [sinkBranchWalk.eq_3]
    have := ih body (show exprSize body < exprSize (.Lam b body) from by simp only [exprSize]; omega)
      (Γ.filter fun entry => !(entry.1 == b))
    simp only [maxUidExpr]; omega
  | Fix b body =>
    rw [sinkBranchWalk.eq_4]
    have := ih body (show exprSize body < exprSize (.Fix b body) from by simp only [exprSize]; omega)
      (Γ.filter fun entry => !(entry.1 == b))
    simp only [maxUidExpr]; omega
  | App f a =>
    rw [sinkBranchWalk.eq_5]
    have hf := ih f (show exprSize f < exprSize (.App f a) from by simp only [exprSize]; omega) Γ
    have ha := ih a (show exprSize a < exprSize (.App f a) from by simp only [exprSize]; omega) Γ
    simp only [maxUidExpr]; omega
  | Force b =>
    rw [sinkBranchWalk.eq_6]
    have := ih b (show exprSize b < exprSize (.Force b) from by simp only [exprSize]; omega) Γ
    simp only [maxUidExpr]; omega
  | Delay b =>
    rw [sinkBranchWalk.eq_7]
    have := ih b (show exprSize b < exprSize (.Delay b) from by simp only [exprSize]; omega) Γ
    simp only [maxUidExpr]; omega
  | Constr tag fields =>
    rw [sinkBranchWalk.eq_8, map_attach_eq]
    simp only [maxUidExpr]
    exact maxUidExprList_map_le (sinkBranchWalk Γ) fields
      (fun f hf => ih f (show exprSize f < exprSize (.Constr tag fields) from by
        have := exprSize_lt_of_mem hf; simp only [exprSize]; omega) Γ)
  | Case scrut alts =>
    rw [sinkBranchWalk.eq_9, map_attach_eq]
    have hs := ih scrut (show exprSize scrut < exprSize (.Case scrut alts) from by simp only [exprSize]; omega) Γ
    have ha := maxUidExprList_map_le (sinkBranchWalk Γ) alts
      (fun a ha => ih a (show exprSize a < exprSize (.Case scrut alts) from by
        have := exprSize_lt_of_mem ha; simp only [exprSize]; omega) Γ)
    simp only [maxUidExpr]; omega
  | Let bs body =>
    cases bs with
    | nil =>
      rw [sinkBranchWalk.eq_1]
      have := ih body (show exprSize body < exprSize (.Let [] body) from by
        simp only [exprSize, exprSizeBinds]; omega) Γ
      simp only [maxUidExpr, maxUidExprBinds]; omega
    | cons hd rest =>
      rcases hd with ⟨x, rhs, er⟩
      rw [sinkBranchWalk.eq_2]
      have hr := ih rhs (show exprSize rhs < exprSize (.Let ((x, rhs, er) :: rest) body) from by
        simp only [exprSize, exprSizeBinds]; omega) Γ
      have hb := ih (.Let rest body)
        (show exprSize (.Let rest body) < exprSize (.Let ((x, rhs, er) :: rest) body) from by
          simp only [exprSize, exprSizeBinds]; have := exprSize_pos rhs; omega)
        ((x, sinkBranchWalk Γ rhs) :: Γ)
      have hbind := sinkLetBinding_maxUid_le Γ x (sinkBranchWalk Γ rhs) er
        (sinkBranchWalk ((x, sinkBranchWalk Γ rhs) :: Γ) (.Let rest body))
      simp only [maxUidExpr, maxUidExprBinds] at hr hb hbind ⊢
      omega

omit sv in
private theorem freshInList_map (f : Expr → Expr) (avoid : List VarId) (es : List Expr)
    (hf : ∀ e ∈ es, freshIn avoid e = true → freshIn avoid (f e) = true) :
    freshInList avoid es = true →
    freshInList avoid (es.map f) = true := by
  induction es with
  | nil => simp [freshInList]
  | cons x xs ih =>
    intro h
    simp only [freshInList, Bool.and_eq_true, List.map_cons] at h ⊢
    exact ⟨hf x (.head _) h.1, ih (fun e he => hf e (.tail _ he)) h.2⟩

theorem sinkBranchWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      EnvDistinct env →
      freshIn env e = true →
      freshIn env (sinkBranchWalk Γ e) = true := by
  intro e
  refine WellFounded.induction (measure exprSize).wf (C := fun e =>
    ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      EnvDistinct env → freshIn env e = true → freshIn env (sinkBranchWalk Γ e) = true) e ?_
  intro e ih Γ env hd hfb
  cases e with
  | Var _ | Lit _ | Builtin _ | Error =>
    simpa [sinkBranchWalk] using hfb
  | Lam b body =>
    rw [sinkBranchWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hfb ⊢
    exact ⟨hfb.1, ih body (show exprSize body < exprSize (.Lam b body) from by simp only [exprSize]; omega)
      (Γ.filter fun entry => !(entry.1 == b)) (b :: env) (hd.cons hfb.1) hfb.2⟩
  | Fix b body =>
    rw [sinkBranchWalk.eq_4]
    simp only [freshIn, Bool.and_eq_true] at hfb ⊢
    exact ⟨hfb.1, ih body (show exprSize body < exprSize (.Fix b body) from by simp only [exprSize]; omega)
      (Γ.filter fun entry => !(entry.1 == b)) (b :: env) (hd.cons hfb.1) hfb.2⟩
  | App f a =>
    rw [sinkBranchWalk.eq_5]
    simp only [freshIn, Bool.and_eq_true] at hfb ⊢
    exact ⟨ih f (show exprSize f < exprSize (.App f a) from by simp only [exprSize]; omega) Γ env hd hfb.1,
      ih a (show exprSize a < exprSize (.App f a) from by simp only [exprSize]; omega) Γ env hd hfb.2⟩
  | Force b =>
    rw [sinkBranchWalk.eq_6]
    simp only [freshIn] at hfb ⊢
    exact ih b (show exprSize b < exprSize (.Force b) from by simp only [exprSize]; omega) Γ env hd hfb
  | Delay b =>
    rw [sinkBranchWalk.eq_7]
    simp only [freshIn] at hfb ⊢
    exact ih b (show exprSize b < exprSize (.Delay b) from by simp only [exprSize]; omega) Γ env hd hfb
  | Constr tag fields =>
    rw [sinkBranchWalk.eq_8, map_attach_eq]
    simp only [freshIn] at hfb ⊢
    exact freshInList_map (sinkBranchWalk Γ) env fields
      (fun f hf hff => ih f (show exprSize f < exprSize (.Constr tag fields) from by
        have := exprSize_lt_of_mem hf; simp only [exprSize]; omega) Γ env hd hff) hfb
  | Case scrut alts =>
    rw [sinkBranchWalk.eq_9, map_attach_eq]
    simp only [freshIn, Bool.and_eq_true] at hfb ⊢
    refine ⟨ih scrut (show exprSize scrut < exprSize (.Case scrut alts) from by
      simp only [exprSize]; omega) Γ env hd hfb.1, ?_⟩
    exact freshInList_map (sinkBranchWalk Γ) env alts
      (fun a ha hfa => ih a (show exprSize a < exprSize (.Case scrut alts) from by
        have := exprSize_lt_of_mem ha; simp only [exprSize]; omega) Γ env hd hfa) hfb.2
  | Let bs body =>
    cases bs with
    | nil =>
      rw [sinkBranchWalk.eq_1]
      rw [freshIn_let_nil] at hfb
      exact ih body (show exprSize body < exprSize (.Let [] body) from by
        simp only [exprSize, exprSizeBinds]; omega) Γ env hd hfb
    | cons head rest =>
      rcases head with ⟨x, rhs, er⟩
      rw [sinkBranchWalk.eq_2]
      rw [freshIn_let_cons, freshIn_let_single] at hfb
      simp only [Bool.and_eq_true] at hfb
      obtain ⟨⟨hfr, hx⟩, hfb'⟩ := hfb
      let rhs' := sinkBranchWalk Γ rhs
      let body' := sinkBranchWalk ((x, rhs') :: Γ) (.Let rest body)
      have hfr' : freshIn env rhs' = true :=
        ih rhs (show exprSize rhs < exprSize (.Let ((x, rhs, er) :: rest) body) from by
          simp only [exprSize, exprSizeBinds]; omega) Γ env hd hfr
      have hfb'' : freshIn (x :: env) body' = true :=
        ih (.Let rest body) (show exprSize (.Let rest body) < exprSize (.Let ((x, rhs, er) :: rest) body) from by
          simp only [exprSize, exprSizeBinds]; have := exprSize_pos rhs; omega)
          ((x, rhs') :: Γ) (x :: env) (hd.cons hx) hfb'
      unfold sinkLetBinding
      split
      · cases hs : trySinkOne Γ x rhs' er body' with
        | some res =>
          rw [Option.getD_some]
          exact trySinkOne_fresh body' Γ x rhs' er res env hd hfr' hx hfb'' hs
        | none =>
          rw [Option.getD_none, prependLet_freshIn, freshIn_let_single]
          simp only [Bool.and_eq_true]
          exact ⟨⟨hfr', hx⟩, hfb''⟩
      · rw [prependLet_freshIn, freshIn_let_single]
        simp only [Bool.and_eq_true]
        exact ⟨⟨hfr', hx⟩, hfb''⟩

omit sv in
private theorem filter_neq_eq_of_unbound {Γ : List (VarId × Expr)} {env : List VarId} {b : VarId}
    (hk : KeysBound Γ env) (hb : (envLookupT env b).isNone = true) :
    (Γ.filter fun entry => !(entry.1 == b)) = Γ := by
  have h1 : (Γ.filter fun entry => ![b].contains entry.1) = Γ :=
    filter_keysBound_list hk (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact hb)
  have heq : (fun entry : VarId × Expr => !(entry.1 == b)) =
      (fun entry : VarId × Expr => ![b].contains entry.1) := by
    funext entry
    simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  rw [heq]; exact h1

omit sv in
private theorem listRel_map {α : Type _} (R : α → α → Prop) (f : α → α) (xs : List α)
    (h : ∀ x ∈ xs, R x (f x)) :
    ListRel R xs (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    simp only [List.map_cons]
    exact ⟨h x (.head _), ih (fun y hy => h y (.tail _ hy))⟩

theorem sinkLetBinding_factRel (base : Nat) {Γ : List (VarId × Expr)} {x : VarId}
    {rhs : Expr} {er : Bool} {body : Expr} (hmax : maxUidExpr body < base) :
    FactRel (GenSafe base) PF Γ (.Let [(x, rhs, er)] body) (sinkLetBinding Γ x rhs er body) := by
  unfold sinkLetBinding
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
    have htotal : TotalIn Γ rhs := by
      rcases hcond.2 with hp | ⟨ht, _⟩
      · exact totalIn_of_isPure hp
      · exact totalIn_of_totalWithFacts ht
    cases hs : trySinkOne Γ x rhs er body with
    | some res =>
      rw [Option.getD_some]
      exact trySinkOne_factRel base body Γ x rhs er res hmax htotal hs
    | none =>
      rw [Option.getD_none]
      exact FactRel.of_lowerEq (fun env => prependLet_lowerTotalExpr env x rhs er body)
  · exact FactRel.of_lowerEq (fun env => prependLet_lowerTotalExpr env x rhs er body)

theorem sinkBranchWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (sinkBranchWalk Γ e) := by
  intro e
  refine WellFounded.induction (measure exprSize).wf (C := fun e =>
    ∀ (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (sinkBranchWalk Γ e)) e ?_
  intro e ih Γ hmax
  cases e with
  | Var _ | Lit _ | Builtin _ | Error =>
    simp only [sinkBranchWalk]
    exact FactRel.refl _ _ _ _
  | Lam b body =>
    rw [sinkBranchWalk.eq_3]
    simp only [maxUidExpr] at hmax
    intro env t hG hd hfresh hk hsc hlow
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    let Γ' := Γ.filter fun entry => !(entry.1 == b)
    let rhsB := sinkBranchWalk Γ' body
    have hfilt : Γ' = Γ := filter_neq_eq_of_unbound hk hfresh'.1
    have h_ih : FactRel (GenSafe base) PF Γ' body rhsB :=
      ih body (show exprSize body < exprSize (.Lam b body) from by simp only [exprSize]; omega) Γ' (by omega)
    have h_ih' : FactRel (GenSafe base) PF Γ body rhsB := by
      simpa only [hfilt] using h_ih
    exact (h_ih'.lam (.inl (by omega))) env t hG hd hfresh hk hsc hlow
  | Fix f body =>
    rw [sinkBranchWalk.eq_4]
    cases body with
    | Lam x inner =>
      rw [sinkBranchWalk.eq_3]
      simp only [maxUidExpr] at hmax
      intro env t hG hd hfresh hk hsc hlow
      have hfresh' := hfresh
      simp only [freshIn, Bool.and_eq_true] at hfresh'
      have hx_env : (envLookupT env x).isNone = true := isNone_of_cons_isNone' hfresh'.2.1
      let Γ₁ := Γ.filter fun entry => !(entry.1 == f)
      let Γ₂ := Γ₁.filter fun entry => !(entry.1 == x)
      let rhsI := sinkBranchWalk Γ₂ inner
      have hfilt₁ : Γ₁ = Γ := filter_neq_eq_of_unbound hk hfresh'.1
      have hfilt₂ : Γ₂ = Γ := by
        dsimp only [Γ₂]; rw [hfilt₁]; exact filter_neq_eq_of_unbound hk hx_env
      have h_ih : FactRel (GenSafe base) PF Γ₂ inner rhsI :=
        ih inner (show exprSize inner < exprSize (.Fix f (.Lam x inner)) from by
          simp only [exprSize]; omega) Γ₂ (by omega)
      have h_ih' : FactRel (GenSafe base) PF Γ inner rhsI := by
        simpa only [hfilt₂] using h_ih
      exact (h_ih'.fix_lam (.inl (by omega)) (.inl (by omega))
        (fun y hy => .inr (by rw [hy]; simp))) env t hG hd hfresh hk hsc hlow
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | App f a =>
    rw [sinkBranchWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (ih f (show exprSize f < exprSize (.App f a) from by simp only [exprSize]; omega) Γ (by omega)).app
      (ih a (show exprSize a < exprSize (.App f a) from by simp only [exprSize]; omega) Γ (by omega))
  | Force b =>
    rw [sinkBranchWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (ih b (show exprSize b < exprSize (.Force b) from by simp only [exprSize]; omega) Γ (by omega)).force
  | Delay b =>
    rw [sinkBranchWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact (ih b (show exprSize b < exprSize (.Delay b) from by simp only [exprSize]; omega) Γ (by omega)).delay
  | Constr tag fields =>
    rw [sinkBranchWalk.eq_8, map_attach_eq]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_map (FactRel (GenSafe base) PF Γ) (sinkBranchWalk Γ) fields
      (fun f hf => ih f (show exprSize f < exprSize (.Constr tag fields) from by
        have := exprSize_lt_of_mem hf; simp only [exprSize]; omega) Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hf; omega)))
  | Case scrut alts =>
    rw [sinkBranchWalk.eq_9, map_attach_eq]
    simp only [maxUidExpr] at hmax
    exact FactRel.case
      (ih scrut (show exprSize scrut < exprSize (.Case scrut alts) from by
        simp only [exprSize]; omega) Γ (by omega))
      (listRel_map (FactRel (GenSafe base) PF Γ) (sinkBranchWalk Γ) alts
        (fun a ha => ih a (show exprSize a < exprSize (.Case scrut alts) from by
          have := exprSize_lt_of_mem ha; simp only [exprSize]; omega) Γ
          (by have := maxUidExpr_le_maxUidExprList_of_mem ha; omega)))
  | Let bs body =>
    cases bs with
    | nil =>
      rw [sinkBranchWalk.eq_1]
      simp only [maxUidExpr, maxUidExprBinds] at hmax
      exact (ih body (show exprSize body < exprSize (.Let [] body) from by
        simp only [exprSize, exprSizeBinds]; omega) Γ (by omega)).congr_left
        (fun env => lowerTotalExpr_let_nil env body)
        (fun avoid => freshIn_let_nil avoid body)
    | cons head rest =>
      rcases head with ⟨x, rhs, er⟩
      rw [sinkBranchWalk.eq_2]
      simp only [maxUidExpr, maxUidExprBinds] at hmax
      let rhs' := sinkBranchWalk Γ rhs
      let body' := sinkBranchWalk ((x, rhs') :: Γ) (.Let rest body)
      have h_rhs : FactRel (GenSafe base) PF Γ rhs rhs' :=
        ih rhs (show exprSize rhs < exprSize (.Let ((x, rhs, er) :: rest) body) from by
          simp only [exprSize, exprSizeBinds]; omega) Γ (by omega)
      have h_rest : FactRel (GenSafe base) PF ((x, rhs') :: Γ) (.Let rest body) body' :=
        ih (.Let rest body) (show exprSize (.Let rest body) < exprSize (.Let ((x, rhs, er) :: rest) body) from by
          simp only [exprSize, exprSizeBinds]; have := exprSize_pos rhs; omega)
          ((x, rhs') :: Γ) (by simp only [maxUidExpr]; omega)
      have h_walk : FactRel (GenSafe base) PF Γ (.Let ((x, rhs, er) :: rest) body)
          (.Let [(x, rhs', er)] body') :=
        (FactRel.let_single rhs' (.inl (by omega)) (.inr rfl) h_rhs h_rest
          (fun env _ _ _ hd hf hp => ⟨hp, sinkBranchWalk_fresh rhs Γ env hd hf⟩)).congr_left
          (fun env => lowerTotalExpr_let_cons env (x, rhs, er) rest body)
          (fun avoid => freshIn_let_cons avoid (x, rhs, er) rest body)
      have hb_max : maxUidExpr body' < base :=
        Nat.lt_of_le_of_lt (maxUidExpr_sinkBranchWalk_le (.Let rest body) ((x, rhs') :: Γ))
          (by simp only [maxUidExpr]; omega)
      have h_sink : FactRel (GenSafe base) PF Γ (.Let [(x, rhs', er)] body')
          (sinkLetBinding Γ x rhs' er body') :=
        sinkLetBinding_factRel base hb_max
      intro env t hG hd hfresh hk hsc hlow
      obtain ⟨t1, ht1, hr1⟩ := h_walk env t hG hd hfresh hk hsc hlow
      have hfresh_mid : freshIn env (.Let [(x, rhs', er)] body') = true := by
        rw [freshIn_let_cons, freshIn_let_single] at hfresh
        simp only [Bool.and_eq_true] at hfresh
        rw [freshIn_let_single]
        simp only [Bool.and_eq_true]
        refine ⟨⟨sinkBranchWalk_fresh rhs Γ env hd hfresh.1.1, hfresh.1.2⟩, ?_⟩
        exact sinkBranchWalk_fresh (.Let rest body) ((x, rhs') :: Γ) (x :: env)
          (hd.cons hfresh.1.2) hfresh.2
      obtain ⟨t2, ht2, hr2⟩ := h_sink env t1 hG hd hfresh_mid hk hsc ht1
      exact ⟨t2, ht2, hr1.trans hr2⟩

end Moist.Verified.BranchSinking

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts
open Moist.Verified.BranchSinking

/-- Pass 15 (`sinkBranchLets`) preserves contextual refinement. -/
theorem sinkBranchLets_refines (e : Expr) :
    MIRCtxRefines e (sinkBranchLets e) := by
  unfold sinkBranchLets
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (sinkBranchWalk_factRel (maxUidExpr (uniqueOptimizationBinders e) + 1) _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
