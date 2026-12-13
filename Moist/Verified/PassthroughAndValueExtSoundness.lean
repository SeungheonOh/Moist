import Lean
import Moist.MIR.Optimize.Advanced.PassthroughAndValueExt
import Moist.Verified.ValueAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Passthrough & Extended Value Algebra (`simplifyPassthroughValueExt`)

Proves `Moist.Verified.PassthroughAndValueExt.simplifyPassthroughValueExt_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyPassthroughValueExt e)`
for every `SemVariant` (`C` and `E`):

1. `Moist.Plutus.Value` self-union identity: `unionValue entries entries = scaleValue 2 entries`
   for any `WellFormedEntries entries`, matching both success and `quantityOk` overflow failure.
2. `FactRel` soundness for all 4 rewrite rules:
   - Rule 1 (`unionSelf_factRel`): `UnionValue x y ⟶ ScaleValue 2 x` (`x == y`, `knownWellFormedValue`).
   - Rule 2 (`chooseList_unforced_equal_factRel`): unforced equal-arms `ChooseList`.
   - Rule 3 (`chooseData_unforced_equal_factRel`): unforced equal-arms `ChooseData`.
   - Rule 4 (`force_trace_delay_factRel`): `Force (Trace msg (Delay body)) ⟶ Trace msg body`
     for pure, trace-free `body` (preserving `msg` errors, divergence, and traces).
3. Freshness preservation (`passthroughValueWalk_fresh`), `FactRel` for
   `passthroughValueWalk` (clearing shadowed binders via `envCleared`), and top-level
   `simplifyPassthroughValueExt_refines`.
-/

namespace Moist.Verified.ShapeFacts.PassthroughAndValueExt

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.PassthroughAndValueExt
open Moist.MIR.Advanced (resolveHead exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownData)
open Moist.MIR.Advanced.ValueAlgebra (knownWellFormedValue)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (DataValue knownData_sound ret_builtin_final ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.ValueAlgebra
  (WellFormedEntries wellFormedEntries_parts knownWellFormedValue_sound)

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

private theorem obsRefines_of_errors {s₁ s₂ : State}
    (h₁ : Reaches s₁ .error) (h₂ : Reaches s₂ .error) : ObsRefines s₁ s₂ :=
  obsRefines_of_reaches h₁ h₂ (obsRefines_refl .error)

omit sv in
private theorem lowerTotalExpr_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Builtin b) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Builtin b) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, t₁, htb, ht₁, rfl⟩ := lowerTotalExpr_app_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

omit sv in
private theorem beq_chooseList {x : Expr} (h : (x == Expr.Force (.Force (.Builtin .ChooseList))) = true) :
    x = .Force (.Force (.Builtin .ChooseList)) := by
  cases x with
  | Force e =>
    cases e with
    | Force e' =>
      cases e' with
      | Builtin b =>
        have : (b == BuiltinFun.ChooseList) = true := h
        cases b <;> first | rfl | cases this
      | _ => cases h
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_chooseData {x : Expr} (h : (x == Expr.Force (.Builtin .ChooseData)) = true) :
    x = .Force (.Builtin .ChooseData) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.ChooseData) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_trace {x : Expr} (h : (x == Expr.Force (.Builtin .Trace)) = true) :
    x = .Force (.Builtin .Trace) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.Trace) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

/-! ## `Moist.Plutus.Value` self-union identity -/

section ValueSelfUnion

open Moist.Plutus (ByteString)
open Moist.Plutus.Value

omit sv in
private theorem byteString_beq_refl (a : ByteString) : (a == a) = true := by
  cases a; rename_i x; change (x == x) = true; exact beq_self_eq_true x

omit sv in
private theorem mergeWith_self_of_mapM {α : Type}
    (combine : α → α → Option (Option α))
    (step : α → Option α) :
    ∀ (xs : List (ByteString × α)),
      (∀ p ∈ xs, combine p.2 p.2 = (step p.2).map some) →
      mergeWith combine xs xs =
        xs.mapM (fun (k, v) => (step v).map (fun v' => (k, v')))
  | [], _ => by simp [mergeWith]
  | (k, v) :: rest, h => by
    rw [mergeWith]
    have hk : (k == k) = true := byteString_beq_refl k
    have hv := h (k, v) (.head _)
    have hrest := mergeWith_self_of_mapM combine step rest (fun p hp => h p (.tail _ hp))
    simp only [hk, ↓reduceIte, hv, bind]
    rw [List.mapM_cons]
    cases hsv : step v with
    | none => simp
    | some v' =>
      simp only [Option.map_some, Option.bind_some, hrest]
      cases hm : rest.mapM (fun (k, v) => (step v).map (fun v' => (k, v'))) with
      | none => simp
      | some rest' => simp

omit sv in
private theorem mapM_option_congr {α β : Type} {f g : α → Option β} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x (.head _),
      mapM_option_congr xs (fun y hy => h y (.tail _ hy))]

omit sv in
private theorem mapM_nonempty_cons {α β : Type} {f : α → Option β}
    {x : α} {xs : List α} {ys : List β}
    (h : (x :: xs).mapM f = some ys) : (!ys.isEmpty) = true := by
  rw [List.mapM_cons] at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

omit sv in
theorem unionValue_self_eq_scaleValue_two {entries : Entries}
    (hwf : WellFormedEntries entries) :
    unionValue entries entries = scaleValue 2 entries := by
  unfold unionValue scaleValue
  rw [if_neg (by decide : ¬(((2 : Int) == 0) = true))]
  cases entries with
  | nil => simp [totalSize]
  | cons hd tl =>
    obtain ⟨cur₀, inner₀⟩ := hd
    obtain ⟨_, hall⟩ := wellFormedEntries_parts hwf
    have hall₀ := (List.all_eq_true.mp hall) (cur₀, inner₀) (.head _)
    simp only [Bool.and_eq_true] at hall₀
    have hne₀ : (!inner₀.isEmpty) = true := hall₀.1.2
    have hpos₀ : 0 < inner₀.length := by
      cases h : inner₀ with
      | nil => simp [h] at hne₀
      | cons _ _ => simp
    have hfold : ∀ (xs : Entries) (init : Nat),
        init ≤ xs.foldl (fun acc e => acc + e.2.length) init := by
      intro xs
      induction xs with
      | nil => intro init; exact Nat.le_refl _
      | cons x rest ih =>
        intro init
        simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_add_right _ _) (ih _)
    have hts : totalSize ((cur₀, inner₀) :: tl) ≠ 0 := by
      unfold totalSize
      simp only [List.foldl_cons, Nat.zero_add]
      have := hfold tl inner₀.length
      omega
    have htsb : (totalSize ((cur₀, inner₀) :: tl) == 0) = false := by
      simp [hts]
    rw [if_neg (by simp [hts]), if_neg (by simp [hts])]
    let stepInner : Int → Option Int := fun amt =>
      if quantityOk (2 * amt) then some (2 * amt) else none
    let combineInner : Int → Int → Option (Option Int) := fun x y =>
      let z := x + y
      if !quantityOk z then none else if z == 0 then some none else some (some z)
    let stepOuter : List (ByteString × Int) → Option (List (ByteString × Int)) := fun inner =>
      inner.mapM (fun (token, amount) =>
        if quantityOk (2 * amount) then some (token, 2 * amount) else none)
    let combineOuter : List (ByteString × Int) → List (ByteString × Int) →
        Option (Option (List (ByteString × Int))) := fun innerA innerB => do
      let inner ← mergeWith combineInner innerA innerB
      if inner.isEmpty then some none else some (some inner)
    change mergeWith combineOuter ((cur₀, inner₀) :: tl) ((cur₀, inner₀) :: tl) = _
    rw [mergeWith_self_of_mapM combineOuter stepOuter]
    · apply mapM_option_congr
      intro ⟨cur, inner⟩ _
      dsimp only [stepOuter]
      cases inner.mapM (fun (token, amount) =>
          if quantityOk (2 * amount) then some (token, 2 * amount) else none) <;> rfl
    · intro ⟨cur, inner⟩ hmem
      have hpred := (List.all_eq_true.mp hall) (cur, inner) hmem
      simp only [Bool.and_eq_true, innerOk] at hpred
      have hne_inner : (!inner.isEmpty) = true := hpred.1.2
      have hall_inner := List.all_eq_true.mp hpred.2.2
      have hmerge : mergeWith combineInner inner inner = stepOuter inner := by
        rw [mergeWith_self_of_mapM combineInner stepInner inner]
        · apply mapM_option_congr
          intro ⟨tok, amt⟩ _
          dsimp only [stepInner]
          split <;> rfl
        · intro ⟨tok, amt⟩ hmemI
          have hp := hall_inner (tok, amt) hmemI
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
          have hnz : 2 * amt ≠ 0 := by omega
          have hsum : amt + amt = 2 * amt := by omega
          dsimp only [combineInner, stepInner]
          rw [hsum]
          by_cases hq : quantityOk (2 * amt) = true
          · simp [hq, hnz]
          · simp [hq]
      dsimp only [combineOuter]
      rw [hmerge]
      cases hst : stepOuter inner with
      | none => simp [bind]
      | some inner' =>
        have hne' : (!inner'.isEmpty) = true := by
          cases inner with
          | nil => simp at hne_inner
          | cons hdI tlI => exact mapM_nonempty_cons hst
        have hne_nil : inner' ≠ [] := by intro h; subst h; simp at hne'
        simp [bind, hne_nil]

end ValueSelfUnion

theorem eval_unionValue_self_eq_scaleValue_two {entries : Moist.Plutus.Value.Entries}
    (hwf : WellFormedEntries entries) :
    evalBuiltin .UnionValue [.VCon (.Value entries), .VCon (.Value entries)] =
      evalBuiltin .ScaleValue [.VCon (.Value entries), .VCon (.Integer 2)] := by
  rw [show [CekValue.VCon (.Value entries), .VCon (.Value entries)] =
      [Const.Value entries, .Value entries].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rw [show [CekValue.VCon (.Value entries), .VCon (.Integer 2)] =
      [Const.Value entries, .Integer 2].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [unionValue_self_eq_scaleValue_two hwf]

/-! ## Rule 1: `UnionValue (.Var x) (.Var y) ⟶ ScaleValue 2 (.Var x)` -/

theorem unionSelf_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x y : VarId} (hxy : (x == y) = true) (hwf : knownWellFormedValue 64 Γ (.Var x) = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .UnionValue) (.Var x)) (.Var y))
      (.App (.App (.Builtin .ScaleValue) (.Lit (.Integer 2, .AtomicType .TypeInteger))) (.Var x)) := by
  intro env t hG hd hfresh _ _ hlow
  have hfx : freshIn env (.Var x) = true := by simp [freshIn]
  obtain ⟨tx, ty, htx, hty, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some htx
  rw [lowerTotalExpr_var, ← envLookupT_congr hxy, hi] at hty; cases hty
  refine ⟨.Apply (.Apply (.Builtin .ScaleValue)
      (.Constant (.Integer 2, .AtomicType .TypeInteger))) (.Var (i + 1)), ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htx]
  · intro ρ π henv hlen hπ hF
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
      (by have := envLookupT_bound env x i hi; omega)
    have hhalt : Halts ρ (.Var (i + 1)) w := halts_var_of_lookup hw
    obtain ⟨entries, rfl, hwfE⟩ := knownWellFormedValue_sound PF_hP 64 Γ (.Var x) hwf hF hd hfx htx hhalt
    have hLpre : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .UnionValue) (.Var (i + 1))) (.Var (i + 1))))
        (.ret (.funV (.VBuiltin .UnionValue [.VCon (.Value entries)] (.one .argV)) :: π)
          (.VCon (.Value entries))) :=
      reaches_trans (reaches_of_steps 4 rfl)
        (reaches_trans (halts_on_stack hhalt _)
          (reaches_trans (ret_builtin_partial_arg rfl rfl) (halts_on_stack hhalt _)))
    have hRpre : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ScaleValue)
          (.Constant (.Integer 2, .AtomicType .TypeInteger))) (.Var (i + 1))))
        (.ret (.funV (.VBuiltin .ScaleValue [.VCon (.Integer 2)] (.one .argV)) :: π)
          (.VCon (.Value entries))) :=
      reaches_trans (reaches_of_steps 4 rfl)
        (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
          (reaches_trans (ret_builtin_partial_arg rfl rfl) (halts_on_stack hhalt _)))
    cases hev : evalBuiltin .ScaleValue [.VCon (.Value entries), .VCon (.Integer 2)] with
    | none =>
      have hevU : evalBuiltin .UnionValue [.VCon (.Value entries), .VCon (.Value entries)] = none := by
        rw [eval_unionValue_self_eq_scaleValue_two hwfE, hev]
      exact obsRefines_of_errors
        (reaches_trans hLpre ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hevU]⟩)
        (reaches_trans hRpre ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩)
    | some v' =>
      have hevU : evalBuiltin .UnionValue [.VCon (.Value entries), .VCon (.Value entries)] = some v' := by
        rw [eval_unionValue_self_eq_scaleValue_two hwfE, hev]
      exact obsRefines_of_reaches
        (reaches_trans hLpre (ret_builtin_final rfl rfl hevU))
        (reaches_trans hRpre (ret_builtin_final rfl rfl hev))
        (obsRefines_refl _)

/-! ## Rule 2: Unforced equal-arms `ChooseList` -/

theorem chooseList_unforced_equal_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel xs a b : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Force (.Builtin .ChooseList)))
    (hpa : isPure a = true)
    (halpha : alphaEq a b = true)
    (hlist : Moist.MIR.Advanced.ByteListAlgebra.knownList 64 Γ xs = true)
    (htotal : totalWithFacts 64 Γ xs = true) :
    FactRel G PF Γ (.App (.App (.App sel xs) a) b) a := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfxs : freshIn env xs = true := hfresh.1.1.2
  obtain ⟨t1, tb, ht1, htb, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, ta, ht2, hta, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, txs, htsel, htxs, rfl⟩ := lowerTotalExpr_app_some ht2
  have hteq : tb = ta := by
    rw [← MIR.alphaEq_lowerTotalExpr_eq halpha env, hta] at htb; cases htb; rfl
  refine ⟨ta, hta, ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  obtain ⟨vxs, hvxs⟩ := totalWithFacts_sound PF_hP 64 Γ xs htotal hF hd hfxs hws htxs
  have hkl := ByteListAlgebra.knownList_sound PF_hP 64 Γ xs hlist hF hd hfxs htxs hvxs
  obtain ⟨va, hva⟩ := Purity.isPure_halts (expandFix a) ta env ρ
    (Purity.isPure_expandFix a hpa) hta hws
  cases vxs with
  | VCon c =>
    cases c with
    | ConstList ty l =>
      have hsrc : Reaches
          (.compute π ρ (.Apply (.Apply (.Apply tsel txs) ta) tb)) (.ret π va) := by
        rw [hteq]
        refine reaches_trans (reaches_of_steps 3 rfl) ?_
        refine reaches_trans (halts_on_stack hsel_halts _) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (halts_on_stack hvxs _) ?_
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hva _) ?_
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hva _) ?_
        refine ⟨1, ?_⟩
        cases l <;> rfl
      exact obsRefines_of_reaches hsrc (halts_on_stack hva π) (obsRefines_refl _)
    | _ => simp [Moist.Verified.ListShape.ListValue] at hkl
  | _ => simp [Moist.Verified.ListShape.ListValue] at hkl

/-! ## Rule 3: Unforced equal-arms `ChooseData` -/

theorem chooseData_unforced_equal_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel d c m l i b : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .ChooseData))
    (hpc : isPure c = true)
    (hm : alphaEq c m = true) (hl : alphaEq c l = true)
    (hi : alphaEq c i = true) (hb : alphaEq c b = true)
    (hdata : knownData 64 Γ d = true)
    (htotal : totalWithFacts 64 Γ d = true) :
    FactRel G PF Γ (.App (.App (.App (.App (.App (.App sel d) c) m) l) i) b) c := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfd : freshIn env d = true := hfresh.1.1.1.1.1.2
  obtain ⟨t1, tb, ht1, htb, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, ti, ht2, hti, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tl, ht3, htl, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tm', ht4, htm, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, tc, ht5, htc, rfl⟩ := lowerTotalExpr_app_some ht4
  obtain ⟨tsel, td, htsel, htd, rfl⟩ := lowerTotalExpr_app_some ht5
  have hm_eq : tm' = tc := by rw [← MIR.alphaEq_lowerTotalExpr_eq hm env, htc] at htm; cases htm; rfl
  have hl_eq : tl = tc := by rw [← MIR.alphaEq_lowerTotalExpr_eq hl env, htc] at htl; cases htl; rfl
  have hi_eq : ti = tc := by rw [← MIR.alphaEq_lowerTotalExpr_eq hi env, htc] at hti; cases hti; rfl
  have hb_eq : tb = tc := by rw [← MIR.alphaEq_lowerTotalExpr_eq hb env, htc] at htb; cases htb; rfl
  refine ⟨tc, htc, ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  obtain ⟨vd, hvd⟩ := totalWithFacts_sound PF_hP 64 Γ d htotal hF hd hfd hws htd
  obtain ⟨dat, rfl⟩ := knownData_sound PF_hP 64 Γ d hdata hF hd hfd htd hvd
  obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ
    (Purity.isPure_expandFix c hpc) htc hws
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel td) tc) tm') tl) ti) tb))
      (.ret π vc) := by
    rw [hm_eq, hl_eq, hi_eq, hb_eq]
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack hvd _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvc _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvc _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvc _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvc _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvc _) ?_
    refine ⟨1, ?_⟩
    cases dat <;> rfl
  exact obsRefines_of_reaches hsrc (halts_on_stack hvc π) (obsRefines_refl _)

/-! ## Rule 4: `Force (.App (.App sel msg) (.Delay body)) ⟶ .App (.App sel msg) body` -/

private theorem evalBuiltin_trace_nonstring (vbody vmsg : CekValue)
    (hnot : ∀ s, vmsg ≠ .VCon (.String s)) :
    evalBuiltin .Trace [vbody, vmsg] = none := by
  have hp : evalBuiltinPassThrough .Trace [vbody, vmsg] = none := by
    cases vmsg with
    | VCon c => cases c <;> first | exact absurd rfl (hnot _) | rfl
    | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ => rfl
  unfold evalBuiltin
  rw [hp]
  cases extractConsts [vbody, vmsg] with
  | none => rfl
  | some cs =>
    have hct : evalBuiltinConst .Trace cs = none := by
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> rfl
    simp [hct]

theorem force_trace_delay_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel msg body : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .Trace))
    (hpure : isPure body = true) :
    FactRel G PF Γ
      (.Force (.App (.App sel msg) (.Delay body)))
      (.App (.App sel msg) body) := by
  intro env t hG hd _ _ _ hlow
  obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨t2, tdel, ht2, htdel, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, tmsg, htsel, htmsg, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨tbody, htbody, rfl⟩ := lowerTotalExpr_delay_some htdel
  refine ⟨.Apply (.Apply tsel tmsg) tbody,
    by simp [MIR.lowerTotalExpr_app, htsel, htmsg, htbody], ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  have hLhead : Reaches
      (.compute π ρ (.Force (.Apply (.Apply tsel tmsg) (.Delay tbody))))
      (.compute (.funV (.VBuiltin .Trace [] (.more .argV (.one .argV))) ::
        .arg (.Delay tbody) ρ :: .force :: π) ρ tmsg) := by
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    exact reaches_of_steps 1 rfl
  have hRhead : Reaches
      (.compute π ρ (.Apply (.Apply tsel tmsg) tbody))
      (.compute (.funV (.VBuiltin .Trace [] (.more .argV (.one .argV))) ::
        .arg tbody ρ :: π) ρ tmsg) := by
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    exact reaches_of_steps 1 rfl
  refine obsRefines_of_reaches hLhead hRhead ?_
  refine obsRefines_of_continuation ?_
  intro vmsg _
  obtain ⟨vbody, hbody⟩ := Purity.isPure_halts (expandFix body) tbody env ρ
    (Purity.isPure_expandFix body hpure) htbody hws
  have hLmid : Reaches
      (.ret (.funV (.VBuiltin .Trace [] (.more .argV (.one .argV))) ::
        .arg (.Delay tbody) ρ :: .force :: π) vmsg)
      (.ret (.funV (.VBuiltin .Trace [vmsg] (.one .argV)) :: .force :: π) (.VDelay tbody ρ)) :=
    reaches_trans (ret_builtin_partial_arg rfl rfl) (reaches_of_steps 1 rfl)
  have hRmid : Reaches
      (.ret (.funV (.VBuiltin .Trace [] (.more .argV (.one .argV))) ::
        .arg tbody ρ :: π) vmsg)
      (.ret (.funV (.VBuiltin .Trace [vmsg] (.one .argV)) :: π) vbody) :=
    reaches_trans (ret_builtin_partial_arg rfl rfl) (halts_on_stack hbody _)
  by_cases hstr : ∃ s, vmsg = .VCon (.String s)
  · obtain ⟨s, rfl⟩ := hstr
    have hLfin : Reaches
        (.ret (.funV (.VBuiltin .Trace [.VCon (.String s)] (.one .argV)) :: .force :: π)
          (.VDelay tbody ρ))
        (.ret π vbody) :=
      reaches_trans (reaches_of_steps 2 rfl) (halts_on_stack hbody π)
    have hRfin : Reaches
        (.ret (.funV (.VBuiltin .Trace [.VCon (.String s)] (.one .argV)) :: π) vbody)
        (.ret π vbody) :=
      ⟨1, rfl⟩
    exact obsRefines_of_reaches
      (reaches_trans hLmid hLfin) (reaches_trans hRmid hRfin) (obsRefines_refl _)
  · have hnt : evalBuiltin .Trace [vbody, vmsg] = none :=
      evalBuiltin_trace_nonstring vbody vmsg (fun s hs => hstr ⟨s, hs⟩)
    have hntL : evalBuiltin .Trace [.VDelay tbody ρ, vmsg] = none :=
      evalBuiltin_trace_nonstring (.VDelay tbody ρ) vmsg (fun s hs => hstr ⟨s, hs⟩)
    exact obsRefines_of_errors
      (reaches_trans hLmid ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hntL]⟩)
      (reaches_trans hRmid ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hnt]⟩)

/-! ## Local rewrite `FactRel` & freshness -/

omit sv in
theorem unionSelfRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (unionSelfRewrite Γ x) = true := by
  unfold unionSelfRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, by simp⟩, hx.2⟩
    · exact hx
  · exact hx

omit sv in
theorem chooseListUnforcedRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (chooseListUnforcedRewrite Γ x) = true := by
  unfold chooseListUnforcedRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
    · exact hx
  · exact hx

omit sv in
theorem chooseDataUnforcedRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (chooseDataUnforcedRewrite Γ x) = true := by
  unfold chooseDataUnforcedRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.1.1.1.2
    · exact hx
  · exact hx

omit sv in
theorem passthroughAppRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (passthroughAppRewrite Γ x) = true :=
  chooseDataUnforcedRewrite_fresh (chooseListUnforcedRewrite_fresh (unionSelfRewrite_fresh hx))

omit sv in
theorem passthroughForceRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (passthroughForceRewrite Γ x) = true := by
  unfold passthroughForceRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, hx.2⟩
    · exact hx
  · exact hx

theorem unionSelfRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (unionSelfRewrite Γ e) := by
  unfold unionSelfRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact unionSelf_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem chooseListUnforcedRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (chooseListUnforcedRewrite Γ e) := by
  unfold chooseListUnforcedRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨hsel, _⟩, hpa⟩, _⟩, halpha⟩, hlist⟩, htotal⟩, _⟩ := hcond
      exact chooseList_unforced_equal_factRel (beq_chooseList hsel) hpa halpha hlist htotal
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem chooseDataUnforcedRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (chooseDataUnforcedRewrite Γ e) := by
  unfold chooseDataUnforcedRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hcond
      obtain ⟨⟨⟨⟨⟨⟨hsel, _⟩, hpc, _, _, _, _⟩, hm, hl, hi, hb⟩, hdata⟩, htotal⟩, _⟩ := hcond
      exact chooseData_unforced_equal_factRel (beq_chooseData hsel) hpc hm hl hi hb hdata htotal
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem passthroughAppRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (passthroughAppRewrite Γ e) := by
  unfold passthroughAppRewrite
  exact ((unionSelfRewrite_factRel Γ e).trans
    (chooseListUnforcedRewrite_factRel Γ _) (fun _ _ hf => unionSelfRewrite_fresh hf)).trans
    (chooseDataUnforcedRewrite_factRel Γ _)
    (fun _ _ hf => chooseListUnforcedRewrite_fresh (unionSelfRewrite_fresh hf))

theorem passthroughForceRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (passthroughForceRewrite Γ e) := by
  unfold passthroughForceRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact force_trace_delay_factRel (beq_trace hcond.1.1) hcond.1.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Walk freshness preservation & `FactRel` soundness -/

omit sv in
theorem passthroughValueBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (passthroughValueWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (passthroughValueWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (passthroughValueBindings Γ bindings).1
          (passthroughValueWalk (passthroughValueBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [passthroughValueBindings]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [passthroughValueBindings]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      passthroughValueBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, passthroughValueWalk Γ r) :: envCleared x Γ) (x :: env) hfrest⟩
termination_by bindings => exprSizeBinds bindings + 1
decreasing_by
  all_goals first
    | (simp only [exprSizeBinds]; omega)
    | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)

omit sv in
theorem passthroughValueWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (passthroughValueWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [passthroughValueWalk]
    have hbinds := passthroughValueBindings_fresh body
      (fun Γ' env' hf' => passthroughValueWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => passthroughValueWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [passthroughValueWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, passthroughValueWalk_fresh b (envCleared x Γ) (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [passthroughValueWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, passthroughValueWalk_fresh b (envCleared x Γ) (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [passthroughValueWalk]
    apply passthroughAppRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨passthroughValueWalk_fresh f Γ env hf.1, passthroughValueWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [passthroughValueWalk]
    apply passthroughForceRewrite_fresh
    simp only [freshIn] at hf ⊢
    exact passthroughValueWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [passthroughValueWalk]
    simp only [freshIn] at hf ⊢
    exact passthroughValueWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [passthroughValueWalk]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact passthroughValueWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [passthroughValueWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨passthroughValueWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact passthroughValueWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [passthroughValueWalk]; exact hf
  | .Lit _, _, _, hf => by rw [passthroughValueWalk]; exact hf
  | .Builtin _, _, _, hf => by rw [passthroughValueWalk]; exact hf
  | .Error, _, _, hf => by rw [passthroughValueWalk]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

theorem passthroughValueBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (passthroughValueWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (passthroughValueWalk Γ b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (passthroughValueBindings Γ bindings).1
            (passthroughValueWalk (passthroughValueBindings Γ bindings).2 body))
  | [], _, Γ => by
    rw [passthroughValueBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [passthroughValueBindings]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ := envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := passthroughValueBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((x, passthroughValueWalk Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (passthroughValueWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, passthroughValueWalk_fresh r Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow
termination_by bindings => exprSizeBinds bindings + 1
decreasing_by
  all_goals first
    | (simp only [exprSizeBinds]; omega)
    | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)

theorem passthroughValueWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (passthroughValueWalk Γ e)
  | .Let bindings body, Γ => by
    rw [passthroughValueWalk]
    have hbinds := passthroughValueBindings_factRel body
      (fun Γ' => passthroughValueWalk_factRel body Γ')
      bindings (fun b _ Γ' => passthroughValueWalk_factRel b.2.1 Γ') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [passthroughValueWalk]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    exact (passthroughValueWalk_factRel b Γ).lam trivial env t hG hd hfresh hk hsc hlow
  | .Fix f b, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    cases b with
    | Lam x inner =>
      rw [passthroughValueWalk, passthroughValueWalk]
      have hfresh' := hfresh
      simp only [freshIn, Bool.and_eq_true] at hfresh'
      have hf_none := find?_none_of_unbound hk hfresh'.1
      have hx_env : (envLookupT env x).isNone = true := by
        have hfx := hfresh'.2.1
        rw [envLookupT_cons] at hfx
        split at hfx
        · cases hfx
        · simpa using hfx
      have hx_none := find?_none_of_unbound hk hx_env
      rw [envCleared_eq_of_find?_none hf_none, envCleared_eq_of_find?_none hx_none]
      exact (passthroughValueWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
        env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [passthroughValueWalk]
    refine ((passthroughValueWalk_factRel f Γ).app (passthroughValueWalk_factRel a Γ)).trans
      (passthroughAppRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨passthroughValueWalk_fresh f Γ env hf.1, passthroughValueWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [passthroughValueWalk]
    refine (passthroughValueWalk_factRel b Γ).force.trans (passthroughForceRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn] at hf ⊢
    exact passthroughValueWalk_fresh b Γ env hf
  | .Delay b, Γ => by
    rw [passthroughValueWalk]
    exact (passthroughValueWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [passthroughValueWalk]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => passthroughValueWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [passthroughValueWalk]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (passthroughValueWalk Γ c) :=
      fun c _ => passthroughValueWalk_factRel c Γ
    exact FactRel.case (passthroughValueWalk_factRel scrut Γ) (listRel_attach_map alts _ ihalts)
  | .Var _, _ => by rw [passthroughValueWalk]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [passthroughValueWalk]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [passthroughValueWalk]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [passthroughValueWalk]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.PassthroughAndValueExt

namespace Moist.Verified.PassthroughAndValueExt

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.PassthroughAndValueExt

/-- Pass `W2-M43` (`simplifyPassthroughValueExt`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyPassthroughValueExt_refines (e : Expr) :
    MIRCtxRefines e (simplifyPassthroughValueExt e) := by
  unfold simplifyPassthroughValueExt
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (passthroughValueWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.PassthroughAndValueExt
