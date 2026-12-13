import Moist.MIR.Optimize.Advanced.IntegerAlgebra
import Moist.Verified.ShapesSoundness.Integers

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Extended Integer Algebra & Comparison Normalization (`integerAlgebra`)

Every rewrite in `integerAlgebra` preserves semantics across all variants (`C` and `E`):
`boundedIntAlg` ensures every involved integer expression returns within `(-2^64, 2^64)`,
guaranteeing that all intermediate and final `CInteger` unlift checks pass under variant `E`.
Non-atomic operands are never reordered or dropped.
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines

/-! ## Variant E integer bounds for intermediates -/

omit sv in
theorem two_pow_129_le_bound : (2 ^ 129 : Nat) ≤ 2 ^ 262143 :=
  Nat.pow_le_pow_right (by decide) (by decide)

omit sv in
theorem cIntegerOk_of_natAbs_lt_129 (sv : SemVariant) (i : Int) (h : i.natAbs < 2 ^ 129) :
    cIntegerOk sv i = true := by
  cases sv
  · rfl
  · have hb := two_pow_129_le_bound
    simp only [cIntegerOk, SemVariant.ensurable, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq]
    unfold maxBoundInteger minBoundInteger
    generalize (2 ^ 262143 : Nat) = B at hb
    generalize (2 ^ 129 : Nat) = C at hb h
    omega

theorem cIntegerOk_neg (x : Int) (hx : x.natAbs < 2 ^ 64) :
    cIntegerOk sv (-x) = true :=
  cIntegerOk_of_natAbs_lt sv (-x) (by simpa [Int.natAbs_neg] using hx)

theorem cIntegerOk_add {x y : Int} (hx : x.natAbs < 2 ^ 64) (hy : y.natAbs < 2 ^ 64) :
    cIntegerOk sv (x + y) = true := by
  apply cIntegerOk_of_natAbs_lt_129
  have hle : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
  have : (2 ^ 64 : Nat) + 2 ^ 64 < 2 ^ 129 := by decide
  omega

theorem cIntegerOk_sub {x y : Int} (hx : x.natAbs < 2 ^ 64) (hy : y.natAbs < 2 ^ 64) :
    cIntegerOk sv (x - y) = true := by
  apply cIntegerOk_of_natAbs_lt_129
  have hle : (x - y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_sub_le x y
  have : (2 ^ 64 : Nat) + 2 ^ 64 < 2 ^ 129 := by decide
  omega

theorem cIntegerOk_mul {x y : Int} (hx : x.natAbs < 2 ^ 64) (hy : y.natAbs < 2 ^ 64) :
    cIntegerOk sv (x * y) = true := by
  apply cIntegerOk_of_natAbs_lt_129
  rw [Int.natAbs_mul]
  have h1 : x.natAbs * y.natAbs < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hx hy
  have h2 : (2 ^ 64 : Nat) * 2 ^ 64 < 2 ^ 129 := by decide
  omega

/-! ## Soundness of `boundedIntAlg` (including `IndexByteString`) -/

theorem indexByteString_bounded {vs : List CekValue} {v : CekValue}
    (hlen : vs.length = valueArity (expectedArgs .IndexByteString))
    (h : evalBuiltin .IndexByteString vs = some v) :
    ∃ i, v = .VCon (.Integer i) ∧ i.natAbs < 2 ^ 64 := by
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) h
  have hlen2 : vs.length = 2 := by simpa [expectedArgs, valueArity] using hlen
  rw [← hcs] at hlen2
  rcases cs with _ | ⟨x, _ | ⟨y, _ | rest⟩⟩ <;> simp at hlen2
  cases x <;> (try cases hc)
  cases y <;> (try cases hc)
  rename_i idx bs
  change (if (cByteStringOk sv bs && int64Ok idx && decide (0 ≤ idx) &&
      decide (idx < Int.ofNat bs.size)) = true
    then some (Const.Integer (Int.ofNat (bs.get! idx.toNat).toNat)) else none) = some c at hc
  split at hc
  · cases hc
    refine ⟨Int.ofNat (bs.get! idx.toNat).toNat, rfl, ?_⟩
    have hlt : (bs.get! idx.toNat).toNat < 256 := UInt8.toNat_lt _
    change (bs.get! idx.toNat).toNat < 2 ^ 64
    have : (256 : Nat) < 2 ^ 64 := by decide
    omega
  · cases hc

theorem boundedIntAlg_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedIntAlg n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v →
      ∃ i, v = .VCon (.Integer i) ∧ i.natAbs < 2 ^ 64 := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [boundedIntAlg] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [boundedIntAlg] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> (try cases ty) <;> simp [boundedIntAlg] at h
      rename_i val aty
      cases aty <;> simp at h
      exact ⟨val, rfl, h⟩
    | App f a =>
      simp only [boundedIntAlg] at h
      obtain ⟨tf, ta, htf, _, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, _, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        simp only [Option.any_some, Bool.and_eq_true] at h
        obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
        have hbe : b = .IndexByteString := by cases b <;> first | rfl | cases hb
        subst hbe
        have hrem : rem = .one .argV := by
          cases rem with
          | one k =>
            simp only [ExpectedArgs.head] at hhead
            cases k
            · rfl
            · exact absurd hhead (by decide)
          | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
        subst hrem
        have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        exact indexByteString_bounded hlen heval
    | _ => simp [boundedIntAlg] at h

theorem varOrIntLit_bounded_halts {Γ : List (VarId × Expr)} {e : Expr} {env : List VarId} {ρ : CekEnv}
    {t : Term} (hatom : isVarOrIntLit e = true) (hbounded : boundedIntAlg 64 Γ e = true)
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (henv : EnvWellFormed env.length ρ) (_hlen : env.length ≤ ρ.length)
    (hlow : lowerTotalExpr env e = some t) :
    ∃ i, Halts ρ t (.VCon (.Integer i)) ∧ i.natAbs < 2 ^ 64 := by
  cases e with
  | Var x =>
    obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some hlow
    have hidx_lt := envLookupT_bound env x idx hidx
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega) (by omega)
    have hhalts := halts_var_of_lookup hw
    obtain ⟨i, rfl, hi⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ (.Var x) hbounded hfacts hd
      hlow hhalts
    exact ⟨i, hhalts, hi⟩
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c <;> (try cases ty) <;> simp [isVarOrIntLit] at hatom
    rename_i k aty
    cases aty <;> simp at hatom
    rw [lowerTotalExpr_lit] at hlow; cases hlow
    have hhalts : Halts ρ (.Constant (.Integer k, .AtomicType .TypeInteger)) (.VCon (.Integer k)) :=
      halts_constant_of _ _
    obtain ⟨i, hi_eq, hi⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ _ hbounded hfacts hd
      (lowerTotalExpr_lit env (.Integer k) (.AtomicType .TypeInteger)) hhalts
    cases hi_eq
    exact ⟨k, hhalts, hi⟩
  | _ => simp [isVarOrIntLit] at hatom

/-! ## Builtin evaluation lemmas for bounded intermediates -/

theorem eval_add_ok {x y : Int} (hx : cIntegerOk sv x = true) (hy : cIntegerOk sv y = true) :
    evalBuiltin .AddInteger [.VCon (.Integer y), .VCon (.Integer x)] =
      some (.VCon (.Integer (x + y))) := by
  rw [eval_binary_consts .AddInteger x y rfl]
  change Option.map CekValue.VCon (if (cIntegerOk sv x && cIntegerOk sv y) = true then
    some (.Integer (x + y)) else none) = _
  rw [if_pos (by simp [hx, hy])]; rfl

theorem eval_sub_ok {x y : Int} (hx : cIntegerOk sv x = true) (hy : cIntegerOk sv y = true) :
    evalBuiltin .SubtractInteger [.VCon (.Integer y), .VCon (.Integer x)] =
      some (.VCon (.Integer (x - y))) := by
  rw [eval_binary_consts .SubtractInteger x y rfl]
  change Option.map CekValue.VCon (if (cIntegerOk sv x && cIntegerOk sv y) = true then
    some (.Integer (x - y)) else none) = _
  rw [if_pos (by simp [hx, hy])]; rfl

theorem eval_mul_ok {x y : Int} (hx : cIntegerOk sv x = true) (hy : cIntegerOk sv y = true) :
    evalBuiltin .MultiplyInteger [.VCon (.Integer y), .VCon (.Integer x)] =
      some (.VCon (.Integer (x * y))) := by
  rw [eval_binary_consts .MultiplyInteger x y rfl]
  change Option.map CekValue.VCon (if (cIntegerOk sv x && cIntegerOk sv y) = true then
    some (.Integer (x * y)) else none) = _
  rw [if_pos (by simp [hx, hy])]; rfl

def evalCmpBool : BuiltinFun → Int → Int → Bool
  | .EqualsInteger, x, y => x == y
  | .LessThanInteger, x, y => decide (x < y)
  | .LessThanEqualsInteger, x, y => decide (x ≤ y)
  | _, _, _ => false

theorem eval_cmp_ok {b : BuiltinFun} (hb : isIntComparison b = true)
    {x y : Int} (hx : cIntegerOk sv x = true) (hy : cIntegerOk sv y = true) :
    evalBuiltin b [.VCon (.Integer y), .VCon (.Integer x)] =
      some (.VCon (.Bool (evalCmpBool b x y))) := by
  cases b <;> simp [isIntComparison] at hb
  · rw [eval_binary_consts .EqualsInteger x y rfl]; rfl
  · rw [eval_binary_consts .LessThanInteger x y rfl]
    change Option.map CekValue.VCon (if (cIntegerOk sv x && cIntegerOk sv y) = true then
      some (.Bool (decide (x < y))) else none) = _
    rw [if_pos (by simp [hx, hy])]; rfl
  · rw [eval_binary_consts .LessThanEqualsInteger x y rfl]
    change Option.map CekValue.VCon (if (cIntegerOk sv x && cIntegerOk sv y) = true then
      some (.Bool (decide (x ≤ y))) else none) = _
    rw [if_pos (by simp [hx, hy])]; rfl

omit sv in
theorem isIntComparison_binary {b : BuiltinFun} (hb : isIntComparison b = true) :
    binaryInteger b := by
  cases b <;> simp [isIntComparison] at hb <;> rfl

omit sv in
theorem evalCmpBool_add_right {b : BuiltinFun} (hb : isIntComparison b = true) (x c1 c2 : Int) :
    evalCmpBool b (x + c1) c2 = evalCmpBool b x (c2 - c1) := by
  cases b <;> simp [isIntComparison] at hb <;> simp [evalCmpBool] <;>
    first | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega) | (constructor <;> intro <;> omega)

omit sv in
theorem evalCmpBool_add_left {b : BuiltinFun} (hb : isIntComparison b = true) (x c1 c2 : Int) :
    evalCmpBool b c2 (x + c1) = evalCmpBool b (c2 - c1) x := by
  cases b <;> simp [isIntComparison] at hb <;> simp [evalCmpBool] <;>
    first | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega) | (constructor <;> intro <;> omega)

omit sv in
theorem evalCmpBool_sub_right {b : BuiltinFun} (hb : isIntComparison b = true) (x c1 c2 : Int) :
    evalCmpBool b (x - c1) c2 = evalCmpBool b x (c2 + c1) := by
  cases b <;> simp [isIntComparison] at hb <;> simp [evalCmpBool] <;>
    first | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega) | (constructor <;> intro <;> omega)

omit sv in
theorem evalCmpBool_sub_left {b : BuiltinFun} (hb : isIntComparison b = true) (x c1 c2 : Int) :
    evalCmpBool b c2 (x - c1) = evalCmpBool b (c2 + c1) x := by
  cases b <;> simp [isIntComparison] at hb <;> simp [evalCmpBool] <;>
    first | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega) | (constructor <;> intro <;> omega)

omit sv in
theorem evalCmpBool_sub_zero_right {b : BuiltinFun} (hb : isIntComparison b = true) (x y : Int) :
    evalCmpBool b (x - y) 0 = evalCmpBool b x y := by
  cases b <;> simp [isIntComparison] at hb <;> simp [evalCmpBool] <;>
    first | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega) | (constructor <;> intro <;> omega)

omit sv in
theorem evalCmpBool_sub_zero_left {b : BuiltinFun} (hb : isIntComparison b = true) (x y : Int) :
    evalCmpBool b 0 (x - y) = evalCmpBool b y x := by
  cases b <;> simp [isIntComparison] at hb <;> simp [evalCmpBool] <;>
    first | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega) | (constructor <;> intro <;> omega)

/-! ## CEK stepping lemmas for double negation, sign folding, and reassociation -/

omit sv in
theorem lowerTotalExpr_intBinApp {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} :
    lowerTotalExpr env (intBinApp b e₁ e₂) =
      (do let t₁ ← lowerTotalExpr env e₁
          let t₂ ← lowerTotalExpr env e₂
          some (.Apply (.Apply (.Builtin b) t₁) t₂)) := by
  simp only [intBinApp, MIR.lowerTotalExpr_app, lowerTotalExpr_builtin]
  cases lowerTotalExpr env e₁ <;> simp [Option.bind_eq_bind]

/-- `subtractInteger 0 (subtractInteger 0 x) ⟶ x` for any `boundedIntAlg` `x`. -/
theorem double_neg_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : Expr}
    (hbounded : boundedIntAlg 64 Γ x = true) :
    FactRel G Produces Γ
      (intBinApp .SubtractInteger (intLit 0) (intBinApp .SubtractInteger (intLit 0) x)) x := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t0a, ts1, ht0a, hts1, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht0a; cases ht0a
  obtain ⟨t0b, tx, ht0b, htx, rfl⟩ := lowerTotalExpr_binary hts1
  rw [lowerTotalExpr_intLit] at ht0b; cases ht0b
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  have hreach : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger)
      (.Constant (.Integer 0, .AtomicType .TypeInteger)))
      (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx)))
      (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer 0)] (.one .argV)) ::
        .funV (.VBuiltin .SubtractInteger [.VCon (.Integer 0)] (.one .argV)) :: π) ρ tx) :=
    reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl π ρ 0 _)
      (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
  refine obsRefines_of_reaches hreach (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hbounded hF hd htx hv
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hix_ok : cIntegerOk sv ix = true := cIntegerOk_of_natAbs_lt sv ix hix
  have hneg_ok : cIntegerOk sv (-ix) = true := cIntegerOk_neg ix hix
  have hev1 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-ix))) := by
    rw [eval_sub_ok h0 hix_ok]; simp
  have hev2 : evalBuiltin .SubtractInteger [.VCon (.Integer (-ix)), .VCon (.Integer 0)] =
      some (.VCon (.Integer ix)) := by
    rw [eval_sub_ok h0 hneg_ok]; simp
  exact obsRefines_of_reaches
    (reaches_trans (reaches_of_steps 1 (bin_final hev1)) (reaches_of_steps 1 (bin_final hev2)))
    (reaches_refl _) (obsRefines_refl _)

/-- `binApp b1 x (subtractInteger 0 y) ⟶ binApp b2 x y` for `boundedIntAlg` `x, y`. -/
theorem bin_neg_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b1 b2 : BuiltinFun}
    {x y : Expr} (hb1 : binaryInteger b1) (hb2 : binaryInteger b2)
    (hx : boundedIntAlg 64 Γ x = true) (hy : boundedIntAlg 64 Γ y = true)
    (hop : ∀ ix iy : Int, ix.natAbs < 2 ^ 64 → iy.natAbs < 2 ^ 64 →
      ∃ r, evalBuiltin b1 [.VCon (.Integer (-iy)), .VCon (.Integer ix)] = some r ∧
        evalBuiltin b2 [.VCon (.Integer iy), .VCon (.Integer ix)] = some r) :
    FactRel G Produces Γ
      (intBinApp b1 x (intBinApp .SubtractInteger (intLit 0) y)) (intBinApp b2 x y) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tx, ts, htx, hts, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨t0, ty, ht0, hty, rfl⟩ := lowerTotalExpr_binary hts
  rw [lowerTotalExpr_intLit] at ht0; cases ht0
  refine ⟨.Apply (.Apply (.Builtin b2) tx) ty, by rw [lowerTotalExpr_intBinApp, htx, hty]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 4 (bin_head b1 π ρ tx _))
    (reaches_of_steps 4 (bin_head b2 π ρ tx ty)) ?_
  refine obsRefines_of_continuation ?_
  intro vx hvx
  obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hvx
  refine obsRefines_of_reaches
    (reaches_trans (reaches_of_steps 2 (bin_mid hb1 π ρ _ _))
      (left_literal_reaches (b := .SubtractInteger) rfl
        (.funV (.VBuiltin b1 [.VCon (.Integer ix)] (.one .argV)) :: π) ρ 0 ty))
    (reaches_of_steps 2 (bin_mid hb2 π ρ ty _)) ?_
  refine obsRefines_of_continuation ?_
  intro vy hvy
  obtain ⟨iy, rfl, hiy⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ y hy hF hd hty hvy
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hiy_ok : cIntegerOk sv iy = true := cIntegerOk_of_natAbs_lt sv iy hiy
  have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-iy))) := by
    rw [eval_sub_ok h0 hiy_ok]; simp
  obtain ⟨r, hr1, hr2⟩ := hop ix iy hix hiy
  exact obsRefines_of_reaches
    (reaches_trans (reaches_of_steps 1 (bin_final hev0)) (reaches_of_steps 1 (bin_final hr1)))
    (reaches_of_steps 1 (bin_final hr2))
    (obsRefines_refl _)

/-- `addInteger (subtractInteger 0 y) x ⟶ subtractInteger x y` for atomic `x, y`. -/
theorem neg_add_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (hxAtom : isVarOrIntLit x = true) (hyAtom : isVarOrIntLit y = true)
    (hx : boundedIntAlg 64 Γ x = true) (hy : boundedIntAlg 64 Γ y = true) :
    FactRel G Produces Γ
      (intBinApp .AddInteger (intBinApp .SubtractInteger (intLit 0) y) x)
      (intBinApp .SubtractInteger x y) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ts, tx, hts, htx, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨t0, ty, ht0, hty, rfl⟩ := lowerTotalExpr_binary hts
  rw [lowerTotalExpr_intLit] at ht0; cases ht0
  refine ⟨.Apply (.Apply (.Builtin .SubtractInteger) tx) ty,
    by rw [lowerTotalExpr_intBinApp, htx, hty]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨ix, hvx, hix⟩ := varOrIntLit_bounded_halts hxAtom hx hF hd henv hlen htx
  obtain ⟨iy, hvy, hiy⟩ := varOrIntLit_bounded_halts hyAtom hy hF hd henv hlen hty
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hix_ok : cIntegerOk sv ix = true := cIntegerOk_of_natAbs_lt sv ix hix
  have hiy_ok : cIntegerOk sv iy = true := cIntegerOk_of_natAbs_lt sv iy hiy
  have hneg_ok : cIntegerOk sv (-iy) = true := cIntegerOk_neg iy hiy
  have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-iy))) := by
    rw [eval_sub_ok h0 hiy_ok]; simp
  have hev1 : evalBuiltin .AddInteger [.VCon (.Integer ix), .VCon (.Integer (-iy))] =
      some (.VCon (.Integer (ix - iy))) := by
    rw [eval_add_ok hneg_ok hix_ok, Int.add_comm, ← Int.sub_eq_add_neg]
  have hev2 : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer ix)] =
      some (.VCon (.Integer (ix - iy))) := eval_sub_ok hix_ok hiy_ok
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .AddInteger)
      (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) ty)) tx))
      (.ret π (.VCon (.Integer (ix - iy)))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .AddInteger π ρ _ tx))
      (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 ty)
        (reaches_trans (halts_on_stack hvy _)
          (reaches_trans (reaches_of_steps 1 (bin_final hev0))
            (reaches_trans (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl π ρ tx _))
              (reaches_trans (halts_on_stack hvx _) (reaches_of_steps 1 (bin_final hev1)))))))
  have htgt : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger) tx) ty))
      (.ret π (.VCon (.Integer (ix - iy)))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger π ρ tx ty))
      (reaches_trans (halts_on_stack hvx _)
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl π ρ ty _))
          (reaches_trans (halts_on_stack hvy _) (reaches_of_steps 1 (bin_final hev2)))))
  exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

/-! ## Generic constant-reassociation and comparison-normalization lemmas -/

/-- `(x ⊕ c1) ⊗ c2 ⟶ x ⊙ c'` or `c' ⊙ x`. -/
theorem reassoc_xr_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {outer inner rhsOp : BuiltinFun} {x : Expr} {c1 c2 c' : Int} {rhsLeft : Bool}
    (ho : binaryInteger outer) (hi : binaryInteger inner) (hr : binaryInteger rhsOp)
    (hx : boundedIntAlg 64 Γ x = true)
    (hop : ∀ ix : Int, ix.natAbs < 2 ^ 64 →
      ∃ r1 r, evalBuiltin inner [.VCon (.Integer c1), .VCon (.Integer ix)] = some r1 ∧
        evalBuiltin outer [.VCon (.Integer c2), r1] = some r ∧
        evalBuiltin rhsOp (if rhsLeft then [.VCon (.Integer ix), .VCon (.Integer c')]
          else [.VCon (.Integer c'), .VCon (.Integer ix)]) = some r) :
    FactRel G Produces Γ
      (intBinApp outer (intBinApp inner x (intLit c1)) (intLit c2))
      (if rhsLeft then intBinApp rhsOp (intLit c') x else intBinApp rhsOp x (intLit c')) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tl, tc2, htl, htc2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htc2; cases htc2
  obtain ⟨tx, tc1, htx, htc1, rfl⟩ := lowerTotalExpr_binary htl
  rw [lowerTotalExpr_intLit] at htc1; cases htc1
  cases rhsLeft
  · refine ⟨.Apply (.Apply (.Builtin rhsOp) tx) (.Constant (.Integer c', .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachLhs : Reaches (.compute π ρ (.Apply (.Apply (.Builtin outer)
        (.Apply (.Apply (.Builtin inner) tx) (.Constant (.Integer c1, .AtomicType .TypeInteger))))
        (.Constant (.Integer c2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin inner [] (expectedArgs inner)) ::
          .arg (.Constant (.Integer c1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin outer [] (expectedArgs outer)) ::
          .arg (.Constant (.Integer c2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head outer π ρ _ _)) (reaches_of_steps 4 (bin_head inner _ ρ tx _))
    refine obsRefines_of_reaches hreachLhs (reaches_of_steps 4 (bin_head rhsOp π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix
    simp only [Bool.false_eq_true, ↓reduceIte] at hrr
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish hi hr1) (right_literal_finish ho hr2))
      (right_literal_finish hr hrr) (obsRefines_refl _)
  · refine ⟨.Apply (.Apply (.Builtin rhsOp) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachLhs : Reaches (.compute π ρ (.Apply (.Apply (.Builtin outer)
        (.Apply (.Apply (.Builtin inner) tx) (.Constant (.Integer c1, .AtomicType .TypeInteger))))
        (.Constant (.Integer c2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin inner [] (expectedArgs inner)) ::
          .arg (.Constant (.Integer c1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin outer [] (expectedArgs outer)) ::
          .arg (.Constant (.Integer c2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head outer π ρ _ _)) (reaches_of_steps 4 (bin_head inner _ ρ tx _))
    refine obsRefines_of_reaches hreachLhs (left_literal_reaches hr π ρ c' tx) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix
    simp only [↓reduceIte] at hrr
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish hi hr1) (right_literal_finish ho hr2))
      (reaches_of_steps 1 (bin_final hrr)) (obsRefines_refl _)

/-- `(c1 ⊕ x) ⊗ c2 ⟶ x ⊙ c'` or `c' ⊙ x`. -/
theorem reassoc_lx_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {outer inner rhsOp : BuiltinFun} {x : Expr} {c1 c2 c' : Int} {rhsLeft : Bool}
    (ho : binaryInteger outer) (hi : binaryInteger inner) (hr : binaryInteger rhsOp)
    (hx : boundedIntAlg 64 Γ x = true)
    (hop : ∀ ix : Int, ix.natAbs < 2 ^ 64 →
      ∃ r1 r, evalBuiltin inner [.VCon (.Integer ix), .VCon (.Integer c1)] = some r1 ∧
        evalBuiltin outer [.VCon (.Integer c2), r1] = some r ∧
        evalBuiltin rhsOp (if rhsLeft then [.VCon (.Integer ix), .VCon (.Integer c')]
          else [.VCon (.Integer c'), .VCon (.Integer ix)]) = some r) :
    FactRel G Produces Γ
      (intBinApp outer (intBinApp inner (intLit c1) x) (intLit c2))
      (if rhsLeft then intBinApp rhsOp (intLit c') x else intBinApp rhsOp x (intLit c')) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tl, tc2, htl, htc2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htc2; cases htc2
  obtain ⟨tc1, tx, htc1, htx, rfl⟩ := lowerTotalExpr_binary htl
  rw [lowerTotalExpr_intLit] at htc1; cases htc1
  cases rhsLeft
  · refine ⟨.Apply (.Apply (.Builtin rhsOp) tx) (.Constant (.Integer c', .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachLhs : Reaches (.compute π ρ (.Apply (.Apply (.Builtin outer)
        (.Apply (.Apply (.Builtin inner) (.Constant (.Integer c1, .AtomicType .TypeInteger))) tx))
        (.Constant (.Integer c2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin inner [.VCon (.Integer c1)] (.one .argV)) ::
          .funV (.VBuiltin outer [] (expectedArgs outer)) ::
          .arg (.Constant (.Integer c2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head outer π ρ _ _)) (left_literal_reaches hi _ ρ c1 tx)
    refine obsRefines_of_reaches hreachLhs (reaches_of_steps 4 (bin_head rhsOp π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix
    simp only [Bool.false_eq_true, ↓reduceIte] at hrr
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hr1)) (right_literal_finish ho hr2))
      (right_literal_finish hr hrr) (obsRefines_refl _)
  · refine ⟨.Apply (.Apply (.Builtin rhsOp) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachLhs : Reaches (.compute π ρ (.Apply (.Apply (.Builtin outer)
        (.Apply (.Apply (.Builtin inner) (.Constant (.Integer c1, .AtomicType .TypeInteger))) tx))
        (.Constant (.Integer c2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin inner [.VCon (.Integer c1)] (.one .argV)) ::
          .funV (.VBuiltin outer [] (expectedArgs outer)) ::
          .arg (.Constant (.Integer c2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head outer π ρ _ _)) (left_literal_reaches hi _ ρ c1 tx)
    refine obsRefines_of_reaches hreachLhs (left_literal_reaches hr π ρ c' tx) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix
    simp only [↓reduceIte] at hrr
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hr1)) (right_literal_finish ho hr2))
      (reaches_of_steps 1 (bin_final hrr)) (obsRefines_refl _)

/-- `c2 ⊗ (x ⊕ c1) ⟶ x ⊙ c'` or `c' ⊙ x`. -/
theorem reassoc_c_xr_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {outer inner rhsOp : BuiltinFun} {x : Expr} {c1 c2 c' : Int} {rhsLeft : Bool}
    (ho : binaryInteger outer) (hi : binaryInteger inner) (hr : binaryInteger rhsOp)
    (hx : boundedIntAlg 64 Γ x = true)
    (hop : ∀ ix : Int, ix.natAbs < 2 ^ 64 →
      ∃ r1 r, evalBuiltin inner [.VCon (.Integer c1), .VCon (.Integer ix)] = some r1 ∧
        evalBuiltin outer [r1, .VCon (.Integer c2)] = some r ∧
        evalBuiltin rhsOp (if rhsLeft then [.VCon (.Integer ix), .VCon (.Integer c')]
          else [.VCon (.Integer c'), .VCon (.Integer ix)]) = some r) :
    FactRel G Produces Γ
      (intBinApp outer (intLit c2) (intBinApp inner x (intLit c1)))
      (if rhsLeft then intBinApp rhsOp (intLit c') x else intBinApp rhsOp x (intLit c')) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tc2, tr', htc2, htr', rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htc2; cases htc2
  obtain ⟨tx, tc1, htx, htc1, rfl⟩ := lowerTotalExpr_binary htr'
  rw [lowerTotalExpr_intLit] at htc1; cases htc1
  cases rhsLeft
  · refine ⟨.Apply (.Apply (.Builtin rhsOp) tx) (.Constant (.Integer c', .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachLhs : Reaches (.compute π ρ (.Apply (.Apply (.Builtin outer)
        (.Constant (.Integer c2, .AtomicType .TypeInteger)))
        (.Apply (.Apply (.Builtin inner) tx) (.Constant (.Integer c1, .AtomicType .TypeInteger)))))
        (.compute (.funV (.VBuiltin inner [] (expectedArgs inner)) ::
          .arg (.Constant (.Integer c1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin outer [.VCon (.Integer c2)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches ho π ρ c2 _) (reaches_of_steps 4 (bin_head inner _ ρ tx _))
    refine obsRefines_of_reaches hreachLhs (reaches_of_steps 4 (bin_head rhsOp π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix
    simp only [Bool.false_eq_true, ↓reduceIte] at hrr
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish hi hr1) (reaches_of_steps 1 (bin_final hr2)))
      (right_literal_finish hr hrr) (obsRefines_refl _)
  · refine ⟨.Apply (.Apply (.Builtin rhsOp) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachLhs : Reaches (.compute π ρ (.Apply (.Apply (.Builtin outer)
        (.Constant (.Integer c2, .AtomicType .TypeInteger)))
        (.Apply (.Apply (.Builtin inner) tx) (.Constant (.Integer c1, .AtomicType .TypeInteger)))))
        (.compute (.funV (.VBuiltin inner [] (expectedArgs inner)) ::
          .arg (.Constant (.Integer c1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin outer [.VCon (.Integer c2)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches ho π ρ c2 _) (reaches_of_steps 4 (bin_head inner _ ρ tx _))
    refine obsRefines_of_reaches hreachLhs (left_literal_reaches hr π ρ c' tx) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix
    simp only [↓reduceIte] at hrr
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish hi hr1) (reaches_of_steps 1 (bin_final hr2)))
      (reaches_of_steps 1 (bin_final hrr)) (obsRefines_refl _)

/-- `c2 ⊗ (c1 ⊕ x) ⟶ x ⊙ c'` or `c' ⊙ x`. -/
theorem reassoc_c_lx_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {outer inner rhsOp : BuiltinFun} {x : Expr} {c1 c2 c' : Int} {rhsLeft : Bool}
    (ho : binaryInteger outer) (hi : binaryInteger inner) (hr : binaryInteger rhsOp)
    (hx : boundedIntAlg 64 Γ x = true)
    (hop : ∀ ix : Int, ix.natAbs < 2 ^ 64 →
      ∃ r1 r, evalBuiltin inner [.VCon (.Integer ix), .VCon (.Integer c1)] = some r1 ∧
        evalBuiltin outer [r1, .VCon (.Integer c2)] = some r ∧
        evalBuiltin rhsOp (if rhsLeft then [.VCon (.Integer ix), .VCon (.Integer c')]
          else [.VCon (.Integer c'), .VCon (.Integer ix)]) = some r) :
    FactRel G Produces Γ
      (intBinApp outer (intLit c2) (intBinApp inner (intLit c1) x))
      (if rhsLeft then intBinApp rhsOp (intLit c') x else intBinApp rhsOp x (intLit c')) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tc2, tr', htc2, htr', rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htc2; cases htc2
  obtain ⟨tc1, tx, htc1, htx, rfl⟩ := lowerTotalExpr_binary htr'
  rw [lowerTotalExpr_intLit] at htc1; cases htc1
  cases rhsLeft
  · refine ⟨.Apply (.Apply (.Builtin rhsOp) tx) (.Constant (.Integer c', .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachLhs : Reaches (.compute π ρ (.Apply (.Apply (.Builtin outer)
        (.Constant (.Integer c2, .AtomicType .TypeInteger)))
        (.Apply (.Apply (.Builtin inner) (.Constant (.Integer c1, .AtomicType .TypeInteger))) tx)))
        (.compute (.funV (.VBuiltin inner [.VCon (.Integer c1)] (.one .argV)) ::
          .funV (.VBuiltin outer [.VCon (.Integer c2)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches ho π ρ c2 _) (left_literal_reaches hi _ ρ c1 tx)
    refine obsRefines_of_reaches hreachLhs (reaches_of_steps 4 (bin_head rhsOp π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix
    simp only [Bool.false_eq_true, ↓reduceIte] at hrr
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hr1)) (reaches_of_steps 1 (bin_final hr2)))
      (right_literal_finish hr hrr) (obsRefines_refl _)
  · refine ⟨.Apply (.Apply (.Builtin rhsOp) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachLhs : Reaches (.compute π ρ (.Apply (.Apply (.Builtin outer)
        (.Constant (.Integer c2, .AtomicType .TypeInteger)))
        (.Apply (.Apply (.Builtin inner) (.Constant (.Integer c1, .AtomicType .TypeInteger))) tx)))
        (.compute (.funV (.VBuiltin inner [.VCon (.Integer c1)] (.one .argV)) ::
          .funV (.VBuiltin outer [.VCon (.Integer c2)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches ho π ρ c2 _) (left_literal_reaches hi _ ρ c1 tx)
    refine obsRefines_of_reaches hreachLhs (left_literal_reaches hr π ρ c' tx) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix
    simp only [↓reduceIte] at hrr
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hr1)) (reaches_of_steps 1 (bin_final hr2)))
      (reaches_of_steps 1 (bin_final hrr)) (obsRefines_refl _)

/-- `cmp (subtractInteger x y) 0 ⟶ cmp x y` for `boundedIntAlg` `x, y`. -/
theorem cmp_sub_zero_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun}
    {x y : Expr} (hb : isIntComparison b = true)
    (hx : boundedIntAlg 64 Γ x = true) (hy : boundedIntAlg 64 Γ y = true) :
    FactRel G Produces Γ
      (intBinApp b (intBinApp .SubtractInteger x y) (intLit 0)) (intBinApp b x y) := by
  have hb_bin : binaryInteger b := isIntComparison_binary hb
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ts, t0, hts, ht0, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht0; cases ht0
  obtain ⟨tx, ty, htx, hty, rfl⟩ := lowerTotalExpr_binary hts
  refine ⟨.Apply (.Apply (.Builtin b) tx) ty, by rw [lowerTotalExpr_intBinApp, htx, hty]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  have hreach1 : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b)
      (.Apply (.Apply (.Builtin .SubtractInteger) tx) ty)) (.Constant (.Integer 0, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin .SubtractInteger [] (expectedArgs .SubtractInteger)) :: .arg ty ρ ::
        .funV (.VBuiltin b [] (expectedArgs b)) ::
        .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
    reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
      (reaches_of_steps 4 (bin_head .SubtractInteger _ ρ tx ty))
  refine obsRefines_of_reaches hreach1 (reaches_of_steps 4 (bin_head b π ρ tx ty)) ?_
  refine obsRefines_of_continuation ?_
  intro vx hvx
  obtain ⟨ix, rfl, hix⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hvx
  refine obsRefines_of_reaches (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl _ ρ ty _))
    (reaches_of_steps 2 (bin_mid hb_bin π ρ ty _)) ?_
  refine obsRefines_of_continuation ?_
  intro vy hvy
  obtain ⟨iy, rfl, hiy⟩ := boundedIntAlg_sound (fun _ _ _ _ h => h) 64 Γ y hy hF hd hty hvy
  have hix_ok : cIntegerOk sv ix = true := cIntegerOk_of_natAbs_lt sv ix hix
  have hiy_ok : cIntegerOk sv iy = true := cIntegerOk_of_natAbs_lt sv iy hiy
  have hdiff_ok : cIntegerOk sv (ix - iy) = true := cIntegerOk_sub hix hiy
  have h0_ok : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hev_sub : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer ix)] =
      some (.VCon (.Integer (ix - iy))) := eval_sub_ok hix_ok hiy_ok
  have hev_cmp1 : evalBuiltin b [.VCon (.Integer 0), .VCon (.Integer (ix - iy))] =
      some (.VCon (.Bool (evalCmpBool b (ix - iy) 0))) := eval_cmp_ok hb hdiff_ok h0_ok
  have hev_cmp2 : evalBuiltin b [.VCon (.Integer iy), .VCon (.Integer ix)] =
      some (.VCon (.Bool (evalCmpBool b ix iy))) := eval_cmp_ok hb hix_ok hiy_ok
  rw [evalCmpBool_sub_zero_right hb] at hev_cmp1
  exact obsRefines_of_reaches
    (reaches_trans (reaches_of_steps 1 (bin_final hev_sub)) (right_literal_finish hb_bin hev_cmp1))
    (reaches_of_steps 1 (bin_final hev_cmp2))
    (obsRefines_refl _)

/-- `cmp 0 (subtractInteger x y) ⟶ cmp y x` for atomic `x, y`. -/
theorem cmp_sub_zero_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun}
    {x y : Expr} (hb : isIntComparison b = true)
    (hxAtom : isVarOrIntLit x = true) (hyAtom : isVarOrIntLit y = true)
    (hx : boundedIntAlg 64 Γ x = true) (hy : boundedIntAlg 64 Γ y = true) :
    FactRel G Produces Γ
      (intBinApp b (intLit 0) (intBinApp .SubtractInteger x y)) (intBinApp b y x) := by
  have hb_bin : binaryInteger b := isIntComparison_binary hb
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t0, ts, ht0, hts, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht0; cases ht0
  obtain ⟨tx, ty, htx, hty, rfl⟩ := lowerTotalExpr_binary hts
  refine ⟨.Apply (.Apply (.Builtin b) ty) tx, by rw [lowerTotalExpr_intBinApp, hty, htx]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨ix, hvx, hix⟩ := varOrIntLit_bounded_halts hxAtom hx hF hd henv hlen htx
  obtain ⟨iy, hvy, hiy⟩ := varOrIntLit_bounded_halts hyAtom hy hF hd henv hlen hty
  have hix_ok : cIntegerOk sv ix = true := cIntegerOk_of_natAbs_lt sv ix hix
  have hiy_ok : cIntegerOk sv iy = true := cIntegerOk_of_natAbs_lt sv iy hiy
  have hdiff_ok : cIntegerOk sv (ix - iy) = true := cIntegerOk_sub hix hiy
  have h0_ok : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hev_sub : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer ix)] =
      some (.VCon (.Integer (ix - iy))) := eval_sub_ok hix_ok hiy_ok
  have hev_cmp1 : evalBuiltin b [.VCon (.Integer (ix - iy)), .VCon (.Integer 0)] =
      some (.VCon (.Bool (evalCmpBool b 0 (ix - iy)))) := eval_cmp_ok hb h0_ok hdiff_ok
  have hev_cmp2 : evalBuiltin b [.VCon (.Integer ix), .VCon (.Integer iy)] =
      some (.VCon (.Bool (evalCmpBool b iy ix))) := eval_cmp_ok hb hiy_ok hix_ok
  rw [evalCmpBool_sub_zero_left hb] at hev_cmp1
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b)
      (.Constant (.Integer 0, .AtomicType .TypeInteger)))
      (.Apply (.Apply (.Builtin .SubtractInteger) tx) ty)))
      (.ret π (.VCon (.Bool (evalCmpBool b iy ix)))) :=
    reaches_trans (left_literal_reaches hb_bin π ρ 0 _)
      (reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger _ ρ tx ty))
        (reaches_trans (halts_on_stack hvx _)
          (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl _ ρ ty _))
            (reaches_trans (halts_on_stack hvy _)
              (reaches_trans (reaches_of_steps 1 (bin_final hev_sub))
                (reaches_of_steps 1 (bin_final hev_cmp1)))))))
  have htgt : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) ty) tx))
      (.ret π (.VCon (.Bool (evalCmpBool b iy ix)))) :=
    reaches_trans (reaches_of_steps 4 (bin_head b π ρ ty tx))
      (reaches_trans (halts_on_stack hvy _)
        (reaches_trans (reaches_of_steps 2 (bin_mid hb_bin π ρ tx _))
          (reaches_trans (halts_on_stack hvx _) (reaches_of_steps 1 (bin_final hev_cmp2)))))
  exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

/-! ## Inversion helpers for extractors -/

omit sv in
theorem asBoundedIntLit_some {e : Expr} {k : Int} (h : asBoundedIntLit e = some k) :
    e = intLit k ∧ k.natAbs < 2 ^ 64 := by
  unfold asBoundedIntLit at h
  split at h
  · rename_i value
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

omit sv in
theorem boundedIntConst_some {k : Int} {e : Expr} (h : boundedIntConst k = some e) :
    e = intLit k ∧ k.natAbs < 2 ^ 64 := by
  unfold boundedIntConst at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

omit sv in
theorem matchZeroNeg_some {e y : Expr} (h : matchZeroNeg e = some y) :
    e = intBinApp .SubtractInteger (intLit 0) y := by
  unfold matchZeroNeg at h
  split at h
  · cases h; rfl
  · cases h

omit sv in
theorem matchSubConst_some {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchSubConst Γ e = some (x, c1)) :
    e = intBinApp .SubtractInteger x (intLit c1) ∧ c1.natAbs < 2 ^ 64 ∧ boundedIntAlg 64 Γ x = true := by
  unfold matchSubConst at h
  split at h
  · rename_i x' l1
    cases hl : asBoundedIntLit l1 with
    | none => simp [hl] at h
    | some c =>
      simp only [hl] at h
      split at h
      · cases h
        obtain ⟨rfl, hc⟩ := asBoundedIntLit_some hl
        exact ⟨rfl, hc, by assumption⟩
      · cases h
  · cases h

omit sv in
theorem matchAddConst_some {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchAddConst Γ e = some (x, c1)) :
    (e = intBinApp .AddInteger x (intLit c1) ∨ e = intBinApp .AddInteger (intLit c1) x) ∧
      c1.natAbs < 2 ^ 64 ∧ boundedIntAlg 64 Γ x = true := by
  unfold matchAddConst at h
  split at h
  · rename_i a1 a2
    cases h2 : asBoundedIntLit a2 with
    | some c =>
      simp only [h2] at h
      split at h
      · cases h
        obtain ⟨rfl, hc⟩ := asBoundedIntLit_some h2
        exact ⟨.inl rfl, hc, by assumption⟩
      · cases h
    | none =>
      simp only [h2] at h
      cases h1 : asBoundedIntLit a1 with
      | none => simp [h1] at h
      | some c =>
        simp only [h1] at h
        split at h
        · cases h
          obtain ⟨rfl, hc⟩ := asBoundedIntLit_some h1
          exact ⟨.inr rfl, hc, by assumption⟩
        · cases h
  · cases h

omit sv in
theorem matchMulConst_some {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchMulConst Γ e = some (x, c1)) :
    (e = intBinApp .MultiplyInteger x (intLit c1) ∨ e = intBinApp .MultiplyInteger (intLit c1) x) ∧
      c1.natAbs < 2 ^ 64 ∧ boundedIntAlg 64 Γ x = true := by
  unfold matchMulConst at h
  split at h
  · rename_i a1 a2
    cases h2 : asBoundedIntLit a2 with
    | some c =>
      simp only [h2] at h
      split at h
      · cases h
        obtain ⟨rfl, hc⟩ := asBoundedIntLit_some h2
        exact ⟨.inl rfl, hc, by assumption⟩
      · cases h
    | none =>
      simp only [h2] at h
      cases h1 : asBoundedIntLit a1 with
      | none => simp [h1] at h
      | some c =>
        simp only [h1] at h
        split at h
        · cases h
          obtain ⟨rfl, hc⟩ := asBoundedIntLit_some h1
          exact ⟨.inr rfl, hc, by assumption⟩
        · cases h
  · cases h

/-! ## Freshness of `integerAlgebraRewrite` and `integerAlgebraWalk` -/

omit sv in
theorem matchZeroNeg_fresh {avoid : List VarId} {e y : Expr}
    (h : matchZeroNeg e = some y) (hf : freshIn avoid e = true) : freshIn avoid y = true := by
  obtain rfl := matchZeroNeg_some h
  simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  exact hf.2

omit sv in
theorem matchAddConst_fresh {avoid : List VarId} {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchAddConst Γ e = some (x, c1)) (hf : freshIn avoid e = true) : freshIn avoid x = true := by
  obtain ⟨rfl | rfl, _, _⟩ := matchAddConst_some h <;>
    simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  · exact hf.1.2
  · exact hf.2

omit sv in
theorem matchMulConst_fresh {avoid : List VarId} {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchMulConst Γ e = some (x, c1)) (hf : freshIn avoid e = true) : freshIn avoid x = true := by
  obtain ⟨rfl | rfl, _, _⟩ := matchMulConst_some h <;>
    simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  · exact hf.1.2
  · exact hf.2

omit sv in
theorem matchSubConst_fresh {avoid : List VarId} {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchSubConst Γ e = some (x, c1)) (hf : freshIn avoid e = true) : freshIn avoid x = true := by
  obtain ⟨rfl, _, _⟩ := matchSubConst_some h
  simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  exact hf.1.2

omit sv in
theorem intBinApp_fresh {avoid : List VarId} {b : BuiltinFun} {l r : Expr}
    (hl : freshIn avoid l = true) (hr : freshIn avoid r = true) :
    freshIn avoid (intBinApp b l r) = true := by
  simp [intBinApp, freshIn, hl, hr]

omit sv in
theorem integerAlgebraRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (integerAlgebraRewrite Γ e) = true := by
  unfold integerAlgebraRewrite
  split
  · rename_i b left right
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨_, hfl⟩, hfr⟩ := hf
    cases b
    all_goals try (simp [freshIn, hfl, hfr]; done)
    all_goals dsimp only
    · -- AddInteger
      cases hmr : matchZeroNeg right with
      | some y =>
        dsimp only; split
        · exact intBinApp_fresh hfl (matchZeroNeg_fresh hmr hfr)
        · exact intBinApp_fresh hfl hfr
      | none =>
        dsimp only
        cases hml : matchZeroNeg left with
        | some y =>
          dsimp only; split
          · exact intBinApp_fresh hfr (matchZeroNeg_fresh hml hfl)
          · exact intBinApp_fresh hfl hfr
        | none =>
          dsimp only
          cases hbr : asBoundedIntLit right with
          | some c2 =>
            dsimp only
            cases hma : matchAddConst Γ left with
            | some p =>
              dsimp only; split
              · rename_i hbc
                obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                exact intBinApp_fresh (matchAddConst_fresh hma hfl) (by simp [intLit, freshIn])
              · exact intBinApp_fresh hfl hfr
            | none =>
              dsimp only
              cases hms : matchSubConst Γ left with
              | some p =>
                dsimp only; split
                · rename_i hbc
                  obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                  exact intBinApp_fresh (matchSubConst_fresh hms hfl) (by simp [intLit, freshIn])
                · exact intBinApp_fresh hfl hfr
              | none => exact intBinApp_fresh hfl hfr
          | none =>
            dsimp only
            cases hbl : asBoundedIntLit left with
            | some c2 =>
              dsimp only
              cases hma : matchAddConst Γ right with
              | some p =>
                dsimp only; split
                · rename_i hbc
                  obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                  exact intBinApp_fresh (matchAddConst_fresh hma hfr) (by simp [intLit, freshIn])
                · exact intBinApp_fresh hfl hfr
              | none =>
                dsimp only
                cases hms : matchSubConst Γ right with
                | some p =>
                  dsimp only; split
                  · rename_i hbc
                    obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                    exact intBinApp_fresh (matchSubConst_fresh hms hfr) (by simp [intLit, freshIn])
                  · exact intBinApp_fresh hfl hfr
                | none => exact intBinApp_fresh hfl hfr
            | none => exact intBinApp_fresh hfl hfr
    · -- SubtractInteger
      cases hm : matchZeroNeg right with
      | some y =>
        dsimp only; split
        · split
          · exact matchZeroNeg_fresh hm hfr
          · exact intBinApp_fresh hfl hfr
        · split
          · exact intBinApp_fresh hfl (matchZeroNeg_fresh hm hfr)
          · exact intBinApp_fresh hfl hfr
      | none =>
        dsimp only
        cases hbr : asBoundedIntLit right with
        | none => exact intBinApp_fresh hfl hfr
        | some c2 =>
          dsimp only
          cases hma : matchAddConst Γ left with
          | some p =>
            dsimp only; split
            · rename_i hbc
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (matchAddConst_fresh hma hfl) (by simp [intLit, freshIn])
            · exact intBinApp_fresh hfl hfr
          | none =>
            dsimp only
            cases hms : matchSubConst Γ left with
            | some p =>
              dsimp only; split
              · rename_i hbc
                obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                exact intBinApp_fresh (matchSubConst_fresh hms hfl) (by simp [intLit, freshIn])
              · exact intBinApp_fresh hfl hfr
            | none => exact intBinApp_fresh hfl hfr
    · -- MultiplyInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        cases hmm : matchMulConst Γ left with
        | some p =>
          dsimp only; split
          · rename_i hbc
            obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
            exact intBinApp_fresh (matchMulConst_fresh hmm hfl) (by simp [intLit, freshIn])
          · exact intBinApp_fresh hfl hfr
        | none => exact intBinApp_fresh hfl hfr
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | some c2 =>
          dsimp only
          cases hmm : matchMulConst Γ right with
          | some p =>
            dsimp only; split
            · rename_i hbc
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (matchMulConst_fresh hmm hfr) (by simp [intLit, freshIn])
            · exact intBinApp_fresh hfl hfr
          | none => exact intBinApp_fresh hfl hfr
        | none => exact intBinApp_fresh hfl hfr
    all_goals
      -- EqualsInteger, LessThanInteger, LessThanEqualsInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        cases hma : matchAddConst Γ left with
        | some p =>
          dsimp only; split
          · rename_i hbc
            obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
            exact intBinApp_fresh (matchAddConst_fresh hma hfl) (by simp [intLit, freshIn])
          · exact intBinApp_fresh hfl hfr
        | none =>
          dsimp only
          cases hms : matchSubConst Γ left with
          | some p =>
            dsimp only; split
            · rename_i hbc
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (matchSubConst_fresh hms hfl) (by simp [intLit, freshIn])
            · exact intBinApp_fresh hfl hfr
          | none =>
            dsimp only; split
            · cases left with
              | App lf ly =>
                cases lf with
                | App lbf lx =>
                  cases lbf with
                  | Builtin lb =>
                    cases lb <;> simp only [] <;> try exact intBinApp_fresh hfl hfr
                    split
                    · simp only [freshIn, Bool.and_eq_true] at hfl
                      exact intBinApp_fresh hfl.1.2 hfl.2
                    · exact intBinApp_fresh hfl hfr
                  | _ => exact intBinApp_fresh hfl hfr
                | _ => exact intBinApp_fresh hfl hfr
              | _ => exact intBinApp_fresh hfl hfr
            · exact intBinApp_fresh hfl hfr
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | some c2 =>
          dsimp only
          cases hma : matchAddConst Γ right with
          | some p =>
            dsimp only; split
            · rename_i hbc
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (by simp [intLit, freshIn]) (matchAddConst_fresh hma hfr)
            · exact intBinApp_fresh hfl hfr
          | none =>
            dsimp only
            cases hms : matchSubConst Γ right with
            | some p =>
              dsimp only; split
              · rename_i hbc
                obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                exact intBinApp_fresh (by simp [intLit, freshIn]) (matchSubConst_fresh hms hfr)
              · exact intBinApp_fresh hfl hfr
            | none =>
              dsimp only; split
              · cases right with
                | App rf ry =>
                  cases rf with
                  | App rbf rx =>
                    cases rbf with
                    | Builtin rb =>
                      cases rb <;> simp only [] <;> try exact intBinApp_fresh hfl hfr
                      split
                      · simp only [freshIn, Bool.and_eq_true] at hfr
                        exact intBinApp_fresh hfr.2 hfr.1.2
                      · exact intBinApp_fresh hfl hfr
                    | _ => exact intBinApp_fresh hfl hfr
                  | _ => exact intBinApp_fresh hfl hfr
                | _ => exact intBinApp_fresh hfl hfr
              · exact intBinApp_fresh hfl hfr
        | none => exact intBinApp_fresh hfl hfr
  · exact hf

omit sv in
mutual
  theorem integerAlgebraWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (avoid : List VarId)
      (hf : freshIn avoid e = true) : freshIn avoid (integerAlgebraWalk Γ e) = true := by
    match e with
    | .Let bindings body =>
      rw [integerAlgebraWalk]
      exact integerAlgebraBindings_fresh body
        (fun Γ' avoid' hf' => integerAlgebraWalk_fresh body Γ' avoid' hf')
        bindings (fun b _ Γ' avoid' hf' => integerAlgebraWalk_fresh b.2.1 Γ' avoid' hf')
        Γ avoid hf
    | .Lam x b =>
      rw [integerAlgebraWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, integerAlgebraWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .Fix x b =>
      rw [integerAlgebraWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, integerAlgebraWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .App f a =>
      rw [integerAlgebraWalk]
      apply integerAlgebraRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨integerAlgebraWalk_fresh f Γ avoid hf.1, integerAlgebraWalk_fresh a Γ avoid hf.2⟩
    | .Force b =>
      rw [integerAlgebraWalk]
      simp only [freshIn] at hf ⊢
      exact integerAlgebraWalk_fresh b Γ avoid hf
    | .Delay b =>
      rw [integerAlgebraWalk]
      simp only [freshIn] at hf ⊢
      exact integerAlgebraWalk_fresh b Γ avoid hf
    | .Constr tag fields =>
      rw [integerAlgebraWalk]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact integerAlgebraWalk_fresh c Γ avoid (hf c hc)
    | .Case scrut alts =>
      rw [integerAlgebraWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨integerAlgebraWalk_fresh scrut Γ avoid hf.1, ?_⟩
      have hf2 := hf.2
      rw [freshInList_iff] at hf2 ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact integerAlgebraWalk_fresh c Γ avoid (hf2 c hc)
    | .Var _ | .Lit _ | .Builtin _ | .Error => rw [integerAlgebraWalk]; exact hf
  termination_by exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem integerAlgebraBindings_fresh (body : Expr)
      (hb : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid body = true → freshIn avoid (integerAlgebraWalk Γ body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid b.2.1 = true → freshIn avoid (integerAlgebraWalk Γ b.2.1) = true) →
        ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid (.Let bindings body) = true →
          freshIn avoid (.Let (integerAlgebraBindings Γ bindings).1
            (integerAlgebraWalk (integerAlgebraBindings Γ bindings).2 body)) = true
    | [], _, Γ, avoid, hf => by
      rw [integerAlgebraBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ avoid hf
    | (x, r, er) :: rest, hr, Γ, avoid, hf => by
      rw [integerAlgebraBindings]
      simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      rw [freshIn_let_cons, freshIn_let_single]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hr _ (.head _) Γ avoid hfr, hxe⟩,
        integerAlgebraBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
          ((x, integerAlgebraWalk Γ r) :: Γ) (x :: avoid) hfrest⟩
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

/-! ## `FactRel` soundness of `integerAlgebraRewrite` -/

theorem integerAlgebraRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G Produces Γ e (integerAlgebraRewrite Γ e) := by
  unfold integerAlgebraRewrite
  split
  · rename_i b left right
    cases b
    all_goals try exact FactRel.refl _ _ _ _
    all_goals dsimp only
    · -- AddInteger
      cases hmr : matchZeroNeg right with
      | some y =>
        dsimp only; split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          rw [matchZeroNeg_some hmr]
          exact bin_neg_right_factRel rfl rfl hcond.1 hcond.2 fun ix iy hix hiy => by
            have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
            have hy_ok := cIntegerOk_of_natAbs_lt sv iy hiy
            have hny_ok := cIntegerOk_neg iy hiy
            refine ⟨.VCon (.Integer (ix - iy)), ?_, eval_sub_ok hx_ok hy_ok⟩
            rw [eval_add_ok hx_ok hny_ok, show ix + -iy = ix - iy by omega]
        · exact FactRel.refl _ _ _ _
      | none =>
        dsimp only
        cases hml : matchZeroNeg left with
        | some y =>
          dsimp only; split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            rw [matchZeroNeg_some hml]
            exact neg_add_left_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
          · exact FactRel.refl _ _ _ _
        | none =>
          dsimp only
          cases hbr : asBoundedIntLit right with
          | some c2 =>
            dsimp only
            obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
            cases hma : matchAddConst Γ left with
            | some p =>
              obtain ⟨x, c1⟩ := p
              dsimp only
              cases hbc : boundedIntConst (c1 + c2) with
              | none => exact FactRel.refl _ _ _ _
              | some c' =>
                dsimp only
                obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
                obtain ⟨rfl | rfl, hc1, hx⟩ := matchAddConst_some hma
                · refine reassoc_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                  have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                  have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                  have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                  have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 + c2) hc'
                  have h1_ok := cIntegerOk_add hix hc1
                  refine ⟨_, _, eval_add_ok hx_ok hc1_ok, eval_add_ok h1_ok hc2_ok, ?_⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [eval_add_ok hx_ok hc'_ok, show ix + (c1 + c2) = ix + c1 + c2 by omega]
                · refine reassoc_lx_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                  have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                  have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                  have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                  have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 + c2) hc'
                  have h1_ok := cIntegerOk_add hc1 hix
                  refine ⟨_, _, eval_add_ok hc1_ok hx_ok, eval_add_ok h1_ok hc2_ok, ?_⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [eval_add_ok hx_ok hc'_ok, show ix + (c1 + c2) = c1 + ix + c2 by omega]
            | none =>
              dsimp only
              cases hms : matchSubConst Γ left with
              | none => exact FactRel.refl _ _ _ _
              | some p =>
                obtain ⟨x, c1⟩ := p
                dsimp only
                cases hbc : boundedIntConst (c2 - c1) with
                | none => exact FactRel.refl _ _ _ _
                | some c' =>
                  dsimp only
                  obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
                  obtain ⟨rfl, hc1, hx⟩ := matchSubConst_some hms
                  refine reassoc_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                  have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                  have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                  have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                  have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
                  have h1_ok := cIntegerOk_sub hix hc1
                  refine ⟨_, _, eval_sub_ok hx_ok hc1_ok, eval_add_ok h1_ok hc2_ok, ?_⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [eval_add_ok hx_ok hc'_ok, show ix + (c2 - c1) = ix - c1 + c2 by omega]
          | none =>
            dsimp only
            cases hbl : asBoundedIntLit left with
            | none => exact FactRel.refl _ _ _ _
            | some c2 =>
              dsimp only
              obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbl
              cases hma : matchAddConst Γ right with
              | some p =>
                obtain ⟨x, c1⟩ := p
                dsimp only
                cases hbc : boundedIntConst (c1 + c2) with
                | none => exact FactRel.refl _ _ _ _
                | some c' =>
                  dsimp only
                  obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
                  obtain ⟨rfl | rfl, hc1, hx⟩ := matchAddConst_some hma
                  · refine reassoc_c_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                    have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                    have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                    have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                    have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 + c2) hc'
                    have h1_ok := cIntegerOk_add hix hc1
                    refine ⟨_, _, eval_add_ok hx_ok hc1_ok, eval_add_ok hc2_ok h1_ok, ?_⟩
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [eval_add_ok hx_ok hc'_ok, show ix + (c1 + c2) = c2 + (ix + c1) by omega]
                  · refine reassoc_c_lx_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                    have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                    have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                    have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                    have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 + c2) hc'
                    have h1_ok := cIntegerOk_add hc1 hix
                    refine ⟨_, _, eval_add_ok hc1_ok hx_ok, eval_add_ok hc2_ok h1_ok, ?_⟩
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [eval_add_ok hx_ok hc'_ok, show ix + (c1 + c2) = c2 + (c1 + ix) by omega]
              | none =>
                dsimp only
                cases hms : matchSubConst Γ right with
                | none => exact FactRel.refl _ _ _ _
                | some p =>
                  obtain ⟨x, c1⟩ := p
                  dsimp only
                  cases hbc : boundedIntConst (c2 - c1) with
                  | none => exact FactRel.refl _ _ _ _
                  | some c' =>
                    dsimp only
                    obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
                    obtain ⟨rfl, hc1, hx⟩ := matchSubConst_some hms
                    refine reassoc_c_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                    have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                    have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                    have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                    have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
                    have h1_ok := cIntegerOk_sub hix hc1
                    refine ⟨_, _, eval_sub_ok hx_ok hc1_ok, eval_add_ok hc2_ok h1_ok, ?_⟩
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [eval_add_ok hx_ok hc'_ok, show ix + (c2 - c1) = c2 + (ix - c1) by omega]
    · -- SubtractInteger
      cases hm : matchZeroNeg right with
      | some y =>
        dsimp only; split
        · rename_i h0
          split
          · rename_i hbound
            rw [isIntegerLiteral_eq h0, matchZeroNeg_some hm]
            exact double_neg_factRel hbound
          · exact FactRel.refl _ _ _ _
        · split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            rw [matchZeroNeg_some hm]
            exact bin_neg_right_factRel rfl rfl hcond.1.2 hcond.2 fun ix iy hix hiy => by
              have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
              have hy_ok := cIntegerOk_of_natAbs_lt sv iy hiy
              have hny_ok := cIntegerOk_neg iy hiy
              refine ⟨.VCon (.Integer (ix + iy)), ?_, eval_add_ok hx_ok hy_ok⟩
              rw [eval_sub_ok hx_ok hny_ok, show ix - -iy = ix + iy by omega]
          · exact FactRel.refl _ _ _ _
      | none =>
        dsimp only
        cases hbr : asBoundedIntLit right with
        | none => exact FactRel.refl _ _ _ _
        | some c2 =>
          dsimp only
          obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
          cases hma : matchAddConst Γ left with
          | some p =>
            obtain ⟨x, c1⟩ := p
            dsimp only
            cases hbc : boundedIntConst (c1 - c2) with
            | none => exact FactRel.refl _ _ _ _
            | some c' =>
              dsimp only
              obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
              obtain ⟨rfl | rfl, hc1, hx⟩ := matchAddConst_some hma
              · refine reassoc_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 - c2) hc'
                have h1_ok := cIntegerOk_add hix hc1
                refine ⟨_, _, eval_add_ok hx_ok hc1_ok, eval_sub_ok h1_ok hc2_ok, ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [eval_add_ok hx_ok hc'_ok, show ix + (c1 - c2) = ix + c1 - c2 by omega]
              · refine reassoc_lx_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 - c2) hc'
                have h1_ok := cIntegerOk_add hc1 hix
                refine ⟨_, _, eval_add_ok hc1_ok hx_ok, eval_sub_ok h1_ok hc2_ok, ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [eval_add_ok hx_ok hc'_ok, show ix + (c1 - c2) = c1 + ix - c2 by omega]
          | none =>
            dsimp only
            cases hms : matchSubConst Γ left with
            | none => exact FactRel.refl _ _ _ _
            | some p =>
              obtain ⟨x, c1⟩ := p
              dsimp only
              cases hbc : boundedIntConst (c1 + c2) with
              | none => exact FactRel.refl _ _ _ _
              | some c' =>
                dsimp only
                obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
                obtain ⟨rfl, hc1, hx⟩ := matchSubConst_some hms
                refine reassoc_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 + c2) hc'
                have h1_ok := cIntegerOk_sub hix hc1
                refine ⟨_, _, eval_sub_ok hx_ok hc1_ok, eval_sub_ok h1_ok hc2_ok, ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [eval_sub_ok hx_ok hc'_ok, show ix - (c1 + c2) = ix - c1 - c2 by omega]
    · -- MultiplyInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
        cases hmm : matchMulConst Γ left with
        | none => exact FactRel.refl _ _ _ _
        | some p =>
          obtain ⟨x, c1⟩ := p
          dsimp only
          cases hbc : boundedIntConst (c1 * c2) with
          | none => exact FactRel.refl _ _ _ _
          | some c' =>
            dsimp only
            obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
            obtain ⟨rfl | rfl, hc1, hx⟩ := matchMulConst_some hmm
            · refine reassoc_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
              have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
              have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
              have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
              have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 * c2) hc'
              have h1_ok := cIntegerOk_mul hix hc1
              refine ⟨_, _, eval_mul_ok hx_ok hc1_ok, eval_mul_ok h1_ok hc2_ok, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [eval_mul_ok hx_ok hc'_ok, Int.mul_assoc]
            · refine reassoc_lx_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
              have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
              have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
              have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
              have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 * c2) hc'
              have h1_ok := cIntegerOk_mul hc1 hix
              refine ⟨_, _, eval_mul_ok hc1_ok hx_ok, eval_mul_ok h1_ok hc2_ok, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [eval_mul_ok hx_ok hc'_ok, Int.mul_comm c1 ix, Int.mul_assoc]
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => exact FactRel.refl _ _ _ _
        | some c2 =>
          dsimp only
          obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbl
          cases hmm : matchMulConst Γ right with
          | none => exact FactRel.refl _ _ _ _
          | some p =>
            obtain ⟨x, c1⟩ := p
            dsimp only
            cases hbc : boundedIntConst (c1 * c2) with
            | none => exact FactRel.refl _ _ _ _
            | some c' =>
              dsimp only
              obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
              obtain ⟨rfl | rfl, hc1, hx⟩ := matchMulConst_some hmm
              · refine reassoc_c_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 * c2) hc'
                have h1_ok := cIntegerOk_mul hix hc1
                refine ⟨_, _, eval_mul_ok hx_ok hc1_ok, eval_mul_ok hc2_ok h1_ok, ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [eval_mul_ok hx_ok hc'_ok, Int.mul_comm c2 (ix * c1), Int.mul_assoc]
              · refine reassoc_c_lx_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
                have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 * c2) hc'
                have h1_ok := cIntegerOk_mul hc1 hix
                refine ⟨_, _, eval_mul_ok hc1_ok hx_ok, eval_mul_ok hc2_ok h1_ok, ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [eval_mul_ok hx_ok hc'_ok, Int.mul_comm c2 (c1 * ix),
                  Int.mul_comm c1 ix, Int.mul_assoc]
    all_goals
      -- EqualsInteger, LessThanInteger, LessThanEqualsInteger
      (cases hbr : asBoundedIntLit right with
       | some c2 =>
         dsimp only
         obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
         cases hma : matchAddConst Γ left with
         | some p =>
           obtain ⟨x, c1⟩ := p
           dsimp only
           cases hbc : boundedIntConst (c2 - c1) with
           | none => exact FactRel.refl _ _ _ _
           | some c' =>
             dsimp only
             obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
             obtain ⟨rfl | rfl, hc1, hx⟩ := matchAddConst_some hma
             · refine reassoc_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
               have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
               have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
               have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
               have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
               have h1_ok := cIntegerOk_add hix hc1
               refine ⟨_, _, eval_add_ok hx_ok hc1_ok, eval_cmp_ok rfl h1_ok hc2_ok, ?_⟩
               simp only [Bool.false_eq_true, ↓reduceIte]
               rw [eval_cmp_ok (hx := hx_ok) (hy := hc'_ok), evalCmpBool_add_right (x := ix)] <;> rfl
             · refine reassoc_lx_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
               have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
               have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
               have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
               have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
               have h1_ok := cIntegerOk_add hc1 hix
               refine ⟨_, _, eval_add_ok hc1_ok hx_ok, eval_cmp_ok rfl h1_ok hc2_ok, ?_⟩
               simp only [Bool.false_eq_true, ↓reduceIte]
               rw [eval_cmp_ok (hx := hx_ok) (hy := hc'_ok), Int.add_comm c1 ix,
                 evalCmpBool_add_right (x := ix)] <;> rfl
         | none =>
           dsimp only
           cases hms : matchSubConst Γ left with
           | some p =>
             obtain ⟨x, c1⟩ := p
             dsimp only
             cases hbc : boundedIntConst (c2 + c1) with
             | none => exact FactRel.refl _ _ _ _
             | some c' =>
               dsimp only
               obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
               obtain ⟨rfl, hc1, hx⟩ := matchSubConst_some hms
               refine reassoc_xr_factRel (rhsLeft := false) rfl rfl rfl hx fun ix hix => ?_
               have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
               have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
               have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
               have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 + c1) hc'
               have h1_ok := cIntegerOk_sub hix hc1
               refine ⟨_, _, eval_sub_ok hx_ok hc1_ok, eval_cmp_ok rfl h1_ok hc2_ok, ?_⟩
               simp only [Bool.false_eq_true, ↓reduceIte]
               rw [eval_cmp_ok (hx := hx_ok) (hy := hc'_ok), evalCmpBool_sub_right (x := ix)] <;> rfl
           | none =>
             dsimp only
             split
             · rename_i hc0
               have hc2_0 : c2 = 0 := by simpa using hc0
               subst hc2_0
               cases left with
               | App lf ly =>
                 cases lf with
                 | App lbf lx =>
                   cases lbf with
                   | Builtin lb =>
                     cases lb <;> simp only [] <;> try exact FactRel.refl _ _ _ _
                     split
                     · rename_i hcond
                       simp only [Bool.and_eq_true] at hcond
                       exact cmp_sub_zero_right_factRel rfl hcond.1 hcond.2
                     · exact FactRel.refl _ _ _ _
                   | _ => exact FactRel.refl _ _ _ _
                 | _ => exact FactRel.refl _ _ _ _
               | _ => exact FactRel.refl _ _ _ _
             · exact FactRel.refl _ _ _ _
       | none =>
         dsimp only
         cases hbl : asBoundedIntLit left with
         | none => exact FactRel.refl _ _ _ _
         | some c2 =>
           dsimp only
           obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbl
           cases hma : matchAddConst Γ right with
           | some p =>
             obtain ⟨x, c1⟩ := p
             dsimp only
             cases hbc : boundedIntConst (c2 - c1) with
             | none => exact FactRel.refl _ _ _ _
             | some c' =>
               dsimp only
               obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
               obtain ⟨rfl | rfl, hc1, hx⟩ := matchAddConst_some hma
               · refine reassoc_c_xr_factRel (rhsLeft := true) rfl rfl rfl hx fun ix hix => ?_
                 have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                 have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                 have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                 have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
                 have h1_ok := cIntegerOk_add hix hc1
                 refine ⟨_, _, eval_add_ok hx_ok hc1_ok, eval_cmp_ok rfl hc2_ok h1_ok, ?_⟩
                 simp only [↓reduceIte]
                 rw [eval_cmp_ok (hx := hc'_ok) (hy := hx_ok), evalCmpBool_add_left (x := ix)] <;> rfl
               · refine reassoc_c_lx_factRel (rhsLeft := true) rfl rfl rfl hx fun ix hix => ?_
                 have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                 have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                 have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                 have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
                 have h1_ok := cIntegerOk_add hc1 hix
                 refine ⟨_, _, eval_add_ok hc1_ok hx_ok, eval_cmp_ok rfl hc2_ok h1_ok, ?_⟩
                 simp only [↓reduceIte]
                 rw [eval_cmp_ok (hx := hc'_ok) (hy := hx_ok), Int.add_comm c1 ix,
                   evalCmpBool_add_left (x := ix)] <;> rfl
           | none =>
             dsimp only
             cases hms : matchSubConst Γ right with
             | some p =>
               obtain ⟨x, c1⟩ := p
               dsimp only
               cases hbc : boundedIntConst (c2 + c1) with
               | none => exact FactRel.refl _ _ _ _
               | some c' =>
                 dsimp only
                 obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
                 obtain ⟨rfl, hc1, hx⟩ := matchSubConst_some hms
                 refine reassoc_c_xr_factRel (rhsLeft := true) rfl rfl rfl hx fun ix hix => ?_
                 have hx_ok := cIntegerOk_of_natAbs_lt sv ix hix
                 have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                 have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                 have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 + c1) hc'
                 have h1_ok := cIntegerOk_sub hix hc1
                 refine ⟨_, _, eval_sub_ok hx_ok hc1_ok, eval_cmp_ok rfl hc2_ok h1_ok, ?_⟩
                 simp only [↓reduceIte]
                 rw [eval_cmp_ok (hx := hc'_ok) (hy := hx_ok), evalCmpBool_sub_left (x := ix)] <;> rfl
             | none =>
               dsimp only
               split
               · rename_i hc0
                 have hc2_0 : c2 = 0 := by simpa using hc0
                 subst hc2_0
                 cases right with
                 | App rf ry =>
                   cases rf with
                   | App rbf rx =>
                     cases rbf with
                     | Builtin rb =>
                       cases rb <;> simp only [] <;> try exact FactRel.refl _ _ _ _
                       split
                       · rename_i hcond
                         simp only [Bool.and_eq_true] at hcond
                         exact cmp_sub_zero_left_factRel rfl hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
                       · exact FactRel.refl _ _ _ _
                     | _ => exact FactRel.refl _ _ _ _
                   | _ => exact FactRel.refl _ _ _ _
                 | _ => exact FactRel.refl _ _ _ _
               · exact FactRel.refl _ _ _ _)
  · exact FactRel.refl _ _ _ _

/-! ## `FactRel` soundness of `integerAlgebraWalk` -/

theorem integerAlgebraBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) Produces Γ body (integerAlgebraWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
      freshIn avoid body = true → freshIn avoid (integerAlgebraWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) Produces Γ b.2.1 (integerAlgebraWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid b.2.1 = true → freshIn avoid (integerAlgebraWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) Produces Γ (.Let bindings body)
          (.Let (integerAlgebraBindings Γ bindings).1
            (integerAlgebraWalk (integerAlgebraBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [integerAlgebraBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [integerAlgebraBindings]
    simp only []
    have ih := integerAlgebraBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, integerAlgebraWalk Γ r) :: Γ)
    exact ((FactRel.let_single (er := er) (integerAlgebraWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih (fun _ _ _ _ _ _ hp => hp)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem integerAlgebraWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) Produces Γ e (integerAlgebraWalk Γ e) := by
  match e with
  | .Let bindings body =>
    rw [integerAlgebraWalk]
    exact integerAlgebraBindings_factRel body
      (fun Γ' => integerAlgebraWalk_factRel body Γ')
      (fun Γ' avoid' hf' => integerAlgebraWalk_fresh body Γ' avoid' hf')
      bindings
      (fun b hb Γ' => integerAlgebraWalk_factRel b.2.1 Γ')
      (fun b hb Γ' avoid' hf' => integerAlgebraWalk_fresh b.2.1 Γ' avoid' hf') Γ
  | .Lam x b =>
    rw [integerAlgebraWalk]
    exact (integerAlgebraWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [integerAlgebraWalk]
    cases b with
    | Lam x inner =>
      rw [integerAlgebraWalk]
      exact (integerAlgebraWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [integerAlgebraWalk]
    refine ((integerAlgebraWalk_factRel f Γ).app (integerAlgebraWalk_factRel a Γ)).trans
      (integerAlgebraRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨integerAlgebraWalk_fresh f Γ env hf.1, integerAlgebraWalk_fresh a Γ env hf.2⟩
  | .Force b =>
    rw [integerAlgebraWalk]
    exact (integerAlgebraWalk_factRel b Γ).force
  | .Delay b =>
    rw [integerAlgebraWalk]
    exact (integerAlgebraWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [integerAlgebraWalk]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => integerAlgebraWalk_factRel c Γ)
  | .Case scrut alts =>
    rw [integerAlgebraWalk]
    exact FactRel.case (integerAlgebraWalk_factRel scrut Γ)
      (listRel_attach_map alts _ fun c _ => integerAlgebraWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [integerAlgebraWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts

/-- Extended integer algebra and comparison normalization refines its input under
    every semantics variant. -/
theorem integerAlgebra_refines (e : Expr) : MIRCtxRefines e (integerAlgebra e) := by
  unfold integerAlgebra
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (integerAlgebraWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
