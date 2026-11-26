import LeanClassics.RS12Tree
import LeanClassics.PiWalkS

/-!
# Rosser-Schoenfeld Theorem 12 below `1.01e7`, unconditionally: `ψ(x) < c₀ x` for `0 < x < 10106809`

`c₀ = cN / cD = 1.03883` (read from upstream PNT+ by `scripts/rs_theorem12/gen_lean.py`).

* **Low** (`0 < x < 4097`): `ψ(n) = log lcm(1..n)` (Mathlib `Chebyshev.psi_eq_log_lcmUpto`), and the kernel walk `lw`
  checks `lcm(1..n) · B^n < A^n` for every `n ≤ 4096` with `A / B ≤ exp c₀` (20-term Taylor sum). The tightest
  point is `n = 113` (`ψ(113) / 113 = 1.0388206`).
* **Mid** (`4097 ≤ x < 10106809`): on each chunk `[a, b)` of the grid `g`,
  `ψ(x) ≤ θ(x) + ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/5})` (Mathlib), `θ(x) ≤ θ(b - 1) ≤ T_b` with `T` carried along the
  grid from exact prime counts (`T_b ≥ T_a + (π-count difference) · log b`), the roots bounded by the low range
  (`x^{1/j} ≤ r_j ≤ 4096`), and the kernel checks `T_b + c₀ (r₂ + r₃ + r₅) < c₀ a`. Prime counts: the fine grid
  below `1256809` is re-walked with `PiWalkS.gw`; above, the grid is PiWalkS's own and the counts are
  `PiWalkS.count_at`. `log b` is carried as `λ_b ≥ λ_a + t + t²/2 + t³/(1-t)`, `t = (b-a)/b`, from `log 64 ≤ 6 · 0.6931471808`.
-/

open Real Finset

noncomputable section

namespace LeanClassics.RS12

open LeanClassics.RobinPrimorialUncond (ST theta_eq_ST ST_succ)

/-- `c₀` as the real `cN / cD`. -/
def cR : ℝ := (cN : ℝ) / cD

lemma cR_eq : cR = 103883 / 100000 := by norm_num [cR, cN, cD]

lemma cR_pos : 0 < cR := by rw [cR_eq]; norm_num

/-! ### Low range: the lcm walk -/

/-- `lcm(1..n)`, by recursion. -/
def lcmRec : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmRec n) (n + 1)

lemma lcmRec_eq (n : ℕ) : lcmRec n = Nat.lcmUpto n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lcmRec, ih, Nat.lcmUpto, Nat.lcmUpto, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.lcm_insert, id, lcm_comm]
    rfl

lemma lw_sound : ∀ f n, 1 ≤ n → lw f n (lcmRec (n - 1)) (A ^ (n - 1)) (B ^ (n - 1)) ≠ 0 →
    (∀ m, n ≤ m → m < n + f → lcmRec m * B ^ m < A ^ m) ∧
      lw f n (lcmRec (n - 1)) (A ^ (n - 1)) (B ^ (n - 1)) = lcmRec (n + f - 1) := by
  intro f
  induction f with
  | zero =>
    intro n _ _
    exact ⟨fun m h1 h2 => absurd h2 (by omega), by simp [lw]⟩
  | succ f ih =>
    intro n hn hne
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have e1 : Nat.lcm (lcmRec p) (p + 1) = lcmRec (p + 1) := rfl
    have e2 : A ^ p * A = A ^ (p + 1) := (pow_succ A p).symm
    have e3 : B ^ p * B = B ^ (p + 1) := (pow_succ B p).symm
    simp only [Nat.add_sub_cancel] at hne ⊢
    simp only [lw, e1, e2, e3] at hne ⊢
    cases hb : Nat.blt (lcmRec (p + 1) * B ^ (p + 1)) (A ^ (p + 1))
    · simp [hb] at hne
    · simp only [hb, cond_true] at hne ⊢
      have ih' := ih (p + 2) (by omega)
      simp only [show p + 2 - 1 = p + 1 from rfl] at ih'
      obtain ⟨h1, h2⟩ := ih' hne
      refine ⟨fun m hm1 hm2 => ?_, by rw [h2]; congr 1; omega⟩
      rcases Nat.eq_or_lt_of_le hm1 with h | h
      · subst h; exact Nat.blt_eq.mp hb
      · exact h1 m (by omega) (by omega)

/-- One low chunk: from a certified `lcm(1..e)` literal to the next. -/
lemma low_chunk {f s e e' L R : ℕ} (hs : e + 1 = s) (he' : s + f = e' + 1) (hL : lcmRec e = L)
    (hR : lw f s L (A ^ e) (B ^ e) = R) (hR0 : R ≠ 0) :
    (∀ m, s ≤ m → m < s + f → lcmRec m * B ^ m < A ^ m) ∧ lcmRec e' = R := by
  subst hs hL
  have h := lw_sound f (e + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  obtain ⟨h1, h2⟩ := h (by rw [hR]; exact hR0)
  refine ⟨h1, ?_⟩
  rw [← hR, h2]; congr 1; omega

theorem low_all : ∀ m, 1 ≤ m → m ≤ 4096 → lcmRec m * B ^ m < A ^ m := by
  have c1 := low_chunk (s := 1) (e := 0) (e' := 512) rfl rfl rfl low_1 (by norm_num)
  have c2 := low_chunk (s := 513) (e' := 1024) rfl rfl c1.2 low_513 (by norm_num)
  have c3 := low_chunk (s := 1025) (e' := 1536) rfl rfl c2.2 low_1025 (by norm_num)
  have c4 := low_chunk (s := 1537) (e' := 2048) rfl rfl c3.2 low_1537 (by norm_num)
  have c5 := low_chunk (s := 2049) (e' := 2560) rfl rfl c4.2 low_2049 (by norm_num)
  have c6 := low_chunk (s := 2561) (e' := 3072) rfl rfl c5.2 low_2561 (by norm_num)
  have c7 := low_chunk (s := 3073) (e' := 3584) rfl rfl c6.2 low_3073 (by norm_num)
  have c8 := low_chunk (s := 3585) (e' := 4096) rfl rfl c7.2 low_3585 (by norm_num)
  intro m h1 h2
  rcases lt_or_ge m 513 with h | h
  · exact c1.1 m h1 h
  rcases lt_or_ge m 1025 with h' | h'
  · exact c2.1 m h h'
  rcases lt_or_ge m 1537 with h | h
  · exact c3.1 m h' h
  rcases lt_or_ge m 2049 with h' | h'
  · exact c4.1 m h h'
  rcases lt_or_ge m 2561 with h | h
  · exact c5.1 m h' h
  rcases lt_or_ge m 3073 with h' | h'
  · exact c6.1 m h h'
  rcases lt_or_ge m 3585 with h | h
  · exact c7.1 m h' h
  · exact c8.1 m h (by omega)

/-- `A / B ≤ exp c₀`: the 20-term Taylor sum of `exp c₀` is above `A / B`. -/
lemma AB_le : (A : ℝ) / B ≤ Real.exp cR := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg cR_pos.le 20)
  rw [cR_eq]
  norm_num [Finset.sum_range_succ, Nat.factorial, A, B]

lemma log_AB_le : Real.log ((A : ℝ) / B) ≤ cR := by
  have hpos : (0 : ℝ) < (A : ℝ) / B := by norm_num [A, B]
  calc Real.log ((A : ℝ) / B) ≤ Real.log (Real.exp cR) := Real.log_le_log hpos AB_le
    _ = cR := Real.log_exp cR

/-- `ψ(n) < c₀ n` for `1 ≤ n ≤ 4096`. -/
lemma psi_nat_lt {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 4096) : Chebyshev.psi n < cR * n := by
  have hw := low_all n h1 h2
  rw [Chebyshev.psi_eq_log_lcmUpto, ← lcmRec_eq]
  have hB : (0 : ℝ) < (B : ℝ) := by norm_num [B]
  have hL : (0 : ℝ) < (lcmRec n : ℝ) := by
    rw [lcmRec_eq]; exact_mod_cast Nat.lcmUpto_pos n
  have hw' : (lcmRec n : ℝ) * (B : ℝ) ^ n < (A : ℝ) ^ n := by exact_mod_cast hw
  have hlt : (lcmRec n : ℝ) < ((A : ℝ) / B) ^ n := by
    rw [div_pow, lt_div_iff₀ (pow_pos hB n)]; exact hw'
  have h3 : Real.log (lcmRec n : ℝ) < Real.log (((A : ℝ) / B) ^ n) := Real.log_lt_log hL hlt
  rw [Real.log_pow] at h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [log_AB_le]

/-- **Low range**: `ψ(x) < c₀ x` for `0 < x < 4097`. -/
theorem psi_lt_low {x : ℝ} (hx : 0 < x) (h : x < 4097) : Chebyshev.psi x < cR * x := by
  rcases lt_or_ge x 2 with h2 | h2
  · rw [Chebyshev.psi_eq_zero_of_lt_two h2]; exact mul_pos cR_pos hx
  set n := ⌊x⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hn2 : n ≤ 4096 := by
    have : n < 4097 := (Nat.floor_lt hx.le).mpr (by exact_mod_cast h)
    omega
  rw [Chebyshev.psi_eq_psi_coe_floor, ← hn]
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx.le
  calc Chebyshev.psi n < cR * n := psi_nat_lt hn1 hn2
    _ ≤ cR * x := mul_le_mul_of_nonneg_left hnx cR_pos.le

lemma psi_le_low {y : ℝ} (hy : 0 ≤ y) (h : y < 4097) : Chebyshev.psi y ≤ cR * y := by
  rcases hy.lt_or_eq with h0 | h0
  · exact (psi_lt_low h0 h).le
  · subst h0; rw [Chebyshev.psi_eq_zero_of_le_one (by norm_num)]; simp

/-! ### Mid range: the prime-sum chain -/

/-- The scale of `lam`. -/
abbrev Dl : ℝ := 1000000000000

/-- The scale of `Tn`. -/
abbrev Dt : ℝ := 1000000

lemma ST_mono {m n : ℕ} (h : m ≤ n) : ST m ≤ ST n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [ST_succ]
    have : (0 : ℝ) ≤ if n.Prime then Real.log (n : ℝ) else 0 := by
      split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      · exact le_rfl
    linarith

/-- `θ(b - 1) - θ(a - 1) ≤ (π-count difference) · log b`. -/
lemma ST_step (a : ℕ) (ha : 1 ≤ a) : ∀ d : ℕ, ST (a + d) ≤ ST a +
    ((Nat.count Nat.Prime (a + d) : ℝ) - Nat.count Nat.Prime a) * Real.log (a + d : ℕ) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, ST_succ, Nat.count_succ]
    have hl : Real.log ((a + d : ℕ) : ℝ) ≤ Real.log ((a + d + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by norm_cast; omega) (by norm_cast; omega)
    have hl0 : 0 ≤ Real.log ((a + d : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
    have hc : (Nat.count Nat.Prime a : ℝ) ≤ Nat.count Nat.Prime (a + d) := by
      exact_mod_cast Nat.count_monotone _ (by omega)
    have hk : (0 : ℝ) ≤ (Nat.count Nat.Prime (a + d) : ℝ) - Nat.count Nat.Prime a := by linarith
    have hm := mul_le_mul_of_nonneg_left hl hk
    have hm1 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ (Nat.count Nat.Prime (a + d) : ℝ) + 1 - Nat.count Nat.Prime a)
    split_ifs with hp
    · push_cast at hm1 ⊢
      push_cast at ih hm
      nlinarith
    · push_cast at hm ⊢
      push_cast at ih
      nlinarith

/-- One `log` step: `log b ≤ log a + t + t²/2 + t³/(1-t)` with `t = (b - a)/b`, in the kernel's integer form. -/
lemma log_step {a b la lb : ℕ} (ha : 0 < a) (hab : a < b) (hl : Real.log a ≤ la / Dl)
    (hs : logStep la lb a b = true) : Real.log b ≤ lb / Dl := by
  unfold logStep at hs
  rw [Nat.ble_eq] at hs
  have hs' : (la : ℝ) * (2 * b * b * a) + 1000000000000 * (2 * a * b * ((b : ℝ) - a) + a * ((b : ℝ) - a) * ((b : ℝ) - a)
      + 2 * (((b : ℝ) - a) * ((b : ℝ) - a) * ((b : ℝ) - a))) ≤ lb * (2 * b * b * a) := by
    have := (Nat.cast_le (α := ℝ)).mpr hs
    push_cast [Nat.cast_sub hab.le] at this
    linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  set t : ℝ := ((b : ℝ) - a) / b with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hb'.le
  have ht1 : t < 1 := by rw [ht, div_lt_one hb']; linarith
  have h1t : 1 - t = (a : ℝ) / b := by rw [ht]; field_simp; ring
  have hser := Real.abs_log_sub_add_sum_range_le (show |t| < 1 by rw [abs_of_nonneg ht0]; exact ht1) 2
  rw [abs_of_nonneg ht0] at hser
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hser
  have hup := (abs_le.mp hser).1
  have hlogb : Real.log b = Real.log a - Real.log (1 - t) := by
    rw [h1t, Real.log_div ha'.ne' hb'.ne']; ring
  have key : Real.log b ≤ la / Dl + (t + t ^ 2 / 2 + t ^ 3 / (1 - t)) := by
    rw [hlogb]; norm_num at hup ⊢; linarith
  have hE : la / Dl + (t + t ^ 2 / 2 + t ^ 3 / (1 - t)) ≤ lb / Dl := by
    rw [h1t, ht]
    rw [div_add' _ _ _ (by norm_num : (Dl : ℝ) ≠ 0), div_le_div_iff₀ (by positivity) (by norm_num)]
    field_simp
    simp only [Dl]
    nlinarith [hs', mul_pos ha' hb', mul_pos hb' hb', mul_pos (mul_pos ha' hb') hb']
  linarith

/-- The chain state at grid index `k`. -/
def Inv (k : ℕ) : Prop :=
  Real.log (g.getD k 0 : ℝ) ≤ (lam.getD k 0 : ℝ) / Dl ∧ ST (g.getD k 0) ≤ (Tn.getD k 0 : ℝ) / Dt ∧
    Nat.count Nat.Prime (g.getD k 0) = C.getD k 0 ∧ 69 ≤ g.getD k 0

lemma base_parts : logStep lam64 (lam.getD 0 0) 64 69 = true ∧ g.getD 0 0 = 69 ∧ C.getD 0 0 = 19 ∧
    PiWalkS.Q * B ^ M0 < A ^ M0 ∧ M0 * cN * 1000000 ≤ Tn.getD 0 0 * cD := by
  have h := base_ok
  unfold base at h
  simpa only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, and_assoc] using h

lemma primorial_68 : primorial 68 = PiWalkS.Q := by decide +kernel

lemma inv_zero : Inv 0 := by
  obtain ⟨hl, hg, hc, hQ, hT⟩ := base_parts
  refine ⟨?_, ?_, ?_, by rw [hg]⟩
  · rw [hg]
    have h64 : Real.log ((64 : ℕ) : ℝ) ≤ (lam64 : ℝ) / Dl := by
      have : ((64 : ℕ) : ℝ) = 2 ^ 6 := by norm_num
      rw [this, Real.log_pow]
      have := Real.log_two_lt_d9
      norm_num [lam64, Dl] at this ⊢; linarith
    exact log_step (by norm_num) (by norm_num) h64 hl
  · rw [hg]
    have hST : ST 69 = Real.log (PiWalkS.Q : ℝ) := by
      rw [← theta_eq_ST 68, Chebyshev.theta_eq_log_primorial]
      simp [primorial_68]
    rw [hST]
    have hB : (0 : ℝ) < (B : ℝ) := by norm_num [B]
    have hQ' : (PiWalkS.Q : ℝ) * (B : ℝ) ^ M0 < (A : ℝ) ^ M0 := by exact_mod_cast hQ
    have hQpos : (0 : ℝ) < PiWalkS.Q := by norm_num [PiWalkS.Q]
    have hlt : (PiWalkS.Q : ℝ) < ((A : ℝ) / B) ^ M0 := by
      rw [div_pow, lt_div_iff₀ (pow_pos hB M0)]; exact hQ'
    have h3 : Real.log (PiWalkS.Q : ℝ) < M0 * Real.log ((A : ℝ) / B) := by
      rw [← Real.log_pow]; exact Real.log_lt_log hQpos hlt
    have hT' : (M0 : ℝ) * cN * 1000000 ≤ (Tn.getD 0 0 : ℝ) * cD := by exact_mod_cast hT
    have hcD : (0 : ℝ) < cD := by norm_num [cD]
    have h4 : (M0 : ℝ) * cR ≤ (Tn.getD 0 0 : ℝ) / Dt := by
      rw [cR, Dt, mul_div_assoc', div_le_div_iff₀ hcD (by norm_num)]; linarith
    have hM : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
    nlinarith [log_AB_le]
  · rw [hg, hc]; exact PiWalkS.count_69

/-- The parts of `chunk k`. -/
lemma chunk_parts {k : ℕ} (hk : k < K) :
    let a := g.getD k 0; let b := g.getD (k + 1) 0
    a < b ∧ logStep (lam.getD k 0) (lam.getD (k + 1) 0) a b = true ∧ C.getD k 0 ≤ C.getD (k + 1) 0 ∧
      Tn.getD k 0 * 1000000 + (C.getD (k + 1) 0 - C.getD k 0) * lam.getD (k + 1) 0 ≤ Tn.getD (k + 1) 0 * 1000000 ∧
      (a < 4097 ∨ (b ≤ r2.getD (k + 1) 0 * r2.getD (k + 1) 0 ∧
        b ≤ r3.getD (k + 1) 0 * r3.getD (k + 1) 0 * r3.getD (k + 1) 0 ∧
        b ≤ r5.getD (k + 1) 0 * r5.getD (k + 1) 0 * r5.getD (k + 1) 0 * r5.getD (k + 1) 0 * r5.getD (k + 1) 0 ∧
        r2.getD (k + 1) 0 ≤ 4096 ∧ r3.getD (k + 1) 0 ≤ 4096 ∧ r5.getD (k + 1) 0 ≤ 4096 ∧
        Tn.getD (k + 1) 0 * cD + cN * 1000000 * (r2.getD (k + 1) 0 + r3.getD (k + 1) 0 + r5.getD (k + 1) 0)
          < cN * 1000000 * a)) ∧
      (NF ≤ k ∨ (67 < a ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ b ≤ 20259001 ∧
        PiWalkS.gw ((b - a) / 2) a (C.getD k 0) = C.getD (k + 1) 0)) := by
  have h := chunk_all k hk
  unfold chunk chunkAt at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, and_assoc] using h

lemma coarse_at {i : ℕ} (hi : NF + i ≤ K) :
    g.getD (NF + i) 0 = PiWalkS.starts.getD (J0 + i) 0 ∧ C.getD (NF + i) 0 = PiWalkS.cs.getD (J0 + i) 0 := by
  have h := coarse_ok
  unfold coarse at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hlt : i < K + 1 - NF := by omega
  constructor
  · have := congrArg (fun l => l.getD i 0) h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take, hlt] using this
  · have := congrArg (fun l => l.getD i 0) h2
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take, hlt] using this

lemma J0_K : J0 + (K - NF) ≤ PiWalkS.K := by decide

lemma inv_succ {k : ℕ} (hk : k < K) (h : Inv k) : Inv (k + 1) := by
  unfold Inv at h ⊢
  obtain ⟨hl, hS, hc, h69⟩ := h
  obtain ⟨hab, hls, hcc, hT, -, hfine⟩ := chunk_parts hk
  set a := g.getD k 0 with ha
  set b := g.getD (k + 1) 0 with hb
  clear_value a b
  have ha0 : 0 < a := by omega
  have hl' := log_step ha0 hab hl hls
  -- the count at `b`
  have hcb : Nat.count Nat.Prime b = C.getD (k + 1) 0 := by
    rcases hfine with hNF | ⟨h67, hao, hbo, hb20, hgw⟩
    · obtain ⟨e1, e2⟩ := coarse_at (i := k + 1 - NF) (by omega)
      rw [show NF + (k + 1 - NF) = k + 1 by omega] at e1 e2
      rw [hb, e1, e2]
      exact PiWalkS.count_at _ (by have := J0_K; omega)
    · rw [PiWalkS.gw_sound _ _ _ h67 hao (by omega) hc.symm] at hgw
      rw [← hgw]; congr 1; omega
  refine ⟨hl', ?_, hcb, by omega⟩
  have hstep := ST_step a (by omega) (b - a)
  rw [show a + (b - a) = b by omega, hc, hcb] at hstep
  have hT' : (Tn.getD k 0 : ℝ) * 1000000 + ((C.getD (k + 1) 0 : ℝ) - C.getD k 0) * lam.getD (k + 1) 0
      ≤ (Tn.getD (k + 1) 0 : ℝ) * 1000000 := by
    have := (Nat.cast_le (α := ℝ)).mpr hT
    push_cast [Nat.cast_sub hcc] at this
    linarith
  have hcc' : (C.getD k 0 : ℝ) ≤ C.getD (k + 1) 0 := by exact_mod_cast hcc
  have hlogb0 : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  calc ST b ≤ ST a + ((C.getD (k + 1) 0 : ℝ) - C.getD k 0) * Real.log (b : ℝ) := hstep
    _ ≤ (Tn.getD k 0 : ℝ) / Dt + ((C.getD (k + 1) 0 : ℝ) - C.getD k 0) * ((lam.getD (k + 1) 0 : ℝ) / Dl) := by
        gcongr
    _ ≤ (Tn.getD (k + 1) 0 : ℝ) / Dt := by
        simp only [Dt, Dl]
        rw [div_add' _ _ _ (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]
        have : ((C.getD (k + 1) 0 : ℝ) - C.getD k 0) * ((lam.getD (k + 1) 0 : ℝ) / 1000000000000) * 1000000
            = ((C.getD (k + 1) 0 : ℝ) - C.getD k 0) * lam.getD (k + 1) 0 / 1000000 := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hcc') (Nat.cast_nonneg (α := ℝ) (lam.getD (k + 1) 0))]

theorem inv_all : ∀ k, k ≤ K → Inv k := by
  intro k
  induction k with
  | zero => intro _; exact inv_zero
  | succ k ih => intro hk; exact inv_succ (by omega) (ih (by omega))

lemma g_mono : ∀ i j, i ≤ j → j ≤ K → g.getD i 0 ≤ g.getD j 0 := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (chunk_parts (k := j) (by omega)).1.le

lemma root_le {x : ℝ} (hx : 0 ≤ x) {r j : ℕ} (hj : j ≠ 0) (h : x ≤ (r : ℝ) ^ j) :
    x ^ ((j : ℝ)⁻¹) ≤ r := by
  have := Real.rpow_le_rpow hx h (inv_nonneg.mpr (Nat.cast_nonneg j))
  rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg r) hj] at this

lemma psi_root_le_low {x : ℝ} (hx : 0 ≤ x) {r j : ℕ} (hj : j ≠ 0) (h : x ≤ (r : ℝ) ^ j) (hr : r ≤ 4096) :
    Chebyshev.psi (x ^ ((j : ℝ)⁻¹)) ≤ cR * r := by
  have h1 := root_le hx hj h
  have h0 : 0 ≤ x ^ ((j : ℝ)⁻¹) := Real.rpow_nonneg hx _
  have hr' : (r : ℝ) ≤ 4096 := by exact_mod_cast hr
  calc Chebyshev.psi (x ^ ((j : ℝ)⁻¹)) ≤ cR * x ^ ((j : ℝ)⁻¹) := psi_le_low h0 (by linarith)
    _ ≤ cR * r := mul_le_mul_of_nonneg_left h1 cR_pos.le

/-- One mid chunk: `ψ(x) < c₀ x` on `[g k, g (k+1))` once `g k ≥ 4097`. -/
lemma psi_lt_chunk {k : ℕ} (hk : k < K) (ha : 4097 ≤ g.getD k 0) {x : ℝ} (hx1 : (g.getD k 0 : ℝ) ≤ x)
    (hx2 : x < g.getD (k + 1) 0) : Chebyshev.psi x < cR * x := by
  obtain ⟨-, hS, -, -⟩ := inv_all (k + 1) (by omega)
  obtain ⟨hab, -, -, -, hroot, -⟩ := chunk_parts hk
  rcases hroot with h | ⟨h2, h3, h5, hr2, hr3, hr5, hm⟩
  · exact absurd h (not_lt.mpr ha)
  set a := g.getD k 0 with hadef
  set b := g.getD (k + 1) 0 with hbdef
  clear_value a b
  have hx0 : 0 ≤ x := le_trans (by positivity) hx1
  have hxb : x ≤ (b : ℝ) := hx2.le
  -- θ(x) ≤ ST b
  have hθ : Chebyshev.theta x ≤ ST b := by
    rw [Chebyshev.theta_eq_theta_coe_floor, theta_eq_ST]
    apply ST_mono
    have : ⌊x⌋₊ < b := (Nat.floor_lt hx0).mpr hx2
    omega
  have p2 := psi_root_le_low hx0 (j := 2) (r := r2.getD (k + 1) 0) (by norm_num)
    (by
      have hb2 : b ≤ r2.getD (k + 1) 0 ^ 2 := by rw [show ∀ r : ℕ, r ^ 2 = r*r from fun r => by ring]; exact h2
      have : (b : ℝ) ≤ (r2.getD (k + 1) 0 : ℝ) ^ 2 := by exact_mod_cast hb2
      linarith) hr2
  have p3 := psi_root_le_low hx0 (j := 3) (r := r3.getD (k + 1) 0) (by norm_num)
    (by
      have hb3 : b ≤ r3.getD (k + 1) 0 ^ 3 := by rw [show ∀ r : ℕ, r ^ 3 = r*r*r from fun r => by ring]; exact h3
      have : (b : ℝ) ≤ (r3.getD (k + 1) 0 : ℝ) ^ 3 := by exact_mod_cast hb3
      linarith) hr3
  have p5 := psi_root_le_low hx0 (j := 5) (r := r5.getD (k + 1) 0) (by norm_num)
    (by
      have hb5 : b ≤ r5.getD (k + 1) 0 ^ 5 := by rw [show ∀ r : ℕ, r ^ 5 = r*r*r*r*r from fun r => by ring]; exact h5
      have : (b : ℝ) ≤ (r5.getD (k + 1) 0 : ℝ) ^ 5 := by exact_mod_cast hb5
      linarith) hr5
  have hsub := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  simp only [Nat.cast_ofNat] at p2 p3 p5
  have hm' : (Tn.getD (k + 1) 0 : ℝ) * cD + cN * 1000000 * ((r2.getD (k + 1) 0 : ℝ) + r3.getD (k + 1) 0 +
      r5.getD (k + 1) 0) < cN * 1000000 * a := by exact_mod_cast hm
  have hcD : (0 : ℝ) < cD := by norm_num [cD]
  have key : (Tn.getD (k + 1) 0 : ℝ) / Dt + cR * ((r2.getD (k + 1) 0 : ℝ) + r3.getD (k + 1) 0 + r5.getD (k + 1) 0)
      < cR * a := by
    simp only [cR, Dt]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ (by norm_num) hcD.ne',
      div_lt_div_iff₀ (by positivity) hcD]
    nlinarith
  have hax : cR * a ≤ cR * x := mul_le_mul_of_nonneg_left hx1 cR_pos.le
  nlinarith

/-- `g` passes through `4097`. -/
lemma g_4097 : ∃ k4, k4 ≤ K ∧ g.getD k4 0 = 4097 := ⟨_, by decide, g_K4⟩

/-- **Mid range**: `ψ(x) < c₀ x` for `4097 ≤ x < 10106809`. -/
theorem psi_lt_mid {x : ℝ} (h1 : 4097 ≤ x) (h2 : x < 10106809) : Chebyshev.psi x < cR * x := by
  obtain ⟨k4, hk4, hg4⟩ := g_4097
  have hx0 : 0 ≤ x := by linarith
  set m := ⌊x⌋₊ with hm
  have hm1 : 4097 ≤ m := Nat.le_floor (by exact_mod_cast h1)
  have hm2 : m < g.getD K 0 := by
    rw [g_K]; exact (Nat.floor_lt hx0).mpr (by exact_mod_cast h2)
  have key : ∀ j, k4 ≤ j → j ≤ K → m < g.getD j 0 →
      ∃ k, k4 ≤ k ∧ k < j ∧ g.getD k 0 ≤ m ∧ m < g.getD (k + 1) 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _ h; omega
    | succ j hj ih =>
      intro hjK h
      by_cases hmj : m < g.getD j 0
      · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ih (by omega) hmj
        exact ⟨k, hk1, by omega, hk3, hk4⟩
      · exact ⟨j, hj, by omega, by omega, h⟩
  obtain ⟨k, hk1, hk2, hk3, hk4'⟩ := key K hk4 le_rfl hm2
  have hga : 4097 ≤ g.getD k 0 := hg4 ▸ g_mono k4 k hk1 (by omega)
  refine psi_lt_chunk hk2 hga ?_ ?_
  · exact le_trans (by exact_mod_cast hk3) (Nat.floor_le hx0)
  · exact (Nat.floor_lt hx0).mp hk4'

/-- **Unconditionally**, `ψ(x) < c₀ x` for `0 < x < 10106809`. -/
theorem psi_lt_below {x : ℝ} (hx : 0 < x) (h : x < 10106809) : Chebyshev.psi x < cR * x := by
  rcases lt_or_ge x 4097 with h' | h'
  · exact psi_lt_low hx h'
  · exact psi_lt_mid h' h

end LeanClassics.RS12
