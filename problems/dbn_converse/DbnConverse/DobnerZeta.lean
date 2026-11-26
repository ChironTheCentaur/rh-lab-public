import DbnConverse.DobnerShift
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order

/-!
# Dobner's `ζ_t` and Lemma `Ftzerolemma`: `ζ_t` has a zero for every `t < 0`

A. Dobner, "A proof of Newman's conjecture for the extended Selberg class", arXiv:2005.05142. For
`t < 0`, `ζ_t(s) = ∑_{n ≥ 1} exp((t/4) log² n) n^{−s}` (the case `F = ζ` of the paper's `F_t`, with
`a_n = 1`) converges absolutely for every `s`. Here:

* `zetaT_summable`, `differentiable_zetaT`: `ζ_t` is entire;
* `norm_zetaT_le`, `entireOfOrderAtMost_two`: `|ζ_t(s)| ≤ K e^{(Re s)²/(2c)}` with `c = −t/4`, so `ζ_t`
  has order at most 2;
* `zetaT_almostPeriodic`: Bohr's almost periodicity on every half-plane (`DobnerShift`);
* `exists_zero_zetaT` (**Lemma `Ftzerolemma`**): `ζ_t` has a zero. As in the paper: otherwise
  `ζ_t = e^{P}` with `deg P ≤ 2` (PNT+'s Hadamard factorization); boundedness on `Re s ≥ 1` forces
  `P = b s + c` with `b ≤ 0` real; `ζ_t(σ) → 1` as `σ → ∞` forces `b = 0`, `e^c = 1`; so `ζ_t = 1`,
  against uniqueness of Dirichlet coefficients (the coefficient of `2^{−s}` is `e^{(t/4)log² 2} ≠ 0`).
-/

open Complex Filter Topology Set
open scoped LSeries.notation

namespace DbnConverse.Dobner

/-- The coefficients `exp((t/4) log² n)` (`0` at `n = 0`). -/
noncomputable def ct (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((Real.exp (t / 4 * Real.log n ^ 2) : ℝ) : ℂ)

/-- **Dobner's `ζ_t(s) = ∑_{n≥1} exp((t/4) log² n) n^{−s}`.** -/
noncomputable def zetaT (t : ℝ) (s : ℂ) : ℂ := LSeries (ct t) s

/-- The Gaussian-in-`log n` majorant `exp(−(c/2) log² n)`. -/
noncomputable def gmaj (c : ℝ) (n : ℕ) : ℝ := Real.exp (-(c / 2) * Real.log n ^ 2)

lemma summable_gmaj {c : ℝ} (hc : 0 < c) : Summable (gmaj c) := by
  have h2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  refine Summable.of_norm_bounded_eventually_nat h2 ?_
  have hev : ∀ᶠ n : ℕ in atTop, Real.exp (4 / c) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev] with n hn
  have hn1 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hL : 4 / c ≤ Real.log n := by
    rw [← Real.log_exp (4 / c)]; exact Real.log_le_log (Real.exp_pos _) hn
  have hL0 : 0 ≤ Real.log n := le_trans (by positivity) hL
  rw [gmaj, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hpow : 1 / (n : ℝ) ^ 2 = Real.exp (-(2 * Real.log n)) := by
    rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hn1]; push_cast; ring_nf
  rw [hpow]
  apply Real.exp_le_exp.mpr
  have : 2 * Real.log n ≤ c / 2 * Real.log n ^ 2 := by
    have h4 : 4 ≤ c * Real.log n := by rwa [div_le_iff₀' hc] at hL
    nlinarith
  linarith

/-- The term bound `|exp((t/4)L²) n^{−σ}| ≤ e^{σ²/(2c)} exp(−(c/2)L²)`, `c = −t/4`, `L = log n`. -/
lemma norm_term_le {t : ℝ} (ht : t < 0) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (ct t) s n‖ ≤ Real.exp (s.re ^ 2 / (2 * (-t / 4))) * gmaj (-t / 4) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [LSeries.term_zero, norm_zero]; unfold gmaj; positivity
  have hc : 0 < -t / 4 := by linarith
  have hn0 : n ≠ 0 := hn.ne'
  rw [LSeries.norm_term_eq, ct]
  simp only [hn0, ite_false]
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), gmaj, ← Real.exp_add, Real.rpow_def_of_pos (by exact_mod_cast hn),
    ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  set Lg := Real.log n
  set c := -t / 4
  have ht' : t / 4 = -c := by simp only [c]; ring
  rw [ht']
  have key : 0 ≤ c / 2 * (Lg + s.re / c) ^ 2 := by positivity
  have : c / 2 * (Lg + s.re / c) ^ 2 = c / 2 * Lg ^ 2 + s.re * Lg + s.re ^ 2 / (2 * c) := by
    field_simp; ring
  nlinarith

/-- `ζ_t` converges absolutely at every `s` (`t < 0`). -/
theorem zetaT_summable {t : ℝ} (ht : t < 0) (s : ℂ) : LSeriesSummable (ct t) s := by
  have hc : 0 < -t / 4 := by linarith
  refine Summable.of_norm_bounded ((summable_gmaj hc).mul_left _) fun n => norm_term_le ht s n

lemma abscissa_lt {t : ℝ} (ht : t < 0) (s : ℂ) : LSeries.abscissaOfAbsConv (ct t) < s.re := by
  have h := (zetaT_summable ht ((s.re - 1 : ℝ) : ℂ)).abscissaOfAbsConv_le
  simp only [ofReal_re] at h
  exact lt_of_le_of_lt h (by exact_mod_cast sub_one_lt s.re)

/-- `ζ_t` is entire. -/
theorem differentiable_zetaT {t : ℝ} (ht : t < 0) : Differentiable ℂ (zetaT t) := by
  intro s
  have hmem : {z : ℂ | LSeries.abscissaOfAbsConv (ct t) < z.re} ∈ 𝓝 s :=
    (isOpen_re_gt_EReal _).mem_nhds (abscissa_lt ht s)
  exact (LSeries_differentiableOn (ct t)).differentiableAt hmem

/-- `|ζ_t(s)| ≤ e^{(Re s)²/(2c)} ∑ exp(−(c/2) log² n)`, `c = −t/4`. -/
theorem norm_zetaT_le {t : ℝ} (ht : t < 0) (s : ℂ) :
    ‖zetaT t s‖ ≤ Real.exp (s.re ^ 2 / (2 * (-t / 4))) * ∑' n, gmaj (-t / 4) n := by
  have hc : 0 < -t / 4 := by linarith
  have hs := (summable_gmaj hc).mul_left (Real.exp (s.re ^ 2 / (2 * (-t / 4))))
  have hs1 : Summable fun n => ‖LSeries.term (ct t) s n‖ :=
    summable_norm_iff.mpr (zetaT_summable ht s)
  calc ‖zetaT t s‖ = ‖∑' n, LSeries.term (ct t) s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term (ct t) s n‖ := norm_tsum_le_tsum_norm hs1
    _ ≤ ∑' n, Real.exp (s.re ^ 2 / (2 * (-t / 4))) * gmaj (-t / 4) n :=
        hs1.tsum_le_tsum (norm_term_le ht s) hs
    _ = _ := tsum_mul_left

/-- `ζ_t` has order at most 2 (PNT+'s `EntireOfOrderAtMost`). -/
theorem entireOfOrderAtMost_two {t : ℝ} (ht : t < 0) :
    Complex.Hadamard.EntireOfOrderAtMost 2 (zetaT t) := by
  refine ⟨differentiable_zetaT ht, fun ε hε => ?_⟩
  have hc : 0 < -t / 4 := by linarith
  set G := ∑' n, gmaj (-t / 4) n
  have hG : 0 ≤ G := tsum_nonneg fun n => (Real.exp_pos _).le
  set C := |Real.log (G + 1)| + 1 / (2 * (-t / 4)) + 1
  refine ⟨C, by positivity, fun z => ?_⟩
  have h1 := norm_zetaT_le ht z
  have hz1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hpow : (1 + ‖z‖) ^ (2 : ℝ) ≤ (1 + ‖z‖) ^ ((2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
  have hsq : (1 + ‖z‖) ^ (2 : ℝ) = (1 + ‖z‖) ^ 2 := by norm_cast
  have hre : z.re ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    have := abs_re_le_norm z
    have : |z.re| ≤ 1 + ‖z‖ := by linarith
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have hone : (1 : ℝ) ≤ (1 + ‖z‖) ^ ((2 : ℝ) + ε) := by
    have : (1 : ℝ) ≤ (1 + ‖z‖) ^ (2 : ℝ) := Real.one_le_rpow hz1 (by norm_num)
    linarith
  calc ‖zetaT t z‖ ≤ Real.exp (z.re ^ 2 / (2 * (-t / 4))) * G := h1
    _ ≤ Real.exp (z.re ^ 2 / (2 * (-t / 4))) * (G + 1) := by gcongr; linarith
    _ = Real.exp (z.re ^ 2 / (2 * (-t / 4)) + Real.log (G + 1)) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ Real.exp (C * (1 + ‖z‖) ^ ((2 : ℝ) + ε)) := by
        apply Real.exp_le_exp.mpr
        have hA : z.re ^ 2 / (2 * (-t / 4)) ≤ 1 / (2 * (-t / 4)) * (1 + ‖z‖) ^ ((2 : ℝ) + ε) := by
          rw [div_eq_mul_one_div, mul_comm]
          exact mul_le_mul_of_nonneg_left (by rw [← hsq] at hre; linarith) (by positivity)
        have hB : Real.log (G + 1) ≤ (|Real.log (G + 1)| + 1) * (1 + ‖z‖) ^ ((2 : ℝ) + ε) := by
          have := le_abs_self (Real.log (G + 1))
          nlinarith [abs_nonneg (Real.log (G + 1))]
        have : C * (1 + ‖z‖) ^ ((2 : ℝ) + ε) = 1 / (2 * (-t / 4)) * (1 + ‖z‖) ^ ((2 : ℝ) + ε) +
            (|Real.log (G + 1)| + 1) * (1 + ‖z‖) ^ ((2 : ℝ) + ε) := by simp only [C]; ring
        linarith

/-- **Bohr's almost periodicity for `ζ_t`** on every half-plane `Re s ≥ α`. -/
theorem zetaT_almostPeriodic {t : ℝ} (ht : t < 0) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ τ : ℝ, T ≤ τ ∧ ∀ s : ℂ, α ≤ s.re → ‖zetaT t (s + τ * I) - zetaT t s‖ < ε :=
  LSeries_almostPeriodic (zetaT_summable ht α) hε T

/-- `ζ_t(σ) → 1` as `σ → +∞`. -/
theorem tendsto_zetaT_atTop {t : ℝ} (ht : t < 0) :
    Tendsto (fun x : ℝ => zetaT t x) atTop (𝓝 1) := by
  have h := LSeries.tendsto_atTop (f := ct t)
    (lt_of_lt_of_le (abscissa_lt ht 0) le_top)
  have h1 : ct t 1 = 1 := by simp [ct]
  rw [h1] at h
  exact h

/-! ### Lemma `Ftzerolemma`: `ζ_t` has a zero -/

/-- A quadratic bounded above on `[1, ∞)` has `A ≤ 0`, and `B ≤ 0` when `A = 0`. -/
lemma quad_bdd {A B C M : ℝ} (h : ∀ y : ℝ, 1 ≤ y → A * y ^ 2 + B * y + C ≤ M) :
    A ≤ 0 ∧ (A = 0 → B ≤ 0) := by
  constructor
  · by_contra hA
    push Not at hA
    set y := (|B| + |C - M| + 1) / A + 1
    have hy1 : 1 ≤ y := by
      have : 0 ≤ (|B| + |C - M| + 1) / A := by positivity
      linarith
    have hAy : |B| + |C - M| + 1 ≤ A * y := by
      have : A * y = (|B| + |C - M| + 1) + A := by simp only [y]; field_simp
      linarith
    have h1 := h y hy1
    have hB := neg_abs_le B
    have hC := neg_abs_le (C - M)
    nlinarith [abs_nonneg B, abs_nonneg (C - M)]
  · intro hA
    by_contra hB
    push Not at hB
    set y := (|C - M| + 1) / B + 1
    have hy1 : 1 ≤ y := by
      have : 0 ≤ (|C - M| + 1) / B := by positivity
      linarith
    have hBy : |C - M| + 1 ≤ B * y := by
      have : B * y = (|C - M| + 1) + B := by simp only [y]; field_simp
      linarith
    have h1 := h y hy1
    rw [hA] at h1
    have hC := neg_abs_le (C - M)
    nlinarith

/-- A zero-free entire function has empty zero index (PNT+'s `divisorZeroIndex₀`). -/
lemma isEmpty_divisorZeroIndex₀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnz : ∀ z, f z ≠ 0) :
    IsEmpty (Complex.Hadamard.divisorZeroIndex₀ f univ) := by
  refine ⟨fun p => Complex.Hadamard.divisorZeroIndex₀_val_mem_divisor_support p ?_⟩
  set z := Complex.Hadamard.divisorZeroIndex₀_val p
  have ha : AnalyticAt ℂ f z := hf.analyticAt z
  rw [MeromorphicOn.divisor_apply (fun w _ => (hf.analyticAt w).meromorphicAt) (mem_univ z),
    ha.meromorphicOrderAt_eq, (ha.analyticOrderAt_eq_zero).mpr (hnz z)]
  rfl

/-- **Dobner's Lemma `Ftzerolemma`** (case `F = ζ`): for every `t < 0`, `ζ_t` has a zero. -/
theorem exists_zero_zetaT {t : ℝ} (ht : t < 0) : ∃ s : ℂ, zetaT t s = 0 := by
  by_contra hno
  push Not at hno
  have hd := differentiable_zetaT ht
  obtain ⟨P, hdeg, hfac⟩ := Complex.Hadamard.hadamard_factorization_of_order (ρ := 2)
    (by norm_num) ⟨0, hno 0⟩ (entireOfOrderAtMost_two ht)
  have hord : analyticOrderNatAt (zetaT t) 0 = 0 := by
    simp [analyticOrderNatAt, ((hd.analyticAt 0).analyticOrderAt_eq_zero).mpr (hno 0)]
  have := isEmpty_divisorZeroIndex₀ hd hno
  have hcp : ∀ z, Complex.Hadamard.divisorCanonicalProduct (Nat.floor (2 : ℝ)) (zetaT t) univ z = 1 :=
    fun z => by simp [Complex.Hadamard.divisorCanonicalProduct]
  have hexp : ∀ z, zetaT t z = Complex.exp (P.eval z) := by
    intro z; rw [hfac z, hord, pow_zero, mul_one, hcp, mul_one]
  have hnat : P.natDegree < 3 := by
    have hf2 : Nat.floor (2 : ℝ) = 2 := by norm_num
    rw [hf2] at hdeg
    exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hdeg)
  set a := P.coeff 2
  set b := P.coeff 1
  set c := P.coeff 0
  have hev : ∀ z, P.eval z = c + b * z + a * z ^ 2 := by
    intro z
    rw [Polynomial.eval_eq_sum_range' hnat]
    simp [Finset.sum_range_succ, a, b, c]
  -- `|ζ_t| ≤ B` on `Re s ≥ 1`
  set B := ∑' n, ‖LSeries.term (ct t) 1 n‖
  have hB : ∀ s : ℂ, 1 ≤ s.re → ‖zetaT t s‖ ≤ B := by
    intro s hs
    have hs1 : Summable fun n => ‖LSeries.term (ct t) 1 n‖ :=
      summable_norm_iff.mpr (zetaT_summable ht 1)
    have hs2 : Summable fun n => ‖LSeries.term (ct t) s n‖ :=
      summable_norm_iff.mpr (zetaT_summable ht s)
    calc ‖zetaT t s‖ = ‖∑' n, LSeries.term (ct t) s n‖ := rfl
      _ ≤ ∑' n, ‖LSeries.term (ct t) s n‖ := norm_tsum_le_tsum_norm hs2
      _ ≤ B := hs2.tsum_le_tsum (fun n => LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n) hs1
  have hBpos : 0 < B := lt_of_lt_of_le (by rw [hexp 1, Complex.norm_exp]; exact Real.exp_pos _)
    (hB 1 (by simp))
  -- `Re P ≤ log B` on `Re s ≥ 1`
  have hre : ∀ σ y : ℝ, 1 ≤ σ → c.re + b.re * σ - b.im * y + a.re * (σ ^ 2 - y ^ 2) -
      2 * a.im * σ * y ≤ Real.log B := by
    intro σ y hσ
    have h := hB (σ + y * I) (by simpa using hσ)
    rw [hexp, Complex.norm_exp, hev] at h
    have h' := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at h'
    convert h' using 1
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, pow_two, add_im, mul_im]
    ring
  -- σ = 1, y → ∞: `a.re ≥ 0`
  have h1 := (quad_bdd (A := -a.re) (B := -(b.im + 2 * a.im)) (C := c.re + b.re + a.re)
    (M := Real.log B) fun y _ => by have := hre 1 y le_rfl; nlinarith).1
  -- y = 0, σ → ∞: `a.re ≤ 0`, then `b.re ≤ 0`
  have h2 := quad_bdd (A := a.re) (B := b.re) (C := c.re) (M := Real.log B)
    fun σ hσ => by have := hre σ 0 hσ; nlinarith
  have hare : a.re = 0 := le_antisymm h2.1 (by linarith)
  have hbre : b.re ≤ 0 := h2.2 hare
  -- with `a.re = 0`: `b.im + 2 a.im σ = 0` for every `σ ≥ 1`
  have hlin : ∀ σ : ℝ, 1 ≤ σ → b.im + 2 * a.im * σ = 0 := by
    intro σ hσ
    have hp := (quad_bdd (A := 0) (B := -(b.im + 2 * a.im * σ)) (C := c.re + b.re * σ)
      (M := Real.log B) fun y _ => by have := hre σ y hσ; rw [hare] at this; nlinarith).2 rfl
    have hm := (quad_bdd (A := 0) (B := b.im + 2 * a.im * σ) (C := c.re + b.re * σ)
      (M := Real.log B) fun y _ => by have := hre σ (-y) hσ; rw [hare] at this; nlinarith).2 rfl
    linarith
  have haim : a.im = 0 := by have := hlin 1 le_rfl; have := hlin 2 (by norm_num); linarith
  have hbim : b.im = 0 := by have := hlin 1 le_rfl; rw [haim] at this; linarith
  have ha0 : a = 0 := Complex.ext hare haim
  -- on the real axis `|ζ_t(σ)| = e^{c.re + b.re σ} → 1`, so `b.re = 0`
  have hlim := (tendsto_zetaT_atTop ht).norm
  rw [norm_one] at hlim
  have hnormσ : ∀ σ : ℝ, ‖zetaT t σ‖ = Real.exp (c.re + b.re * σ) := by
    intro σ
    rw [hexp, Complex.norm_exp, hev, ha0]
    simp [hbim]
  have hbre0 : b.re = 0 := by
    by_contra hne
    have hneg : b.re < 0 := lt_of_le_of_ne hbre hne
    have h0 : Tendsto (fun σ : ℝ => ‖zetaT t σ‖) atTop (𝓝 0) := by
      simp_rw [hnormσ]
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atTop_of_neg hneg)
    exact zero_ne_one (tendsto_nhds_unique h0 hlim)
  have hb0 : b = 0 := Complex.ext hbre0 hbim
  -- so `ζ_t ≡ e^c`, and `e^c = 1`
  have hconst : ∀ z, zetaT t z = Complex.exp c := by
    intro z; rw [hexp, hev, ha0, hb0]; ring_nf
  have hc1 : Complex.exp c = 1 := by
    have := tendsto_zetaT_atTop ht
    simp_rw [hconst] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  have hone : LSeries (ct t) = LSeries δ := by
    rw [LSeries_delta]; funext z; exact (hconst z).trans hc1
  have hδ : LSeries.abscissaOfAbsConv (δ : ℕ → ℂ) < ⊤ := by
    have := LSeries.abscissaOfAbsConv_le_of_le_const (f := (δ : ℕ → ℂ)) ⟨1, fun n _ => by
      simp only [LSeries.delta]; split_ifs <;> simp⟩
    exact lt_of_le_of_lt this (by exact EReal.coe_lt_top 1)
  have h2 := (LSeries_eq_iff_of_abscissaOfAbsConv_lt_top
    (lt_of_lt_of_le (abscissa_lt ht 0) le_top) hδ).mp hone 2 (by norm_num)
  simp only [ct, LSeries.delta] at h2
  norm_num at h2

/-- **The deduction step of Dobner's proof, with the approximation theorem as a hypothesis.** For
`t < 0` there is a strip `|Re s − σ₀| < r` such that every `h` holomorphic on `Im s > 0` that
approaches `ζ_t` uniformly on the closed strip as `Im s → ∞` has zeros in it above every height.
Dobner's Theorem `mainthm` supplies such an `h` (`ξ_t ∘ J_t / γ_t`); it is not proved here. -/
theorem exists_zero_high_of_approx {t : ℝ} (ht : t < 0) :
    ∃ σ₀ r : ℝ, 0 < r ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h {s | 0 < s.im} →
      (∀ ε > 0, ∃ Y : ℝ, ∀ s : ℂ, |s.re - σ₀| ≤ r → Y ≤ s.im → ‖h s - zetaT t s‖ < ε) →
      ∀ Y : ℝ, ∃ s : ℂ, |s.re - σ₀| < r ∧ Y < s.im ∧ h s = 0 := by
  obtain ⟨s₀, hs₀⟩ := exists_zero_zetaT ht
  have hnz : ∃ z, zetaT t z ≠ 0 := by
    obtain ⟨x, hx⟩ := ((tendsto_zetaT_atTop ht).eventually
      (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))).exists
    exact ⟨x, hx⟩
  refine ⟨s₀.re, 1, one_pos, fun h hh happrox Y => ?_⟩
  refine exists_zero_high (differentiable_zetaT ht) hs₀ hnz one_pos ?_ hh happrox Y
  intro ε hε T
  obtain ⟨τ, hτ, hb⟩ := zetaT_almostPeriodic ht (s₀.re - 1) hε T
  exact ⟨τ, hτ, fun s hs => hb s (by linarith [(abs_le.mp hs).1])⟩

end DbnConverse.Dobner
