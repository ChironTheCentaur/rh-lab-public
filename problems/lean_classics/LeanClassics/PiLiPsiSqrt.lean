import LeanClassics.PiLiSqrt

/-!
# `ψ(x) − x` is not `O(√x)` on either side

Rung 3c of Littlewood's theorem, from rung 3a (`PiLiSqrt`) by partial summation. Since
`π(x) − Li(x) = (θ(x) − x)/log x + ∫₂ˣ (θ(t) − t)/(t log² t) dt + 2/log 2` and
`∫_{t₀}^x dt/(√t log² t) ≤ 4 √x/log x` (`t₀ ≥ 21`), a ONE-SIDED bound `θ(t) − t ≤ K √t` gives the one-sided
bound `π(n) − Li(n) ≤ (5K + 1) √n/log n`, and likewise from below (`primeCounting_le_of_theta_le`,
`primeCounting_ge_of_theta_ge`). `ψ ≥ θ` and `ψ − θ ≤ C √x` move the bound from `ψ` to `θ`.

* `psi_sub_sqrt_omega_pm`: for every `K`, `ψ(n) > n + K √n` for infinitely many `n` and `ψ(n) < n − K √n`
  for infinitely many `n` (unconditional). This strengthens E. Schmidt's `ψ(x) − x = Ω±(c √x)` for one `c > 0`
  (`PsiSchmidt.psi_sub_omega_pm_sqrt`) to every `c`.
* `theta_sub_sqrt_omega_pm`: the same for `θ`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.PiLiPsiSqrt

open LeanClassics.PiLiOmegaPM (Li)

/-- `F(t) = √t/log t`. -/
def F (t : ℝ) : ℝ := √t / Real.log t

lemma hasDerivAt_F {t : ℝ} (ht : 1 < t) :
    HasDerivAt F ((Real.log t - 2) / (2 * √t * Real.log t ^ 2)) t := by
  have ht0 : 0 < t := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hs : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have := (Real.hasDerivAt_sqrt ht0.ne').div (Real.hasDerivAt_log ht0.ne') hl
  refine this.congr_deriv ?_
  have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
  field_simp
  nlinarith [hsq]

lemma continuousOn_F {a b : ℝ} (ha : 1 < a) : ContinuousOn F (Icc a b) := fun t ht =>
  (hasDerivAt_F (by linarith [ht.1])).continuousAt.continuousWithinAt

lemma exp_three_lt : Real.exp 3 < 21 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 1
  have : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 * 2.7182818286 := by
    gcongr
  linarith

/-- `∫_{t₀}^x φ ≤ 4K √x/log x` when `φ(t) ≤ K/(√t log² t)` on `(t₀, x)`, `t₀ ≥ 21`, `K ≥ 0`. -/
lemma integral_le_of_le {φ : ℝ → ℝ} {K t₀ x : ℝ} (hK : 0 ≤ K) (ht₀ : 21 ≤ t₀) (hx : t₀ ≤ x)
    (hint : IntegrableOn φ (Icc t₀ x))
    (hb : ∀ t ∈ Ioo t₀ x, φ t ≤ K / (√t * Real.log t ^ 2)) :
    ∫ t in t₀..x, φ t ≤ 4 * K * F x := by
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun t => 4 * K * F t)
    (g' := fun t => 4 * K * ((Real.log t - 2) / (2 * √t * Real.log t ^ 2))) hx
    ((continuousOn_F (by linarith)).const_smul (4 * K))
    (fun t ht => ((hasDerivAt_F (by linarith [ht.1])).const_mul (4 * K)).hasDerivWithinAt) hint
    (fun t ht => by
      have ht1 : 21 < t := lt_of_le_of_lt ht₀ ht.1
      have ht0 : 0 < t := by linarith
      have hl3 : 3 ≤ Real.log t := by
        rw [Real.le_log_iff_exp_le ht0]; linarith [exp_three_lt]
      have hs : 0 < √t := Real.sqrt_pos.mpr ht0
      refine (hb t ht).trans ?_
      have hd : 0 < √t * Real.log t ^ 2 := by positivity
      rw [div_le_iff₀ hd]
      have e : 4 * K * ((Real.log t - 2) / (2 * √t * Real.log t ^ 2)) * (√t * Real.log t ^ 2) =
          2 * K * (Real.log t - 2) := by field_simp; ring
      rw [e]; nlinarith)
  have hF0 : 0 ≤ F t₀ := by
    unfold F; have := Real.log_nonneg (show (1 : ℝ) ≤ t₀ by linarith); positivity
  have : 0 ≤ 4 * K * F t₀ := by positivity
  linarith

/-- `π(⌊x⌋) − Li(x) = (θ(x) − x)/log x + ∫₂ˣ (θ(t)/(t log² t) − 1/log² t) dt + 2/log 2`. -/
lemma primeCounting_sub_Li_eq {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x =
      (Chebyshev.theta x - x) / Real.log x
        + (∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2))
        + 2 / Real.log 2 := by
  have hθi : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num) (by linarith)
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, Li, PiCriterion.Li_eq hx,
    intervalIntegral.integral_sub hθi hi2, sub_div]
  ring

/-- The integrand `f(t) = θ(t)/(t log² t) − 1/log² t = (θ(t) − t)/(t log² t)`. -/
def f (t : ℝ) : ℝ := Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2

lemma f_eq {t : ℝ} (ht : 1 < t) : f t = (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by
  have ht0 : t ≠ 0 := by positivity
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  unfold f; field_simp

lemma intervalIntegrable_f {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  have hθi : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Icc_subset_Icc_left ha))
  exact hθi.sub (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith))

lemma eventually_const_le_F (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ F n := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (2 : ℝ)))
  filter_upwards [h'] with n ⟨hn, hn2⟩
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow] at hn
  unfold F
  rw [le_div_iff₀ hl]
  have : Real.log n * (|c| + 1) ≤ √(n : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hn; linarith
  nlinarith [le_abs_self c, abs_nonneg c]

/-- **One-sided transfer, upper.** `θ(t) − t ≤ K √t` for all large `t` (`K ≥ 0`) gives
`π(n) ≤ Li(n) + (5K + 1) √n/log n` for all large `n`. -/
theorem primeCounting_le_of_theta_le {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ K * √t) :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + (5 * K + 1) * √(n : ℝ) / Real.log n := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hθ
  set t₀ := max t₁ 21
  set c₁ := ∫ t in (2 : ℝ)..t₀, f t
  filter_upwards [eventually_const_le_F (c₁ + 2 / Real.log 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t₀)] with n hc hn
  have h21 : (21 : ℝ) ≤ t₀ := le_max_right _ _
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have e := primeCounting_sub_Li_eq hn2
  rw [Nat.floor_natCast] at e
  have hsplit : ∫ t in (2 : ℝ)..(n : ℝ), f t = c₁ + ∫ t in t₀..(n : ℝ), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_f le_rfl (by linarith))
      (intervalIntegrable_f (by linarith) hn)).symm
  have hI : ∫ t in t₀..(n : ℝ), f t ≤ 4 * K * F n := by
    refine integral_le_of_le hK h21 hn ((intervalIntegrable_iff_integrableOn_Icc_of_le hn).mp
      (intervalIntegrable_f (by linarith) hn)) fun t ht => ?_
    have ht21 : 21 < t := lt_of_le_of_lt h21 ht.1
    have ht0 : 0 < t := by linarith
    rw [f_eq (by linarith)]
    have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
    have hs : 0 < √t := Real.sqrt_pos.mpr ht0
    have hθt := ht₁ t ((le_max_left _ _).trans ht.1.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    have : (Chebyshev.theta t - t) * (√t * Real.log t ^ 2) ≤ K * √t * (√t * Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_right hθt (by positivity)
    have hk : K * √t * (√t * Real.log t ^ 2) = K * (t * Real.log t ^ 2) := by
      rw [show K * √t * (√t * Real.log t ^ 2) = K * (√t * √t) * Real.log t ^ 2 by ring, hsq]; ring
    linarith
  have hA : (Chebyshev.theta n - n) / Real.log n ≤ K * F n := by
    have := ht₁ n ((le_max_left _ _).trans hn)
    unfold F; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right this hl.le
  have hF : (5 * K + 1) * √(n : ℝ) / Real.log n = 5 * K * F n + F n := by unfold F; ring
  have e2 : (Nat.primeCounting n : ℝ) - Li n = (Chebyshev.theta n - n) / Real.log n
      + (∫ t in (2 : ℝ)..(n : ℝ), f t) + 2 / Real.log 2 := e
  rw [hsplit] at e2
  rw [hF]
  linarith

/-- **One-sided transfer, lower.** `θ(t) − t ≥ −K √t` for all large `t` (`K ≥ 0`) gives
`π(n) ≥ Li(n) − (5K + 1) √n/log n` for all large `n`. -/
theorem primeCounting_ge_of_theta_ge {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ᶠ t : ℝ in atTop, -(K * √t) ≤ Chebyshev.theta t - t) :
    ∀ᶠ n : ℕ in atTop, Li n - (5 * K + 1) * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ) := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hθ
  set t₀ := max t₁ 21
  set c₁ := ∫ t in (2 : ℝ)..t₀, f t
  filter_upwards [eventually_const_le_F (-c₁ + 2 / Real.log 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t₀)] with n hc hn
  have h21 : (21 : ℝ) ≤ t₀ := le_max_right _ _
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hl2 : 0 < 2 / Real.log 2 := div_pos two_pos (Real.log_pos one_lt_two)
  have e := primeCounting_sub_Li_eq hn2
  rw [Nat.floor_natCast] at e
  have hsplit : ∫ t in (2 : ℝ)..(n : ℝ), f t = c₁ + ∫ t in t₀..(n : ℝ), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_f le_rfl (by linarith))
      (intervalIntegrable_f (by linarith) hn)).symm
  have hI : ∫ t in t₀..(n : ℝ), -f t ≤ 4 * K * F n := by
    refine integral_le_of_le hK h21 hn ((intervalIntegrable_iff_integrableOn_Icc_of_le hn).mp
      (intervalIntegrable_f (by linarith) hn)).neg fun t ht => ?_
    have ht21 : 21 < t := lt_of_le_of_lt h21 ht.1
    have ht0 : 0 < t := by linarith
    rw [f_eq (by linarith), ← neg_div]
    have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
    have hs : 0 < √t := Real.sqrt_pos.mpr ht0
    have hθt := ht₁ t ((le_max_left _ _).trans ht.1.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    have : -(Chebyshev.theta t - t) * (√t * Real.log t ^ 2) ≤ K * √t * (√t * Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hk : K * √t * (√t * Real.log t ^ 2) = K * (t * Real.log t ^ 2) := by
      rw [show K * √t * (√t * Real.log t ^ 2) = K * (√t * √t) * Real.log t ^ 2 by ring, hsq]; ring
    linarith
  rw [intervalIntegral.integral_neg] at hI
  have hA : -(K * F n) ≤ (Chebyshev.theta n - n) / Real.log n := by
    have := ht₁ n ((le_max_left _ _).trans hn)
    unfold F; rw [mul_div_assoc', ← neg_div]; exact div_le_div_of_nonneg_right this hl.le
  have hF : (5 * K + 1) * √(n : ℝ) / Real.log n = 5 * K * F n + F n := by unfold F; ring
  have e2 : (Nat.primeCounting n : ℝ) - Li n = (Chebyshev.theta n - n) / Real.log n
      + (∫ t in (2 : ℝ)..(n : ℝ), f t) + 2 / Real.log 2 := e
  rw [hsplit] at e2
  rw [hF]
  linarith

/-! ### From `ψ` to `θ` -/

lemma theta_le_of_psi_le {K : ℝ} (hK : 0 ≤ K)
    (hψ : ∀ᶠ n : ℕ in atTop, Chebyshev.psi n ≤ n + K * √(n : ℝ)) :
    ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ K * √t := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (0 : ℝ)] with t ht ht0
  have hfl : N ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h1 := hN _ hfl
  have h2 := Chebyshev.theta_le_psi t
  rw [Chebyshev.psi_eq_psi_coe_floor] at h2
  have h3 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have h4 : √(⌊t⌋₊ : ℝ) ≤ √t := Real.sqrt_le_sqrt h3
  have := mul_le_mul_of_nonneg_left h4 hK
  linarith

lemma theta_ge_of_psi_ge {K : ℝ} (hK : 0 ≤ K)
    (hψ : ∀ᶠ n : ℕ in atTop, (n : ℝ) - K * √(n : ℝ) ≤ Chebyshev.psi n) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ t : ℝ in atTop, -(K' * √t) ≤ Chebyshev.theta t - t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  refine ⟨K + |C| + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have ht0 : 0 ≤ t := by linarith
  have hfl : N ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h1 := hN _ hfl
  have h2 := hC t
  rw [Chebyshev.psi_eq_psi_coe_floor] at h2
  have h3 : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
  have h4 : √(⌊t⌋₊ : ℝ) ≤ √t := Real.sqrt_le_sqrt (Nat.floor_le ht0)
  have h5 : 1 ≤ √t := Real.one_le_sqrt.mpr ht1
  have h6 : C * √t ≤ |C| * √t := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg t)
  have := mul_le_mul_of_nonneg_left h4 hK
  nlinarith

/-! ### The theorems -/

/-- **`θ(x) − x` is not `O(√x)` on either side (unconditional).** -/
theorem theta_sub_sqrt_omega_pm (K : ℝ) :
    (∃ᶠ t : ℝ in atTop, t + K * √t < Chebyshev.theta t) ∧
      (∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - K * √t) := by
  constructor
  · by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ |K| * √t := by
      filter_upwards [hcon] with t h
      have := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg t)
      linarith [not_lt.mp h]
    have hπ := primeCounting_le_of_theta_le (abs_nonneg K) hθ
    have hf := (LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm (5 * |K| + 1)).1
    obtain ⟨n, h1, h2⟩ := (hf.and_eventually hπ).exists
    linarith
  · by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hθ : ∀ᶠ t : ℝ in atTop, -(|K| * √t) ≤ Chebyshev.theta t - t := by
      filter_upwards [hcon] with t h
      have := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg t)
      linarith [not_lt.mp h]
    have hπ := primeCounting_ge_of_theta_ge (abs_nonneg K) hθ
    have hf := (LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm (5 * |K| + 1)).2
    obtain ⟨n, h1, h2⟩ := (hf.and_eventually hπ).exists
    linarith

/-- **`ψ(x) − x` is not `O(√x)` on either side (unconditional).** For every `K`, `ψ(n) > n + K √n` for
infinitely many `n` and `ψ(n) < n − K √n` for infinitely many `n`. -/
theorem psi_sub_sqrt_omega_pm (K : ℝ) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + K * √(n : ℝ) < Chebyshev.psi n) ∧
      (∃ᶠ n : ℕ in atTop, Chebyshev.psi n < n - K * √(n : ℝ)) := by
  constructor
  · by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hψ : ∀ᶠ n : ℕ in atTop, Chebyshev.psi n ≤ n + |K| * √(n : ℝ) := by
      filter_upwards [hcon] with n h
      have := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg (n : ℝ))
      linarith [not_lt.mp h]
    have hπ := primeCounting_le_of_theta_le (abs_nonneg K) (theta_le_of_psi_le (abs_nonneg K) hψ)
    have hf := (LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm (5 * |K| + 1)).1
    obtain ⟨n, h1, h2⟩ := (hf.and_eventually hπ).exists
    linarith
  · by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hψ : ∀ᶠ n : ℕ in atTop, (n : ℝ) - |K| * √(n : ℝ) ≤ Chebyshev.psi n := by
      filter_upwards [hcon] with n h
      have := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg (n : ℝ))
      linarith [not_lt.mp h]
    obtain ⟨K', hK', hθ⟩ := theta_ge_of_psi_ge (abs_nonneg K) hψ
    have hπ := primeCounting_ge_of_theta_ge hK' hθ
    have hf := (LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm (5 * K' + 1)).2
    obtain ⟨n, h1, h2⟩ := (hf.and_eventually hπ).exists
    linarith

/-- **`ψ(x) − x ≠ O(√x)`.** -/
theorem psi_sub_not_isBigO_sqrt :
    ¬ (fun n : ℕ => Chebyshev.psi n - n) =O[atTop] fun n : ℕ => √(n : ℝ) := by
  intro h
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨n, h1, h2⟩ := ((psi_sub_sqrt_omega_pm |c|).1.and_eventually hc).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
  have := mul_le_mul_of_nonneg_right (le_abs_self c) (Real.sqrt_nonneg (n : ℝ))
  linarith [le_abs_self (Chebyshev.psi n - n)]

end LeanClassics.PiLiPsiSqrt
