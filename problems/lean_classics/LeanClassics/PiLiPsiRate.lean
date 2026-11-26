import LeanClassics.PiLiPsiSqrt
import LeanClassics.PiLiRateLower

/-!
# Littlewood's rate for `ψ(x) − x` and `θ(x) − x`, both sides

Rung 3b for `ψ` and `θ`, from the `π − Li` rate (`PiLiRate.frequently_rate`,
`PiLiRateLower.frequently_rate_lower`) by the partial summation of `PiLiPsiSqrt`, now with a slowly
growing coefficient. With `κc(x) = c₀ log log log max(x, 100)`, `c₀ = 1/(1024 π²)`:

* `theta_le_rate_transfer`: `θ(t) − t ≤ (a κc(t) + b) √t` for all large `t` (`a, b ≥ 0`) gives
  `π(n) ≤ Li(n) + (5 (a κc(n) + b) + 1) √n/log n` for all large `n` (`κc` is monotone, so the integrand
  on `(t₀, n)` is bounded with the coefficient frozen at `n`); `theta_ge_rate_transfer` likewise below.
* `psi_sub_rate_omega_pm`: `ψ(n) > n + (κc(n)/10) √n` for infinitely many `n` and
  `ψ(n) < n − (κc(n)/10) √n` for infinitely many `n` (unconditional). That is
  `ψ(x) − x = Ω±(√x log log log x)` with the explicit constant `c₀/10 = 1/(10240 π²)`.
* `theta_sub_rate_omega_pm`: the same for `θ`.
* `psi_sub_not_isLittleO_rate`: `ψ(x) − x ≠ o(√x log log log x)`.

The constant is fixed, so this is `Ω±` (Littlewood 1914), not `¬ isBigO` (which is open).
-/

open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.PiLiPsiRate

open LeanClassics.PiLiOmegaPM (Li)
open LeanClassics.PiLiPsiSqrt (F integral_le_of_le primeCounting_sub_Li_eq f f_eq intervalIntegrable_f
  eventually_const_le_F)
open LeanClassics.PiLiRate (κc κc_nonneg κc_mono c₀ c₀_pos)

lemma tendsto_κc : Tendsto κc atTop atTop := by
  have h : Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have h2 : Tendsto (fun x : ℝ => c₀ * Real.log (Real.log (Real.log x))) atTop atTop :=
    h.const_mul_atTop c₀_pos
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with x hx
  unfold κc; rw [max_eq_left hx]

lemma eventually_lt_κc (c : ℝ) : ∀ᶠ n : ℕ in atTop, c < κc n :=
  tendsto_natCast_atTop_atTop.eventually (tendsto_κc.eventually_gt_atTop c)

/-- **Transfer with a growing coefficient, upper.** -/
theorem theta_le_rate_transfer {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ (a * κc t + b) * √t) :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤
      Li n + (5 * (a * κc n + b) + 1) * √(n : ℝ) / Real.log n := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hθ
  set t₀ := max t₁ 21
  set c₁ := ∫ t in (2 : ℝ)..t₀, f t
  filter_upwards [eventually_const_le_F (c₁ + 2 / Real.log 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t₀)] with n hc hn
  set K := a * κc n + b with hKdef
  have hK : 0 ≤ K := by have := κc_nonneg n; positivity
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
    have hκ : a * κc t + b ≤ K := by
      have := κc_mono ht.2.le; rw [hKdef]; nlinarith
    have hθt' : Chebyshev.theta t - t ≤ K * √t :=
      hθt.trans (mul_le_mul_of_nonneg_right hκ hs.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    have : (Chebyshev.theta t - t) * (√t * Real.log t ^ 2) ≤ K * √t * (√t * Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_right hθt' (by positivity)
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

/-- **Transfer with a growing coefficient, lower.** -/
theorem theta_ge_rate_transfer {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : ∀ᶠ t : ℝ in atTop, -((a * κc t + b) * √t) ≤ Chebyshev.theta t - t) :
    ∀ᶠ n : ℕ in atTop, Li n - (5 * (a * κc n + b) + 1) * √(n : ℝ) / Real.log n ≤
      (Nat.primeCounting n : ℝ) := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hθ
  set t₀ := max t₁ 21
  set c₁ := ∫ t in (2 : ℝ)..t₀, f t
  filter_upwards [eventually_const_le_F (-c₁ + 2 / Real.log 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t₀)] with n hc hn
  set K := a * κc n + b with hKdef
  have hK : 0 ≤ K := by have := κc_nonneg n; positivity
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
    have hκ : a * κc t + b ≤ K := by
      have := κc_mono ht.2.le; rw [hKdef]; nlinarith
    have hθt' : -(K * √t) ≤ Chebyshev.theta t - t :=
      le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hκ hs.le)) hθt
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

lemma theta_le_of_psi_le_rate {a : ℝ} (ha : 0 ≤ a)
    (hψ : ∀ᶠ n : ℕ in atTop, Chebyshev.psi n ≤ n + a * κc n * √(n : ℝ)) :
    ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ (a * κc t + 0) * √t := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (0 : ℝ)] with t ht ht0
  have hfl : N ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h1 := hN _ hfl
  have h2 := Chebyshev.theta_le_psi t
  rw [Chebyshev.psi_eq_psi_coe_floor] at h2
  have h3 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have h4 : √(⌊t⌋₊ : ℝ) ≤ √t := Real.sqrt_le_sqrt h3
  have h5 : a * κc ⌊t⌋₊ ≤ a * κc t := mul_le_mul_of_nonneg_left (κc_mono h3) ha
  have h6 : a * κc ⌊t⌋₊ * √(⌊t⌋₊ : ℝ) ≤ a * κc t * √t :=
    mul_le_mul h5 h4 (Real.sqrt_nonneg _) (mul_nonneg ha (κc_nonneg _) |>.trans h5)
  rw [add_zero]
  linarith

lemma theta_ge_of_psi_ge_rate {a : ℝ} (ha : 0 ≤ a)
    (hψ : ∀ᶠ n : ℕ in atTop, (n : ℝ) - a * κc n * √(n : ℝ) ≤ Chebyshev.psi n) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ t : ℝ in atTop, -((a * κc t + b) * √t) ≤ Chebyshev.theta t - t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have ht0 : 0 ≤ t := by linarith
  have hfl : N ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h1 := hN _ hfl
  have h2 := hC t
  rw [Chebyshev.psi_eq_psi_coe_floor] at h2
  have h3 : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
  have h3' : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have h4 : √(⌊t⌋₊ : ℝ) ≤ √t := Real.sqrt_le_sqrt h3'
  have h5 : 1 ≤ √t := Real.one_le_sqrt.mpr ht1
  have h6 : C * √t ≤ |C| * √t := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg t)
  have h7 : a * κc ⌊t⌋₊ ≤ a * κc t := mul_le_mul_of_nonneg_left (κc_mono h3') ha
  have h8 : a * κc ⌊t⌋₊ * √(⌊t⌋₊ : ℝ) ≤ a * κc t * √t :=
    mul_le_mul h7 h4 (Real.sqrt_nonneg _) (mul_nonneg ha (κc_nonneg _) |>.trans h7)
  have e : (a * κc t + (|C| + 1)) * √t = a * κc t * √t + |C| * √t + √t := by ring
  rw [e]
  linarith

/-! ### The theorems -/

/-- `5 (κc/10 + b) + 1 < κc` eventually. -/
lemma eventually_coef_lt (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 5 * (1 / 10 * κc n + b) + 1 < κc n := by
  filter_upwards [eventually_lt_κc (10 * b + 2)] with n hn
  linarith

/-- **Littlewood's rate for `θ`, both sides (unconditional).** -/
theorem theta_sub_rate_omega_pm :
    (∃ᶠ t : ℝ in atTop, t + κc t / 10 * √t < Chebyshev.theta t) ∧
      (∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - κc t / 10 * √t) := by
  constructor
  · by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ (1 / 10 * κc t + 0) * √t := by
      filter_upwards [hcon] with t h
      have : (1 / 10 * κc t + 0) * √t = κc t / 10 * √t := by ring
      rw [this]; linarith [not_lt.mp h]
    have hπ := theta_le_rate_transfer (by norm_num) le_rfl hθ
    obtain ⟨n, h1, ⟨h2, h3⟩, h4⟩ := (LeanClassics.PiLiRate.frequently_rate.and_eventually
      ((hπ.and (eventually_coef_lt 0)).and (eventually_ge_atTop 2))).exists
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast h4
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3.le hs.le) hl.le
    linarith
  · by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hθ : ∀ᶠ t : ℝ in atTop, -((1 / 10 * κc t + 0) * √t) ≤ Chebyshev.theta t - t := by
      filter_upwards [hcon] with t h
      have : (1 / 10 * κc t + 0) * √t = κc t / 10 * √t := by ring
      rw [this]; linarith [not_lt.mp h]
    have hπ := theta_ge_rate_transfer (by norm_num) le_rfl hθ
    obtain ⟨n, h1, ⟨h2, h3⟩, h4⟩ := (LeanClassics.PiLiRateLower.frequently_rate_lower.and_eventually
      ((hπ.and (eventually_coef_lt 0)).and (eventually_ge_atTop 2))).exists
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast h4
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3.le hs.le) hl.le
    linarith

/-- **Littlewood's rate for `ψ`, both sides (unconditional).** `ψ(n) > n + (κc(n)/10) √n` for
infinitely many `n` and `ψ(n) < n − (κc(n)/10) √n` for infinitely many `n`, where
`κc(n)/10 = log log log n/(10240 π²)` for `n ≥ 100`. -/
theorem psi_sub_rate_omega_pm :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + κc n / 10 * √(n : ℝ) < Chebyshev.psi n) ∧
      (∃ᶠ n : ℕ in atTop, Chebyshev.psi n < n - κc n / 10 * √(n : ℝ)) := by
  constructor
  · by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hψ : ∀ᶠ n : ℕ in atTop, Chebyshev.psi n ≤ n + 1 / 10 * κc n * √(n : ℝ) := by
      filter_upwards [hcon] with n h
      have : 1 / 10 * κc n * √(n : ℝ) = κc n / 10 * √(n : ℝ) := by ring
      rw [this]; linarith [not_lt.mp h]
    have hπ := theta_le_rate_transfer (by norm_num) le_rfl (theta_le_of_psi_le_rate (by norm_num) hψ)
    obtain ⟨n, h1, ⟨h2, h3⟩, h4⟩ := (LeanClassics.PiLiRate.frequently_rate.and_eventually
      ((hπ.and (eventually_coef_lt 0)).and (eventually_ge_atTop 2))).exists
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast h4
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3.le hs.le) hl.le
    linarith
  · by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hψ : ∀ᶠ n : ℕ in atTop, (n : ℝ) - 1 / 10 * κc n * √(n : ℝ) ≤ Chebyshev.psi n := by
      filter_upwards [hcon] with n h
      have : 1 / 10 * κc n * √(n : ℝ) = κc n / 10 * √(n : ℝ) := by ring
      rw [this]; linarith [not_lt.mp h]
    obtain ⟨b, hb, hθ⟩ := theta_ge_of_psi_ge_rate (by norm_num) hψ
    have hπ := theta_ge_rate_transfer (by norm_num) hb hθ
    obtain ⟨n, h1, ⟨h2, h3⟩, h4⟩ := (LeanClassics.PiLiRateLower.frequently_rate_lower.and_eventually
      ((hπ.and (eventually_coef_lt b)).and (eventually_ge_atTop 2))).exists
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast h4
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3.le hs.le) hl.le
    linarith

/-- **`ψ(x) − x` is not `o(√x log log log x)`.** -/
theorem psi_sub_not_isLittleO_rate :
    ¬ (fun n : ℕ => Chebyshev.psi n - n) =o[atTop]
      fun n : ℕ => √(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
  intro h
  have hc := h.def (show (0:ℝ) < c₀ / 10 by have := c₀_pos; positivity)
  refine ((psi_sub_rate_omega_pm).1.and_eventually (hc.and (eventually_ge_atTop 100))).exists.elim
    fun n ⟨h1, h2, hn⟩ => ?_
  have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hll : 0 ≤ Real.log (Real.log (Real.log (n : ℝ))) := by
    have := LeanClassics.PiLiRate.one_le_log_log hn100
    exact Real.log_nonneg this
  have hf : 0 ≤ √(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf] at h2
  have hκ : κc n = c₀ * Real.log (Real.log (Real.log (n : ℝ))) := by
    unfold κc; rw [max_eq_left hn100]
  have he : κc n / 10 * √(n : ℝ) =
      c₀ / 10 * (√(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) := by
    rw [hκ]; ring
  rw [he] at h1
  linarith [le_abs_self (Chebyshev.psi n - n)]

end LeanClassics.PiLiPsiRate
