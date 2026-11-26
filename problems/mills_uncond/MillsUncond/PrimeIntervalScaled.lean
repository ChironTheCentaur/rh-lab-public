import Sidon.NumberTheory.PrimeGapFromDensity
import Sidon.NumberTheory.ZetaDensity

/-!
# Unconditional primes in `[x - C x^{2/3}, x]` for every `C > 0`

`Sidon.exists_primeIntervalBound_two_thirds` (TomasOrtega/Sidon, Apache-2.0) gives width `128 x^{2/3}`: its
B-spline detector has 128 steps of relative length `x^{-1/3}`. Here the step is `κ x^{-1/3}` for any `κ > 0`, with
Sidon's height `x^{17/50}` and zero weight unchanged. Every error term changes by a constant power of `κ` and keeps
its decaying power of `x`, so the proof below is Sidon's `eventually_prime_interval_of_zeroWeight_tendsto` with
`κ` threaded through.
-/

noncomputable section

open RiemannGaussian Filter
open scoped Topology

namespace MillsUncond

open Sidon

/-- The rescaled detector step `κ x^{-1/3}`. -/
def stepK (κ x : ℝ) : ℝ := κ * primeDetectorStep x
def timeK (κ x : ℝ) : ℝ := Real.log x - 128 * stepK κ x
def scaleK (κ x : ℝ) : ℝ := x * stepK κ x ^ 128

theorem stepK_pos {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) : 0 < stepK κ x :=
  mul_pos hκ (primeDetectorStep_pos hx)

theorem scaleK_eq (κ x : ℝ) : scaleK κ x = κ ^ 128 * primeDetectorScale x := by
  unfold scaleK stepK primeDetectorScale
  rw [mul_pow]
  ring

theorem windowK (κ x : ℝ) : timeK κ x + 128 * stepK κ x = Real.log x := by
  unfold timeK
  ring

theorem highK_eq {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) (M : ℝ) :
    (x * 2 ^ 128 / primeDetectorHeight x ^ 126) * M =
      scaleK κ x * ((2 ^ 128 * M / κ ^ 128) * x ^ ((-13 : ℝ) / 75)) := by
  rw [primeDetector_high_error_eq hx, scaleK_eq]
  have hk : κ ^ 128 ≠ 0 := pow_ne_zero _ hκ.ne'
  field_simp

theorem trivialK_eq {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    (Real.pi ^ 2 / 6) * stepK κ x ^ 126 =
      scaleK κ x * ((Real.pi ^ 2 / 6 / κ ^ 2) * x ^ ((-1 : ℝ) / 3)) := by
  have h := primeDetector_trivial_error_eq hx
  have hk : κ ^ 2 ≠ 0 := pow_ne_zero _ hκ.ne'
  rw [scaleK_eq]
  unfold stepK
  rw [mul_pow]
  calc
    (Real.pi ^ 2 / 6) * (κ ^ 126 * primeDetectorStep x ^ 126)
        = κ ^ 126 * ((Real.pi ^ 2 / 6) * primeDetectorStep x ^ 126) := by ring
    _ = κ ^ 126 * (primeDetectorScale x * ((Real.pi ^ 2 / 6) * x ^ ((-1 : ℝ) / 3))) := by rw [h]
    _ = _ := by field_simp

theorem mul_stepK_eq {κ x : ℝ} (hx : 0 < x) : x * stepK κ x = κ * x ^ ((2 : ℝ) / 3) := by
  unfold stepK
  rw [← mul_primeDetectorStep_eq hx]
  ring

/-- **Sidon's detector with step `κ x^{-1/3}`.** -/
theorem eventually_prime_interval_scaled_of_zeroWeight_tendsto {κ : ℝ} (hκ : 0 < κ)
    (hweight : Tendsto primeDetectorZeroWeight atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧
      x - 128 * κ * x ^ ((2 : ℝ) / 3) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let M : ℝ := ∑' ρ : NontrivialZetaZero,
    (analyticZetaZeroMultiplicity ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2
  have hw := hweight.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hhi := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 75)).const_mul
    (2 ^ 128 * M / κ ^ 128)).eventually (Iio_mem_nhds (by simp : (2 ^ 128 * M / κ ^ 128) * (0 : ℝ) < 1 / 16))
  have hv := (tendsto_primeDetectorStep.const_mul (Real.pi ^ 2 / 6 / κ ^ 2)).eventually
    (Iio_mem_nhds (by simp : (Real.pi ^ 2 / 6 / κ ^ 2) * (0 : ℝ) < 1 / 16))
  have hs : Tendsto (fun x => 128 * stepK κ x) atTop (𝓝 0) := by
    have h := tendsto_primeDetectorStep.const_mul (128 * κ)
    rw [mul_zero] at h
    refine h.congr (fun x => ?_)
    unfold stepK
    ring
  have hstep := hs.eventually (Iio_mem_nhds
    (lt_min (Real.log_pos (by norm_num : (1 : ℝ) < 2)) zero_lt_one))
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hnp := eventually_nonprimeKernel_error_lt 127 (by positivity : (0 : ℝ) < κ / 16)
  filter_upwards [hw, hhi, hv, hstep, hlog, hnp, eventually_gt_atTop (1 : ℝ)]
    with x hw hhi hv hstep hlog hnp hx1
  have hx : 0 < x := zero_lt_one.trans hx1
  have hh : 0 < stepK κ x := stepK_pos hκ hx
  have hT : 0 < primeDetectorHeight x := primeDetectorHeight_pos hx
  have hspos : 0 < scaleK κ x := mul_pos hx (pow_pos hh _)
  have ht : 0 ≤ timeK κ x := by
    unfold timeK
    have hstep1 := hstep.trans_le (min_le_right _ _)
    linarith
  have hmain : scaleK κ x / 2 ≤
      Real.exp (timeK κ x) * (Real.exp (stepK κ x) - 1) ^ 128 := by
    calc
      _ = (x / 2) * stepK κ x ^ 128 := by unfold scaleK; ring
      _ ≤ _ := exponential_mainTerm_lower_bound_at_log 128 hx hh.le
        (hstep.le.trans (min_le_left _ _))
  have hlo : 2 * x * stepK κ x ^ 128 * primeDetectorZeroWeight x < scaleK κ x / 8 := by
    calc
      _ = (2 * scaleK κ x) * primeDetectorZeroWeight x := by unfold scaleK; ring
      _ < (2 * scaleK κ x) * (1 / 16) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = _ := by ring
  have hhibound : (x * 2 ^ 128 / primeDetectorHeight x ^ 126) * M < scaleK κ x / 16 := by
    rw [highK_eq hκ hx]
    have hhi' : (2 ^ 128 * M / κ ^ 128) * x ^ ((-13 : ℝ) / 75) < 1 / 16 := by
      simpa only [neg_div] using hhi
    calc
      _ < scaleK κ x * (1 / 16) := mul_lt_mul_of_pos_left hhi' hspos
      _ = _ := by ring
  have hvbound : (Real.pi ^ 2 / 6) * stepK κ x ^ 126 < scaleK κ x / 16 := by
    rw [trivialK_eq hκ hx]
    have hv' : (Real.pi ^ 2 / 6 / κ ^ 2) * x ^ ((-1 : ℝ) / 3) < 1 / 16 := hv
    calc
      _ < scaleK κ x * (1 / 16) := mul_lt_mul_of_pos_left hv' hspos
      _ = _ := by ring
  have hnpbound : stepK κ x ^ 127 * nonprimeMangoldtMass ⌊x⌋₊ < scaleK κ x / 16 := by
    have hk : 0 < κ ^ 127 := pow_pos hκ _
    calc
      _ = κ ^ 127 * ((x ^ ((-1 : ℝ) / 3)) ^ 127 * nonprimeMangoldtMass ⌊x⌋₊) := by
        unfold stepK primeDetectorStep; ring
      _ < κ ^ 127 * (κ / 16 * x * (x ^ ((-1 : ℝ) / 3)) ^ (127 + 1)) :=
        mul_lt_mul_of_pos_left hnp hk
      _ = _ := by unfold scaleK stepK primeDetectorStep; ring
  have herror :
      2 * x * stepK κ x ^ 128 * primeDetectorZeroWeight x +
        (x * 2 ^ 128 / primeDetectorHeight x ^ 126) * M +
        (Real.pi ^ 2 / 6) * stepK κ x ^ 126 +
        stepK κ x ^ 127 * nonprimeMangoldtMass ⌊x⌋₊ <
      Real.exp (timeK κ x) * (Real.exp (stepK κ x) - 1) ^ 128 := by
    linarith
  have hp := exists_prime_of_smoothed_total_error 126 hT hh.le ht (by
    simpa only [show 126 + 2 = 128 from rfl, show 126 + 1 = 127 from rfl,
      Nat.cast_ofNat, windowK, Real.exp_log hx,
      primeDetectorZeroWeight, primeDetectorHeight] using herror)
  obtain ⟨p, hprime, hlower, hupper⟩ := hp
  have hupper' : Real.log p ≤ Real.log x := by
    simpa only [show 126 + 2 = 128 from rfl, Nat.cast_ofNat, windowK] using hupper
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hple : (p : ℝ) ≤ x := by
    have hh := Real.exp_le_exp.mpr hupper'
    simpa only [Real.exp_log hp0, Real.exp_log hx] using hh
  have hplower : Real.exp (timeK κ x) ≤ (p : ℝ) := by
    simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hlower
  have hnear : x - 128 * κ * x ^ ((2 : ℝ) / 3) ≤ Real.exp (timeK κ x) := by
    have he := Real.add_one_le_exp (-128 * stepK κ x)
    have hm := mul_le_mul_of_nonneg_left he hx.le
    have hexp : Real.exp (timeK κ x) = x * Real.exp (-128 * stepK κ x) := by
      unfold timeK
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx]
      simp only [neg_mul]
    rw [hexp]
    have hxs := mul_stepK_eq (κ := κ) hx
    nlinarith
  exact ⟨p, hprime, hnear.trans hplower, hple⟩

/-- **Unconditional**: for every `C > 0`, every large real `x` has a prime in `[x - C x^{2/3}, x]`. -/
theorem eventually_prime_interval_two_thirds {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x - C * x ^ ((2 : ℝ) / 3) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  obtain ⟨K, hK, T₀, hdensity⟩ := exists_uniformZetaZeroDensity
  have hweight : Tendsto primeDetectorZeroWeight atTop (𝓝 0) := by
    unfold primeDetectorZeroWeight primeDetectorHeight
    exact tendsto_zetaZeroWeight_seventeen_fiftieths_of_density
      (by norm_num : (0 : ℝ) ≤ 23 / 8) hK.le (by norm_num : (23 : ℝ) / 8 < 50 / 17) hdensity
  have h := eventually_prime_interval_scaled_of_zeroWeight_tendsto
    (by positivity : (0 : ℝ) < C / 128) hweight
  refine h.mono fun x hx => ?_
  obtain ⟨p, hp, h1, h2⟩ := hx
  exact ⟨p, hp, by convert h1 using 2; ring, h2⟩

end MillsUncond
