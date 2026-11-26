import SpeiserLM

open Complex Set Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace SpeiserLM

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.Hardy Zeta23.XiPrime.ZeroCount Zeta23.Analytic

theorem pair_nonneg_plant (x y h : ℝ) (hx : 0 < x) (hc : h ^ 2 ≤ x ^ 2 + y ^ 2)
    (hA : 0 < (x - h) ^ 2 + y ^ 2) (hB : 0 < (x + h) ^ 2 + y ^ 2) :
    0 ≤ (x - h) / ((x - h) ^ 2 + y ^ 2) + (x + h) / ((x + h) ^ 2 + y ^ 2) := by
  rw [div_add_div _ _ hA.ne' hB.ne']
  apply div_nonneg _ (by positivity)
  have : (x - h) * ((x + h) ^ 2 + y ^ 2) + ((x - h) ^ 2 + y ^ 2) * (x + h)
      = 2 * x * (x ^ 2 + y ^ 2 - h ^ 2) := by ring
  rw [this]
  have : 0 ≤ x ^ 2 + y ^ 2 - h ^ 2 := by linarith
  positivity

theorem pair_ge_plant (x y h : ℝ) (hx : 0 < x) (hxh : 2 * x ≤ |h|) :
    -(32 * x / h ^ 2) ≤ (x - h) / ((x - h) ^ 2 + y ^ 2) + (x + h) / ((x + h) ^ 2 + y ^ 2) := by
  have hh : 0 < |h| := by linarith
  have hh2 : 0 < h ^ 2 := by rw [← sq_abs]; positivity
  have hA4 : h ^ 2 / 4 ≤ (x - h) ^ 2 + y ^ 2 := by
    have : |h| / 2 ≤ |x - h| := by
      have := abs_sub_abs_le_abs_sub h x
      rw [abs_sub_comm h x, abs_of_pos hx] at this; linarith
    have : (|h| / 2) ^ 2 ≤ (x - h) ^ 2 := by
      rw [← sq_abs (x - h)]; exact pow_le_pow_left₀ (by positivity) this 2
    rw [div_pow, sq_abs] at this
    nlinarith [sq_nonneg y]
  have hB4 : h ^ 2 / 4 ≤ (x + h) ^ 2 + y ^ 2 := by
    have : |h| / 2 ≤ |x + h| := by
      have := abs_sub_abs_le_abs_sub h (-x)
      rw [sub_neg_eq_add, abs_neg, abs_of_pos hx, add_comm h x] at this; linarith
    have : (|h| / 2) ^ 2 ≤ (x + h) ^ 2 := by
      rw [← sq_abs (x + h)]; exact pow_le_pow_left₀ (by positivity) this 2
    rw [div_pow, sq_abs] at this
    nlinarith [sq_nonneg y]
  have hA : 0 < (x - h) ^ 2 + y ^ 2 := lt_of_lt_of_le (by positivity) hA4
  have hB : 0 < (x + h) ^ 2 + y ^ 2 := lt_of_lt_of_le (by positivity) hB4
  set A := (x - h) ^ 2 + y ^ 2
  set B := (x + h) ^ 2 + y ^ 2
  rw [div_add_div _ _ hA.ne' hB.ne']
  have hnum : (x - h) * B + A * (x + h) = 2 * x * (x ^ 2 + y ^ 2 - h ^ 2) := by
    simp only [A, B]; ring
  rw [hnum]
  have hAB : h ^ 2 / 4 * (h ^ 2 / 4) ≤ A * B := mul_le_mul hA4 hB4 (by positivity) hA.le
  have hAB0 : 0 < A * B := by positivity
  -- 2x(x²+y²−h²) ≥ −2x h²  and  AB ≥ h⁴/16
  have h1 : -(2 * x * h ^ 2) ≤ 2 * x * (x ^ 2 + y ^ 2 - h ^ 2) := by nlinarith [sq_nonneg x, sq_nonneg y]
  have h2 : -(32 * x / h ^ 2) ≤ -(2 * x * h ^ 2) / (A * B) := by
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hAB0 hh2]
    nlinarith
  exact h2.trans (div_le_div_of_nonneg_right h1 hAB0.le)

theorem re_gammaPart_ge_plant {s : ℂ} (h0 : 0 < s.re) (h2 : s.re ≤ 2) (him : 2 ≤ |s.im|) :
    (1 / 2) * Real.log (|s.im| / 2) - 7 / 2
      ≤ (logDeriv Gammaℝ (1 - s) - 1 / s - 1 / (s - 1)).re := by
  have hs : s.im ≠ 0 := by intro h; rw [h] at him; norm_num at him
  have hu : (1 - s).im ≠ 0 := im_one_sub_ne_zero hs
  have hshift := logDeriv_Gammaℝ_shift hu
  have e3 : (1 : ℂ) - s + 2 = 3 - s := by ring
  rw [e3] at hshift
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_im_ne_zero hs)
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (ne_one_of_im_ne_zero hs).symm
  have hcollapse : logDeriv Gammaℝ (1 - s) - 1 / s - 1 / (s - 1) = logDeriv Gammaℝ (3 - s) - 1 / s := by
    rw [hshift]
    have : (1 : ℂ) / (1 - s) + 1 / (s - 1) = 0 := by
      rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]; ring
    linear_combination -this
  rw [hcollapse, Complex.sub_re]
  have hA := re_logDeriv_Gammaℝ_ge (s := 3 - s) (by simp; linarith) (by simpa [abs_neg] using him)
  have him3 : |(3 - s).im| = |s.im| := by simp [abs_neg]
  rw [him3] at hA
  -- Re (1/s) = σ/|s|² ≤ 2/4
  have hinv : (1 / s).re ≤ 1 / 2 := by
    rw [one_div, Complex.inv_re]
    have hn : s.im ^ 2 ≤ Complex.normSq s := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg s.re]
    have h4 : 4 ≤ s.im ^ 2 := by nlinarith [sq_abs s.im, abs_nonneg s.im]
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

theorem Psi_eq_neg_chiFE_mul_plant {s : ℂ} (hs : s.im ≠ 0) :
    Psi s = -chiFE s * deriv riemannZeta (1 - s) := by
  rw [Psi, deriv_riemannZeta_eq hs, deriv_chiFE hs, zeta_eq_chiFE_mul hs]
  ring

theorem eventually_log_lt_plant (C : ℝ) (hC : 0 < C) : ∃ T₀ : ℝ, ∀ T ≥ T₀, 1 + C * Real.log (2 * T + 5) < T := by
  -- log y ≤ y^{1/2}·2 ... use log y ≤ √y (Real.log_le_rpow_div) in the crude form log y ≤ 2√y
  have key : ∀ y : ℝ, 0 < y → Real.log y ≤ 2 * Real.sqrt y := by
    intro y hy
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
    rw [Real.log_sqrt hy.le] at h
    nlinarith [Real.sqrt_nonneg y]
  refine ⟨(8 * C + 4) ^ 2 + 5, fun T hT => ?_⟩
  have hT5 : 5 ≤ T := by nlinarith [sq_nonneg (8 * C + 4)]
  have hy : 0 < 2 * T + 5 := by linarith
  have h1 := key _ hy
  have hs : Real.sqrt (2 * T + 5) ≤ 2 * Real.sqrt T := by
    rw [show 2 * Real.sqrt T = Real.sqrt (4 * T) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsT : 8 * C + 4 ≤ Real.sqrt T := by
    rw [show 8 * C + 4 = Real.sqrt ((8 * C + 4) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by linarith)
  have hlog : C * Real.log (2 * T + 5) ≤ 4 * C * Real.sqrt T := by
    have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : 2 * Real.sqrt (2 * T + 5) ≤ 4 * Real.sqrt T))
      hC.le
    linarith
  nlinarith [Real.sqrt_nonneg T]

end SpeiserLM
