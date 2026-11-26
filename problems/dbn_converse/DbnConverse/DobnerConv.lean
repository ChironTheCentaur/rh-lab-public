import DeBruijnNewman.Constant
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# `H_t` for `t < 0` is a Gaussian average of `H_0`

Dobner (arXiv:2005.05142, §3, first display): for `t < 0`, `c = −t`,

  `H_t(z) = (4πc)^{−1/2} ∫ e^{−x²/(4c)} H_0(z + x) dx`        for every `z ∈ ℂ`,

from `e^{−cu²} = (4πc)^{−1/2} ∫ e^{iux} e^{−x²/(4c)} dx` (Mathlib's Gaussian Fourier transform) and
Fubini. The shift `x` sits inside `H_0`'s argument, so no contour shift is needed. In terms of
`ξ_t(s) = 8 H_t(i(1 − 2s))` (so that `ξ_t((1+iz)/2) = 8 H_t(z)` and `ξ_0 = ξ`):

  `ξ_t(s) = (πc)^{−1/2} ∫ e^{−v²/c} ξ(s + iv) dv`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace DbnConverse.Dobner

open DeBruijnNewman

/-- `∫_ℝ e^{tu²} Φ(u) e^{izu} du = 2 H_t(z)` for `t ≤ 0`. -/
lemma integrable_wt_mul_exp {t : ℝ} (ht : t ≤ 0) (z : ℂ) :
    Integrable fun u : ℝ => ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.exp (I * z * u) := by
  have h := integrable_Φ_mul_exp z
  have h2 : Integrable fun u : ℝ => ((Real.exp (t * u ^ 2) : ℝ) : ℂ) *
      ((Φ u : ℂ) * Complex.exp (I * z * u)) := by
    refine h.bdd_mul (c := 1) ?_ (Eventually.of_forall fun u => ?_)
    · exact (by fun_prop : Continuous fun u : ℝ => ((Real.exp (t * u ^ 2) : ℝ) : ℂ)).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  refine h2.congr (Eventually.of_forall fun u => ?_)
  push_cast; ring

lemma integral_line_eq_two_H_of_nonpos {t : ℝ} (ht : t ≤ 0) (z : ℂ) :
    ∫ u : ℝ, ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.exp (I * z * u) = 2 * H t z := by
  set f : ℝ → ℂ := fun u => ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.exp (I * z * u)
  have hf := integrable_wt_mul_exp ht z
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn,
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero,
    ← integral_add (hf.comp_neg).integrableOn hf.integrableOn, H, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [Φ_neg, neg_sq]
  have h := Complex.two_cos (z * u)
  push_cast
  rw [show I * z * -(u : ℂ) = -(z * u) * I by ring, show I * z * (u : ℂ) = z * u * I by ring]
  linear_combination (-(Complex.exp ((t : ℂ) * (u : ℂ) ^ 2) * (Φ u : ℂ))) * h

/-- The Gaussian Fourier transform in the form used here: `e^{−cu²} = K⁻¹ ∫ e^{iux} e^{−bx²} dx`,
`b = 1/(4c)`, `K = (π/b)^{1/2}`. -/
lemma cexp_neg_mul_sq_eq {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Complex.exp (-(c : ℂ) * u ^ 2) =
      ((π / (1 / (4 * c) : ℂ)) ^ (1 / 2 : ℂ))⁻¹ *
        ∫ x : ℝ, Complex.exp (I * u * x) * Complex.exp (-(1 / (4 * c) : ℂ) * x ^ 2) := by
  have hb : 0 < (1 / (4 * c) : ℂ).re := by
    have : (1 / (4 * c) : ℂ) = ((1 / (4 * c) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]; positivity
  rw [fourierIntegral_gaussian hb (u : ℂ)]
  have hK : (π / (1 / (4 * c) : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h
    have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    exfalso; field_simp at h
    have : ((π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    simp_all
  rw [← mul_assoc, inv_mul_cancel₀ hK, one_mul]
  congr 1
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  field_simp

/-- `(π / (1/(4c)))^{1/2} = √(4πc)` as a complex number. -/
lemma gauss_const_eq {c : ℝ} (hc : 0 < c) :
    (π / (1 / (4 * c) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (4 * π * c) : ℝ) : ℂ) := by
  have e : (π / (1 / (4 * c) : ℂ)) = ((4 * π * c : ℝ) : ℂ) := by
    have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    push_cast; field_simp
  rw [e, Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  push_cast; ring_nf

/-- **Gaussian convolution** (Dobner §3): for `t < 0`, `c = −t` and every `z ∈ ℂ`,
`H_t(z) = (4πc)^{−1/2} ∫ e^{−x²/(4c)} H_0(z + x) dx`. -/
theorem H_eq_gaussian_average {t : ℝ} (ht : t < 0) (z : ℂ) :
    H t z = ((Real.sqrt (4 * π * (-t)) : ℝ) : ℂ)⁻¹ *
      ∫ x : ℝ, Complex.exp (-(1 / (4 * (-t)) : ℂ) * x ^ 2) * H 0 (z + x) := by
  set c : ℝ := -t with hc_def
  have hc : 0 < c := by simp [c]; linarith
  set b : ℂ := (1 / (4 * c) : ℂ)
  set K : ℂ := (π / b) ^ (1 / 2 : ℂ)
  have hKeq : K = ((Real.sqrt (4 * π * c) : ℝ) : ℂ) := gauss_const_eq hc
  -- the integrand on ℝ × ℝ
  set g1 : ℝ → ℂ := fun u => (Φ u : ℂ) * Complex.exp (I * z * u)
  set g2 : ℝ → ℂ := fun x => Complex.exp (-b * x ^ 2)
  set F : ℝ → ℝ → ℂ := fun u x => g1 u * (Complex.exp (I * u * x) * g2 x)
  have hg1 : Integrable g1 := integrable_Φ_mul_exp z
  have hb_re : 0 < b.re := by
    have : b = ((1 / (4 * c) : ℝ) : ℂ) := by simp [b]
    rw [this, ofReal_re]; positivity
  have hg2 : Integrable g2 := by
    have := integrable_cexp_quadratic hb_re 0 0
    simpa [g2] using this
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hprod := (Integrable.mul_prod hg1.norm hg2.norm : Integrable (fun p : ℝ × ℝ => ‖g1 p.1‖ * ‖g2 p.2‖)
      (volume.prod volume))
    refine hprod.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have : Continuous g1 := by
        have := continuous_Φ; simp only [g1]; fun_prop
      exact (by simp only [F, g2]; fun_prop :
        Continuous (Function.uncurry F)).aestronglyMeasurable
    · simp only [Function.uncurry, F, norm_mul]
      have : ‖Complex.exp (I * (p.1 : ℂ) * p.2)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [this, one_mul]
  have hstep1 : 2 * H t z = ∫ u : ℝ, g1 u * Complex.exp (-(c : ℂ) * u ^ 2) := by
    rw [← integral_line_eq_two_H_of_nonpos ht.le z]
    congr 1; funext u
    simp only [g1, c]; push_cast; ring_nf
  have hstep2 : ∫ u : ℝ, g1 u * Complex.exp (-(c : ℂ) * u ^ 2) = K⁻¹ * ∫ u : ℝ, ∫ x : ℝ, F u x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show g1 u * Complex.exp (-(c : ℂ) * u ^ 2) = K⁻¹ * ∫ x : ℝ, F u x
    rw [cexp_neg_mul_sq_eq hc u, ← integral_const_mul, ← integral_const_mul K⁻¹, ← integral_const_mul (g1 u)]
    congr 1; funext x
    simp only [F, g2, K, b]; ring
  have hstep3 : ∫ u : ℝ, ∫ x : ℝ, F u x = ∫ x : ℝ, g2 x * (2 * H 0 (z + x)) := by
    rw [integral_integral_swap hF]
    congr 1; funext x
    rw [← integral_line_eq_two_H (z + x), ← integral_const_mul]
    congr 1; funext u
    simp only [F, g1, g2]
    rw [show I * (z + x) * (u : ℂ) = I * z * u + I * u * x by ring, Complex.exp_add]
    ring
  have h := hstep1.trans (hstep2.trans (by rw [hstep3]))
  have e2 : ∫ x : ℝ, g2 x * (2 * H 0 (z + x)) = 2 * ∫ x : ℝ, g2 x * H 0 (z + x) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e2] at h
  rw [← hKeq]
  have : H t z = K⁻¹ * ∫ x : ℝ, g2 x * H 0 (z + x) := by
    linear_combination h / 2
  rw [this]
  congr 2; funext x
  simp only [g2, b, c]; push_cast; ring_nf

/-- `ξ_t(s) = 8 H_t(i(1 − 2s))`, so that `ξ_t((1 + iz)/2) = 8 H_t(z)` and `ξ_0 = ξ`. -/
noncomputable def xiT (t : ℝ) (s : ℂ) : ℂ := 8 * H t (I * (1 - 2 * s))

lemma xiT_zero (s : ℂ) : xiT 0 s = xi s := by
  have e : (1 + I * (I * (1 - 2 * s))) / 2 = s := by linear_combination (1 - 2 * s) / 2 * I_sq
  rw [xiT, H_zero_eq, e]; ring

lemma xiT_half (t : ℝ) (z : ℂ) : xiT t ((1 + I * z) / 2) = 8 * H t z := by
  rw [xiT]; congr 2; linear_combination (-z) * I_sq

/-- **Gaussian convolution, `ξ` form**: for `t < 0`, `c = −t`,
`ξ_t(s) = (πc)^{−1/2} ∫ e^{−v²/c} ξ(s + iv) dv`. -/
theorem xiT_eq_gaussian_average {t : ℝ} (ht : t < 0) (s : ℂ) :
    xiT t s = ((Real.sqrt (π * (-t)) : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, Complex.exp (-(1 / (-t) : ℂ) * v ^ 2) * xi (s + I * v) := by
  have hc : 0 < -t := by linarith
  rw [xiT, H_eq_gaussian_average ht]
  set g : ℝ → ℂ := fun v => Complex.exp (-(1 / (-t) : ℂ) * v ^ 2) * xi (s + I * v)
  have hx : ∀ x : ℝ, Complex.exp (-(1 / (4 * (-t)) : ℂ) * x ^ 2) * H 0 (I * (1 - 2 * s) + x) =
      g ((1 / 2 : ℝ) * x) / 8 := by
    intro x
    have e1 : (1 + I * (I * (1 - 2 * s) + x)) / 2 = s + I * (((1 / 2 : ℝ) * x : ℝ) : ℂ) := by
      push_cast; linear_combination (1 - 2 * s) / 2 * I_sq
    have e2 : -(1 / (4 * (-t)) : ℂ) * x ^ 2 = -(1 / (-t) : ℂ) * (((1 / 2 : ℝ) * x : ℝ) : ℂ) ^ 2 := by
      push_cast; ring
    rw [H_zero_eq, e1, e2]; simp only [g]; ring
  simp_rw [hx]
  rw [integral_div, Measure.integral_comp_mul_left g (1 / 2 : ℝ)]
  have h4 : Real.sqrt (4 * π * (-t)) = 2 * Real.sqrt (π * (-t)) := by
    rw [show 4 * π * (-t) = 2 ^ 2 * (π * (-t)) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h4]
  have hs : Real.sqrt (π * (-t)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [one_div, inv_inv, abs_two, Complex.real_smul]
  push_cast
  field_simp

end DbnConverse.Dobner
