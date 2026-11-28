import Mathlib
import HardyOmegaFC.Vendor.HeatFlowStirling

/-!
# Hardy Ω, rung D2: the functional-equation factor `χ` is large left of the critical line

With Mathlib's functional equation `riemannZeta_one_sub` (applied at `1 − s`),

  `ζ(s) = χ(s) ζ(1 − s)`,   `χ(s) = 2 (2π)^{s−1} Γ(1 − s) cos(π(1 − s)/2)`,

and for `0 ≤ σ = Re s ≤ 1/2`, `|t| = |Im s| ≥ 2`:

  `‖χ(s)‖ ≥ |t|^{1/2−σ} / (4π e²)`                                   (`norm_chi_ge`),

so `‖ζ(s)‖ ≥ |t|^{1/2−σ}/(4π e²) · ‖ζ(1 − s)‖` (`norm_zeta_ge`) and, in the shape rung D4 integrates,
`‖ζ(s)²/s‖² ≥ |t|^{−4σ} / (2 (4π e²)⁴) · ‖ζ(1 − s)‖⁴` (`norm_zeta_sq_div_sq_ge`); at `σ = 1/4 + ε` the
exponent is `−1 − 4ε`.

Pieces: `‖Γ(x + iy)‖ ≥ e^{−2} |y|^{x−1/2} e^{−π|y|/2}` for `x ∈ [1/2, 1]`, `|y| ≥ 2` from the vendored explicit
vertical Stirling formula (`HardyOmegaFC.Vendor.Stirling.vertical_stirling`, remainder `< 1/(12(|y| − 1))`), using
only `|y · arg z| ≤ |y| π/2` (so no case split on the sign of `y`); `‖cos w‖ ≥ (e^{|Im w|} − 1)/2` by the reverse
triangle inequality; `‖(2π)^{s−1}‖ = (2π)^{σ−1} ≥ 1/(2π)`. Constants are not sharp. No hypotheses beyond the
stated ranges; Mathlib plus the vendored file only.
-/

open Complex
open scoped Real

namespace DirichletDivisorProblem.HardyD2

/-- The functional-equation factor in Mathlib's normalisation: `ζ(s) = χ(s) ζ(1 − s)` (`zeta_eq_chi_mul`). -/
noncomputable def chi (s : ℂ) : ℂ :=
  2 * (2 * π) ^ (s - 1) * Gamma (1 - s) * cos (π * (1 - s) / 2)

/-- `ζ(s) = χ(s) ζ(1 − s)` off the real axis (Mathlib `riemannZeta_one_sub` at `1 − s`). -/
theorem zeta_eq_chi_mul {s : ℂ} (hs : s.im ≠ 0) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs
    have := congrArg Complex.im h
    simpa using this
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs
    have : s = 0 := by linear_combination -h
    simp [this]
  have := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at this
  rw [this, chi, neg_sub]

/-- Lower bound for `Γ` on vertical lines, real part in `[1/2, 1]`, from the explicit vertical Stirling formula. -/
theorem norm_Gamma_ge {z : ℂ} (hx0 : 1 / 2 ≤ z.re) (hx1 : z.re ≤ 1) (hy : 2 ≤ |z.im|) :
    Real.exp (-2) * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π * |z.im| / 2)) ≤ ‖Gamma z‖ := by
  obtain ⟨θ, hθ, hG⟩ := HardyOmegaFC.Vendor.Stirling.vertical_stirling (z := z) (by linarith)
  have hy0 : 0 < |z.im| := by linarith
  rw [hG, Complex.norm_exp]
  have hre : ((z - 1 / 2) * log z - z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) + θ).re
      = (z.re - 1 / 2) * Real.log ‖z‖ - z.im * arg z - z.re + Real.log (2 * π) / 2 + θ.re := by
    simp [Complex.mul_re, Complex.log_re, Complex.log_im]
  rw [hre, Real.rpow_def_of_pos hy0, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- the four estimates
  have hlog : Real.log |z.im| ≤ Real.log ‖z‖ :=
    Real.log_le_log hy0 (Complex.abs_im_le_norm z)
  have harg : z.im * arg z ≤ |z.im| * (π / 2) := by
    have h1 : |arg z| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
    calc z.im * arg z ≤ |z.im * arg z| := le_abs_self _
      _ = |z.im| * |arg z| := abs_mul _ _
      _ ≤ |z.im| * (π / 2) := by gcongr
  have hc : 0 ≤ Real.log (2 * π) / 2 := by
    have : (1 : ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg this
    linarith
  have hθre : -(1 / 12 : ℝ) ≤ θ.re := by
    have h1 : -‖θ‖ ≤ θ.re := by
      have := Complex.abs_re_le_norm θ
      have := neg_abs_le θ.re
      linarith
    have h2 : 1 / (12 * (|z.im| - 1)) ≤ 1 / 12 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  have hmul : (z.re - 1 / 2) * Real.log |z.im| ≤ (z.re - 1 / 2) * Real.log ‖z‖ :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  nlinarith

/-- `‖cos w‖ ≥ (e^{|Im w|} − 1)/2`. -/
theorem norm_cos_ge (w : ℂ) : (Real.exp |w.im| - 1) / 2 ≤ ‖cos w‖ := by
  have hcos : cos w = (cexp (w * I) + cexp (-w * I)) / 2 := Complex.cos.eq_1 w
  have ha : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have hb : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  rw [hcos, norm_div, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h]
    have : ‖cexp (-w * I)‖ - ‖cexp (w * I)‖ ≤ ‖cexp (w * I) + cexp (-w * I)‖ := by
      have := norm_sub_le (cexp (w * I) + cexp (-w * I)) (cexp (w * I))
      simp only [add_sub_cancel_left] at this
      linarith
    have : Real.exp (-w.im) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [ha, hb] at *
    linarith
  · rw [abs_of_nonpos h]
    have : ‖cexp (w * I)‖ - ‖cexp (-w * I)‖ ≤ ‖cexp (w * I) + cexp (-w * I)‖ := by
      have := norm_sub_le (cexp (w * I) + cexp (-w * I)) (cexp (-w * I))
      simp only [add_sub_cancel_right] at this
      linarith
    have : Real.exp w.im ≤ 1 := Real.exp_le_one_iff.mpr h
    rw [ha, hb] at *
    linarith

/-- The constant of D2: `K = 4π e²`. -/
noncomputable def K : ℝ := 4 * π * Real.exp 2

lemma K_pos : 0 < K := by unfold K; positivity

/-- **D2.** For `0 ≤ σ ≤ 1/2` and `|t| ≥ 2`: `‖χ(σ + it)‖ ≥ |t|^{1/2−σ} / (4π e²)`. -/
theorem norm_chi_ge {s : ℂ} (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K ≤ ‖chi s‖ := by
  have ht0 : 0 < |s.im| := by linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  -- the power of `2π`
  have hpow : 1 / π ≤ 2 * ‖((2 * π : ℝ) : ℂ) ^ (s - 1)‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h2π]
    have : (2 * π) ^ (-1 : ℝ) ≤ (2 * π) ^ (s - 1).re := by
      apply Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.pi_gt_three])
      simp; linarith
    rw [Real.rpow_neg_one] at this
    have hπ : 0 < π := Real.pi_pos
    calc 1 / π = 2 * (2 * π)⁻¹ := by field_simp
      _ ≤ _ := by linarith
  -- Gamma
  have hG := norm_Gamma_ge (z := 1 - s) (by simp; linarith) (by simp; linarith)
    (by simpa [abs_neg] using ht)
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg] at hG
  -- cos
  have hC := norm_cos_ge (π * (1 - s) / 2)
  have him : (π * (1 - s) / 2 : ℂ).im = -(π * s.im / 2) := by simp; ring
  rw [him, abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two] at hC
  have hE : 2 ≤ Real.exp (π * |s.im| / 2) := by
    have := Real.add_one_le_exp (π * |s.im| / 2)
    nlinarith [Real.pi_gt_three]
  have hC' : Real.exp (π * |s.im| / 2) / 4 ≤ ‖cos (π * (1 - s) / 2)‖ := by linarith
  -- assemble
  have hnorm : ‖chi s‖ = 2 * ‖((2 * π : ℝ) : ℂ) ^ (s - 1)‖ * ‖Gamma (1 - s)‖
      * ‖cos (π * (1 - s) / 2)‖ := by
    simp only [chi, norm_mul, Complex.norm_ofNat]
    push_cast
    ring
  rw [hnorm]
  have hrp : 0 ≤ |s.im| ^ (1 - s.re - 1 / 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hexp : Real.exp (-(π * |s.im| / 2)) * Real.exp (π * |s.im| / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have he : (1 - s.re - 1 / 2) = 1 / 2 - s.re := by ring
  rw [he] at hG hrp
  calc |s.im| ^ (1 / 2 - s.re) / K
      = 1 / π * (Real.exp (-2) * |s.im| ^ (1 / 2 - s.re) * Real.exp (-(π * |s.im| / 2)))
          * (Real.exp (π * |s.im| / 2) / 4) := by
        unfold K
        have hπ : 0 < π := Real.pi_pos
        rw [Real.exp_neg]
        field_simp
        rw [← Real.exp_add]
        simp
    _ ≤ _ := by
        gcongr

/-- **D2, zeta form.** For `0 ≤ σ ≤ 1/2` and `|t| ≥ 2`: `‖ζ(s)‖ ≥ |t|^{1/2−σ}/(4π e²) · ‖ζ(1 − s)‖`. -/
theorem norm_zeta_ge {s : ℂ} (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K * ‖riemannZeta (1 - s)‖ ≤ ‖riemannZeta s‖ := by
  have hs : s.im ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  rw [zeta_eq_chi_mul hs, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_chi_ge hσ0 hσ1 ht) (norm_nonneg _)

/-- **D2, D4's shape.** For `0 ≤ σ ≤ 1/2` and `|t| ≥ 2`:
`‖ζ(s)²/s‖² ≥ |t|^{−4σ} / (2 K⁴) · ‖ζ(1 − s)‖⁴` (at `σ = 1/4 + ε` the exponent is `−1 − 4ε`). -/
theorem norm_zeta_sq_div_sq_ge {s : ℂ} (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (-4 * s.re) / (2 * K ^ 4) * ‖riemannZeta (1 - s)‖ ^ 4
      ≤ ‖riemannZeta s ^ 2 / s‖ ^ 2 := by
  have ht0 : 0 < |s.im| := by linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at ht; simp at ht; linarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hZ := norm_zeta_ge hσ0 hσ1 ht
  set A := |s.im| ^ (1 / 2 - s.re) / K with hA
  have hA0 : 0 ≤ A := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) K_pos.le
  -- `‖s‖² ≤ 2 t²`
  have hss : ‖s‖ ^ 2 ≤ 2 * |s.im| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]
    have : |s.re| ≤ |s.im| := by rw [abs_of_nonneg hσ0]; linarith
    have h2 := sq_le_sq.mpr this
    nlinarith [h2]
  -- `A⁴ = |t|^{2−4σ}/K⁴ = |t|^{−4σ} t² / K⁴`
  have hA4 : A ^ 4 = |s.im| ^ (-4 * s.re) * |s.im| ^ 2 / K ^ 4 := by
    rw [hA, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast (|s.im|) 2,
      ← Real.rpow_add ht0]
    congr 2
    push_cast
    ring
  rw [norm_div, norm_pow, div_pow, ← pow_mul]
  rw [le_div_iff₀ (by positivity)]
  have hZ4 : (A * ‖riemannZeta (1 - s)‖) ^ 4 ≤ ‖riemannZeta s‖ ^ (2 * 2) :=
    pow_le_pow_left₀ (mul_nonneg hA0 (norm_nonneg _)) hZ 4
  rw [mul_pow, hA4] at hZ4
  have hK4 : 0 < K ^ 4 := pow_pos K_pos 4
  have hp : 0 ≤ |s.im| ^ (-4 * s.re) := Real.rpow_nonneg (abs_nonneg _) _
  have hz4 : 0 ≤ ‖riemannZeta (1 - s)‖ ^ 4 := by positivity
  calc |s.im| ^ (-4 * s.re) / (2 * K ^ 4) * ‖riemannZeta (1 - s)‖ ^ 4 * ‖s‖ ^ 2
      ≤ |s.im| ^ (-4 * s.re) / (2 * K ^ 4) * ‖riemannZeta (1 - s)‖ ^ 4 * (2 * |s.im| ^ 2) := by
        gcongr
    _ = |s.im| ^ (-4 * s.re) * |s.im| ^ 2 / K ^ 4 * ‖riemannZeta (1 - s)‖ ^ 4 := by
        field_simp
    _ ≤ _ := hZ4

end DirichletDivisorProblem.HardyD2
