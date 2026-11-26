import Mathlib
import Zeta23.ExplicitFormula
import Zeta23.Poisson.PaperFT

/-!
# The Fejér weight

For `T > 0` let `tri T u = max 0 (1 − |u|/T)` (the triangle on `[−T, T]`) and
`fej T r = 2(1 − cos rT)/(T r²)` (`fej T 0 = T`). Then

* `paperFT_tri`: `∫ tri(u) e^{iru} du = fej T r`;
* `W T y = fej T y / 2π ≥ 0`, `W` is continuous and integrable, `W T y ≤ (2T + 8/T)/(1 + y²)`;
* `integral_W_mul_cexp`: `∫ W(y) e^{iγy} dy = tri T γ` (Fourier inversion, `Zeta23.EF.paper_inversion`).

So `W` is a nonnegative weight whose Fourier transform is supported in `[−T, T]`: averaging a
function of `v` against `W(v − v₁)` multiplies the frequency `γ` by `tri T γ`, which kills `|γ| ≥ T`.
-/

open MeasureTheory Complex Set Filter
open scoped Real FourierTransform

noncomputable section

namespace LeanClassics.PiLiFejer

variable {T : ℝ}

/-- The triangle `max 0 (1 − |u|/T)`. -/
def tri (T u : ℝ) : ℝ := max 0 (1 - |u| / T)

lemma tri_nonneg (u : ℝ) : 0 ≤ tri T u := le_max_left _ _

lemma tri_le_one (hT : 0 < T) (u : ℝ) : tri T u ≤ 1 :=
  max_le zero_le_one (by have : 0 ≤ |u| / T := by positivity
                         linarith)

lemma tri_eq_zero (hT : 0 < T) {u : ℝ} (hu : T ≤ |u|) : tri T u = 0 := by
  unfold tri
  refine max_eq_left ?_
  rw [sub_nonpos, le_div_iff₀ hT]; linarith

lemma tri_eq (hT : 0 < T) {u : ℝ} (hu : |u| ≤ T) : tri T u = 1 - |u| / T := by
  unfold tri
  refine max_eq_right ?_
  rw [sub_nonneg, div_le_one hT]; exact hu

lemma tri_neg (u : ℝ) : tri T (-u) = tri T u := by simp [tri]

lemma continuous_tri : Continuous (tri T) := by
  unfold tri; fun_prop

lemma tri_zero (hT : 0 < T) : tri T 0 = 1 := by
  rw [tri_eq hT (by simp [hT.le])]; simp

/-- `fej T r = 2(1 − cos rT)/(T r²)`, and `T` at `r = 0`. -/
def fej (T r : ℝ) : ℝ := if r = 0 then T else 2 * (1 - Real.cos (r * T)) / (T * r ^ 2)

lemma fej_nonneg (hT : 0 < T) (r : ℝ) : 0 ≤ fej T r := by
  unfold fej
  split_ifs with hr
  · exact hT.le
  · have := Real.cos_le_one (r * T); positivity

lemma fej_le (hT : 0 < T) (r : ℝ) : fej T r ≤ T := by
  unfold fej
  split_ifs with hr
  · exact le_rfl
  · have hc := Real.one_sub_sq_div_two_le_cos (x := r * T)
    have hr2 : 0 < r ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma fej_le_div (hT : 0 < T) {r : ℝ} (hr : r ≠ 0) : fej T r ≤ 4 / (T * r ^ 2) := by
  unfold fej
  rw [if_neg hr]
  have := Real.neg_one_le_cos (r * T)
  have hr2 : 0 < T * r ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hr2]; linarith

lemma fej_le_inv (hT : 0 < T) (r : ℝ) : fej T r ≤ (2 * T + 8 / T) * (1 + r ^ 2)⁻¹ := by
  have h1 : 0 < 1 + r ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1]
  rcases le_or_gt (r ^ 2) 1 with hr | hr
  · have := fej_le hT r
    have := fej_nonneg hT r
    have : 0 < 8 / T := by positivity
    nlinarith
  · have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
    have h := fej_le_div hT hr0
    have hf0 := fej_nonneg hT r
    have hr2 : 0 < r ^ 2 := by positivity
    have e : 4 / (T * r ^ 2) * (2 * r ^ 2) = 8 / T := by field_simp; ring
    have h2 : fej T r * (1 + r ^ 2) ≤ fej T r * (2 * r ^ 2) := by nlinarith
    have h3 : fej T r * (2 * r ^ 2) ≤ 4 / (T * r ^ 2) * (2 * r ^ 2) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have : 0 ≤ 2 * T * (1 + r ^ 2) := by positivity
    nlinarith

/-- `∫₀ᵀ (1 − u/T) cos(ru) du = (1 − cos rT)/(T r²)` for `r ≠ 0`. -/
lemma integral_one_sub_mul_cos (hT : 0 < T) {r : ℝ} (hr : r ≠ 0) :
    ∫ u in (0 : ℝ)..T, (1 - u / T) * Real.cos (r * u) = (1 - Real.cos (r * T)) / (T * r ^ 2) := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) T, HasDerivAt
      (fun u => (1 - u / T) * Real.sin (r * u) / r - Real.cos (r * u) / (T * r ^ 2))
      ((1 - u / T) * Real.cos (r * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u => r * u) r u := by simpa using (hasDerivAt_id u).const_mul r
    have hs := (Real.hasDerivAt_sin (r * u)).comp u h1
    have hc := (Real.hasDerivAt_cos (r * u)).comp u h1
    have hl : HasDerivAt (fun u => 1 - u / T) (-(1 / T)) u := by
      simpa using ((hasDerivAt_id u).div_const T).const_sub 1
    have := ((hl.mul hs).div_const r).sub (hc.div_const (T * r ^ 2))
    refine this.congr_deriv ?_
    simp only [Function.comp]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, div_self hT.ne', sub_self, zero_mul, zero_div]
  field_simp
  ring

lemma integral_one_sub (hT : 0 < T) : ∫ u in (0 : ℝ)..T, (1 - u / T) = T / 2 := by
  rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_div, integral_id]
  simp
  field_simp
  ring

/-- The triangle as a complex function. -/
def triC (T : ℝ) : ℝ → ℂ := fun u => (tri T u : ℂ)

lemma continuous_triC : Continuous (triC T) := Complex.continuous_ofReal.comp continuous_tri

lemma triC_support (hT : 0 < T) (u : ℝ) (hu : triC T u ≠ 0) : |u| ≤ T := by
  by_contra h
  exact hu (by simp [triC, tri_eq_zero hT (not_le.mp h).le])

lemma integrable_triC (hT : 0 < T) : Integrable (triC T) :=
  continuous_triC.integrable_of_hasCompactSupport
    (Zeta23.hasCompactSupport_of_support_subset_abs (triC_support hT))

/-- `paperFT tri = fej`. -/
lemma paperFT_tri (hT : 0 < T) (r : ℝ) : Zeta23.paperFT (triC T) r = (fej T r : ℂ) := by
  rw [Zeta23.paperFT_def]
  set g : ℝ → ℂ := fun u => triC T u * cexp (I * (r : ℂ) * u) with hg
  have hsupp : ∀ u ∉ Icc (-T) T, g u = 0 := fun u hu => by
    have : T ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hg, triC, tri_eq_zero hT this]
  have hgc : Continuous g := by
    simp only [hg]; exact continuous_triC.mul (by fun_prop)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
  have hneg : ∫ u in (-T)..0, g u = ∫ u in (0 : ℝ)..T, g (-u) := by
    rw [intervalIntegral.integral_comp_neg]; simp
  have hgn : Continuous fun u => g (-u) := hgc.comp continuous_neg
  rw [hneg, ← intervalIntegral.integral_add (hgn.intervalIntegrable _ _)
    (hgc.intervalIntegrable _ _)]
  have hpt : ∀ u ∈ uIcc (0 : ℝ) T, g (-u) + g u = (((2 * ((1 - u / T) * Real.cos (r * u))) : ℝ) : ℂ) := by
    intro u hu
    rw [uIcc_of_le hT.le] at hu
    have h1 : tri T u = 1 - u / T := by rw [tri_eq hT (by rw [abs_of_nonneg hu.1]; exact hu.2), abs_of_nonneg hu.1]
    simp only [hg, triC, tri_neg, h1]
    push_cast
    rw [Complex.cos, show I * (r : ℂ) * (-(u : ℂ)) = -((r : ℂ) * u) * I by ring,
      show I * (r : ℂ) * (u : ℂ) = ((r : ℂ) * u) * I by ring]
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_const_mul]
  unfold fej
  split_ifs with hr
  · subst hr
    simp only [zero_mul, Real.cos_zero, mul_one]
    rw [integral_one_sub hT]; ring
  · rw [integral_one_sub_mul_cos hT hr]; ring

/-- The Fejér weight `W T y = fej T y / 2π`. -/
def W (T y : ℝ) : ℝ := fej T y / (2 * π)

lemma W_nonneg (hT : 0 < T) (y : ℝ) : 0 ≤ W T y := by
  unfold W; have := fej_nonneg hT y; positivity

lemma W_le_inv (hT : 0 < T) (y : ℝ) : W T y ≤ (2 * T + 8 / T) * (1 + y ^ 2)⁻¹ := by
  unfold W
  have := fej_le_inv hT y
  have h0 := fej_nonneg hT y
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ (2 * T + 8 / T) * (1 + y ^ 2)⁻¹ := by positivity
  nlinarith [Real.pi_gt_three]

lemma W_eq_paperFT (hT : 0 < T) (y : ℝ) :
    ((W T y : ℝ) : ℂ) = (1 / (2 * π) : ℂ) * Zeta23.paperFT (triC T) y := by
  rw [paperFT_tri hT, W]; push_cast; ring

lemma measurable_fej : Measurable (fej T) := by
  unfold fej
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

lemma measurable_W : Measurable (W T) := by
  unfold W; exact measurable_fej.div_const _

lemma integrable_W (hT : 0 < T) : Integrable (W T) := by
  refine (integrable_inv_one_add_sq.const_mul (2 * T + 8 / T)).mono'
    measurable_W.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
  exact W_le_inv hT y

lemma integrable_fourier_triC (hT : 0 < T) : Integrable (𝓕 (triC T)) := by
  have h : 𝓕 (triC T) = fun w => (((2 * π) * W T (-(2 * π) * w) : ℝ) : ℂ) := by
    ext w
    rw [Zeta23.fourier_eq_paperFT,
      show (-(2 * (π : ℂ) * (w : ℂ))) = ((-(2 * π * w) : ℝ) : ℂ) by push_cast; ring,
      paperFT_tri hT, W]
    push_cast
    rw [neg_mul]
    field_simp
  rw [h]
  refine Integrable.ofReal ?_
  exact ((integrable_W hT).comp_mul_left' (neg_ne_zero.mpr (by positivity) : -(2 * π) ≠ 0)).const_mul _

/-- **Fejér**: `∫ W(y) e^{iγy} dy = tri T γ`. -/
lemma integral_W_mul_cexp (hT : 0 < T) (γ : ℝ) :
    ∫ y : ℝ, ((W T y : ℝ) : ℂ) * cexp (I * γ * y) = (tri T γ : ℂ) := by
  have hinv := Zeta23.EF.paper_inversion continuous_triC (integrable_triC hT)
    (integrable_fourier_triC hT) (-γ)
  simp only [triC, tri_neg] at hinv
  rw [hinv, ← Zeta23.EF.cintegral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [W_eq_paperFT hT]
  push_cast
  ring_nf

lemma integral_W (hT : 0 < T) : ∫ y : ℝ, W T y = 1 := by
  have h := integral_W_mul_cexp hT 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    tri_zero hT, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

end LeanClassics.PiLiFejer
