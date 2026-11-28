/- rh-lab attribution notice: this file contains text from another repository.
* the rectangle-to-vertical-lines step (`verticalIntegral_eq_verticalIntegral`): from AlexKontorovich/PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit 127b50e33f6033e2147921167a117af96d9ba4ea,
  file `PrimeNumberTheoremAnd/PerronFormula.lean`.
  Copyright its contributors (the PrimeNumberTheoremAnd project). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import DbnConverse.DobnerConv
import DbnConverse.DobnerGamma
import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

/-!
# `ξ_t` as a Dirichlet series of deformed gamma factors

Dobner (arXiv:2005.05142) §3, reorganised. Write `c = −t > 0` and

  `gK c W z = e^{(z − W)²/c} γ(z)`,  `γ(z) = z(z−1)/2 · π^{−z/2} Γ(z/2)`.

* `integral_gK_shift`: `∫ gK c W (p + iv) dv` does not depend on the line `Re p ≥ 4` (rectangle
  contour shift, PNT+ `verticalIntegral_eq_verticalIntegral`, copied here; `γ` is holomorphic on `Re z > 0` and
  bounded by `|z|² Γ(Re z/2)` there, and the Gaussian kills the horizontal sides).
* `xiT_eq_tsum`: for `Re w ≥ 2`, with `L = log(n+1)`,

    `ξ_t(w) = (πc)^{−1/2} ∑_n e^{−Lw − cL²/4} ∫ gK c (w + cL/2) (w + iv) dv`.

  Proof: the Gaussian average of `ξ = γ ζ` (`xiT_eq_gaussian_average`), `ζ(z) = ∑ (n+1)^{−z}`,
  the exact identity `e^{−v²/c} (n+1)^{−z} = e^{−Lw − cL²/4} e^{(z − w − cL/2)²/c}` on `z = w + iv`
  (completing the square), and `∫ ∑ = ∑ ∫` (absolute convergence, `Re w > 1`).
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace DbnConverse.Dobner

open DeBruijnNewman

/-- The deformation kernel `e^{(z − W)²/c} γ(z)`. -/
noncomputable def gK (c : ℝ) (W z : ℂ) : ℂ := cexp ((z - W) ^ 2 / c) * gam z

lemma differentiableAt_gam {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ gam z := by
  have h1 : DifferentiableAt ℂ (fun s => (Gammaℝ s)⁻¹) z := differentiable_Gammaℝ_inv z
  have h2 := h1.inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
  have h3 : DifferentiableAt ℂ Gammaℝ z := by convert h2 using 1; funext s; simp
  exact ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).div_const 2).mul h3

lemma differentiableAt_gK (c : ℝ) (W : ℂ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (gK c W) z := by
  have := differentiableAt_gam hz
  unfold gK; fun_prop

lemma norm_cexp_div_real (w : ℂ) (c : ℝ) : ‖cexp (w / c)‖ = Real.exp (w.re / c) := by
  rw [Complex.norm_exp, Complex.div_ofReal_re]

/-- `A + w² ≤ (A + 2m² + 4c) e^{(w−m)²/(2c)}`. -/
lemma add_sq_le_exp {c : ℝ} (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A) (m w : ℝ) :
    A + w ^ 2 ≤ (A + 2 * m ^ 2 + 4 * c) * Real.exp ((w - m) ^ 2 / (2 * c)) := by
  set X := (w - m) ^ 2 / (2 * c)
  have h1 := Real.add_one_le_exp X
  have hX : (w - m) ^ 2 = 2 * c * X := by simp only [X]; field_simp
  have hX0 : 0 ≤ X := by positivity
  have h2 : w ^ 2 ≤ 2 * (w - m) ^ 2 + 2 * m ^ 2 := by nlinarith [sq_nonneg (w - 2 * m)]
  have he : 1 ≤ Real.exp X := Real.one_le_exp hX0
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ A + 2 * m ^ 2)]

lemma norm_sq_re_add_im (σ v : ℝ) : ‖(σ : ℂ) + v * I‖ ^ 2 = σ ^ 2 + v ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

/-- **The basic Gaussian bound** on a vertical line `Re z = σ ≥ 2`. -/
theorem norm_gK_le {c : ℝ} (hc : 0 < c) (W : ℂ) {σ : ℝ} (hσ : 2 ≤ σ) (v : ℝ) :
    ‖gK c W (σ + v * I)‖ ≤ Real.exp ((σ - W.re) ^ 2 / c) * Real.Gamma (σ / 2) *
      (σ ^ 2 + 2 * W.im ^ 2 + 4 * c) * Real.exp (-(v - W.im) ^ 2 / (2 * c)) := by
  have hz : 2 ≤ ((σ : ℂ) + v * I).re := by simpa using hσ
  have hg := norm_gam_le hz
  rw [norm_sq_re_add_im] at hg
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero] at hg
  have hre : (((σ : ℂ) + v * I - W) ^ 2).re = (σ - W.re) ^ 2 - (v - W.im) ^ 2 := by
    simp [sq]
  have hG : 0 ≤ Real.Gamma (σ / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hq := add_sq_le_exp hc (sq_nonneg σ) W.im v
  unfold gK
  rw [norm_mul, norm_cexp_div_real, hre]
  have e : Real.exp (((σ - W.re) ^ 2 - (v - W.im) ^ 2) / c) =
      Real.exp ((σ - W.re) ^ 2 / c) * Real.exp (-(v - W.im) ^ 2 / (2 * c)) *
        Real.exp (-(v - W.im) ^ 2 / (2 * c)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [e]
  have h3 : ‖gam (σ + v * I)‖ * Real.exp (-(v - W.im) ^ 2 / (2 * c)) ≤
      Real.Gamma (σ / 2) * (σ ^ 2 + 2 * W.im ^ 2 + 4 * c) := by
    have e2 : Real.exp ((v - W.im) ^ 2 / (2 * c)) * Real.exp (-(v - W.im) ^ 2 / (2 * c)) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    calc ‖gam (σ + v * I)‖ * Real.exp (-(v - W.im) ^ 2 / (2 * c))
        ≤ (σ ^ 2 + v ^ 2) * Real.Gamma (σ / 2) * Real.exp (-(v - W.im) ^ 2 / (2 * c)) :=
          mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
      _ ≤ (σ ^ 2 + 2 * W.im ^ 2 + 4 * c) * Real.exp ((v - W.im) ^ 2 / (2 * c)) *
            Real.Gamma (σ / 2) * Real.exp (-(v - W.im) ^ 2 / (2 * c)) := by
          gcongr
      _ = Real.Gamma (σ / 2) * (σ ^ 2 + 2 * W.im ^ 2 + 4 * c) *
            (Real.exp ((v - W.im) ^ 2 / (2 * c)) * Real.exp (-(v - W.im) ^ 2 / (2 * c))) := by ring
      _ = Real.Gamma (σ / 2) * (σ ^ 2 + 2 * W.im ^ 2 + 4 * c) := by rw [e2, mul_one]
  have hE := Real.exp_pos ((σ - W.re) ^ 2 / c)
  have hF := Real.exp_pos (-(v - W.im) ^ 2 / (2 * c))
  calc Real.exp ((σ - W.re) ^ 2 / c) * Real.exp (-(v - W.im) ^ 2 / (2 * c)) *
        Real.exp (-(v - W.im) ^ 2 / (2 * c)) * ‖gam (σ + v * I)‖
      = Real.exp ((σ - W.re) ^ 2 / c) * Real.exp (-(v - W.im) ^ 2 / (2 * c)) *
        (‖gam (σ + v * I)‖ * Real.exp (-(v - W.im) ^ 2 / (2 * c))) := by ring
    _ ≤ Real.exp ((σ - W.re) ^ 2 / c) * Real.exp (-(v - W.im) ^ 2 / (2 * c)) *
        (Real.Gamma (σ / 2) * (σ ^ 2 + 2 * W.im ^ 2 + 4 * c)) := by gcongr
    _ = _ := by ring

/-- The Gaussian `e^{−(v−m)²/(2c)}` is integrable. -/
lemma integrable_gauss {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Integrable fun v : ℝ => Real.exp (-(v - m) ^ 2 / (2 * c)) := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / (2 * c)) (by positivity)).comp_sub_right m
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only; congr 1; field_simp

lemma continuousAt_gK_line (c : ℝ) (W : ℂ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    ContinuousAt (fun v : ℝ => gK c W (σ + v * I)) v := by
  have h := (differentiableAt_gK c W (z := σ + v * I) (by simpa using hσ)).continuousAt
  exact ContinuousAt.comp (g := gK c W) h (by fun_prop : ContinuousAt (fun v : ℝ => (σ : ℂ) + v * I) v)

lemma integrable_gK_line {c : ℝ} (hc : 0 < c) (W : ℂ) {σ : ℝ} (hσ : 2 ≤ σ) :
    Integrable fun v : ℝ => gK c W (σ + v * I) := by
  refine ((integrable_gauss hc W.im).const_mul (Real.exp ((σ - W.re) ^ 2 / c) *
    Real.Gamma (σ / 2) * (σ ^ 2 + 2 * W.im ^ 2 + 4 * c))).mono' ?_
    (Eventually.of_forall fun v => norm_gK_le hc W hσ v)
  exact (continuous_iff_continuousAt.mpr fun v =>
    continuousAt_gK_line c W (by linarith) v).aestronglyMeasurable

/-- Moving the base point of a vertical line integral along the line. -/
lemma integral_line_base (f : ℂ → ℂ) (p : ℂ) :
    ∫ v : ℝ, f (p + v * I) = ∫ v : ℝ, f (p.re + v * I) := by
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun v : ℝ => f (p.re + v * I)) p.im
  rw [← h]; congr 1; funext v
  congr 1; apply Complex.ext <;> simp; ring

lemma integrable_gK_line' {c : ℝ} (hc : 0 < c) (W : ℂ) {p : ℂ} (hp : 2 ≤ p.re) :
    Integrable fun v : ℝ => gK c W (p + v * I) := by
  have h := (integrable_gK_line hc W hp).comp_add_right p.im
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only; congr 1; apply Complex.ext <;> simp; ring

lemma sq_sub_le_of_mem {a b x r : ℝ} (hx : x ∈ Icc a b) :
    (x - r) ^ 2 ≤ (a - r) ^ 2 + (b - r) ^ 2 := by
  obtain ⟨h1, h2⟩ := hx
  rcases le_total 0 (x - r) with h | h
  · have : (x - r) ^ 2 ≤ (b - r) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a - r)]
  · have : (x - r) ^ 2 ≤ (a - r) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (b - r)]

lemma tendsto_gauss_atTop {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Tendsto (fun y : ℝ => Real.exp (-(y - m) ^ 2 / (2 * c))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => (y - m) ^ 2 / (2 * c)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-m) tendsto_id
      |>.congr fun y => by simp [sub_eq_add_neg])).atTop_div_const (by positivity)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun y => ?_
  simp [neg_div]

lemma tendsto_gauss_atBot {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Tendsto (fun y : ℝ => Real.exp (-(y - m) ^ 2 / (2 * c))) atBot (𝓝 0) := by
  have h := (tendsto_gauss_atTop hc (-m)).comp tendsto_neg_atBot_atTop
  refine h.congr fun y => ?_
  simp only [Function.comp]; congr 2; ring

/-! The rectangle-to-vertical-lines step, copied from PNT+ `PerronFormula.lean`
(`zeroTendstoDiff`, `RectangleIntegral_tendsTo_VerticalIntegral`, `verticalIntegral_eq_verticalIntegral`)
so that this file does not import `PerronFormula` (whose own imports contain `sorry`). -/

lemma zeroTendstoDiff' (L₁ L₂ : ℂ) (f : ℝ → ℂ) (h : ∀ᶠ T in atTop, f T = 0)
    (h' : Tendsto f atTop (𝓝 (L₂ - L₁))) : L₁ = L₂ := by
  rw [← zero_add L₁, ← @eq_sub_iff_add_eq]
  exact tendsto_nhds_unique (EventuallyEq.tendsto h) h'

lemma rectangleIntegral_tendsto_verticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (T : ℝ) ↦ RectangleIntegral f (σ - I * T) (σ' + I * T)) atTop
      (𝓝 (VerticalIntegral f σ' - VerticalIntegral f σ)) := by
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub,
    add_im]
  apply Tendsto.sub
  · rewrite [← zero_add (VerticalIntegral _ _), ← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I

lemma verticalIntegral_eq_verticalIntegral' {σ σ' : ℝ} {f : ℂ → ℂ}
    (hf : HolomorphicOn f ([[σ, σ']] ×ℂ univ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    VerticalIntegral f σ = VerticalIntegral f σ' := by
  refine zeroTendstoDiff' _ _ _ (univ_mem' fun _ ↦ ?_)
    (rectangleIntegral_tendsto_verticalIntegral hbot htop hleft hright)
  exact integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    (hf.mono fun z hrect ↦ ⟨by simpa using hrect.1, trivial⟩)

/-- **Line shift**: the line integral of `gK c W` is the same on `Re z = σ₁` and `Re z = σ₂`
(`σ₁, σ₂ ≥ 4`). -/
theorem integral_gK_shift {c : ℝ} (hc : 0 < c) (W : ℂ) {σ₁ σ₂ : ℝ} (h₁ : 4 ≤ σ₁) (h₂ : σ₁ ≤ σ₂) :
    ∫ v : ℝ, gK c W (σ₁ + v * I) = ∫ v : ℝ, gK c W (σ₂ + v * I) := by
  set M : ℝ := Real.exp (((σ₁ - W.re) ^ 2 + (σ₂ - W.re) ^ 2) / c) * Real.Gamma (σ₂ / 2) *
    (σ₂ ^ 2 + 2 * W.im ^ 2 + 4 * c)
  have hbd : ∀ x ∈ Ι σ₁ σ₂, ∀ y : ℝ,
      ‖gK c W (x + y * I)‖ ≤ M * Real.exp (-(y - W.im) ^ 2 / (2 * c)) := by
    intro x hx y
    rw [uIoc_of_le h₂] at hx
    have hxI : x ∈ Icc σ₁ σ₂ := ⟨hx.1.le, hx.2⟩
    have hx2 : 2 ≤ x := by linarith [hx.1]
    refine (norm_gK_le hc W hx2 y).trans ?_
    have e1 : Real.exp ((x - W.re) ^ 2 / c) ≤
        Real.exp (((σ₁ - W.re) ^ 2 + (σ₂ - W.re) ^ 2) / c) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sq_sub_le_of_mem hxI) hc.le)
    have e2 : Real.Gamma (x / 2) ≤ Real.Gamma (σ₂ / 2) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp; linarith [hx.1]) (by simp; linarith)
        (by linarith [hx.2])
    have e3 : x ^ 2 + 2 * W.im ^ 2 + 4 * c ≤ σ₂ ^ 2 + 2 * W.im ^ 2 + 4 * c := by
      nlinarith [hx.2]
    have hG : 0 ≤ Real.Gamma (x / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
    have hP : 0 ≤ x ^ 2 + 2 * W.im ^ 2 + 4 * c := by positivity
    have hE := Real.exp_pos (-(y - W.im) ^ 2 / (2 * c))
    have hM0 : 0 ≤ Real.exp (((σ₁ - W.re) ^ 2 + (σ₂ - W.re) ^ 2) / c) * Real.Gamma (σ₂ / 2) :=
      mul_nonneg (Real.exp_pos _).le (Real.Gamma_pos_of_pos (by linarith)).le
    simp only [M]
    gcongr
  have hside : ∀ y : ℝ, ‖∫ x in σ₁..σ₂, gK c W (x + y * I)‖ ≤
      M * Real.exp (-(y - W.im) ^ 2 / (2 * c)) * |σ₂ - σ₁| :=
    fun y => intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => hbd x hx y
  have hhol : HolomorphicOn (gK c W) ([[σ₁, σ₂]] ×ℂ univ) := by
    intro z hz
    rw [Complex.mem_reProdIm, uIcc_of_le h₂] at hz
    exact (differentiableAt_gK c W (by linarith [hz.1.1])).differentiableWithinAt
  have hb1 := ((tendsto_gauss_atBot hc W.im).const_mul M).mul_const |σ₂ - σ₁|
  have hb2 := ((tendsto_gauss_atTop hc W.im).const_mul M).mul_const |σ₂ - σ₁|
  rw [mul_zero, zero_mul] at hb1 hb2
  have hV := verticalIntegral_eq_verticalIntegral' hhol
    (squeeze_zero_norm hside hb1) (squeeze_zero_norm hside hb2)
    (integrable_gK_line hc W (by linarith)) (integrable_gK_line hc W (by linarith))
  unfold VerticalIntegral at hV
  exact smul_right_injective ℂ I_ne_zero hV

/-- The line shift with complex base points. -/
theorem integral_gK_shift' {c : ℝ} (hc : 0 < c) (W : ℂ) {p q : ℂ} (hp : 4 ≤ p.re) (hq : 4 ≤ q.re) :
    ∫ v : ℝ, gK c W (p + v * I) = ∫ v : ℝ, gK c W (q + v * I) := by
  rw [integral_line_base _ p, integral_line_base _ q]
  rcases le_total p.re q.re with h | h
  · exact integral_gK_shift hc W hp h
  · exact (integral_gK_shift hc W hq h).symm

/-! ### The Dirichlet series -/

/-- `ξ = γ ζ` on `Re z > 1`. -/
lemma xi_eq_gam_mul_zeta {z : ℂ} (hz : 1 < z.re) : xi z = gam z * riemannZeta z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have hz1 : z ≠ 1 := fun h => by simp [h] at hz
  have hG : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [← xi_eq_completed hz0 hz1, riemannZeta_def_of_ne_zero hz0, gam]
  field_simp

/-- `L_n = log(n+1)`. -/
noncomputable def Lg (n : ℕ) : ℝ := Real.log (n + 1)

lemma Lg_nonneg (n : ℕ) : 0 ≤ Lg n := Real.log_nonneg (by have := n.cast_nonneg (α := ℝ); linarith)

lemma one_div_cpow_eq (n : ℕ) (z : ℂ) : 1 / ((n : ℂ) + 1) ^ z = cexp (-(Lg n * z)) := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by
    have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_ne_zero.mpr (by positivity)
  rw [cpow_def_of_ne_zero hn, one_div, ← Complex.exp_neg]
  congr 2
  have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← ofReal_log (by positivity), Lg]

/-- **Completing the square** on the line `z = w + iv`. -/
lemma gauss_mul_cpow_eq {c : ℝ} (hc : 0 < c) (w : ℂ) (v : ℝ) (n : ℕ) :
    cexp (-(1 / c : ℂ) * v ^ 2) * gam (w + v * I) * (1 / ((n : ℂ) + 1) ^ (w + v * I)) =
      cexp (-(Lg n * w) - c * Lg n ^ 2 / 4) * gK c (w + c * Lg n / 2) (w + v * I) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [one_div_cpow_eq, gK]
  have : cexp (-(1 / c : ℂ) * v ^ 2) * cexp (-(Lg n * (w + v * I))) =
      cexp (-(Lg n * w) - c * Lg n ^ 2 / 4) * cexp ((w + v * I - (w + c * Lg n / 2)) ^ 2 / c) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    linear_combination (-(v : ℂ) ^ 2 * 16) * I_sq
  linear_combination gam (w + v * I) * this

lemma norm_one_div_cpow (n : ℕ) (z : ℂ) :
    ‖1 / ((n : ℂ) + 1) ^ z‖ = ((n : ℝ) + 1) ^ (-z.re) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hn, Real.rpow_neg hn.le, one_div]

/-- **`ξ_t` as a series of deformed gamma factors** (`Re w ≥ 2`, `c = −t`). -/
theorem xiT_eq_tsum {t : ℝ} (ht : t < 0) {w : ℂ} (hw : 2 ≤ w.re) :
    xiT t w = ((Real.sqrt (π * (-t)) : ℝ) : ℂ)⁻¹ *
      ∑' n : ℕ, cexp (-(Lg n * w) - (-t) * Lg n ^ 2 / 4) *
        ∫ v : ℝ, gK (-t) (w + (-t) * Lg n / 2) (w + v * I) := by
  set c : ℝ := -t with hc_def
  have hc : 0 < c := by simp [c]; linarith
  rw [xiT_eq_gaussian_average ht]
  congr 1
  set F : ℕ → ℝ → ℂ := fun n v =>
    cexp (-(1 / c : ℂ) * v ^ 2) * gam (w + v * I) * (1 / ((n : ℂ) + 1) ^ (w + v * I))
  have hpt : ∀ v : ℝ, cexp (-(1 / (-t) : ℂ) * v ^ 2) * xi (w + I * v) = ∑' n, F n v := by
    intro v
    have hre : 1 < (w + v * I).re := by simp; linarith
    rw [mul_comm I, xi_eq_gam_mul_zeta hre, zeta_eq_tsum_one_div_nat_add_one_cpow hre,
      ← tsum_mul_left, ← tsum_mul_left]
    congr 1; funext n
    simp only [F, c]; push_cast; ring
  have hFeq : ∀ n v, F n v = cexp (-(Lg n * w) - c * Lg n ^ 2 / 4) *
      gK c (w + c * Lg n / 2) (w + v * I) := fun n v => gauss_mul_cpow_eq hc w v n
  have hFint : ∀ n, Integrable (F n) := by
    intro n
    have := (integrable_gK_line' hc (w + c * Lg n / 2) (p := w) hw).const_mul
      (cexp (-(Lg n * w) - c * Lg n ^ 2 / 4))
    exact this.congr (Eventually.of_forall fun v => (hFeq n v).symm)
  have hFnorm : ∀ n v, ‖F n v‖ = ((n : ℝ) + 1) ^ (-w.re) * ‖gK c w (w + v * I)‖ := by
    intro n v
    simp only [F, gK, norm_mul, norm_one_div_cpow]
    have : ((w + v * I).re) = w.re := by simp
    rw [this]
    have e : ‖cexp (-(1 / c : ℂ) * v ^ 2)‖ = ‖cexp ((w + v * I - w) ^ 2 / c)‖ := by
      congr 2; field_simp; ring_nf; rw [I_sq]; ring
    rw [e]; ring
  have hsum : Summable fun n => ∫ v, ‖F n v‖ := by
    simp_rw [hFnorm]
    simp_rw [integral_const_mul]
    refine Summable.mul_right _ ?_
    have h := (Real.summable_nat_rpow (p := -w.re)).mpr (by linarith)
    have h' := (summable_nat_add_iff 1).mpr h
    refine h'.congr fun n => ?_
    push_cast; ring_nf
  rw [show (fun v : ℝ => cexp (-(1 / (-t) : ℂ) * v ^ 2) * xi (w + I * v)) =
    fun v => ∑' n, F n v from funext hpt]
  rw [← integral_tsum_of_summable_integral_norm hFint hsum]
  congr 1; funext n
  simp_rw [hFeq n]
  rw [integral_const_mul]
  simp only [c]; push_cast; rfl

end DbnConverse.Dobner
