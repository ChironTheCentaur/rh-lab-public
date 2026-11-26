/-
Gaussian smoothing of Riemann's kernel, and its link with `H_t` for `t → −∞`.

`F ε w = ∫_ℝ e^{−t²} Φ(εt + w) dt` (with `Φ = Φc` continued to the strip `|Im w| < π/8`).

* `F ε` is holomorphic on every strip `|Im w| < c < π/8` (`differentiableOn_F`);
* `F ε → √π Φ` uniformly on every closed strip `|Im w| ≤ c < π/8` as `ε → 0⁺`
  (`tendstoUniformlyOn_F`), since `‖F ε w − √π Φ(w)‖ ≤ L ε √(2π)`;
* `H_{−1/ε²}(z) = (ε/2) e^{−ε²z²/4} F ε (iε²z/2)` whenever `|ε² Re z / 2| < c < π/8`
  (`H_eq_F`): completing the square, checked on the imaginary axis `z = iζ` (where it is a
  real change of variables) and extended by the identity theorem.
-/
import DbnConverse.NewmanSeries

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace DbnConverse.Newman

/-- `F ε w = ∫_ℝ e^{−t²} Φ(εt + w) dt`. -/
def F (ε : ℝ) (w : ℂ) : ℂ := ∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * Φc (((ε * t : ℝ) : ℂ) + w)

lemma shift_mem_Sc {c : ℝ} {w : ℂ} (hw : w ∈ Sc c) (v : ℝ) : ((v : ℝ) : ℂ) + w ∈ Sc c := by
  rw [mem_Sc] at hw ⊢; simpa using hw

lemma shift_mem_S {c : ℝ} {w : ℂ} (hw : w ∈ S c) (v : ℝ) : ((v : ℝ) : ℂ) + w ∈ S c := by
  rw [mem_S] at hw ⊢; simpa using hw

lemma continuous_shift_Φc {c : ℝ} (hc : c < π / 8) (ε : ℝ) {w : ℂ} (hw : w ∈ Sc c) :
    Continuous fun t : ℝ => Φc (((ε * t : ℝ) : ℂ) + w) :=
  continuousOn_Φc.comp_continuous (by fun_prop)
    (fun t => Sc_subset_S (by linarith) (shift_mem_Sc hw _))

lemma integrable_gauss_const (C : ℝ) : Integrable fun t : ℝ => C * Real.exp (-t ^ 2) := by
  have := (integrable_exp_neg_mul_sq one_pos).const_mul C
  simpa using this

lemma integrable_F {c : ℝ} (hc : c < π / 8) (ε : ℝ) {w : ℂ} (hw : w ∈ Sc c) :
    Integrable fun t : ℝ => (Real.exp (-t ^ 2) : ℂ) * Φc (((ε * t : ℝ) : ℂ) + w) := by
  obtain ⟨M, hM⟩ := norm_Φc_le hc
  refine (integrable_gauss_const M).mono'
    ((by have := continuous_shift_Φc hc ε hw; fun_prop :
      Continuous fun t : ℝ => (Real.exp (-t ^ 2) : ℂ) * Φc (((ε * t : ℝ) : ℂ) + w)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ (shift_mem_Sc hw _)) (Real.exp_pos _).le

lemma abs_le_exp_half (t : ℝ) : |t| ≤ Real.exp (t ^ 2 / 2) := by
  have h1 := Real.add_one_le_exp (t ^ 2 / 2)
  have h2 : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
  have h3 : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

lemma exp_mul_abs_le (t : ℝ) : Real.exp (-t ^ 2) * |t| ≤ Real.exp (-(1 / 2) * t ^ 2) := by
  calc Real.exp (-t ^ 2) * |t| ≤ Real.exp (-t ^ 2) * Real.exp (t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (abs_le_exp_half t) (Real.exp_pos _).le
    _ = Real.exp (-(1 / 2) * t ^ 2) := by rw [← Real.exp_add]; ring_nf

/-- `∫ e^{−t²} = √π`, as a complex number. -/
lemma integral_gauss_complex : ∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) = (Real.sqrt π : ℂ) := by
  rw [integral_complex_ofReal]
  congr 1
  have := integral_gaussian 1
  simpa using this

/-- **The smoothing error**: `‖F ε w − √π Φ(w)‖ ≤ L |ε| √(2π)` on `|Im w| ≤ c < π/8`. -/
theorem norm_F_sub_le {c : ℝ} (hc : c < π / 8) :
    ∃ L, 0 ≤ L ∧ ∀ ε : ℝ, ∀ w ∈ Sc c,
      ‖F ε w - (Real.sqrt π : ℂ) * Φc w‖ ≤ L * |ε| * Real.sqrt (π / (1 / 2)) := by
  obtain ⟨L, hL0, hL⟩ := lipschitz_Φc hc
  refine ⟨L, hL0, fun ε w hw => ?_⟩
  have hI1 := integrable_F hc ε hw
  have hI2 : Integrable fun t : ℝ => (Real.exp (-t ^ 2) : ℂ) * Φc w := by
    have := (integrable_gauss_const 1).ofReal (𝕜 := ℂ)
    simpa using this.mul_const (Φc w)
  have hsplit : F ε w - (Real.sqrt π : ℂ) * Φc w =
      ∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * (Φc (((ε * t : ℝ) : ℂ) + w) - Φc w) := by
    rw [← integral_gauss_complex, ← integral_mul_const, F, ← integral_sub hI1 hI2]
    congr 1; funext t; ring
  rw [hsplit]
  have hg : Integrable fun t : ℝ => L * |ε| * Real.exp (-(1 / 2) * t ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  calc ‖∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * (Φc (((ε * t : ℝ) : ℂ) + w) - Φc w)‖
      ≤ ∫ t : ℝ, L * |ε| * Real.exp (-(1 / 2) * t ^ 2) := by
        refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-t ^ 2) * ‖Φc (((ε * t : ℝ) : ℂ) + w) - Φc w‖
            ≤ Real.exp (-t ^ 2) * (L * |ε * t|) :=
              mul_le_mul_of_nonneg_left (hL w hw _) (Real.exp_pos _).le
          _ = L * |ε| * (Real.exp (-t ^ 2) * |t|) := by rw [abs_mul]; ring
          _ ≤ L * |ε| * Real.exp (-(1 / 2) * t ^ 2) :=
              mul_le_mul_of_nonneg_left (exp_mul_abs_le t) (by positivity)
    _ = L * |ε| * Real.sqrt (π / (1 / 2)) := by rw [integral_const_mul, integral_gaussian]

/-- **`F ε → √π Φ` uniformly on `|Im w| ≤ c < π/8` as `ε → 0⁺`.** -/
theorem tendstoUniformlyOn_F {c : ℝ} (hc : c < π / 8) :
    TendstoUniformlyOn F (fun w => (Real.sqrt π : ℂ) * Φc w) (𝓝[>] 0) (Sc c) := by
  obtain ⟨L, hL0, hL⟩ := norm_F_sub_le hc
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  set K := L * Real.sqrt (π / (1 / 2)) + 1
  have hK : 0 < K := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / K by positivity)] with ε hε w hw
  rw [dist_eq_norm, norm_sub_rev]
  have h := hL ε w hw
  rw [abs_of_pos hε.1] at h
  have hε2 : ε * K < δ := by have := hε.2; rwa [lt_div_iff₀ hK] at this
  have : L * ε * Real.sqrt (π / (1 / 2)) ≤ ε * K := by
    have hK' : ε * K = L * ε * Real.sqrt (π / (1 / 2)) + ε := by simp only [K]; ring
    have := hε.1; linarith
  linarith

theorem tendstoLocallyUniformlyOn_F {c : ℝ} (hc : c < π / 8) :
    TendstoLocallyUniformlyOn F (fun w => (Real.sqrt π : ℂ) * Φc w) (𝓝[>] 0) (S c) :=
  ((tendstoUniformlyOn_F hc).tendstoLocallyUniformlyOn).mono (fun w hw => by
    rw [mem_S] at hw; rw [mem_Sc]; exact hw.le)

/-- **Each `F ε` is holomorphic on `|Im w| < c < π/8`.** -/
theorem differentiableOn_F {c : ℝ} (hc : c < π / 8) (ε : ℝ) : DifferentiableOn ℂ (F ε) (S c) := by
  intro w₀ hw₀
  set c₂ := (c + π / 8) / 2
  have hc₂ : c₂ < π / 8 := by simp only [c₂]; linarith
  obtain ⟨L, hL⟩ := norm_deriv_Φc_le (c := (c₂ + π / 8) / 2) (c' := c₂) (by linarith) (by linarith)
  rw [mem_S] at hw₀
  set r := c₂ - |w₀.im|
  have hr : 0 < r := by simp only [r, c₂]; linarith
  have hball : ∀ x ∈ ball w₀ r, x ∈ Sc c₂ := fun x hx => by
    rw [mem_Sc]
    rw [mem_ball, dist_eq_norm] at hx
    have h1 := Complex.abs_im_le_norm (x - w₀)
    simp only [Complex.sub_im] at h1
    have := abs_sub_abs_le_abs_sub x.im w₀.im
    simp only [r] at hx; linarith
  have hw₀c : w₀ ∈ Sc c₂ := hball w₀ (mem_ball_self hr)
  have hdS : ∀ x ∈ Sc c₂, ∀ t : ℝ, DifferentiableAt ℂ Φc (((ε * t : ℝ) : ℂ) + x) := fun x hx t =>
    differentiableOn_Φc.differentiableAt ((isOpen_S _).mem_nhds
      (Sc_subset_S hc₂ (shift_mem_Sc hx _)))
  have hderiv_cont : ContinuousOn (deriv Φc) (S (π / 8)) :=
    (differentiableOn_Φc.deriv (isOpen_S _)).continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
    (x₀ := w₀) (s := ball w₀ r)
    (F := fun x t => (Real.exp (-t ^ 2) : ℂ) * Φc (((ε * t : ℝ) : ℂ) + x))
    (F' := fun x t => (Real.exp (-t ^ 2) : ℂ) * deriv Φc (((ε * t : ℝ) : ℂ) + x))
    (bound := fun t => L * Real.exp (-t ^ 2))
    (ball_mem_nhds w₀ hr)
    (Filter.eventually_of_mem (ball_mem_nhds w₀ hr) fun x hx =>
      (integrable_F hc₂ ε (hball x hx)).aestronglyMeasurable)
    (integrable_F hc₂ ε hw₀c)
    ((show Continuous fun t : ℝ => (Real.exp (-t ^ 2) : ℂ) * deriv Φc (((ε * t : ℝ) : ℂ) + w₀) by
        have : Continuous fun t : ℝ => deriv Φc (((ε * t : ℝ) : ℂ) + w₀) :=
          hderiv_cont.comp_continuous (by fun_prop)
            (fun t => Sc_subset_S hc₂ (shift_mem_Sc hw₀c _))
        fun_prop).aestronglyMeasurable)
    (Eventually.of_forall fun t x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hL _ (shift_mem_Sc (hball x hx) _)) (Real.exp_pos _).le)
    (integrable_gauss_const L)
    (Eventually.of_forall fun t x hx => by
      have h1 := (hdS x (hball x hx) t).hasDerivAt
      have h2 : HasDerivAt (fun y : ℂ => ((ε * t : ℝ) : ℂ) + y) 1 x :=
        (hasDerivAt_id x).const_add _
      have h3 := (h1.comp x h2).const_mul ((Real.exp (-t ^ 2) : ℝ) : ℂ)
      simpa using h3)
  exact key.2.differentiableAt.differentiableWithinAt

/-! ### The link with `H_t` -/

open DeBruijnNewman in
lemma integrable_line (t : ℝ) (z : ℂ) :
    Integrable fun u : ℝ => ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * cexp (I * z * u) := by
  refine (integrable_gauss (480 * Real.exp ((t + 2) ^ 2 / 64 + |z.im| ^ 2 / 4))).mono' ?_
    (Eventually.of_forall (fun u => ?_))
  · have := continuous_Φ; fun_prop
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    refine le_trans ?_ (master_bound t |z.im| u)
    have : (I * z * u).re = -(z.im * u) := by simp
    rw [this]
    have h : -(z.im * u) ≤ |z.im| * |u| := by
      calc -(z.im * u) ≤ |z.im * u| := neg_le_abs _
        _ = |z.im| * |u| := abs_mul _ _
    calc Real.exp (t * u ^ 2) * |Φ u| * Real.exp (-(z.im * u))
        ≤ Real.exp (t * u ^ 2) * |Φ u| * Real.exp (|z.im| * |u|) := by gcongr
      _ = _ := by ring

open DeBruijnNewman in
/-- `∫_ℝ e^{tu²} Φ(u) e^{izu} du = 2 H_t(z)`. -/
lemma integral_line_eq_two_H (t : ℝ) (z : ℂ) :
    ∫ u : ℝ, ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * cexp (I * z * u) = 2 * H t z := by
  set f : ℝ → ℂ := fun u => ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * cexp (I * z * u)
  have hf := integrable_line t z
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn,
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero,
    ← integral_add (hf.comp_neg).integrableOn hf.integrableOn, H, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [Φ_neg, neg_sq]
  have h := Complex.two_cos (z * u)
  generalize ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) = c
  rw [Complex.ofReal_neg, show I * z * -(u : ℂ) = -(z * u) * I by ring,
    show I * z * (u : ℂ) = z * u * I by ring]
  linear_combination (-c) * h

open DeBruijnNewman in
/-- On the imaginary axis: `F ε (−ε²ζ/2) = (2/ε) e^{−ε²ζ²/4} H_{−1/ε²}(iζ)`. -/
lemma F_imag {ε : ℝ} (hε : 0 < ε) (ζ : ℝ) :
    F ε ((-(ε ^ 2 * ζ / 2) : ℝ) : ℂ) =
      (2 / ε : ℂ) * (Real.exp (-(ε ^ 2 * ζ ^ 2 / 4)) : ℂ) * H (-1 / ε ^ 2) (I * ζ) := by
  -- the real integrand after the substitution `u = εt − ε²ζ/2`
  set g : ℝ → ℝ := fun u => Real.exp (-((u + ε ^ 2 * ζ / 2) / ε) ^ 2) * Φ u
  have hF : F ε ((-(ε ^ 2 * ζ / 2) : ℝ) : ℂ) = ((∫ t : ℝ, g (ε * t + -(ε ^ 2 * ζ / 2)) : ℝ) : ℂ) := by
    rw [F, ← integral_complex_ofReal]
    congr 1; funext t
    rw [← Complex.ofReal_add, Φc_ofReal]
    simp only [g]
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast
    congr 3
    field_simp
    ring
  have hsub : ∫ t : ℝ, g (ε * t + -(ε ^ 2 * ζ / 2)) = ε⁻¹ * ∫ u : ℝ, g u := by
    have h1 := integral_add_right_eq_self (μ := volume) g (-(ε ^ 2 * ζ / 2))
    have h2 := Measure.integral_comp_mul_left (fun u => g (u + -(ε ^ 2 * ζ / 2))) ε
    rw [h2, h1, abs_of_pos (inv_pos.mpr hε), smul_eq_mul]
  have hg : ∀ u : ℝ, g u = Real.exp (-(ε ^ 2 * ζ ^ 2 / 4)) *
      (Real.exp (-1 / ε ^ 2 * u ^ 2) * Φ u * Real.exp (-(ζ * u))) := by
    intro u
    simp only [g]
    rw [show Real.exp (-(ε ^ 2 * ζ ^ 2 / 4)) * (Real.exp (-1 / ε ^ 2 * u ^ 2) * Φ u *
        Real.exp (-(ζ * u))) = Real.exp (-(ε ^ 2 * ζ ^ 2 / 4) + -1 / ε ^ 2 * u ^ 2 + -(ζ * u)) * Φ u by
      rw [Real.exp_add, Real.exp_add]; ring]
    congr 2
    field_simp
    ring
  have hH : 2 * H (-1 / ε ^ 2) (I * ζ) =
      ((∫ u : ℝ, Real.exp (-1 / ε ^ 2 * u ^ 2) * Φ u * Real.exp (-(ζ * u)) : ℝ) : ℂ) := by
    rw [← integral_line_eq_two_H, ← integral_complex_ofReal]
    congr 1; funext u
    push_cast
    rw [show I * (I * (ζ : ℂ)) * (u : ℂ) = ((-(ζ * u) : ℝ) : ℂ) by push_cast; ring_nf; simp]
    push_cast; ring
  rw [hF, hsub, integral_congr_ae (Eventually.of_forall hg), integral_const_mul]
  have : (2 / ε : ℂ) * (Real.exp (-(ε ^ 2 * ζ ^ 2 / 4)) : ℂ) * H (-1 / ε ^ 2) (I * ζ) =
      (ε⁻¹ : ℂ) * (Real.exp (-(ε ^ 2 * ζ ^ 2 / 4)) : ℂ) * (2 * H (-1 / ε ^ 2) (I * ζ)) := by
    ring
  rw [this, hH]
  push_cast
  ring

/-- The region where `iε²z/2` lies in the strip `|Im| < c`, i.e. `|ε² Re z / 2| < c`. -/
def D (ε c : ℝ) : Set ℂ := (fun z : ℂ => I * (ε ^ 2 : ℂ) / 2 * z) ⁻¹' S c

lemma isOpen_D (ε c : ℝ) : IsOpen (D ε c) := (isOpen_S c).preimage (by fun_prop)

lemma convex_D (ε c : ℝ) : Convex ℝ (D ε c) :=
  (convex_S c).is_linear_preimage (f := fun z : ℂ => I * (ε ^ 2 : ℂ) / 2 * z)
    ⟨fun x y => mul_add _ _ _, fun r x => by simp only [Complex.real_smul]; ring⟩

lemma zero_mem_D {ε c : ℝ} (hc : 0 < c) : (0 : ℂ) ∈ D ε c := by
  simp only [D, mem_preimage, mul_zero]; rw [mem_S]; simpa using hc

open DeBruijnNewman in
/-- **`H_{−1/ε²}(z) = (ε/2) e^{−ε²z²/4} F ε (iε²z/2)`** on the region `D ε c` (identity theorem from
the imaginary axis, `F_imag`). -/
theorem H_eq_F {ε c : ℝ} (hε : 0 < ε) (hc : c < π / 8) (hc0 : 0 < c) {z : ℂ} (hz : z ∈ D ε c) :
    H (-1 / ε ^ 2) z =
      (ε / 2 : ℂ) * cexp (-(ε ^ 2 : ℂ) * z ^ 2 / 4) * F ε (I * (ε ^ 2 : ℂ) / 2 * z) := by
  have hA1 : AnalyticOnNhd ℂ (H (-1 / ε ^ 2)) (D ε c) := fun z _ =>
    (differentiable_H _).analyticAt z
  have hd : DifferentiableOn ℂ
      (fun z : ℂ => (ε / 2 : ℂ) * cexp (-(ε ^ 2 : ℂ) * z ^ 2 / 4) * F ε (I * (ε ^ 2 : ℂ) / 2 * z))
      (D ε c) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => F ε (I * (ε ^ 2 : ℂ) / 2 * z)) (D ε c) :=
      (differentiableOn_F hc ε).comp (by fun_prop) (fun z hz => hz)
    exact (by fun_prop : Differentiable ℂ fun z : ℂ => (ε / 2 : ℂ) *
      cexp (-(ε ^ 2 : ℂ) * z ^ 2 / 4)).differentiableOn.mul h1
  have hA2 := hd.analyticOnNhd (isOpen_D ε c)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), H (-1 / ε ^ 2) z =
      (ε / 2 : ℂ) * cexp (-(ε ^ 2 : ℂ) * z ^ 2 / 4) * F ε (I * (ε ^ 2 : ℂ) / 2 * z) := by
    have h0 : Tendsto (fun x : ℝ => I * (x : ℂ)) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun x : ℝ => I * (x : ℂ)).tendsto' 0 0 (by simp)
    have ht : Tendsto (fun x : ℝ => I * (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h0.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by
          simpa [Complex.I_ne_zero] using (show x ≠ 0 from hx))
    refine ht.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun ζ => ?_))
    have harg : I * (ε ^ 2 : ℂ) / 2 * (I * ζ) = ((-(ε ^ 2 * ζ / 2) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [harg, F_imag hε ζ]
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hexp : cexp (-(ε ^ 2 : ℂ) * (I * ζ) ^ 2 / 4) * (Real.exp (-(ε ^ 2 * ζ ^ 2 / 4)) : ℂ) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf; rw [Complex.I_sq]; ring_nf; exact Complex.exp_zero
    rw [show (ε / 2 : ℂ) * cexp (-(ε ^ 2 : ℂ) * (I * ζ) ^ 2 / 4) *
        ((2 / ε : ℂ) * (Real.exp (-(ε ^ 2 * ζ ^ 2 / 4)) : ℂ) * H (-1 / ε ^ 2) (I * ζ)) =
        ((ε / 2 : ℂ) * (2 / ε)) * (cexp (-(ε ^ 2 : ℂ) * (I * ζ) ^ 2 / 4) *
          (Real.exp (-(ε ^ 2 * ζ ^ 2 / 4)) : ℂ)) * H (-1 / ε ^ 2) (I * ζ) by ring, hexp,
      show (ε / 2 : ℂ) * (2 / ε) = 1 by field_simp]
    ring
  exact hA1.eqOn_of_preconnected_of_frequently_eq hA2 (convex_D ε c).isPreconnected
    (zero_mem_D hc0) hfreq hz

end DbnConverse.Newman
