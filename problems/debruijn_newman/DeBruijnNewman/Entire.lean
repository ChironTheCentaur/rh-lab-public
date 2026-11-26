/-
The de Bruijn–Newman family

  H_t(z) = ∫_0^∞ e^{tu²} Φ(u) cos(zu) du        (t ∈ ℝ, z ∈ ℂ),

the super-exponential decay of Φ that makes it converge for every t, and holomorphy of each H_t
in z. Then, for Im z < −1, H_0(z) = s(s−1)/2 · Λ(s) / 8 with s = (1 + iz)/2 (the Mellin identity
of `Line.lean` and the evenness of Φ).
-/
import DeBruijnNewman.Line

open Real Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DeBruijnNewman

/-! ### Decay of Φ -/

/-- `|Φ(u)| ≤ 480 exp(−(π/2) e^{4u})` for `u ≥ 0`. -/
lemma abs_Φ_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    |Φ u| ≤ 480 * Real.exp (-(π * Real.exp (4 * u)) / 2) := by
  set q := Real.exp (-(π * Real.exp (4 * u)) / 2) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := ratio_lt_one u
  have hqh : q ≤ 1 / 2 := by
    have h1 : Real.exp (4 * u) ≥ 1 := Real.one_le_exp (by linarith)
    have h2 : q ≤ Real.exp (-(π * 1) / 2) := by
      rw [hq, Real.exp_le_exp]; have := pi_pos; nlinarith
    have h3 : Real.exp (-(π * 1) / 2) ≤ 1 / 2 := by
      rw [show -(π * 1) / 2 = -(π / 2) by ring, Real.exp_neg]
      have : (2 : ℝ) ≤ Real.exp (π / 2) := by
        have := Real.add_one_le_exp (π / 2); have := pi_gt_three; linarith
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  have hs : HasSum (fun n : ℕ => 240 * q ^ (n + 1)) (240 * q * (1 - q)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (240 * q)
    have e : (fun n : ℕ => 240 * q ^ (n + 1)) = fun n => 240 * q * q ^ n := by funext n; ring
    rw [e]; exact this
  have hb : ∀ n, ‖phiTerm n u‖ ≤ 240 * q ^ (n + 1) := fun n => by
    rw [Real.norm_eq_abs]
    exact (abs_phiTerm_le n u).trans (by norm_num; exact exp_neg_Y_le le_rfl n)
  have := tsum_of_norm_bounded hs hb
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  have h1q : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith

/-- `|Φ(u)| ≤ 480 exp(−(π/2) e^{4|u|})` for all `u`. -/
lemma abs_Φ_le (u : ℝ) : |Φ u| ≤ 480 * Real.exp (-(π * Real.exp (4 * |u|)) / 2) := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact abs_Φ_le_of_nonneg hu
  · rw [abs_of_neg hu, ← Φ_neg]; exact abs_Φ_le_of_nonneg (by linarith)

/-- `(π/2) e^{4x} ≥ 16 x⁴` for `x ≥ 0`. -/
lemma sixteen_mul_pow_four_le {x : ℝ} (hx : 0 ≤ x) : 16 * x ^ 4 ≤ π * Real.exp (4 * x) / 2 := by
  have h := pow_div_factorial_le_exp (4 * x) (by positivity) 4
  have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have := pi_gt_three
  have hx4 : 0 ≤ x ^ 4 := by positivity
  nlinarith

/-- **Master bound**: for every `t` and `K`, `e^{tu²} e^{K|u|} |Φ(u)| ≤ C e^{−u²}`. -/
lemma master_bound (t K : ℝ) :
    ∀ u : ℝ, Real.exp (t * u ^ 2) * Real.exp (K * |u|) * |Φ u| ≤
      480 * Real.exp ((t + 2) ^ 2 / 64 + K ^ 2 / 4) * Real.exp (-1 * u ^ 2) := by
  intro u
  have h1 := abs_Φ_le u
  have h2 := sixteen_mul_pow_four_le (abs_nonneg u)
  have hu4 : |u| ^ 4 = (u ^ 2) ^ 2 := by rw [← sq_abs u]; ring
  have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
  calc Real.exp (t * u ^ 2) * Real.exp (K * |u|) * |Φ u|
      ≤ Real.exp (t * u ^ 2) * Real.exp (K * |u|) *
          (480 * Real.exp (-(π * Real.exp (4 * |u|)) / 2)) := by gcongr
    _ = 480 * Real.exp (t * u ^ 2 + K * |u| - π * Real.exp (4 * |u|) / 2) := by
        rw [Real.exp_sub, ← Real.exp_add, neg_div, Real.exp_neg]; field_simp
    _ ≤ 480 * Real.exp ((t + 2) ^ 2 / 64 + K ^ 2 / 4 + -1 * u ^ 2) := by
        gcongr
        nlinarith [sq_nonneg (4 * u ^ 2 - (t + 2) / 8), sq_nonneg (|u| - K / 2)]
    _ = 480 * Real.exp ((t + 2) ^ 2 / 64 + K ^ 2 / 4) * Real.exp (-1 * u ^ 2) := by
        rw [Real.exp_add]; ring

lemma integrable_gauss (C : ℝ) : Integrable (fun u : ℝ => C * Real.exp (-1 * u ^ 2)) :=
  (integrable_exp_neg_mul_sq one_pos).const_mul C

/-! ### Continuity of Φ -/

lemma continuous_phiTerm (n : ℕ) : Continuous (phiTerm n) := by
  unfold phiTerm; fun_prop

lemma continuous_Φ : Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro u
  have hc : ContinuousOn Φ (Ioi (u - 1)) :=
    continuousOn_tsum (fun n => (continuous_phiTerm n).continuousOn)
      (summable_geom_shift (u - 1) (80 * 3)) (fun n y hy => by
        rw [Real.norm_eq_abs]
        exact (abs_phiTerm_le n y).trans (by gcongr; exact exp_neg_Y_le (le_of_lt hy) n))
  exact hc.continuousAt (Ioi_mem_nhds (by linarith))

/-! ### The family H_t -/

/-- **The de Bruijn–Newman family** `H_t(z) = ∫_0^∞ e^{tu²} Φ(u) cos(zu) du`. -/
def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)

lemma norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h := Complex.two_cos w
  have e1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp; exact neg_le_abs _
  have e2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp; exact le_abs_self _
  have : ‖2 * Complex.cos w‖ ≤ 2 * Real.exp |w.im| := by
    rw [h]; exact (norm_add_le _ _).trans (by linarith)
  rw [norm_mul] at this; simp at this; linarith

lemma norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h := Complex.two_sin w
  have e1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp; exact neg_le_abs _
  have e2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp; exact le_abs_self _
  have : ‖2 * Complex.sin w‖ ≤ 2 * Real.exp |w.im| := by
    rw [h, norm_mul, norm_I, mul_one]; exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_mul] at this; simp at this; linarith

lemma abs_im_mul_ofReal (z : ℂ) (u : ℝ) : |(z * u).im| = |z.im| * |u| := by
  simp [abs_mul]

/-- The integrand of `H_t` is dominated by `C e^{−u²}`, uniformly for `|Im z| ≤ M`. -/
lemma integrand_bound (t M : ℝ) {z : ℂ} (hz : |z.im| ≤ M) (u : ℝ) :
    ‖((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖ ≤
      480 * Real.exp ((t + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc := norm_cos_le (z * u)
  rw [abs_im_mul_ofReal] at hc
  have hc' : ‖Complex.cos (z * u)‖ ≤ Real.exp (M * |u|) :=
    hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (abs_nonneg u)))
  calc Real.exp (t * u ^ 2) * |Φ u| * ‖Complex.cos (z * u)‖
      ≤ Real.exp (t * u ^ 2) * |Φ u| * Real.exp (M * |u|) := by gcongr
    _ = Real.exp (t * u ^ 2) * Real.exp (M * |u|) * |Φ u| := by ring
    _ ≤ _ := master_bound t M u

lemma continuous_integrand (t : ℝ) (z : ℂ) :
    Continuous fun u : ℝ => ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u) := by
  have := continuous_Φ
  fun_prop

/-- The integral defining `H_t(z)` converges absolutely for every `t` and `z`. -/
theorem integrable_H (t : ℝ) (z : ℂ) :
    Integrable (fun u : ℝ => ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)) :=
  (integrable_gauss _).mono' (continuous_integrand t z).aestronglyMeasurable
    (Eventually.of_forall (integrand_bound t |z.im| le_rfl))

/-- **Each `H_t` is entire.** -/
theorem differentiable_H (t : ℝ) : Differentiable ℂ (H t) := by
  intro z₀
  set M := |z₀.im| + 2
  set c : ℝ → ℂ := fun u => ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ)
  have hball : ∀ z ∈ Metric.ball z₀ 1, |z.im| ≤ |z₀.im| + 1 := by
    intro z hz
    have : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      rw [← sub_im]; exact abs_im_le_norm _
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have := abs_sub_abs_le_abs_sub z.im z₀.im
    linarith
  have hF' : ∀ z ∈ Metric.ball z₀ 1, ∀ u : ℝ,
      HasDerivAt (fun w : ℂ => c u * Complex.cos (w * u)) (c u * (-Complex.sin (z * u) * u)) z := by
    intro z _ u
    have := (Complex.hasDerivAt_cos (z * u)).comp z ((hasDerivAt_id z).mul_const (u : ℂ))
    simpa using this.const_mul (c u)
  have hbound : ∀ u : ℝ, ∀ z ∈ Metric.ball z₀ 1, ‖c u * (-Complex.sin (z * u) * u)‖ ≤
      480 * Real.exp ((t + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2) := by
    intro u z hz
    have hs := norm_sin_le (z * u)
    rw [abs_im_mul_ofReal] at hs
    have hu : |u| ≤ Real.exp |u| := by have := Real.add_one_le_exp |u|; linarith
    have hzb := hball z hz
    simp only [c]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), Complex.norm_real, Real.norm_eq_abs]
    calc Real.exp (t * u ^ 2) * |Φ u| * (‖Complex.sin (z * u)‖ * |u|)
        ≤ Real.exp (t * u ^ 2) * |Φ u| * (Real.exp ((|z₀.im| + 1) * |u|) * Real.exp |u|) := by
          gcongr
          exact hs.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzb (abs_nonneg u)))
      _ = Real.exp (t * u ^ 2) * Real.exp (M * |u|) * |Φ u| := by
          rw [← Real.exp_add]; simp only [M]; ring_nf
      _ ≤ _ := master_bound t M u
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w u => c u * Complex.cos (w * u)) (x₀ := z₀)
    (F' := fun w u => c u * (-Complex.sin (w * u) * u))
    (bound := fun u => 480 * Real.exp ((t + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall (fun w => (continuous_integrand t w).aestronglyMeasurable))
    (integrable_H t z₀).integrableOn
    (by
      have : Continuous fun u : ℝ => c u * (-Complex.sin (z₀ * u) * u) := by
        have := continuous_Φ; simp only [c]; fun_prop
      exact this.aestronglyMeasurable)
    (ae_of_all _ (fun u z hz => hbound u z hz))
    (integrable_gauss _).integrableOn
    (ae_of_all _ (fun u z hz => hF' z hz u))
  exact key.2.differentiableAt

/-! ### H_0 on the half-plane Im z < −1 -/

lemma integrable_Φ_mul_exp (z : ℂ) :
    Integrable fun u : ℝ => (Φ u : ℂ) * Complex.exp (I * z * u) := by
  refine (integrable_gauss (480 * Real.exp ((0 + 2) ^ 2 / 64 + |z.im| ^ 2 / 4))).mono' ?_
    (Eventually.of_forall (fun u => ?_))
  · have := continuous_Φ; fun_prop
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have h := master_bound 0 |z.im| u
    simp only [zero_mul, Real.exp_zero, one_mul] at h
    refine le_trans ?_ h
    rw [mul_comm]
    gcongr
    have : (I * z * u).re = -(z.im * u) := by simp
    rw [this]
    calc -(z.im * u) ≤ |z.im * u| := neg_le_abs _
      _ = |z.im| * |u| := abs_mul _ _

/-- `∫_ℝ Φ(u) e^{izu} du = 2 H_0(z)`. -/
lemma integral_line_eq_two_H (z : ℂ) :
    ∫ u : ℝ, (Φ u : ℂ) * Complex.exp (I * z * u) = 2 * H 0 z := by
  set f : ℝ → ℂ := fun u => (Φ u : ℂ) * Complex.exp (I * z * u)
  have hf := integrable_Φ_mul_exp z
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn,
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero,
    ← integral_add (hf.comp_neg).integrableOn hf.integrableOn, H, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [Φ_neg, zero_mul, Real.exp_zero, one_mul]
  have h := Complex.two_cos (z * u)
  push_cast
  rw [show I * z * -(u : ℂ) = -(z * u) * I by ring, show I * z * (u : ℂ) = z * u * I by ring]
  linear_combination (-(Φ u : ℂ)) * h

/-- For `Im z < −1`, with `s = (1 + iz)/2`: `H_0(z) = s(s−1)/2 · Λ(s) / 8`. -/
theorem H_zero_eq_of_im_lt {z : ℂ} (hz : z.im < -1) :
    H 0 z = (1 + I * z) / 2 * ((1 + I * z) / 2 - 1) / 2 *
      completedRiemannZeta ((1 + I * z) / 2) / 8 := by
  have hs : 1 < ((1 + I * z) / 2).re := by simp; linarith
  have h := integral_Φ_mul_exp hs
  rw [show 2 * ((1 + I * z) / 2) - 1 = I * z by ring] at h
  have h2 := integral_line_eq_two_H z
  rw [h] at h2
  linear_combination (-1 / 2 : ℂ) * h2

end DeBruijnNewman
