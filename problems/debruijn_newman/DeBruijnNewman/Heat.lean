/-
The backward heat equation ∂_t H_t(z) = −∂_z² H_t(z) (Rodgers–Tao, arXiv:1801.05914v3 §1, after (4)),
and the reflection H_t(z̄) = conj H_t(z).

Both z-derivatives and the t-derivative are taken under the integral sign, dominated by
`master_bound`.
-/
import DeBruijnNewman.Constant

open Real Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DeBruijnNewman

/-- The weight `e^{tu²} Φ(u)` as a complex number. -/
def wt (t u : ℝ) : ℂ := ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ)

lemma continuous_wt (t : ℝ) : Continuous (wt t) := by
  unfold wt; have := continuous_Φ; fun_prop

/-- `|u|^k ≤ k! e^{|u|}`. -/
lemma abs_pow_le_exp (k : ℕ) (u : ℝ) : |u| ^ k ≤ k.factorial * Real.exp |u| := by
  have h := pow_div_factorial_le_exp |u| (abs_nonneg u) k
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hk] at h; linarith

lemma im_le_of_mem_ball {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) : |z.im| ≤ |z₀.im| + 1 := by
  have : |z.im - z₀.im| ≤ ‖z - z₀‖ := by rw [← sub_im]; exact abs_im_le_norm _
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have := abs_sub_abs_le_abs_sub z.im z₀.im
  linarith

/-- Domination of `e^{tu²} Φ(u) P(zu) u^k` for `‖P w‖ ≤ e^{|Im w|}` and `|Im z| ≤ M`. -/
lemma family_bound (t M : ℝ) (k : ℕ) {P : ℂ → ℂ} (hP : ∀ w, ‖P w‖ ≤ Real.exp |w.im|) {z : ℂ}
    (hz : |z.im| ≤ M) (u : ℝ) :
    ‖wt t u * (P (z * u) * (u : ℂ) ^ k)‖ ≤
      k.factorial * (480 * Real.exp ((t + 2) ^ 2 / 64 + (M + 1) ^ 2 / 4)) * Real.exp (-1 * u ^ 2) := by
  have hp := hP (z * u)
  rw [abs_im_mul_ofReal] at hp
  have hp' : ‖P (z * u)‖ ≤ Real.exp (M * |u|) :=
    hp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (abs_nonneg u)))
  have hk := abs_pow_le_exp k u
  unfold wt
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), Complex.norm_real, Real.norm_eq_abs]
  have hm := master_bound t (M + 1) u
  calc Real.exp (t * u ^ 2) * |Φ u| * (‖P (z * u)‖ * |u| ^ k)
      ≤ Real.exp (t * u ^ 2) * |Φ u| * (Real.exp (M * |u|) * (k.factorial * Real.exp |u|)) := by
        gcongr
    _ = k.factorial * (Real.exp (t * u ^ 2) * Real.exp ((M + 1) * |u|) * |Φ u|) := by
        rw [show (M + 1) * |u| = M * |u| + |u| by ring, Real.exp_add]; ring
    _ ≤ k.factorial * (480 * Real.exp ((t + 2) ^ 2 / 64 + (M + 1) ^ 2 / 4) * Real.exp (-1 * u ^ 2)) := by
        gcongr
    _ = _ := by ring

lemma continuous_family (t : ℝ) {Q : ℂ → ℂ} (hQ : Continuous Q) (z : ℂ) (j : ℕ) :
    Continuous fun u : ℝ => wt t u * (Q (z * u) * (u : ℂ) ^ j) := by
  have := continuous_wt t; fun_prop

lemma integrable_family (t : ℝ) (k : ℕ) {P : ℂ → ℂ} (hPc : Continuous P)
    (hP : ∀ w, ‖P w‖ ≤ Real.exp |w.im|) (z : ℂ) :
    Integrable fun u : ℝ => wt t u * (P (z * u) * (u : ℂ) ^ k) :=
  (integrable_gauss _).mono' (continuous_family t hPc z k).aestronglyMeasurable
    (Eventually.of_forall (family_bound t |z.im| k hP le_rfl))

/-- Differentiation under the integral sign for `z ↦ ∫_0^∞ e^{tu²}Φ(u) P(zu) u^k du`. -/
lemma hasDerivAt_family (t : ℝ) (k : ℕ) {P P' : ℂ → ℂ} (hd : ∀ w, HasDerivAt P (P' w) w)
    (hPc : Continuous P) (hP'c : Continuous P')
    (hP : ∀ w, ‖P w‖ ≤ Real.exp |w.im|) (hP' : ∀ w, ‖P' w‖ ≤ Real.exp |w.im|) (z₀ : ℂ) :
    HasDerivAt (fun z => ∫ u in Ioi (0 : ℝ), wt t u * (P (z * u) * (u : ℂ) ^ k))
      (∫ u in Ioi (0 : ℝ), wt t u * (P' (z₀ * u) * (u : ℂ) ^ (k + 1))) z₀ := by
  set M := |z₀.im| + 1
  have hF' : ∀ z : ℂ, ∀ u : ℝ, HasDerivAt (fun w : ℂ => wt t u * (P (w * u) * (u : ℂ) ^ k))
      (wt t u * (P' (z * u) * (u : ℂ) ^ (k + 1))) z := by
    intro z u
    have := ((hd (z * u)).comp z ((hasDerivAt_id z).mul_const (u : ℂ))).mul_const ((u : ℂ) ^ k)
    have := this.const_mul (wt t u)
    exact this.congr_deriv (by simp only [one_mul]; ring)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w u => wt t u * (P (w * u) * (u : ℂ) ^ k)) (x₀ := z₀)
    (F' := fun w u => wt t u * (P' (w * u) * (u : ℂ) ^ (k + 1)))
    (bound := fun u => (k + 1).factorial * (480 * Real.exp ((t + 2) ^ 2 / 64 + (M + 1) ^ 2 / 4)) *
      Real.exp (-1 * u ^ 2))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall (fun w => (continuous_family t hPc w k).aestronglyMeasurable))
    (integrable_family t k hPc hP z₀).integrableOn
    (continuous_family t hP'c z₀ (k + 1)).aestronglyMeasurable
    (ae_of_all _ (fun u z hz => family_bound t M (k + 1) hP' (im_le_of_mem_ball hz) u))
    (integrable_gauss _).integrableOn
    (ae_of_all _ (fun u z _ => hF' z u))
  exact key.2

lemma norm_neg_sin_le (w : ℂ) : ‖-Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [norm_neg]; exact norm_sin_le w

lemma norm_neg_cos_le (w : ℂ) : ‖-Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [norm_neg]; exact norm_cos_le w

lemma H_eq_family (t : ℝ) (z : ℂ) :
    H t z = ∫ u in Ioi (0 : ℝ), wt t u * (Complex.cos (z * u) * (u : ℂ) ^ 0) := by
  unfold H wt; simp

/-- `∂_z H_t(z) = −∫_0^∞ e^{tu²}Φ(u) u sin(zu) du`. -/
lemma hasDerivAt_H (t : ℝ) (z : ℂ) :
    HasDerivAt (H t) (∫ u in Ioi (0 : ℝ), wt t u * (-Complex.sin (z * u) * (u : ℂ) ^ 1)) z := by
  have h := hasDerivAt_family t 0 (P := Complex.cos) (P' := fun w => -Complex.sin w)
    Complex.hasDerivAt_cos Complex.continuous_cos Complex.continuous_sin.neg norm_cos_le
    norm_neg_sin_le z
  have e : H t = fun z => ∫ u in Ioi (0 : ℝ), wt t u * (Complex.cos (z * u) * (u : ℂ) ^ 0) :=
    funext (H_eq_family t)
  rw [e]; exact h

/-- `∂_z² H_t(z) = −∫_0^∞ e^{tu²}Φ(u) u² cos(zu) du`. -/
lemma deriv_deriv_H (t : ℝ) (z : ℂ) :
    deriv (deriv (H t)) z = ∫ u in Ioi (0 : ℝ), wt t u * (-Complex.cos (z * u) * (u : ℂ) ^ 2) := by
  have e : deriv (H t) = fun z => ∫ u in Ioi (0 : ℝ), wt t u * (-Complex.sin (z * u) * (u : ℂ) ^ 1) :=
    funext fun z => (hasDerivAt_H t z).deriv
  rw [e]
  have hd : ∀ w, HasDerivAt (fun w => -Complex.sin w) (-Complex.cos w) w :=
    fun w => (Complex.hasDerivAt_sin w).neg
  exact (hasDerivAt_family t 1 hd Complex.continuous_sin.neg Complex.continuous_cos.neg
    norm_neg_sin_le norm_neg_cos_le z).deriv

/-- **The backward heat equation**: `∂_t H_t(z) = −∂_z² H_t(z)` for all real `t` and complex `z`. -/
theorem hasDerivAt_H_time (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => H s z) (-deriv (deriv (H t)) z) t := by
  rw [deriv_deriv_H]
  set M := |z.im|
  have hF' : ∀ s : ℝ, ∀ u : ℝ, HasDerivAt (fun s : ℝ => wt s u * Complex.cos (z * u))
      (((u ^ 2 * (Real.exp (s * u ^ 2) * Φ u) : ℝ) : ℂ) * Complex.cos (z * u)) s := by
    intro s u
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (s * u ^ 2) * Φ u)
        (u ^ 2 * (Real.exp (s * u ^ 2) * Φ u)) s := by
      have := ((hasDerivAt_id s).mul_const (u ^ 2)).exp.mul_const (Φ u)
      exact this.congr_deriv (by simp only [id_eq, one_mul]; ring)
    exact h1.ofReal_comp.mul_const _
  have hb : ∀ u : ℝ, ∀ s ∈ Metric.ball t 1,
      ‖((u ^ 2 * (Real.exp (s * u ^ 2) * Φ u) : ℝ) : ℂ) * Complex.cos (z * u)‖ ≤
        480 * Real.exp (((t + 2) + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2) := by
    intro u s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hc := norm_cos_le (z * u)
    rw [abs_im_mul_ofReal] at hc
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg u)]
    have hu2 : u ^ 2 ≤ Real.exp (u ^ 2) := by have := Real.add_one_le_exp (u ^ 2); linarith
    have hes : Real.exp (s * u ^ 2) ≤ Real.exp ((t + 1) * u ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u))
    have hm := master_bound (t + 2) M u
    calc u ^ 2 * (Real.exp (s * u ^ 2) * |Φ u|) * ‖Complex.cos (z * u)‖
        ≤ Real.exp (u ^ 2) * (Real.exp ((t + 1) * u ^ 2) * |Φ u|) * Real.exp (M * |u|) := by
          gcongr
      _ = Real.exp ((t + 2) * u ^ 2) * Real.exp (M * |u|) * |Φ u| := by
          rw [show (t + 2) * u ^ 2 = u ^ 2 + (t + 1) * u ^ 2 by ring, Real.exp_add]; ring
      _ ≤ _ := hm
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (𝕜 := ℝ) (F := fun s u => wt s u * Complex.cos (z * u)) (x₀ := t)
    (F' := fun s u => ((u ^ 2 * (Real.exp (s * u ^ 2) * Φ u) : ℝ) : ℂ) * Complex.cos (z * u))
    (bound := fun u => 480 * Real.exp (((t + 2) + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2))
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall (fun s => (continuous_integrand s z).aestronglyMeasurable))
    (integrable_H t z).integrableOn
    (by have := continuous_Φ; exact (by fun_prop : Continuous fun u : ℝ =>
      ((u ^ 2 * (Real.exp (t * u ^ 2) * Φ u) : ℝ) : ℂ) * Complex.cos (z * u)).aestronglyMeasurable)
    (ae_of_all _ (fun u s hs => hb u s hs))
    (integrable_gauss _).integrableOn
    (ae_of_all _ (fun u s _ => hF' s u))
  have e : (fun s => H s z) = fun s => ∫ u in Ioi (0 : ℝ), wt s u * Complex.cos (z * u) := by
    funext s; rfl
  rw [e]
  refine key.2.congr_deriv ?_
  rw [← integral_neg]
  congr 1 with u
  unfold wt; push_cast; ring

/-- **Reflection**: `H_t(z̄) = conj H_t(z)`; in particular `H_t` is real on the real axis. -/
theorem H_conj (t : ℝ) (z : ℂ) : H t ((starRingEnd ℂ) z) = (starRingEnd ℂ) (H t z) := by
  unfold H
  rw [← integral_conj]
  congr 1 with u
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

end DeBruijnNewman
