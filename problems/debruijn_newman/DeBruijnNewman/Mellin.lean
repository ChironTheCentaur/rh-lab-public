/-
The Mellin step: for 1 < Re s,

  ∫_{−∞}^{∞} Φ(u) e^{(2s−1)u} du = s(s−1)/2 · Λ(s) / 4,

with Λ = Mathlib's `completedRiemannZeta` (= π^{−s/2} Γ(s/2) ζ(s) there). Substituting x = e^{4u},
the left side is ¼ ∫_0^∞ x^{s/2−1} G(x) dx with G(x) = ∑_{n≥1} (2π²n⁴x² − 3πn²x) e^{−πn²x}; each
term integrates to (πn²)^{−s/2} Γ(s/2) (s/2)(s−1) by Euler's integral, and the sum is the
Dirichlet series of ζ(s).
-/
import DeBruijnNewman.Even

open Real Complex MeasureTheory Set

noncomputable section

namespace DeBruijnNewman

/-- `r n = π (n+1)²`. -/
def r (n : ℕ) : ℝ := π * ((n : ℝ) + 1) ^ 2

lemma r_pos (n : ℕ) : 0 < r n := by unfold r; positivity

/-- The `n`-th term of `G(x) = ∑_{n≥1} (2π²n⁴x² − 3πn²x) e^{−πn²x}`. -/
def Gk (n : ℕ) (x : ℝ) : ℝ := (2 * r n ^ 2 * x ^ 2 - 3 * r n * x) * Real.exp (-(r n * x))

lemma phiTerm_eq_Gk (n : ℕ) (u : ℝ) : phiTerm n u = Real.exp u * Gk n (Real.exp (4 * u)) := by
  unfold phiTerm Gk r
  have h9 : Real.exp (9 * u) = Real.exp u * Real.exp (4 * u) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have h5 : Real.exp (5 * u) = Real.exp u * Real.exp (4 * u) := by rw [← Real.exp_add]; ring_nf
  rw [h9, h5]; ring_nf

/-- `t^(a−1) e^{−ρt}` is integrable on `(0, ∞)` for `0 < Re a`, `0 < ρ`. -/
lemma integrableOn_cpow_mul_exp {a : ℂ} (ha : 0 < a.re) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * (Real.exp (-(ρ * t)) : ℂ)) (Ioi 0) := by
  have h := Complex.GammaIntegral_convergent ha
  rw [← mul_zero ρ, ← integrableOn_Ioi_comp_mul_left_iff _ _ hρ] at h
  refine IntegrableOn.congr_fun (h.const_mul ((ρ : ℂ) ^ (-(a - 1)))) (fun t ht => ?_) measurableSet_Ioi
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hρ.le (le_of_lt ht), cpow_neg]
  have : (ρ : ℂ) ^ (a - 1) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl (ofReal_ne_zero.mpr hρ.ne')
  field_simp

lemma integral_cpow_mul_exp {a : ℂ} (ha : 0 < a.re) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * (Real.exp (-(ρ * t)) : ℂ) =
      (1 / (ρ : ℂ)) ^ a * Complex.Gamma a := by
  rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hρ]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  push_cast; rfl

lemma integral_norm_cpow_mul_exp {a : ℂ} (ha : 0 < a.re) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (a - 1) * (Real.exp (-(ρ * t)) : ℂ)‖ =
      (1 / ρ) ^ a.re * Real.Gamma a.re := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hρ]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), sub_re, one_re]


/-- `t^(a−1) e^{−r_n t}`. -/
def E (n : ℕ) (a : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (a - 1) * (Real.exp (-(r n * t)) : ℂ)

/-- The Mellin integrand `t^(w−1) G_n(t)`. -/
def F (w : ℂ) (n : ℕ) (t : ℝ) : ℂ := (t : ℂ) ^ (w - 1) * (Gk n t : ℂ)

lemma cpow_shift {t : ℝ} (ht : 0 < t) (w : ℂ) (k : ℕ) :
    (t : ℂ) ^ (w + k - 1) = (t : ℂ) ^ (w - 1) * (t : ℂ) ^ k := by
  rw [show w + k - 1 = (w - 1) + (k : ℂ) by ring, cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),
    cpow_natCast]

lemma F_eq {w : ℂ} (n : ℕ) {t : ℝ} (ht : 0 < t) :
    F w n t = 2 * (r n : ℂ) ^ 2 * E n (w + 2) t - 3 * (r n : ℂ) * E n (w + 1) t := by
  unfold F E Gk
  have h2 := cpow_shift ht w 2
  have h1 := cpow_shift ht w 1
  push_cast at h1 h2 ⊢
  rw [h1, h2]; ring

lemma integrableOn_E (n : ℕ) {a : ℂ} (ha : 0 < a.re) : IntegrableOn (E n a) (Ioi 0) :=
  integrableOn_cpow_mul_exp ha (r_pos n)

lemma integrableOn_F {w : ℂ} (hw : 0 < w.re) (n : ℕ) : IntegrableOn (F w n) (Ioi 0) := by
  have h2 := (integrableOn_E n (a := w + 2) (by simp; linarith)).const_mul (2 * (r n : ℂ) ^ 2)
  have h1 := (integrableOn_E n (a := w + 1) (by simp; linarith)).const_mul (3 * (r n : ℂ))
  exact IntegrableOn.congr_fun (h2.sub h1) (fun t ht => (F_eq n ht).symm) measurableSet_Ioi

lemma integral_F {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), F w n t =
      Complex.Gamma w * (w * (2 * w - 1)) * (1 / (r n : ℂ)) ^ w := by
  have ha2 : 0 < (w + 2).re := by simp; linarith
  have ha1 : 0 < (w + 1).re := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => F_eq (w := w) n ht),
    integral_sub ((integrableOn_E n ha2).const_mul _) ((integrableOn_E n ha1).const_mul _),
    integral_const_mul, integral_const_mul]
  unfold E
  rw [integral_cpow_mul_exp ha2 (r_pos n), integral_cpow_mul_exp ha1 (r_pos n)]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hw1 : w + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hr : (r n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (r_pos n).ne'
  have hr' : (1 / (r n : ℂ)) ≠ 0 := one_div_ne_zero hr
  rw [show w + 2 = (w + 1) + 1 by ring, Complex.Gamma_add_one _ hw1, Complex.Gamma_add_one _ hw0,
    cpow_add _ _ hr', cpow_add _ _ hr']
  simp only [Complex.cpow_one]
  field_simp
  ring

lemma integral_norm_F_le {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖F w n t‖ ≤
      (2 * Real.Gamma (w.re + 2) + 3 * Real.Gamma (w.re + 1)) * (1 / r n) ^ w.re := by
  have ha2 : 0 < (w + 2).re := by simp; linarith
  have ha1 : 0 < (w + 1).re := by simp; linarith
  have hb2 := ((integrableOn_E n ha2).norm.const_mul (2 * r n ^ 2))
  have hb1 := ((integrableOn_E n ha1).norm.const_mul (3 * r n))
  have hrp := r_pos n
  calc ∫ t in Ioi (0 : ℝ), ‖F w n t‖
      ≤ ∫ t in Ioi (0 : ℝ), (2 * r n ^ 2 * ‖E n (w + 2) t‖ + 3 * r n * ‖E n (w + 1) t‖) := by
        refine setIntegral_mono_on (integrableOn_F hw n).norm (hb2.add hb1) measurableSet_Ioi
          (fun t ht => ?_)
        rw [F_eq n ht]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hrp]
        norm_num
    _ = 2 * r n ^ 2 * ((1 / r n) ^ (w.re + 2) * Real.Gamma (w.re + 2)) +
          3 * r n * ((1 / r n) ^ (w.re + 1) * Real.Gamma (w.re + 1)) := by
        rw [integral_add hb2 hb1, integral_const_mul, integral_const_mul]
        unfold E
        rw [integral_norm_cpow_mul_exp ha2 hrp, integral_norm_cpow_mul_exp ha1 hrp]
        simp
    _ = (2 * Real.Gamma (w.re + 2) + 3 * Real.Gamma (w.re + 1)) * (1 / r n) ^ w.re := by
        have h1r : 0 < 1 / r n := by positivity
        rw [Real.rpow_add h1r, Real.rpow_add h1r, Real.rpow_two, Real.rpow_one]
        field_simp

/-- `(1/r_n)^w = π^{−w} / (n+1)^{2w}`. -/
lemma one_div_r_cpow (n : ℕ) (w : ℂ) :
    (1 / (r n : ℂ)) ^ w = (π : ℂ) ^ (-w) * (1 / ((n : ℂ) + 1) ^ (2 * w)) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrr : (r n : ℂ) = (π : ℂ) * ((((n : ℝ) + 1) * ((n : ℝ) + 1) : ℝ) : ℂ) := by
    unfold r; push_cast; ring
  have harg : (r n : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg (r_pos n).le]; exact pi_pos.ne
  rw [one_div, inv_cpow _ _ harg, hrr, mul_cpow_ofReal_nonneg pi_pos.le (by positivity),
    ofReal_mul, mul_cpow_ofReal_nonneg hN.le hN.le, ← cpow_add _ _ (ofReal_ne_zero.mpr hN.ne'),
    cpow_neg, show w + w = 2 * w by ring]
  push_cast
  field_simp

lemma summable_integral_norm_F {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable fun n => ∫ t in Ioi (0 : ℝ), ‖F w n t‖ := by
  have hw0 : 0 < w.re := by linarith
  set C := 2 * Real.Gamma (w.re + 2) + 3 * Real.Gamma (w.re + 1)
  have hs : Summable fun n : ℕ => C * (π ^ (-w.re) * (1 / |(n : ℝ) + 1| ^ (2 * w.re))) := by
    refine Summable.mul_left _ (Summable.mul_left _ ?_)
    exact (Real.summable_one_div_nat_add_rpow 1 (2 * w.re)).mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => (integral_norm_F_le hw0 n).trans (le_of_eq ?_)) hs
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  congr 1
  unfold r
  rw [abs_of_pos hN, one_div, Real.inv_rpow (by positivity), Real.mul_rpow pi_pos.le (by positivity),
    Real.rpow_neg pi_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  push_cast
  rw [mul_comm (2 : ℝ) w.re]
  field_simp

/-- The Mellin transform of `G` at `w`, for `1/2 < Re w`, termwise. -/
lemma hasSum_integral_F {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (fun n => ∫ t in Ioi (0 : ℝ), F w n t) (∫ t in Ioi (0 : ℝ), ∑' n, F w n t) :=
  hasSum_integral_of_summable_integral_norm (fun n => integrableOn_F (by linarith) n)
    (summable_integral_norm_F hw)

/-- `Λ(s) = π^{−s/2} Γ(s/2) ζ(s)` for `1 < Re s`, with ζ as its Dirichlet series. -/
lemma completedRiemannZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s = (π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) *
      ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have := riemannZeta_def_of_ne_zero hs0
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs] at this
  rw [this, Gammaℝ_def, neg_div]
  rw [Gammaℝ_def] at hG
  have hg2 := right_ne_zero_of_mul hG
  field_simp

/-- **The Mellin identity**: `∫_0^∞ x^{s/2−1} G(x) dx = s(s−1)/2 · Λ(s)` for `1 < Re s`. -/
theorem integral_G {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) * ((∑' n, Gk n t : ℝ) : ℂ) =
      s * (s - 1) / 2 * completedRiemannZeta s := by
  have hw : 1 / 2 < (s / 2).re := by simp; linarith
  have hw0 : 0 < (s / 2).re := by linarith
  have h := hasSum_integral_F hw
  have hsum : ∀ t : ℝ, t ∈ Ioi 0 → ∑' n, F (s / 2) n t = (t : ℂ) ^ (s / 2 - 1) * ((∑' n, Gk n t : ℝ) : ℂ) := by
    intro t _
    unfold F
    rw [ofReal_tsum, tsum_mul_left]
  rw [setIntegral_congr_fun measurableSet_Ioi hsum] at h
  rw [← h.tsum_eq]
  simp_rw [integral_F hw0, one_div_r_cpow]
  rw [tsum_mul_left, tsum_mul_left, completedRiemannZeta_eq_of_one_lt_re hs,
    show 2 * (s / 2) = s by ring]
  ring

end DeBruijnNewman
