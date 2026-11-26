import DeBruijnNewman.Closed
import JensenPolya.XiPositivity
import JensenPolya.Controls

/-!
# The Taylor coefficients of Riemann's Ξ are positive

GORZ's `γ(n)` (`JensenPolya.xiGamma`, Griffin–Ono–Rolen–Zagier arXiv:1902.07321v2 eq. (1)) are, up to
positive factors, the even moments of Riemann's kernel `Φ` (`DeBruijnNewman.Φ`, Rodgers–Tao
arXiv:1801.05914v3 eq. (2)):

  `γ(n) = 64 · 4ⁿ · n! / (2n)! · ∫_0^∞ Φ(u) u^{2n} du`        (`xiGamma_eq_moment`).

The route: `H_0(z) = ∫_0^∞ Φ(u) cos(zu) du = ξ((1+iz)/2)/8` (`DeBruijnNewman.H_zero_eq`), so
`8 ξ(1/2 + w) = 64 H_0(−2iw)`; differentiating `2n` times under the integral sign (with the de
Bruijn–Newman package's dominated family `hasDerivAt_family`) gives
`H_0^{(2n)}(0) = (−1)ⁿ ∫_0^∞ Φ(u) u^{2n} du`, and the chain rule contributes `(−2i)^{2n} = (−4)ⁿ`.
Since `Φ > 0` on `[0, ∞)` (`DeBruijnNewman.Φ_pos`), every moment is positive:

* **`xiGamma_pos`: `0 < γ(n)` for every `n`, unconditionally.**
* `riemannXi_half_pos`: `ξ(1/2) > 0` (the case `n = 0`).
* `jensenPoly_xiGamma_ne_zero`: no Jensen polynomial `J^{d,n}_γ` is the zero polynomial.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Nat

noncomputable section

namespace XiTaylor

open DeBruijnNewman

/-- The `k`-th moment `∫_0^∞ Φ(u) uᵏ du` of Riemann's kernel. -/
def moment (k : ℕ) : ℝ := ∫ u in Ioi (0 : ℝ), Φ u * u ^ k

lemma wt_zero (u : ℝ) : wt 0 u = ((Φ u : ℝ) : ℂ) := by
  simp [wt]

lemma integrable_Φ_mul_pow (k : ℕ) :
    IntegrableOn (fun u : ℝ => Φ u * u ^ k) (Ioi 0) := by
  have h := (integrable_family 0 k Complex.continuous_cos norm_cos_le 0).re
  refine (h.congr (Eventually.of_forall fun u => ?_)).integrableOn
  simp only [wt_zero, zero_mul, Complex.cos_zero, one_mul, RCLike.re_to_complex]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Every moment of `Φ` is positive.** -/
theorem moment_pos (k : ℕ) : 0 < moment k := by
  unfold moment
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ => Φ u * u ^ k) ∩ Ioi 0 :=
      fun u hu => ⟨(mul_pos (Φ_pos (le_of_lt hu)) (pow_pos hu k)).ne', hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (mul_pos (Φ_pos (le_of_lt (show (0 : ℝ) < u from hu))) (pow_pos hu k)).le
  · exact integrable_Φ_mul_pow k

/-- `I_k(z) = ∫_0^∞ Φ(u) cos(zu) uᵏ du`, the family whose even derivatives are those of `H_0`. -/
def cosFam (k : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), wt 0 u * (Complex.cos (z * u) * (u : ℂ) ^ k)

lemma hasDerivAt_cosFam (k : ℕ) (z : ℂ) :
    HasDerivAt (cosFam k) (∫ u in Ioi (0 : ℝ), wt 0 u * (-Complex.sin (z * u) * (u : ℂ) ^ (k + 1)))
      z :=
  hasDerivAt_family 0 k (P := Complex.cos) (P' := fun w => -Complex.sin w)
    Complex.hasDerivAt_cos Complex.continuous_cos Complex.continuous_sin.neg norm_cos_le
    norm_neg_sin_le z

lemma deriv_deriv_cosFam (k : ℕ) : deriv (deriv (cosFam k)) = fun z => -cosFam (k + 2) z := by
  have e : deriv (cosFam k) = fun z =>
      ∫ u in Ioi (0 : ℝ), wt 0 u * (-Complex.sin (z * u) * (u : ℂ) ^ (k + 1)) :=
    funext fun z => (hasDerivAt_cosFam k z).deriv
  rw [e]
  funext z
  have hd : ∀ w, HasDerivAt (fun w => -Complex.sin w) (-Complex.cos w) w :=
    fun w => (Complex.hasDerivAt_sin w).neg
  rw [(hasDerivAt_family 0 (k + 1) hd Complex.continuous_sin.neg Complex.continuous_cos.neg
    norm_neg_sin_le norm_neg_cos_le z).deriv, cosFam, ← integral_neg]
  congr 1
  funext u
  ring

lemma H_zero_eq_cosFam : H 0 = cosFam 0 := by
  funext z
  rw [H_eq_family]
  rfl

/-- `H_0^{(2n)} = (−1)ⁿ I_{2n}`. -/
theorem iteratedDeriv_H_zero (n : ℕ) :
    iteratedDeriv (2 * n) (H 0) = fun z => (-1 : ℂ) ^ n * cosFam (2 * n) z := by
  induction n with
  | zero => simp [H_zero_eq_cosFam]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, iteratedDeriv_succ, iteratedDeriv_succ, ih]
    have h1 : deriv (fun z => (-1 : ℂ) ^ n * cosFam (2 * n) z) =
        fun z => (-1 : ℂ) ^ n * deriv (cosFam (2 * n)) z := by
      funext z
      rw [((hasDerivAt_cosFam (2 * n) z).const_mul ((-1 : ℂ) ^ n)).deriv,
        (hasDerivAt_cosFam (2 * n) z).deriv]
    have h2 : deriv (fun z => (-1 : ℂ) ^ n * deriv (cosFam (2 * n)) z) =
        fun z => (-1 : ℂ) ^ n * deriv (deriv (cosFam (2 * n))) z := by
      funext z
      have hd : Differentiable ℂ (deriv (cosFam (2 * n))) := by
        rw [show deriv (cosFam (2 * n)) = fun z =>
            ∫ u in Ioi (0 : ℝ), wt 0 u * (-Complex.sin (z * u) * (u : ℂ) ^ (2 * n + 1)) from
          funext fun z => (hasDerivAt_cosFam (2 * n) z).deriv]
        intro w
        exact (hasDerivAt_family 0 (2 * n + 1) (P := fun w => -Complex.sin w)
          (P' := fun w => -Complex.cos w) (fun w => (Complex.hasDerivAt_sin w).neg)
          Complex.continuous_sin.neg Complex.continuous_cos.neg norm_neg_sin_le norm_neg_cos_le
          w).differentiableAt
      exact ((hd z).hasDerivAt.const_mul ((-1 : ℂ) ^ n)).deriv
    rw [h1, h2, deriv_deriv_cosFam]
    funext z
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring]
    ring

lemma cosFam_zero (k : ℕ) : cosFam k 0 = ((moment k : ℝ) : ℂ) := by
  rw [cosFam, moment, show (fun u : ℝ => wt 0 u * (Complex.cos (0 * u) * (u : ℂ) ^ k)) =
      fun u => ((Φ u * u ^ k : ℝ) : ℂ) from funext fun u => by rw [wt_zero]; push_cast; simp]
  exact integral_ofReal

/-- The de Bruijn–Newman package's `xi` is PNT+'s `riemannXi`. -/
lemma xi_eq_riemannXi (s : ℂ) : xi s = riemannXi s := by
  simp only [xi, riemannXi]
  ring

/-- `8 ξ(1/2 + w) = 64 H_0(−2iw)`. -/
lemma xiShift_eq_H (w : ℂ) : JensenPolya.xiShift w = 64 * H 0 (-2 * I * w) := by
  rw [H_zero_eq, xi_eq_riemannXi, JensenPolya.xiShift]
  have : (1 + I * (-2 * I * w)) / 2 = 1 / 2 + w := by
    ring_nf
    rw [I_sq]
    ring
  rw [this]
  ring

/-- `ξShift^{(2n)}(0) = 64 · 4ⁿ · ∫_0^∞ Φ(u) u^{2n} du`. -/
theorem iteratedDeriv_xiShift_eq (n : ℕ) :
    iteratedDeriv (2 * n) JensenPolya.xiShift 0 = 64 * 4 ^ n * ((moment (2 * n) : ℝ) : ℂ) := by
  have hf : JensenPolya.xiShift = fun w => 64 * H 0 (-2 * I * w) := funext xiShift_eq_H
  have hH : ContDiff ℂ (2 * n) (H 0) := (differentiable_H 0).contDiff
  rw [hf, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hH,
    iteratedDeriv_H_zero]
  simp only [mul_zero, cosFam_zero]
  have hI : (-2 * I) ^ (2 * n) = (-4 : ℂ) ^ n := by
    rw [pow_mul]; congr 1; ring_nf; rw [I_sq]; ring
  rw [hI, show (-4 : ℂ) = 4 * -1 by ring, mul_pow]
  have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (64 * 4 ^ n * ((moment (2 * n) : ℝ) : ℂ)) * h1

/-- **GORZ's `γ(n)` as a moment of `Φ`:** `γ(n) = 64 · 4ⁿ · n!/(2n)! · ∫_0^∞ Φ(u) u^{2n} du`. -/
theorem xiGamma_eq_moment (n : ℕ) :
    JensenPolya.xiGamma n = 64 * 4 ^ n * n ! / (2 * n) ! * moment (2 * n) := by
  rw [JensenPolya.xiGamma, iteratedDeriv_xiShift_eq]
  have : ((n ! : ℂ) * (64 * 4 ^ n * ((moment (2 * n) : ℝ) : ℂ)) / ((2 * n) ! : ℂ)) =
      ((64 * 4 ^ n * n ! / (2 * n) ! * moment (2 * n) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- **`γ(n) > 0` for every `n`, unconditionally.** -/
theorem xiGamma_pos (n : ℕ) : 0 < JensenPolya.xiGamma n := by
  rw [xiGamma_eq_moment]
  have := moment_pos (2 * n)
  positivity

/-- `ξ(1/2)` is a positive real number: the case `n = 0`. -/
theorem riemannXi_half_pos : 0 < (riemannXi (1 / 2)).re ∧ (riemannXi (1 / 2)).im = 0 := by
  refine ⟨?_, ?_⟩
  · have h := xiGamma_pos 0
    rw [JensenPolya.Controls.xiGamma_zero] at h
    linarith
  · have h := JensenPolya.iteratedDeriv_xiShift_im 0
    simp only [iteratedDeriv_zero, JensenPolya.xiShift, add_zero] at h
    simpa using h

/-- No Jensen polynomial `J^{d,n}_γ` is the zero polynomial: its leading term is `γ(n+d) > 0`. -/
theorem jensenPoly_xiGamma_ne_zero (d n : ℕ) : JensenPolya.jensenPoly JensenPolya.xiGamma d n ≠ 0 :=
  JensenPolya.jensenPoly_ne_zero (xiGamma_pos (n + d)).ne'

end XiTaylor
