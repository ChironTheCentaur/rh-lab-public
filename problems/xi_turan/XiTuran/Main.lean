import XiTuran.CertGlue
import XiTuran.Tail

/-!
# The Turán inequalities for the Taylor coefficients of Riemann's Ξ (Csordas–Norfolk–Varga 1986)

* `N3_neg`: `Φ³ (log Φ)''' = Φ'''Φ² − 3Φ''Φ'Φ + 2Φ'³ < 0` on `(0, ∞)`. On `(0, 1/32]` because
  `N3(0) = 0` (Φ is even) and `N3' < 0` there (kernel-checked cells, `CertA`); on `[1/32, 3/10]` by
  kernel-checked cells (`CertB1`–`CertB8`); on `[3/10, ∞)` by the first-theta-term bound (`Tail`).
* `monotoneOn_psi`: `ψ(t) = −Φ'(t)/(tΦ(t))` is nondecreasing on `(0, ∞)` (equivalently `log Φ(√t)`
  is concave, the hypothesis of Csordas–Dimitrov 2000, Theorem 2.4(a)).
* **`xiGamma_turan`: `γ(m) γ(m+2) ≤ γ(m+1)²` for every `m`**, for GORZ's `γ` (`JensenPolya.xiGamma`).
* `moment_turan`: `(2m+1) b_m b_{m+2} ≤ (2m+3) b_{m+1}²` for `b_m = ∫_0^∞ Φ(t) t^{2m} dt`.
* `isHyperbolic_jensenPoly_two`: every degree-2 Jensen polynomial `J^{2,n}_γ` of `ξ` has only real
  zeros (via `JensenPolya.isHyperbolic_jensenPoly_two_iff`).
-/

open Set

namespace XiTuran

lemma N3_zero : N3 0 = 0 := by
  unfold N3
  rw [phiD_odd_zero 1 odd_one, phiD_odd_zero 3 (by decide)]
  ring

theorem N3_neg_small {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 32) : N3 u < 0 := by
  have hanti : StrictAntiOn N3 (Icc 0 (1 / 32)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 32))
      (fun x _ => (hasDerivAt_N3 x).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_N3 x).deriv]
    exact dN3_neg_small x ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
  have := hanti ⟨le_rfl, by norm_num⟩ ⟨hu0.le, hu⟩ hu0
  rwa [N3_zero] at this

/-- **`Φ³ (log Φ)''' < 0` on `(0, ∞)`.** -/
theorem N3_neg {u : ℝ} (hu : 0 < u) : N3 u < 0 := by
  rcases le_or_gt u (1 / 32) with h1 | h1
  · exact N3_neg_small hu h1
  rcases le_or_gt u (3 / 10) with h2 | h2
  · exact N3_neg_mid u (by push_cast; linarith) (by push_cast; linarith)
  · exact N3_neg_of_ge h2.le

/-- `ψ(t) = −Φ'(t)/(tΦ(t))` is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_psi : MonotoneOn (fun t => -phiD 1 t / (t * DeBruijnNewman.Φ t)) (Ioi 0) := by
  have h := monotoneOn_psi_of_N3_neg (fun u hu => N3_neg hu)
  rwa [phiD_zero] at h

/-- **Turán inequalities for the moments of Riemann's kernel.** -/
theorem moment_turan (m : ℕ) :
    (2 * m + 1) * XiTaylor.moment (2 * m) * XiTaylor.moment (2 * m + 4) ≤
      (2 * m + 3) * XiTaylor.moment (2 * m + 2) ^ 2 :=
  moment_turan_of_N3_neg (fun u hu => N3_neg hu) m

/-- **The Turán inequalities for the Taylor coefficients of `Ξ`:** `γ(m)γ(m+2) ≤ γ(m+1)²`
(Csordas–Norfolk–Varga 1986), unconditionally, for GORZ's `γ`. -/
theorem xiGamma_turan (m : ℕ) :
    JensenPolya.xiGamma m * JensenPolya.xiGamma (m + 2) ≤ JensenPolya.xiGamma (m + 1) ^ 2 :=
  xiGamma_turan_of_N3_neg (fun u hu => N3_neg hu) m

/-- **Every degree-2 Jensen polynomial `J^{2,n}_γ` of `ξ` is hyperbolic.** -/
theorem isHyperbolic_jensenPoly_two (n : ℕ) :
    JensenPolya.IsHyperbolic (JensenPolya.jensenPoly JensenPolya.xiGamma 2 n) :=
  (JensenPolya.isHyperbolic_jensenPoly_two_iff (XiTaylor.xiGamma_pos (n + 2)).ne').mpr
    (xiGamma_turan n)

end XiTuran
