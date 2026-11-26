import Mathlib

/-!
# Turán inequalities for the moments of a kernel, from a monotonicity property

Csordas–Dimitrov ("Conjectures and theorems in the theory of entire functions", Numer. Algorithms 25
(2000), Theorem 2.4(a); Csordas–Norfolk–Varga, Trans. AMS 296 (1986)): if `φ > 0` on `(0, ∞)` decays
fast and `ψ(t) = −φ'(t)/(t φ(t))` is nondecreasing on `(0, ∞)` (equivalently `log φ(√t)` is concave),
then the moments `b_m = ∫_0^∞ φ(t) t^{2m} dt` satisfy

  `(2m − 1) b_{m−1} b_{m+1} ≤ (2m + 1) b_m²`        (`turan_of_monotoneOn`).

The proof here is the one-integral form of Chebyshev's inequality with the pivot `t₀ = √A`,
`A = b_{m+1}/b_m`: `(t² − A)(ψ(t) − ψ(t₀)) ≥ 0` pointwise, integrated against `t^{2m} φ(t) dt`,
together with the integration by parts `(k + 1) ∫ φ tᵏ = −∫ φ' t^{k+1}`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace XiTuran

/-- Chebyshev's inequality on `(0, ∞)` for the increasing function `t²` and a nondecreasing `g`,
against a nonnegative weight `w` (one-integral proof with the pivot `√(∫ t² w / ∫ w)`). -/
theorem chebyshev_sq {w g : ℝ → ℝ} (hw : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ w t)
    (hg : MonotoneOn g (Ioi 0))
    (i0 : IntegrableOn w (Ioi 0)) (i1 : IntegrableOn (fun t => t ^ 2 * w t) (Ioi 0))
    (i2 : IntegrableOn (fun t => g t * w t) (Ioi 0))
    (i3 : IntegrableOn (fun t => t ^ 2 * (g t * w t)) (Ioi 0))
    (h0 : 0 < ∫ t in Ioi 0, w t) (h1 : 0 < ∫ t in Ioi 0, t ^ 2 * w t) :
    (∫ t in Ioi 0, t ^ 2 * w t) * (∫ t in Ioi 0, g t * w t) ≤
      (∫ t in Ioi 0, w t) * (∫ t in Ioi 0, t ^ 2 * (g t * w t)) := by
  set I0 := ∫ t in Ioi 0, w t
  set I1 := ∫ t in Ioi 0, t ^ 2 * w t
  set Ig := ∫ t in Ioi 0, g t * w t
  set I3 := ∫ t in Ioi 0, t ^ 2 * (g t * w t)
  set A := I1 / I0 with hA
  have hApos : 0 < A := div_pos h1 h0
  set t₀ := Real.sqrt A
  have ht₀ : 0 < t₀ := Real.sqrt_pos.mpr hApos
  have ht₀sq : t₀ ^ 2 = A := Real.sq_sqrt hApos.le
  set c := g t₀
  -- pointwise: (t² − A)(g t − c) w t ≥ 0 on (0, ∞)
  have hpt : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (t ^ 2 - A) * (g t - c) * w t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    refine mul_nonneg ?_ (hw t ht)
    rcases le_total t t₀ with h | h
    · have hg' : g t ≤ c := hg ht ht₀ h
      have : t ^ 2 ≤ A := by rw [← ht₀sq]; exact pow_le_pow_left₀ ht'.le h 2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hg' : c ≤ g t := hg ht₀ ht h
      have : A ≤ t ^ 2 := by rw [← ht₀sq]; exact pow_le_pow_left₀ ht₀.le h 2
      exact mul_nonneg (by linarith) (by linarith)
  have hint : 0 ≤ ∫ t in Ioi 0, (t ^ 2 - A) * (g t - c) * w t :=
    setIntegral_nonneg measurableSet_Ioi hpt
  have hexp : (fun t => (t ^ 2 - A) * (g t - c) * w t) =
      fun t => ((t ^ 2 * (g t * w t) - A * (g t * w t)) - c * (t ^ 2 * w t)) + (c * A) * w t := by
    funext t; ring
  rw [hexp, integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul] at hint
  · -- hint : I3 − A Ig − c I1 + c A I0 ≥ 0, and A I0 = I1
    have hAI : A * I0 = I1 := by rw [hA]; field_simp
    have hint' : 0 ≤ I3 - A * Ig - c * I1 + c * A * I0 := hint
    have hc : c * A * I0 = c * I1 := by rw [mul_assoc, hAI]
    have : A * Ig ≤ I3 := by linarith
    have := mul_le_mul_of_nonneg_left this h0.le
    calc I1 * Ig = I0 * (A * Ig) := by rw [← hAI]; ring
      _ ≤ I0 * I3 := this
  · exact i3
  · exact i2.const_mul A
  · exact i3.sub (i2.const_mul A)
  · exact i1.const_mul c
  · exact (i3.sub (i2.const_mul A)).sub (i1.const_mul c)
  · exact i0.const_mul (c * A)

/-- Integration by parts for the moments: `∫_0^∞ φ' t^{k+1} = −(k+1) ∫_0^∞ φ tᵏ`. -/
theorem integral_deriv_mul_pow {φ φ' : ℝ → ℝ} (hd : ∀ t, HasDerivAt φ (φ' t) t)
    (hint : ∀ k : ℕ, IntegrableOn (fun t => φ t * t ^ k) (Ioi 0))
    (hint' : ∀ k : ℕ, IntegrableOn (fun t => φ' t * t ^ k) (Ioi 0))
    (hlim : ∀ k : ℕ, Tendsto (fun t => t ^ (k + 1) * φ t) atTop (𝓝 0)) (k : ℕ) :
    ∫ t in Ioi 0, φ' t * t ^ (k + 1) = -((k + 1) * ∫ t in Ioi 0, φ t * t ^ k) := by
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => t ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * x ^ k) x := fun x _ => by simpa using hasDerivAt_pow (k + 1) x
  have hcont : Continuous fun t : ℝ => t ^ (k + 1) * φ t :=
    (continuous_pow _).mul (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
  have h0 : Tendsto ((fun t : ℝ => t ^ (k + 1)) * φ) (𝓝[>] 0) (𝓝 0) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Pi.mul_def] using this
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (a' := 0) (b' := 0)
    (u := fun t : ℝ => t ^ (k + 1)) (v := φ) (u' := fun x => ((k + 1 : ℕ) : ℝ) * x ^ k) (v' := φ')
    hu (fun x _ => hd x) ?_ ?_ h0 ?_
  · have e1 : (∫ x in Ioi (0 : ℝ), x ^ (k + 1) * φ' x) = ∫ t in Ioi 0, φ' t * t ^ (k + 1) := by
      congr 1; funext x; ring
    have e2 : (∫ x in Ioi (0 : ℝ), ((k + 1 : ℕ) : ℝ) * x ^ k * φ x) =
        (k + 1) * ∫ t in Ioi 0, φ t * t ^ k := by
      rw [← integral_const_mul]; congr 1; funext x; push_cast; ring
    rw [← e1, h, e2]; ring
  · refine (hint' (k + 1)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  · refine IntegrableOn.congr_fun (Integrable.const_mul (hint k) ((k + 1 : ℕ) : ℝ))
      (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  · simpa [Pi.mul_def] using hlim k

/-- **Turán inequalities for the even moments** of a positive, fast-decaying kernel `φ` whose
`ψ(t) = −φ'(t)/(t φ(t))` is nondecreasing on `(0, ∞)` (Csordas–Dimitrov 2000, Theorem 2.4(a)). -/
theorem turan_of_monotoneOn {φ φ' : ℝ → ℝ} (hd : ∀ t, HasDerivAt φ (φ' t) t)
    (hpos : ∀ t, 0 < t → 0 < φ t)
    (hint : ∀ k : ℕ, IntegrableOn (fun t => φ t * t ^ k) (Ioi 0))
    (hint' : ∀ k : ℕ, IntegrableOn (fun t => φ' t * t ^ k) (Ioi 0))
    (hlim : ∀ k : ℕ, Tendsto (fun t => t ^ (k + 1) * φ t) atTop (𝓝 0))
    (hmono : MonotoneOn (fun t => -φ' t / (t * φ t)) (Ioi 0)) (m : ℕ) :
    (2 * m + 1) * (∫ t in Ioi 0, φ t * t ^ (2 * m)) * (∫ t in Ioi 0, φ t * t ^ (2 * m + 4)) ≤
      (2 * m + 3) * (∫ t in Ioi 0, φ t * t ^ (2 * m + 2)) ^ 2 := by
  -- weight w = φ t^{2m+2}, g = ψ; then g w = −φ' t^{2m+1} and t² g w = −φ' t^{2m+3}
  set ψ := fun t => -φ' t / (t * φ t)
  set w := fun t => φ t * t ^ (2 * m + 2)
  have hgw : ∀ k : ℕ, ∀ t ∈ Ioi (0 : ℝ), t ^ (2 * k) * (ψ t * w t) = -(φ' t * t ^ (2 * m + 2 * k + 1)) := by
    intro k t ht
    have ht' : (0 : ℝ) < t := ht
    have hφ := (hpos t ht').ne'
    have htne := ht'.ne'
    simp only [ψ, w]
    field_simp
    ring
  have hpos_int : ∀ k : ℕ, 0 < ∫ t in Ioi 0, φ t * t ^ k := by
    intro k
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ => φ t * t ^ k) ∩ Ioi 0 :=
        fun t ht => ⟨(mul_pos (hpos t ht) (pow_pos ht k)).ne', ht⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (mul_pos (hpos t ht) (pow_pos ht k)).le
    · exact hint k
  have e2 : ∀ k : ℕ, (fun t => t ^ (2 * k) * (ψ t * w t)) =ᵐ[volume.restrict (Ioi 0)]
      fun t => -(φ' t * t ^ (2 * m + 2 * k + 1)) := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hgw k t ht
  have hw2 : (fun t => t ^ 2 * w t) = fun t => φ t * t ^ (2 * m + 4) := by
    funext t; simp only [w]; ring
  have i2 : IntegrableOn (fun t => ψ t * w t) (Ioi 0) := by
    refine ((hint' (2 * m + 1)).neg).congr_fun_ae ?_
    filter_upwards [e2 0] with t ht
    simp only [pow_zero, one_mul, mul_zero, add_zero] at ht; exact ht.symm
  have i3 : IntegrableOn (fun t => t ^ 2 * (ψ t * w t)) (Ioi 0) := by
    refine ((hint' (2 * m + 3)).neg).congr_fun_ae ?_
    filter_upwards [e2 1] with t ht
    simp only [mul_one] at ht; exact ht.symm
  have hcheb := chebyshev_sq (w := w) (g := ψ)
    (fun t ht => (mul_pos (hpos t ht) (pow_pos ht _)).le) hmono (hint _)
    (by rw [hw2]; exact hint _) i2 i3 (hpos_int _) (by rw [hw2]; exact hpos_int _)
  rw [hw2] at hcheb
  have j2 : ∫ t in Ioi 0, ψ t * w t = (2 * m + 1) * ∫ t in Ioi 0, φ t * t ^ (2 * m) := by
    have := integral_congr_ae (e2 0)
    simp only [pow_zero, one_mul, mul_zero, add_zero] at this
    rw [this, integral_neg, integral_deriv_mul_pow hd hint hint' hlim (2 * m)]
    push_cast; ring
  have j3 : ∫ t in Ioi 0, t ^ 2 * (ψ t * w t) = (2 * m + 3) * ∫ t in Ioi 0, φ t * t ^ (2 * m + 2) := by
    have := integral_congr_ae (e2 1)
    simp only [mul_one] at this
    rw [this, show 2 * m + 2 + 1 = (2 * m + 2) + 1 by ring, integral_neg,
      integral_deriv_mul_pow hd hint hint' hlim (2 * m + 2)]
    push_cast; ring
  rw [j2, j3] at hcheb
  simp only [w] at hcheb
  nlinarith [hcheb]

end XiTuran
