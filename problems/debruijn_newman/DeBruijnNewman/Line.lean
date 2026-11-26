/-
The Mellin identity moved to the real line by x = e^{4u}: for 1 < Re s,

  ∫_ℝ Φ(u) e^{(2s−1)u} du = s(s−1)/2 · Λ(s) / 4.
-/
import DeBruijnNewman.Mellin

open Real Complex MeasureTheory Set

noncomputable section

namespace DeBruijnNewman

lemma range_exp_four_mul : (fun u : ℝ => Real.exp (4 * u)) '' univ = Ioi 0 := by
  ext x; simp only [image_univ, mem_range, mem_Ioi]
  constructor
  · rintro ⟨u, rfl⟩; exact Real.exp_pos _
  · intro hx; exact ⟨Real.log x / 4, by rw [show 4 * (Real.log x / 4) = Real.log x by ring, Real.exp_log hx]⟩

/-- Substitution `x = e^{4u}` from `(0, ∞)` to `ℝ`. -/
lemma integral_Ioi_eq_integral_exp_four_mul (g : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), g t = ∫ u, (4 * Real.exp (4 * u)) • g (Real.exp (4 * u)) := by
  rw [← range_exp_four_mul, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f' := fun u => 4 * Real.exp (4 * u))]
  · rw [Measure.restrict_univ]
    congr 1 with u
    rw [abs_of_pos (by positivity)]
  · intro u _
    have h : HasDerivAt (fun y : ℝ => 4 * y) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
    exact (h.exp.congr_deriv (by ring)).hasDerivWithinAt
  · intro u _ v _ h
    have := Real.exp_injective h
    linarith

lemma Φ_eq_Gk (u : ℝ) : Φ u = Real.exp u * ∑' n, Gk n (Real.exp (4 * u)) := by
  unfold Φ; simp_rw [phiTerm_eq_Gk]; rw [tsum_mul_left]

lemma ofReal_exp_cpow (u : ℝ) (w : ℂ) :
    ((Real.exp (4 * u) : ℝ) : ℂ) ^ w = Complex.exp (4 * u * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le,
    Real.log_exp]; push_cast; ring_nf

/-- **The Mellin identity on the line**: for `1 < Re s`,
`∫_ℝ Φ(u) e^{(2s−1)u} du = s(s−1)/2 · Λ(s) / 4`. -/
theorem integral_Φ_mul_exp {s : ℂ} (hs : 1 < s.re) :
    ∫ u : ℝ, (Φ u : ℂ) * Complex.exp ((2 * s - 1) * u) =
      s * (s - 1) / 2 * completedRiemannZeta s / 4 := by
  rw [← integral_G hs, integral_Ioi_eq_integral_exp_four_mul, ← integral_div]
  congr 1 with u
  rw [ofReal_exp_cpow, Φ_eq_Gk, Complex.real_smul]
  simp only [ofReal_mul, Complex.ofReal_exp, ofReal_ofNat]
  have : Complex.exp (4 * u) * Complex.exp (4 * u * (s / 2 - 1)) =
      Complex.exp u * Complex.exp ((2 * s - 1) * u) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
  linear_combination (4 * ((∑' n, Gk n (Real.exp (4 * u)) : ℝ) : ℂ) / 4) * this.symm
