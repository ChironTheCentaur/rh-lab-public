/-
SPL1 steps 1 and 5 (glue): facts about PNT+'s entire `Complex.riemannXi` and its log-derivative.

* `riemannXi_eq_completedZetaFactor`: on `0 < Re z`, `z ≠ 1`, `ξ(z) = (z-1) π^{-z/2} Γ(z/2+1) ζ(z)`
  (PNT+'s `Kadiri.completedZetaFactor`).
* `riemannXi_conj`: `ξ(conj z) = conj ξ(z)`.
* zeros of `ξ` lie in `0 < Re < 1` and are zeros of `ζ`.
* `logDeriv_riemannXi_one_sub_conj`: `L(1 - conj z) = - conj L(z)` for `L = logDeriv ξ`.
* `logDeriv_riemannZeta_eq`: `ζ'/ζ = L - G` in the strip where `ζ ≠ 0`.
-/
import Mathlib
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard
import SpeiserLean.Vendor.PNTHadamardLogDerivative
import PrimeNumberTheoremAnd.ZetaConj

open Complex ComplexConjugate

namespace SpeiserLean

theorem cpow_pi_eq_exp (z : ℂ) :
    (Real.pi : ℂ) ^ (-z / 2) = Complex.exp (-(z / 2) * (Real.log Real.pi : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_pos.ne'),
    ← Complex.ofReal_log Real.pi_pos.le]
  ring_nf

theorem riemannXi_eq_completedZetaFactor {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    riemannXi z = Kadiri.completedZetaFactor z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [riemannXi_eq_mul_completedRiemannZeta hz0 hz1]
  have hG : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos hz
  have hζ : riemannZeta z = completedRiemannZeta z / Gammaℝ z := riemannZeta_def_of_ne_zero hz0
  have hΛ : completedRiemannZeta z = Gammaℝ z * riemannZeta z := by
    rw [hζ]; field_simp
  rw [hΛ]
  unfold Kadiri.completedZetaFactor Kadiri.zetaPoleFactor Kadiri.zetaPiFactor Kadiri.zetaGammaFactor
  rw [Gammaℝ_def, cpow_pi_eq_exp, Complex.Gamma_add_one _ (by simpa using hz0)]
  ring

theorem completedZetaFactor_conj (z : ℂ) :
    Kadiri.completedZetaFactor (conj z) = conj (Kadiri.completedZetaFactor z) := by
  unfold Kadiri.completedZetaFactor Kadiri.zetaPoleFactor Kadiri.zetaPiFactor Kadiri.zetaGammaFactor
  rw [riemannZeta_conj]
  have hG : Gamma (conj z / 2 + 1) = conj (Gamma (z / 2 + 1)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [map_div₀, map_ofNat]
  have hE : Complex.exp (-(conj z / 2) * (Real.log Real.pi : ℂ)) =
      conj (Complex.exp (-(z / 2) * (Real.log Real.pi : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_div₀, map_ofNat]
  rw [hG, hE]
  simp [map_mul, map_sub]

theorem riemannXi_one : riemannXi 1 = 1 / 2 := by
  have := riemannXi_one_sub 0
  simp only [sub_zero] at this
  rw [this, riemannXi_zero]

theorem riemannXi_conj (z : ℂ) : riemannXi (conj z) = conj (riemannXi z) := by
  by_cases h1 : z = 1
  · subst h1; simp [riemannXi_one, map_ofNat]
  by_cases hre : 0 < z.re
  · have hc : 0 < (conj z).re := by simpa using hre
    have hc1 : conj z ≠ 1 := by
      intro h; apply h1; simpa using congrArg conj h
    rw [riemannXi_eq_completedZetaFactor hc hc1, riemannXi_eq_completedZetaFactor hre h1,
      completedZetaFactor_conj]
  · by_cases h0 : z = 0
    · subst h0; simp [riemannXi_zero, map_ofNat]
    have hre' : 0 < (1 - z).re := by simp; linarith
    have h1' : 1 - z ≠ 1 := by intro h; apply h0; linear_combination -h
    have hc : 0 < (conj (1 - z)).re := by simpa using hre'
    have hc1 : conj (1 - z) ≠ 1 := by
      intro h; apply h1'; simpa using congrArg conj h
    have e : conj z = 1 - conj (1 - z) := by simp
    rw [e, riemannXi_one_sub, riemannXi_eq_completedZetaFactor hc hc1, completedZetaFactor_conj,
      ← riemannXi_eq_completedZetaFactor hre' h1', riemannXi_one_sub z]

/-- A zero of `ξ` with positive real part is a zero of `ζ`. -/
theorem riemannZeta_eq_zero_of_riemannXi {ρ : ℂ} (hρ : riemannXi ρ = 0) (hre : 0 < ρ.re) :
    riemannZeta ρ = 0 := by
  have h1 : ρ ≠ 1 := by rintro rfl; rw [riemannXi_one] at hρ; norm_num at hρ
  rw [riemannXi_eq_completedZetaFactor hre h1] at hρ
  unfold Kadiri.completedZetaFactor Kadiri.zetaPoleFactor Kadiri.zetaPiFactor
    Kadiri.zetaGammaFactor at hρ
  have hG : Gamma (ρ / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hs : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1
  simpa [hs, hG, Complex.exp_ne_zero] using hρ

/-- Zeros of `ξ` lie in the open critical strip. -/
theorem riemannXi_zero_re_lt_one {ρ : ℂ} (hρ : riemannXi ρ = 0) : ρ.re < 1 := by
  by_contra h
  push Not at h
  exact riemannZeta_ne_zero_of_one_le_re h (riemannZeta_eq_zero_of_riemannXi hρ (by linarith))

theorem riemannXi_zero_re_pos {ρ : ℂ} (hρ : riemannXi ρ = 0) : 0 < ρ.re := by
  have h' : riemannXi (1 - ρ) = 0 := by rw [riemannXi_one_sub]; exact hρ
  have := riemannXi_zero_re_lt_one h'
  simp at this
  linarith

/-- `ξ` is nonzero wherever the corresponding `ζ`-value is, on `0 < Re`, `z ≠ 1`. -/
theorem riemannXi_ne_zero_of_riemannZeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hζ : riemannZeta z ≠ 0) : riemannXi z ≠ 0 := by
  rw [riemannXi_eq_completedZetaFactor hz hz1]
  unfold Kadiri.completedZetaFactor Kadiri.zetaPoleFactor Kadiri.zetaPiFactor Kadiri.zetaGammaFactor
  have hG : Gamma (z / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hs : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs (Complex.exp_ne_zero _)) hG) hζ

/-! ### The log-derivative of `ξ` -/

theorem deriv_riemannXi_conj (z : ℂ) : deriv riemannXi (conj z) = conj (deriv riemannXi z) := by
  have hfun : (fun w => conj (riemannXi (conj w))) = riemannXi := by
    funext w; rw [riemannXi_conj, Complex.conj_conj]
  rw [← deriv_conj_conj' riemannXi z, hfun]

theorem logDeriv_riemannXi_conj (z : ℂ) :
    logDeriv riemannXi (conj z) = conj (logDeriv riemannXi z) := by
  simp only [logDeriv_apply, deriv_riemannXi_conj, riemannXi_conj, map_div₀]

theorem logDeriv_riemannXi_one_sub (z : ℂ) :
    logDeriv riemannXi (1 - z) = -logDeriv riemannXi z := by
  have hfun : riemannXi = fun w => riemannXi (1 - w) := by
    funext w; rw [riemannXi_one_sub]
  have hd : deriv riemannXi z = -deriv riemannXi (1 - z) := by
    conv_lhs => rw [hfun]
    have := (differentiable_riemannXi (1 - z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_sub 1)
    rw [show (fun w => riemannXi (1 - w)) = riemannXi ∘ HSub.hSub 1 from rfl, this.deriv]; ring
  simp only [logDeriv_apply]
  rw [hd, riemannXi_one_sub]
  ring

/-- **Reflection.** `L(1 - conj z) = - conj L(z)`; so `Re L(1 - conj z) = - Re L(z)`. -/
theorem logDeriv_riemannXi_one_sub_conj (z : ℂ) :
    logDeriv riemannXi (1 - conj z) = -conj (logDeriv riemannXi z) := by
  rw [logDeriv_riemannXi_one_sub, logDeriv_riemannXi_conj]

/-- **Step 5 glue.** `ζ'/ζ = ξ'/ξ - G` on the open right half-plane minus `1`, where `ζ ≠ 0`. -/
theorem logDeriv_riemannZeta_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    deriv riemannZeta s / riemannZeta s = logDeriv riemannXi s -
      (1 / (s - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * digamma (s / 2 + 1)) := by
  have hev : riemannXi =ᶠ[nhds s] Kadiri.completedZetaFactor := by
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z hz
    exact riemannXi_eq_completedZetaFactor hz.1 hz.2
  have hL : logDeriv riemannXi s = logDeriv Kadiri.completedZetaFactor s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hΓ : Kadiri.zetaGammaFactor s ≠ 0 := by
    unfold Kadiri.zetaGammaFactor
    exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [hL, Kadiri.logDeriv_completedZetaFactor s hs1 hΓdiff hΓ hζ]
  ring

end SpeiserLean
