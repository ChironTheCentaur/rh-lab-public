/-
**Spira's lemma on the critical line**, `|t| ≥ 8`, unconditionally.

On `σ = 1/2` the functional equation of `ξ` gives `L(s) = L(1 - conj s) = -conj L(s)`, so `Re L(s) = 0`
(`L = ξ'/ξ`), and `ζ'/ζ = L - G` gives `Re ζ'/ζ(s) = -Re G(s) < 0` wherever `ζ(s) ≠ 0`. Hence a zero of `ζ'`
on the line is a zero of `ζ` (Spira, J. London Math. Soc. (2) 44, Corollary 3, as cited by Garunkštis,
arXiv:1904.03123; here for `|t| ≥ 8`).

`Re G > 0` on the line: SPL1's step 4 (`SpeiserLean.re_gammaFactor_pos`, stated for `σ < 1/2`) re-proved
below with `σ ≤ 1/2`; the proofs are SPL1's with the strict upper bound relaxed.
-/
import Speiser.Sums
import Speiser.GBounds

open Complex ComplexConjugate

namespace Speiser.Line

/-- The six-term sum is at most `0.665`. -/
theorem shift_sum_re_le' (w : ℂ) (hu1 : 1 < w.re) (hu2 : w.re ≤ 5 / 4) (hv : 16 ≤ w.im ^ 2) :
    (∑ k ∈ Finset.range 6, (w + k)⁻¹).re ≤ 0.665 := by
  rw [Complex.re_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, SpeiserLean.re_inv_add_nat]
  set u := w.re
  set v := w.im
  push_cast
  have hp : 0 ≤ (u - 1) * (5 / 4 - u) := mul_nonneg (by linarith) (by linarith)
  have t0 : (u + 0) / ((u + 0) ^ 2 + v ^ 2) ≤ 0.072 :=
    SpeiserLean.term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  have t1 : (u + 1) / ((u + 1) ^ 2 + v ^ 2) ≤ 0.107 :=
    SpeiserLean.term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  have t2 : (u + 2) / ((u + 2) ^ 2 + v ^ 2) ≤ 0.123 :=
    SpeiserLean.term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  have t3 : (u + 3) / ((u + 3) ^ 2 + v ^ 2) ≤ 0.125 :=
    SpeiserLean.term_le _ _ _ (by linarith) hv (by nlinarith [sq_nonneg (u + 3 - 4)])
  have t4 : (u + 4) / ((u + 4) ^ 2 + v ^ 2) ≤ 0.122 :=
    SpeiserLean.term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  have t5 : (u + 5) / ((u + 5) ^ 2 + v ^ 2) ≤ 0.116 :=
    SpeiserLean.term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  norm_num at t0 t1 t2 t3 t4 t5 ⊢
  linarith

/-- Lower bound for `Re ψ(w)` on the relevant region. -/
theorem re_digamma_ge' (w : ℂ) (hu1 : 1 < w.re) (hu2 : w.re ≤ 5 / 4) (hv : 16 ≤ w.im ^ 2) :
    Real.log ‖w + 6‖ - 1 / 6 - 0.665 ≤ (digamma w).re := by
  have hw0 : 0 < w.re := by linarith
  have hshift := ZeroFreeBridge.digamma_eq_shift_sub hw0 6
  have h6 : ((6 : ℕ) : ℂ) = 6 := by norm_num
  rw [h6] at hshift
  have hre6 : (w + 6).re = w.re + 6 := by simp
  have hb := ZeroFreeBridge.norm_digamma_sub_log_le (s := w + 6) (by rw [hre6]; linarith)
  rw [hre6] at hb
  have hb' : 1 / (w.re + 6 - 1) ≤ 1 / 6 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hre : (Complex.log (w + 6)).re - (digamma (w + 6)).re ≤ 1 / 6 := by
    have := Complex.abs_re_le_norm (digamma (w + 6) - Complex.log (w + 6))
    simp only [Complex.sub_re] at this
    have := (abs_le.mp (le_trans this (le_trans hb hb'))).1
    linarith
  rw [Complex.log_re] at hre
  have hS := shift_sum_re_le' w hu1 hu2 hv
  rw [hshift, Complex.sub_re]
  linarith

/-- `Re G(s) > 0` for `0 < σ ≤ 1/2`, `|t| ≥ 8` (SPL1's step 4 with the line included). -/
theorem re_gammaFactor_pos' (s : ℂ) (h0 : 0 < s.re) (h1 : s.re ≤ 1 / 2) (ht : 8 ≤ |s.im|) :
    0 < (1 / (s - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
      (1 / 2 : ℂ) * digamma (s / 2 + 1)).re := by
  have ht2 : 64 ≤ s.im ^ 2 := by nlinarith [sq_abs s.im, abs_nonneg s.im]
  set w := s / 2 + 1 with hw
  have hwre : w.re = s.re / 2 + 1 := by simp [hw]
  have hwim : w.im = s.im / 2 := by simp [hw]
  have hv : 16 ≤ w.im ^ 2 := by rw [hwim]; nlinarith
  have hψ := re_digamma_ge' w (by rw [hwre]; linarith) (by rw [hwre]; linarith) hv
  have hn : 65 ≤ ‖w + 6‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, hwre, hwim]
    norm_num
    nlinarith
  have hlog := SpeiserLean.log_norm_sub_log_pi (w + 6) hn
  have hpole : -(1 / 64) ≤ (1 / (s - 1)).re := by
    rw [SpeiserLean.re_one_div]
    have e1 : (s - 1).re = s.re - 1 := by simp
    have e2 : (s - 1).im = s.im := by simp
    rw [e1, e2, le_div_iff₀ (by positivity)]
    nlinarith
  have hre : (1 / (s - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
      (1 / 2 : ℂ) * digamma w).re =
      (1 / (s - 1)).re - 1 / 2 * Real.log Real.pi + 1 / 2 * (digamma w).re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  rw [hre]
  norm_num at hψ hlog
  linarith


/-- `Re L = 0` on the critical line. -/
theorem re_L_line {s : ℂ} (hs : s.re = 1 / 2) : (L s).re = 0 := by
  have h1 : 1 - conj s = s := by
    apply Complex.ext <;> simp [hs]; norm_num
  have h := SpeiserLean.logDeriv_riemannXi_one_sub_conj s
  rw [h1] at h
  have := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at this
  change (logDeriv riemannXi s).re = 0
  linarith

/-- **`Re ζ'/ζ < 0` on the critical line** for `|t| ≥ 8`, wherever `ζ ≠ 0`. -/
theorem re_logDeriv_riemannZeta_neg_line {s : ℂ} (hs : s.re = 1 / 2) (ht : 8 ≤ |s.im|)
    (hζ : riemannZeta s ≠ 0) : (deriv riemannZeta s / riemannZeta s).re < 0 := by
  have h0 : 0 < s.re := by rw [hs]; norm_num
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [SpeiserLean.logDeriv_riemannZeta_eq h0 hs1 hζ, Complex.sub_re]
  have hL := re_L_line hs
  have hG := re_gammaFactor_pos' s h0 hs.le ht
  change (L s).re - _ < 0
  linarith

/-- **Spira's lemma** on the critical line, `|t| ≥ 8`: a zero of `ζ'` there is a zero of `ζ`. -/
theorem riemannZeta_eq_zero_of_deriv_eq_zero_line {s : ℂ} (hs : s.re = 1 / 2) (ht : 8 ≤ |s.im|)
    (hd : deriv riemannZeta s = 0) : riemannZeta s = 0 := by
  by_contra hζ
  have := re_logDeriv_riemannZeta_neg_line hs ht hζ
  rw [hd, zero_div, Complex.zero_re] at this
  exact lt_irrefl _ this

end Speiser.Line
