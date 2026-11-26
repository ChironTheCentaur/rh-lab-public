/-
SPL1 step 4: the gamma/pole factor is positive.

  G(s) = 1/(s-1) - (1/2) log π + (1/2) ψ(s/2 + 1),  Re G(s) > 0  for 0 < σ < 1/2, |t| ≥ 8.

Route: ψ(w) = ψ(w+6) - Σ_{k<6} (w+k)⁻¹ (Arda `digamma_eq_shift_sub`), then
|ψ(w+6) - log(w+6)| ≤ 1/(Re(w+6) - 1) ≤ 1/6 (Arda `norm_digamma_sub_log_le`), explicit rational bounds
on the six terms Re (w+k)⁻¹, and log(|w+6|/π) > 0.9 from |w+6|^2 ≥ 65 and π < 3.15.
-/
import Mathlib
import SpeiserLean.Vendor.ArdaDlvpTheta
import SpeiserLean.Pair

open Complex

namespace SpeiserLean

/-- One term of the shifted digamma sum: `a/(a^2+v^2) ≤ c` from a polynomial certificate at `v^2 = 16`. -/
theorem term_le (a v c : ℝ) (ha : 0 < a) (hv : 16 ≤ v ^ 2) (h : a ≤ c * (a ^ 2 + 16)) :
    a / (a ^ 2 + v ^ 2) ≤ c := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem re_inv_add_nat (w : ℂ) (k : ℕ) :
    ((w + k)⁻¹).re = (w.re + k) / ((w.re + k) ^ 2 + w.im ^ 2) := by
  rw [inv_re, normSq_apply]
  simp
  ring_nf

/-- The six-term sum is at most `0.665`. -/
theorem shift_sum_re_le (w : ℂ) (hu1 : 1 < w.re) (hu2 : w.re < 5 / 4) (hv : 16 ≤ w.im ^ 2) :
    (∑ k ∈ Finset.range 6, (w + k)⁻¹).re ≤ 0.665 := by
  rw [Complex.re_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, re_inv_add_nat]
  set u := w.re
  set v := w.im
  push_cast
  have hp : 0 < (u - 1) * (5 / 4 - u) := mul_pos (by linarith) (by linarith)
  have t0 : (u + 0) / ((u + 0) ^ 2 + v ^ 2) ≤ 0.072 :=
    term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  have t1 : (u + 1) / ((u + 1) ^ 2 + v ^ 2) ≤ 0.107 :=
    term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  have t2 : (u + 2) / ((u + 2) ^ 2 + v ^ 2) ≤ 0.123 :=
    term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  have t3 : (u + 3) / ((u + 3) ^ 2 + v ^ 2) ≤ 0.125 :=
    term_le _ _ _ (by linarith) hv (by nlinarith [sq_nonneg (u + 3 - 4)])
  have t4 : (u + 4) / ((u + 4) ^ 2 + v ^ 2) ≤ 0.122 :=
    term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  have t5 : (u + 5) / ((u + 5) ^ 2 + v ^ 2) ≤ 0.116 :=
    term_le _ _ _ (by linarith) hv (by nlinarith [hp])
  norm_num at t0 t1 t2 t3 t4 t5 ⊢
  linarith

/-- Lower bound for `Re ψ(w)` on the relevant region. -/
theorem re_digamma_ge (w : ℂ) (hu1 : 1 < w.re) (hu2 : w.re < 5 / 4) (hv : 16 ≤ w.im ^ 2) :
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
  have hS := shift_sum_re_le w hu1 hu2 hv
  rw [hshift, Complex.sub_re]
  linarith

/-- `Re (1/(s-1)) ≥ -1/64` for `0 < σ < 1/2`, `|t| ≥ 8`. -/
theorem re_pole_ge (s : ℂ) (h0 : 0 < s.re) (_h1 : s.re < 1 / 2) (ht : 64 ≤ s.im ^ 2) :
    -(1 / 64) ≤ (1 / (s - 1)).re := by
  rw [re_one_div]
  have e1 : (s - 1).re = s.re - 1 := by simp
  have e2 : (s - 1).im = s.im := by simp
  rw [e1, e2, le_div_iff₀ (by positivity)]
  nlinarith

/-- `log (‖z‖/π) > 0.9` when `‖z‖^2 ≥ 65`. -/
theorem log_norm_sub_log_pi (z : ℂ) (hz : 65 ≤ ‖z‖ ^ 2) :
    0.9 < Real.log ‖z‖ - Real.log Real.pi := by
  have hn : (8.06 : ℝ) ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  set y := ‖z‖ / Real.pi with hy
  have hy1 : (2.55 : ℝ) < y := by
    rw [hy, lt_div_iff₀ hpi0]; nlinarith
  have hy0 : 0 < y := by linarith
  rw [← Real.log_div (by linarith) hpi0.ne', ← hy]
  have hsplit : Real.log y = Real.log 2 + Real.log (y / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
  have hl2 := Real.log_two_gt_d9
  have hl := Real.one_sub_inv_le_log_of_pos (x := y / 2) (by positivity)
  have hinv : (y / 2)⁻¹ < 0.79 := by
    rw [inv_div, div_lt_iff₀ hy0]; norm_num at hy1 ⊢; linarith
  rw [hsplit]
  have hinv2 : (y / 2)⁻¹ < 79 / 100 := by norm_num at hinv ⊢; linarith [hinv, show (y / 2)⁻¹ = 2 / y by rw [inv_div]]
  norm_num at hl2 ⊢
  linarith

/-- **Step 4.** `Re G(s) > 0` for `0 < σ < 1/2`, `|t| ≥ 8`. -/
theorem re_gammaFactor_pos (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1 / 2) (ht : 8 ≤ |s.im|) :
    0 < (1 / (s - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
      (1 / 2 : ℂ) * digamma (s / 2 + 1)).re := by
  have ht2 : 64 ≤ s.im ^ 2 := by nlinarith [sq_abs s.im, abs_nonneg s.im]
  set w := s / 2 + 1 with hw
  have hwre : w.re = s.re / 2 + 1 := by simp [hw]
  have hwim : w.im = s.im / 2 := by simp [hw]
  have hv : 16 ≤ w.im ^ 2 := by rw [hwim]; nlinarith
  have hψ := re_digamma_ge w (by rw [hwre]; linarith) (by rw [hwre]; linarith) hv
  have hn : 65 ≤ ‖w + 6‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, hwre, hwim]
    norm_num
    nlinarith
  have hlog := log_norm_sub_log_pi (w + 6) hn
  have hpole := re_pole_ge s h0 h1 ht2
  have hre : (1 / (s - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
      (1 / 2 : ℂ) * digamma w).re =
      (1 / (s - 1)).re - 1 / 2 * Real.log Real.pi + 1 / 2 * (digamma w).re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  rw [hre]
  norm_num at hψ hlog
  linarith

end SpeiserLean
