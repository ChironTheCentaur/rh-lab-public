/-
**A sharp Γ-bracket bound** (explicit-PNT E3b S4a').

`Zeta23.EF.gammaBracket r = Re ψ(1/4 + ir/2) − log π` (ψ the digamma function). `PsiExplicit.gammaBracket_le`
bounds it by `13 log(2 + |r|)`. Here

    |gammaBracket r| ≤ log(2 + |r|) + 19/4      (`gammaBracket_le_sharp`),

from the shift `ψ(s) = ψ(s + 16) − ∑_{k<16} 1/(s + k)` and the vendored Stirling step
`ZeroFreeBridge.norm_digamma_sub_log_le` (`‖ψ(w) − log w‖ ≤ 1/(Re w − 1)` on `Re w ≥ 2`), with
`Re (s + k)⁻¹ ∈ [0, 1/(k + 1/4)]`, `log π ≤ π/e` and `log 2 > 0.6931471803`.

The constant is close to the truth: at `r = 0`, `|gammaBracket 0| − log 2 = −ψ(1/4) + log π − log 2 ≈ 4.679`
(mpmath), against `19/4 = 4.75` here. The lower side is the binding one; its slack is about `0.01`.
-/
import LeanClassics.ArdaDigamma
import LeanClassics.PsiExplicit

open Complex

noncomputable section

namespace LeanClassics.PsiDigammaSharp

/-- `Re z⁻¹ ≤ 1/Re z` and `0 ≤ Re z⁻¹` when `0 < Re z`. -/
lemma inv_re_bounds {z : ℂ} (hz : 0 < z.re) : 0 ≤ (z⁻¹).re ∧ (z⁻¹).re ≤ 1 / z.re := by
  rw [Complex.inv_re]
  have hn : z.re * z.re ≤ Complex.normSq z := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg z.im]
  have hn0 : 0 < Complex.normSq z := lt_of_lt_of_le (mul_pos hz hz) hn
  refine ⟨div_nonneg hz.le hn0.le, ?_⟩
  rw [div_le_div_iff₀ hn0 hz]; nlinarith

/-- `log π ≤ π/e < 1.1558`. -/
lemma log_pi_le : Real.log Real.pi ≤ 11558 / 10000 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hq : 0 < Real.pi / Real.exp 1 := div_pos Real.pi_pos he0
  have h1 := Real.log_le_sub_one_of_pos hq
  rw [Real.log_div Real.pi_pos.ne' he0.ne', Real.log_exp] at h1
  have h2 : Real.pi / Real.exp 1 ≤ 11558 / 10000 := by
    rw [div_le_iff₀ he0]; nlinarith
  linarith

lemma log_pi_ge : 1 ≤ Real.log Real.pi := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Real.pi_gt_three])

/-- `∑_{k<16} 1/(k + 1/4) ≤ 6.98447`. -/
lemma sum_inv_le : (∑ k ∈ Finset.range 16, (1 : ℝ) / ((k : ℝ) + 1 / 4)) ≤ 698447 / 100000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- **The sharp Γ-bracket bound**: `|Re ψ(1/4 + ir/2) − log π| ≤ log(2 + |r|) + 19/4`. -/
theorem gammaBracket_le_sharp (r : ℝ) :
    |Zeta23.EF.gammaBracket r| ≤ 1 * Real.log (2 + |r|) + 19 / 4 := by
  set s : ℂ := 1 / 4 + I * r / 2 with hs
  have hsre : s.re = 1 / 4 := by simp [hs]
  have hsim : s.im = r / 2 := by simp [hs]
  have hs0 : 0 < s.re := by rw [hsre]; norm_num
  have hshift := ZeroFreeBridge.digamma_eq_shift_sub hs0 16
  set w : ℂ := s + (16 : ℕ) with hw
  have hwre : w.re = 65 / 4 := by simp [hw, hsre]; norm_num
  have hwim : w.im = r / 2 := by simp [hw, hsim]
  have hstir := ZeroFreeBridge.norm_digamma_sub_log_le (s := w) (by rw [hwre]; norm_num)
  rw [hwre] at hstir
  set L := Real.log (2 + |r|) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg r])
  have hl2 := Real.log_two_gt_d9
  -- `log ‖w‖` from both sides
  have hwge : (16 : ℝ) ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w; rw [hwre, abs_of_pos (by norm_num)] at this; linarith
  have hwle : ‖w‖ ≤ 16 * (2 + |r|) := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [hwre, hwim, abs_of_pos (by norm_num : (0 : ℝ) < 65 / 4), abs_div, abs_two] at h
    nlinarith [abs_nonneg r]
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hlogw_lo : 4 * Real.log 2 ≤ Real.log ‖w‖ := by
    rw [← h16]; exact Real.log_le_log (by norm_num) hwge
  have hlogw_hi : Real.log ‖w‖ ≤ 4 * Real.log 2 + L := by
    have := Real.log_le_log (by linarith) hwle
    rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg r]), h16] at this; exact this
  have hlogre : (Complex.log w).re = Real.log ‖w‖ := Complex.log_re w
  have hψw : |(Complex.digamma w).re - Real.log ‖w‖| ≤ 4 / 61 := by
    have h1 : |(Complex.digamma w - Complex.log w).re| ≤ 4 / 61 :=
      (Complex.abs_re_le_norm _).trans (hstir.trans (by norm_num))
    rwa [Complex.sub_re, hlogre] at h1
  -- the sixteen reciprocals
  have hterm : ∀ k ∈ Finset.range 16,
      0 ≤ ((s + (k : ℂ))⁻¹).re ∧ ((s + (k : ℂ))⁻¹).re ≤ 1 / ((k : ℝ) + 1 / 4) := fun k _ => by
    have hre : (s + (k : ℂ)).re = (k : ℝ) + 1 / 4 := by simp [hsre]; ring
    have h := inv_re_bounds (z := s + (k : ℂ)) (by rw [hre]; positivity)
    rwa [hre] at h
  have hsum_re : (∑ k ∈ Finset.range 16, (s + (k : ℂ))⁻¹).re
      = ∑ k ∈ Finset.range 16, ((s + (k : ℂ))⁻¹).re := Complex.re_sum _ _
  have hS0 : 0 ≤ ∑ k ∈ Finset.range 16, ((s + (k : ℂ))⁻¹).re :=
    Finset.sum_nonneg fun k hk => (hterm k hk).1
  have hS1 : ∑ k ∈ Finset.range 16, ((s + (k : ℂ))⁻¹).re ≤ 698447 / 100000 :=
    (Finset.sum_le_sum fun k hk => (hterm k hk).2).trans sum_inv_le
  have hψs : (Complex.digamma s).re
      = (Complex.digamma w).re - ∑ k ∈ Finset.range 16, ((s + (k : ℂ))⁻¹).re := by
    rw [hshift, Complex.sub_re, hsum_re]
  have hpi1 := log_pi_le
  have hpi0 := log_pi_ge
  unfold Zeta23.EF.gammaBracket
  rw [← hs, hψs]
  rw [abs_le] at hψw ⊢
  constructor <;> nlinarith [hψw.1, hψw.2, Real.log_two_lt_d9]

/-- The sharp bound is below the repository's `13 log(2 + |r|)` for every `r` (as `log(2 + |r|) ≥ log 2 > 19/48`). -/
lemma sharp_le_Cd (r : ℝ) : 1 * Real.log (2 + |r|) + 19 / 4 ≤ 13 * Real.log (2 + |r|) := by
  have hL2 : Real.log 2 ≤ Real.log (2 + |r|) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg r])
  linarith [Real.log_two_gt_d9]

end LeanClassics.PsiDigammaSharp
