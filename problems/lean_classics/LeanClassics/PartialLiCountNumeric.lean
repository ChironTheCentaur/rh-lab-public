import LeanClassics.PartialLiGen
import LeanClassics.PartialLiCount
import LeanClassics.PartialLiSharpNumeric

/-!
# Partial Li at T = 3·10¹² from RH(3·10¹²) alone

`liCoeff_pos_of_RH_3e12_count`: if every nontrivial zero with |Im ρ| ≤ 3·10¹² is on the critical line
(Platt–Trudgian 2021), then λ_n > 0 for every 1 ≤ n ≤ 6.85·10²⁶. This is `liCoeff_pos_of_RH_3e12_L5` with its
count hypothesis `hN` (Hasanalizade–Shen–Wong) replaced by the proved explicit count
`PartialLiCount.zcount_sub_le` (error `E = 110 log t + 1`), through `PartialLiGen.liCoeff_pos_of_RH_upTo_gen`.

Numerics, reusing rung L5's: with `k = 2(110 − 2/5)/T`, `ufG 110 t ≤ (1 + k)·uf t` for `t ≥ T` (as `uf t ≥ 1`),
so the loss integral is at most `(1 + k)·BL5` (`integral_le_BL5_count`); the criterion `crit_count` is
`crit_L5` with `4E(T)` and `S2G 110 1 Y` in place of `4Ef(T)` and `S2two Y`. The cruder error moves both sides
by less than 10⁻⁸ relative.
-/

open Real MeasureTheory intervalIntegral Set

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

lemma five_le_log_Tpl : (5 : ℝ) ≤ Real.log Tpl := by
  rw [Real.le_log_iff_exp_le (by unfold Tpl; norm_num)]
  have := exp_le_split 5 10 (f := 0) (by norm_num) (by norm_num)
  refine (this.trans_eq' (by norm_num)).trans ?_
  unfold Tpl; norm_num

lemma one_le_uf {t : ℝ} (ht : Tpl ≤ t) : 1 ≤ uf t := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hT0 : (0 : ℝ) < Tpl := by unfold Tpl; norm_num
  have ht0 : 0 < t := by linarith
  have hl : Real.log Tpl ≤ Real.log t := Real.log_le_log hT0 ht
  have h5 := five_le_log_Tpl
  have h2 := log_two_pi_le_sharp
  have h1 : 1 ≤ (Real.log t - Real.log (2 * π)) / π := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h3 : 0 ≤ 2 / 5 / t := by positivity
  unfold uf
  have e : 2 * ((Real.log t - Real.log (2 * π)) / (2 * π)) = (Real.log t - Real.log (2 * π)) / π := by
    field_simp
  linarith

/-- k = 2(110 − 2/5)/T. -/
def kCount : ℝ := 2 * (110 - 2 / 5) / Tpl

theorem integral_le_BL5_count (R : ℝ) (hR : 15 / 10 * Tpl ≤ R) :
    ∫ t in Tpl..R, phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * ufG 110 t ≤ (1 + kCount) * BL5 := by
  have hpi := Real.pi_pos
  have hT0 : (0 : ℝ) < Tpl := by unfold Tpl; norm_num
  have hTR : Tpl ≤ R := by linarith
  have hk0 : 0 ≤ kCount := by unfold kCount; positivity
  have hpt : ∀ t ∈ Icc Tpl R, phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * ufG 110 t ≤
      (1 + kCount) * (phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * uf t) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hu := one_le_uf ht.1
    have hinv : t⁻¹ ≤ Tpl⁻¹ := inv_anti₀ hT0 ht.1
    have hg : ufG 110 t ≤ (1 + kCount) * uf t := by
      rw [ufG_eq]
      have : 2 * (110 - 2 / 5) * t⁻¹ ≤ kCount * uf t := by
        calc 2 * (110 - 2 / 5) * t⁻¹ ≤ 2 * (110 - 2 / 5) * Tpl⁻¹ := by gcongr
          _ = kCount * 1 := by unfold kCount; ring
          _ ≤ kCount * uf t := by gcongr
      linarith
    have hp := phi_nonneg ((nstarL5 : ℝ) / (2 * t ^ 2))
    calc phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * ufG 110 t
        ≤ phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * ((1 + kCount) * uf t) := by gcongr
      _ = (1 + kCount) * (phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * uf t) := by ring
  have hint1 : IntervalIntegrable (fun t => phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * ufG 110 t) volume Tpl R :=
    ((continuousOn_Gphi _ hT0).mul (continuousOn_ufG 110 hT0)).intervalIntegrable_of_Icc hTR
  have hint2 : IntervalIntegrable (fun t => (1 + kCount) * (phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * uf t))
      volume Tpl R := (ii_Gu hT0 hTR).const_mul _
  refine (integral_mono_on hTR hint1 hint2 hpt).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_le_BL5 R hR) (by linarith)

/-- The criterion at T = 3·10¹², N = 685·10²⁴, with the proved count's error. -/
theorem crit_count : phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) * (4 * EG 110 1 Tpl) + (1 + kCount) * BL5 <
    (nstarL5 : ℝ) ^ 2 * (4 / π ^ 2 * (YL5 ^ 2 / (1 + YL5 ^ 2)) * S2G 110 1 YL5) := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hY : (10 : ℝ) ^ 26 ≤ YL5 := by unfold YL5; norm_num
  have hlT := log_Tpl_le_sharp
  have hl1 := log_two_pi_ge_sharp
  have hl2 := log_two_pi_le_sharp
  have hlY := le_log_YL5
  have hlY' := log_YL5_le
  have hX : 0 ≤ (nstarL5 : ℝ) / (2 * Tpl ^ 2) := by unfold nstarL5 Tpl; norm_num
  have hphi : phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) ≤
      2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 :=
    (phi_le_exp hX).trans (exp_cell0.trans_eq' (by unfold Tpl; norm_num))
  have hE : EG 110 1 Tpl ≤ 110 * 28.74 + 1 := by unfold EG; linarith
  have hE0 : 0 ≤ EG 110 1 Tpl := by
    unfold EG; have : 0 ≤ Real.log Tpl := Real.log_nonneg (by unfold Tpl; norm_num)
    linarith
  have hL : phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) * (4 * EG 110 1 Tpl) ≤
      2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (110 * 28.74 + 1)) := by
    have : 0 ≤ phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) := phi_nonneg _
    gcongr
  have hYp : 0 < YL5 := by linarith [show (0 : ℝ) < 10 ^ 26 by norm_num]
  have hS2 : (60.6 - 1.84 + 1) / (3.141593 * YL5) - (4 * 110 * 100 + 4 * 1 + 110) / YL5 ^ 2 ≤
      S2G 110 1 YL5 := by
    unfold S2G
    have h1 : (60.6 - 1.84 + 1) / (3.141593 * YL5) ≤ (Real.log YL5 - Real.log (2 * π) + 1) / (π * YL5) := by
      gcongr
      linarith
    have h2 : (4 * 110 * Real.log YL5 + 4 * 1 + 110) / YL5 ^ 2 ≤ (4 * 110 * 100 + 4 * 1 + 110) / YL5 ^ 2 := by
      gcongr
    linarith
  have hfrac : (10 : ℝ) ^ 52 / (1 + 10 ^ 52) ≤ YL5 ^ 2 / (1 + YL5 ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (10 : ℝ) ^ 52 ≤ YL5 ^ 2 := by
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ YL5 ^ 2 := pow_le_pow_left₀ (by positivity) hY 2
    nlinarith
  have hpos2 : 0 ≤ (60.6 - 1.84 + 1) / (3.141593 * YL5) - (4 * 110 * 100 + 4 * 1 + 110) / YL5 ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hR : (nstarL5 : ℝ) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) *
      ((60.6 - 1.84 + 1) / (3.141593 * YL5) - (4 * 110 * 100 + 4 * 1 + 110) / YL5 ^ 2)) ≤
      (nstarL5 : ℝ) ^ 2 * (4 / π ^ 2 * (YL5 ^ 2 / (1 + YL5 ^ 2)) * S2G 110 1 YL5) := by
    gcongr
  refine lt_of_le_of_lt (add_le_add hL le_rfl) (lt_of_lt_of_le ?_ hR)
  unfold BL5 kCount nstarL5 Tpl YL5
  norm_num

/-- **Partial Li at T = 3·10¹² from RH(3·10¹²) alone.** If every nontrivial zero with |Im ρ| ≤ 3·10¹² is on the
critical line (Platt–Trudgian 2021), then λ_n > 0 for every 1 ≤ n ≤ 6.85·10²⁶ (about 2.65·T² log T). The zero count
is proved (`zcount_sub_le`), not assumed. -/
theorem liCoeff_pos_of_RH_3e12_count
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 685 * 10 ^ 24) : 0 < liCoeff n := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hY : Real.exp 1 ≤ YL5 := by
    have := Real.exp_one_lt_d9
    unfold YL5; norm_num at this ⊢; linarith
  have hYn : (nstarL5 : ℝ) * YL5 / (YL5 ^ 2 - 1 / 4) ≤ Real.pi := by
    have hY2 : (10 : ℝ) ^ 52 ≤ YL5 ^ 2 := by
      have h : (10 : ℝ) ^ 26 ≤ YL5 := by unfold YL5; norm_num
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ YL5 ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have hden : 0 < YL5 ^ 2 - 1 / 4 := by nlinarith
    have hn : (nstarL5 : ℝ) = 3.14159 * YL5 := by unfold nstarL5 YL5; push_cast; ring
    rw [div_le_iff₀ hden, hn]
    nlinarith
  have hT : 2 * Real.pi ≤ Tpl := by unfold Tpl; linarith
  have hTY : Tpl ≤ YL5 := by unfold Tpl YL5; norm_num
  have hTc : Tpl ≤ 15 / 10 * Tpl := by unfold Tpl; norm_num
  have hT4 : (4 : ℝ) ≤ Tpl := by unfold Tpl; norm_num
  exact liCoeff_pos_of_RH_upTo_gen (N := nstarL5) 110 1 (by unfold nstarL5; norm_num) hY hYn hT hTY hTc
    (by simpa [Tpl] using hRH)
    (fun t₁ t₂ h1 h12 => zcount_sub_le (hT4.trans h1) h12)
    integral_le_BL5_count crit_count hn1 (by unfold nstarL5; exact hn)

end LeanClassics.PartialLi
