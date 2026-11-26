import LeanClassics.PartialLiZeta
import LeanClassics.PartialLiNumericSharp

/-!
Partial Li at T = 3·10¹² with the sharpened numeric step (`PartialLiNumericSharp`): n* = 5.067·10²⁶.
-/

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

/-- **Partial Li at T = 3·10¹², sharpened numeric step.** RH up to 3·10¹² and the explicit zero count `hN` give
λ_n > 0 for every 1 ≤ n ≤ 5.067·10²⁶ (= 2T²·28.15, about 1.96·T² log T). -/
theorem liCoeff_pos_of_RH_3e12_sharp
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2)
    (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 5067 * 10 ^ 23) : 0 < liCoeff n := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hY : Real.exp 1 ≤ Ysh := by
    have := Real.exp_one_lt_d9
    unfold Ysh; norm_num at this ⊢; linarith
  have hYn : (nstarSh : ℝ) * Ysh / (Ysh ^ 2 - 1 / 4) ≤ Real.pi := by
    have hY2 : (10 : ℝ) ^ 52 ≤ Ysh ^ 2 := by
      have h : (10 : ℝ) ^ 26 ≤ Ysh := by unfold Ysh; norm_num
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ Ysh ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have hden : 0 < Ysh ^ 2 - 1 / 4 := by nlinarith
    have hn : (nstarSh : ℝ) = 3.14159 * Ysh := by unfold nstarSh Ysh; push_cast; ring
    rw [div_le_iff₀ hden, hn]
    nlinarith
  have hT : 2 * Real.pi ≤ Tpl := by unfold Tpl; linarith
  exact liCoeff_pos_of_RH_upTo hY hYn hT (by simpa [Tpl] using hRH) hN crit_sh hn1
    (by unfold nstarSh; exact hn)

end LeanClassics.PartialLi
