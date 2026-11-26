import LeanClassics.PsiSchoenfeldBand
-- Planted control for PsiSchoenfeldBand (banded θ rung B2). Must fail exactly at the PLANT lines, nowhere else.
open Real
noncomputable section
namespace LeanClassics.PsiSchoenfeldBand
namespace Plant
open LeanClassics.PsiHighTail (Uj tailB)
set_option leancert.trust "kernel"

-- ok1: the corollary is accepted.
example {x : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable)
    (hx : Real.exp 72 ≤ x) : |Chebyshev.psi x - x| ≤ 1 / 100 * x ^ QuasiRH.bLiu * Real.log x ^ 2 :=
  psi_schoenfeld_band_liu H hT hC hx

-- ok2: the band bound is accepted.
example {l : ℝ} {n : ℕ} (hl : 72 ≤ l) (hn : (n : ℝ) ≤ 2 / 11 * l - 12) :
    PsiBandSplit.bandB1 12800 n ≤ Real.log 2 / (121 * Real.pi) * l ^ 2 := bandB1_le hl hn

/-- PLANT A: the tail factor below `1/π` (false for large `T`: `tailB T ~ log T/(π T)`); same proof script. -/
theorem tailB_le_plant {T : ℝ} (hT : 12800 ≤ T) : tailB T ≤ 30 / 100 * (Real.log T / T) := by
  have hT0 : 0 < T := by linarith
  have hL := log_ge_nine hT
  set L := Real.log T with hLdef
  have he := ell1_add_log2_le hT0
  have hp := Real.pi_pos
  obtain ⟨hp1, _⟩ := pi_bounds
  obtain ⟨_, h22⟩ := log_two_bounds
  have hLT : 0 ≤ L / T := by positivity
  have t1 : (Zeta23.ell1 T + Real.log 2) / (Real.pi * T) ≤ 3184 / 10000 * (L / T) := by
    rw [div_le_iff₀ (by positivity)]
    have : 3184 / 10000 * (L / T) * (Real.pi * T) = 3184 / 10000 * Real.pi * L := by field_simp
    rw [this]; nlinarith
  have t2 : (4 / 3 * (220 * L + 110 * Real.log 2 + 2) + 880 / 9 * Real.log 2) / T ^ 2
      ≤ 316 / 10000 * (L / T) := by
    rw [div_le_iff₀ (by positivity)]
    have : 316 / 10000 * (L / T) * T ^ 2 = 316 / 10000 * L * T := by field_simp
    rw [this]; nlinarith
  unfold tailB
  linarith

/-- PLANT B: the band constant `log 2/(130 π)` below the schedule's `log 2/(121 π)` (false for large `ℓ`). -/
theorem bandB1_le_plant {l : ℝ} {n : ℕ} (hl : 72 ≤ l) (hn : (n : ℝ) ≤ 2 / 11 * l - 12) :
    PsiBandSplit.bandB1 12800 n ≤ Real.log 2 / (130 * Real.pi) * l ^ 2 := by
  have h := bandB1_le hl hn
  have hp := Real.pi_pos
  have : Real.log 2 / (121 * Real.pi) * l ^ 2 ≤ Real.log 2 / (130 * Real.pi) * l ^ 2 := by
    gcongr
  linarith

/-- PLANT C: the slow schedule `n = ⌈ℓ/8 − 13⌉₊` does not reach `(25/16) e^{βℓ}` (`(1/8) log 2 < β`). -/
theorem U_ge_plant {l : ℝ} (hl : 72 ≤ l) :
    25 / 16 * Real.exp ((1 - QuasiRH.bLiu) * l) ≤ Uj 12800 ⌈l / 8 - 13⌉₊ := by
  obtain ⟨hb1, hb2⟩ := bLiu_bounds
  obtain ⟨h21, h22⟩ := log_two_bounds
  have hn1 : l / 8 - 13 ≤ (⌈l / 8 - 13⌉₊ : ℝ) := Nat.le_ceil _
  have e1 : (2 : ℝ) ^ ⌈l / 8 - 13⌉₊ = Real.exp (⌈l / 8 - 13⌉₊ * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  unfold Uj
  rw [e1]
  have : (1 - QuasiRH.bLiu) * l - 13 * Real.log 2 ≤ ⌈l / 8 - 13⌉₊ * Real.log 2 := by nlinarith
  have h8 : Real.exp (13 * Real.log 2) = 8192 := by
    rw [show (13 : ℝ) * Real.log 2 = ((13 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]; norm_num
  have := Real.exp_le_exp.mpr this
  rw [Real.exp_sub, h8] at this
  linarith

end Plant
end LeanClassics.PsiSchoenfeldBand
