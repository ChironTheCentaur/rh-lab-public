import LeanClassics.PsiBandSplit
-- Planted control for PsiBandSplit (rung B1). Must fail exactly at the marked lines, nowhere else.
open Complex Set
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
noncomputable section
namespace LeanClassics.PsiBandSplit
namespace Plant
open LeanClassics.RvM LeanClassics.PsiHighTail
/-- PLANT: `bandB1` with the count-error terms (the 110 log t of Ncount_sub_F) dropped. -/
def bandB1_noerr (T : ℝ) (n : ℕ) : ℝ :=
  n * ell1 T / (2 * Real.pi) + Real.log 2 / (2 * Real.pi) * ((n : ℝ) ^ 2 / 2)
-- ok1: the real lemma is accepted.
example {T : ℝ} (hT : 12 ≤ T) (n : ℕ) : W w1 T (Uj T n) ≤ bandB1 T n := W1_le hT n
theorem W1_le_noerr {T : ℝ} (hT : 12 ≤ T) (n : ℕ) : W w1 T (Uj T n) ≤ bandB1_noerr T n := by
  have hT0 : 0 < T := by linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell := ell1_nonneg hT
  have hsum : W w1 T (Uj T n) ≤ ∑ j ∈ Finset.range n,
      ((ell1 T / (2 * Real.pi) + Real.log 2 / (2 * Real.pi) * j)
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T + 220 * Real.log 2 / T * j) * (1 / 2 : ℝ) ^ j) := by
    induction n with
    | zero =>
      rw [Uj_zero, Finset.sum_range_zero]
      unfold W
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      exact absurd hρ.2.2 (not_le.mpr hρ.2.1)
    | succ n ih =>
      rw [W_add w1 (b := Uj T n) (le_Uj hT0.le n) (by rw [Uj_succ]; linarith [Uj_pos hT0 n]),
        Finset.sum_range_succ]
      have := W1_window (by linarith : (4 : ℝ) ≤ T) n
      linarith
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib]
  have g1 := sum_lin_le (A := ell1 T / (2 * Real.pi)) (B := Real.log 2 / (2 * Real.pi))
    (by positivity) n
  have g2 := sum_geom_le (r := 1 / 2) (by norm_num) (by norm_num)
    (A := (220 * Real.log T + 110 * Real.log 2 + 2) / T) (B := 220 * Real.log 2 / T)
    (by positivity) (by positivity) n
  have e : bandB1_noerr T n = (n * (ell1 T / (2 * Real.pi)) + Real.log 2 / (2 * Real.pi) * ((n : ℝ) ^ 2 / 2))
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T * (1 - 1 / 2)⁻¹
        + 220 * Real.log 2 / T * ((1 / 2) / (1 - 1 / 2) ^ 2)) := by
    unfold bandB1_noerr
    norm_num
    ring
  rw [e]
  exact add_le_add g1 g2

end Plant
end LeanClassics.PsiBandSplit
