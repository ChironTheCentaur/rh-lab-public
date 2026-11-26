import LeanClassics.OmegaVariance

/-!
# `ω(n)` is usually close to `log log N`

`card_omega_far_le`: there is a constant `C` such that for every natural `N ≥ 3` and every real
`t > 0`, `#{1 ≤ n ≤ N : |ω(n) − log log N| ≥ t} ≤ C N (1 + log log N) / t²`, where `ω(n)` is the
number of distinct prime factors (Mathlib's `ArithmeticFunction.cardDistinctFactors`).

`card_omega_far_div_le`: with `t = ε (1 + log log N)`, the proportion of `n ≤ N` with
`|ω(n) − log log N| ≥ ε (1 + log log N)` is at most `C / (ε² (1 + log log N))`, which tends to `0`.
Only these finite-`N` bounds are stated here.

Proof. Each such `n` contributes at least `t²` to `∑_{n ≤ N} (ω(n) − log log N)²`, which is at most
`C N (1 + log log N)` (`OmegaVariance.sum_omega_sub_sq_le`).
-/

open Real Finset

noncomputable section

namespace LeanClassics.OmegaNormalOrder

theorem card_omega_far_le : ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N → ∀ t : ℝ, 0 < t →
    ((#{n ∈ Ioc 0 N | t ≤ |(ArithmeticFunction.cardDistinctFactors n : ℝ) -
        Real.log (Real.log N)|} : ℕ) : ℝ) ≤ C * N * (1 + Real.log (Real.log N)) / t ^ 2 := by
  obtain ⟨C, hC⟩ := LeanClassics.OmegaVariance.sum_omega_sub_sq_le
  refine ⟨C, fun N hN t ht => ?_⟩
  set L := Real.log (Real.log N)
  set A := {n ∈ Ioc 0 N | t ≤ |(ArithmeticFunction.cardDistinctFactors n : ℝ) - L|}
  rw [le_div_iff₀ (by positivity)]
  calc ((#A : ℕ) : ℝ) * t ^ 2 = ∑ n ∈ A, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ A, ((ArithmeticFunction.cardDistinctFactors n : ℝ) - L) ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        have h := (mem_filter.mp hn).2
        rw [← sq_abs ((ArithmeticFunction.cardDistinctFactors n : ℝ) - L)]
        exact pow_le_pow_left₀ ht.le h 2
    _ ≤ ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.cardDistinctFactors n : ℝ) - L) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ C * N * (1 + L) := hC N hN

theorem card_omega_far_div_le : ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N → ∀ ε : ℝ, 0 < ε →
    ((#{n ∈ Ioc 0 N | ε * (1 + Real.log (Real.log N)) ≤
        |(ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log N)|} : ℕ) : ℝ) / N ≤
      C / (ε ^ 2 * (1 + Real.log (Real.log N))) := by
  obtain ⟨C, hC⟩ := card_omega_far_le
  refine ⟨C, fun N hN ε hε => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlN1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hlN1
  have hL1 : 0 < 1 + Real.log (Real.log N) := by linarith
  have h := hC N hN (ε * (1 + Real.log (Real.log N))) (by positivity)
  rw [div_le_iff₀ hN0]
  refine h.trans (le_of_eq ?_)
  field_simp

end LeanClassics.OmegaNormalOrder
