import Mathlib

/-!
# `σ(n)/n` is unbounded

`exists_sigma_one_gt`: for every real `C` there is a natural `n ≥ 1` with `σ(n) > C n`, where
`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`.

`harmonic_le_sigma_one_factorial_div`: `H(k) ≤ σ(k!)/k!` for every `k`, with `H` Mathlib's
`harmonic`.

Proof. `σ(n)/n = ∑_{d ∣ n} 1/d` (`sigma_one_div_eq`, from Mathlib's `Nat.sum_div_divisors`), and
every `d ≤ k` divides `k!`, so `σ(k!)/k! ≥ H(k) ≥ log(k + 1)` (Mathlib's
`log_add_one_le_harmonic`), which exceeds any `C` for large `k`.
-/

open Finset

noncomputable section

namespace LeanClassics.AbundancyUnbounded

/-- `σ(n)/n = ∑_{d ∣ n} 1/d` for `n ≠ 0`. -/
lemma sigma_one_div_eq {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 1 n : ℝ) / n = ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
  field_simp

/-- `H(k) ≤ σ(k!)/k!`. -/
theorem harmonic_le_sigma_one_factorial_div (k : ℕ) :
    (harmonic k : ℝ) ≤ (ArithmeticFunction.sigma 1 k.factorial : ℝ) / k.factorial := by
  rw [sigma_one_div_eq (Nat.factorial_ne_zero k), harmonic_eq_sum_Icc]
  push_cast
  simp only [← one_div]
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => by positivity
  obtain ⟨hd1, hdk⟩ := mem_Icc.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hd1 hdk, Nat.factorial_ne_zero k⟩

/-- For every `C` there is `n ≥ 1` with `σ(n) > C n`. -/
theorem exists_sigma_one_gt (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ C * n < (ArithmeticFunction.sigma 1 n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp C)
  refine ⟨k.factorial, Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k), ?_⟩
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 := harmonic_le_sigma_one_factorial_div k
  have h2 := log_add_one_le_harmonic k
  have h3 : C < Real.log ((k : ℝ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  have h4 : C < (ArithmeticFunction.sigma 1 k.factorial : ℝ) / k.factorial := by
    push_cast at h2
    linarith
  rwa [lt_div_iff₀ hf] at h4

end LeanClassics.AbundancyUnbounded
