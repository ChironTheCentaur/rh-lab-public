import LeanClassics.AbundancyUnbounded

/-!
# `σ(n)/n` grows along divisibility

`sigma_one_div_le_of_dvd`: if `d ∣ n` and `n ≠ 0`, then `σ(d)/d ≤ σ(n)/n`, where
`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`.

`sigma_one_div_lt_of_dvd`: if moreover `d < n`, the inequality is strict.

`two_mul_lt_sigma_one_of_perfect`: if `σ(n) = 2n` with `n ≠ 0`, then every proper multiple
`kn` (`k ≥ 2`) has `σ(kn) > 2kn`.

Proof. `σ(n)/n = ∑_{e ∣ n} 1/e` (`AbundancyUnbounded.sigma_one_div_eq`), and the divisors of `d`
are divisors of `n`; when `d < n`, the divisor `n` of `n` is missing from the divisors of `d`.
-/

open Finset

noncomputable section

namespace LeanClassics.AbundancyMono

open LeanClassics.AbundancyUnbounded (sigma_one_div_eq)

/-- `d ∣ n`, `n ≠ 0` ⇒ `σ(d)/d ≤ σ(n)/n`. -/
theorem sigma_one_div_le_of_dvd {d n : ℕ} (hdn : d ∣ n) (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 1 d : ℝ) / d ≤ (ArithmeticFunction.sigma 1 n : ℝ) / n := by
  have hd : d ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hdn)
  rw [sigma_one_div_eq hd, sigma_one_div_eq hn]
  exact sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn hdn)
    fun e _ _ => by positivity

/-- `d ∣ n`, `d < n` ⇒ `σ(d)/d < σ(n)/n`. -/
theorem sigma_one_div_lt_of_dvd {d n : ℕ} (hdn : d ∣ n) (hlt : d < n) :
    (ArithmeticFunction.sigma 1 d : ℝ) / d < (ArithmeticFunction.sigma 1 n : ℝ) / n := by
  have hn : n ≠ 0 := by omega
  have hd : d ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hdn)
  rw [sigma_one_div_eq hd, sigma_one_div_eq hn]
  have hsub := Nat.divisors_subset_of_dvd hn hdn
  have hnot : n ∉ d.divisors := fun h => by
    have := Nat.divisor_le h
    omega
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n hn
  have hsub' : insert n d.divisors ⊆ n.divisors := insert_subset hmem hsub
  calc ∑ e ∈ d.divisors, 1 / (e : ℝ) < ∑ e ∈ insert n d.divisors, 1 / (e : ℝ) := by
        rw [sum_insert hnot]
        have : (0 : ℝ) < 1 / (n : ℝ) := by
          have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
          positivity
        linarith
    _ ≤ ∑ e ∈ n.divisors, 1 / (e : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub' fun e _ _ => by positivity

/-- If `σ(n) = 2n` (`n ≠ 0`) and `k ≥ 2`, then `σ(kn) > 2kn`. -/
theorem two_mul_lt_sigma_one_of_perfect {n k : ℕ} (hn : n ≠ 0)
    (hperf : ArithmeticFunction.sigma 1 n = 2 * n) (hk : 2 ≤ k) :
    2 * (k * n) < ArithmeticFunction.sigma 1 (k * n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkn : n < k * n := by nlinarith [Nat.pos_of_ne_zero hn]
  have hknr : (0 : ℝ) < ((k * n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero hn).trans hkn
  have h := sigma_one_div_lt_of_dvd (Dvd.intro_left k rfl) hkn
  have h2 : (ArithmeticFunction.sigma 1 n : ℝ) / n = 2 := by
    rw [hperf]; push_cast; field_simp
  rw [h2, lt_div_iff₀ hknr] at h
  exact_mod_cast h

end LeanClassics.AbundancyMono
