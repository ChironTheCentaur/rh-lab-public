import Mathlib

/-!
# `d(n)` is not `O((log n)^k)` for any `k`

`exists_sigma_zero_gt`: for every natural `k`, every natural `N` and every real `C`, there is
`n ≥ N` with `d(n) > C (log n)^k`, where `d(n)` is the number of divisors (Mathlib's
`ArithmeticFunction.sigma 0`).

`not_isBigO_sigma_zero`: hence `n ↦ d(n)` is not `O((log n)^k)` as `n → ∞`, for any natural `k`.

Proof. Take `k + 1` distinct primes with product `P` and `n = P^m`: then `d(n) = (m + 1)^{k + 1}`
(Mathlib's `IsMultiplicative.map_prod` and `sigma_zero_apply_prime_pow`) and
`log n = m log P`, so `d(n) > m · m^k > C (log n)^k` once `m > |C| (log P)^k`.
-/

open ArithmeticFunction Finset Filter Asymptotics
open scoped ArithmeticFunction.sigma

noncomputable section

namespace LeanClassics.DivisorLogPower

lemma sigma_zero_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (m : ℕ) :
    σ 0 (∏ p ∈ S, p ^ m) = (m + 1) ^ S.card := by
  rw [isMultiplicative_sigma.map_prod (fun p => p ^ m) S fun p hp q hq hpq =>
    Nat.coprime_pow_primes m m (hS p hp) (hS q hq) hpq]
  rw [prod_congr rfl fun p hp => sigma_zero_apply_prime_pow (hS p hp), prod_const]

theorem exists_sigma_zero_gt (k N : ℕ) (C : ℝ) :
    ∃ n : ℕ, N ≤ n ∧ C * Real.log n ^ k < σ 0 n := by
  obtain ⟨S, hSp, hSc⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (k + 1)
  have hS : ∀ p ∈ S, p.Prime := fun p hp => hSp hp
  set P := ∏ p ∈ S, p
  have hP1 : 1 ≤ P := by
    rw [Nat.one_le_iff_ne_zero]
    exact prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  set L := Real.log P
  have hL : 0 ≤ L := Real.log_nonneg hPr
  set m := max N (⌈|C| * L ^ k⌉₊ + 1)
  have hm1 : 1 ≤ m := le_max_of_le_right (Nat.le_add_left 1 _)
  have hmr : |C| * L ^ k < m := by
    have h1 : |C| * L ^ k ≤ ⌈|C| * L ^ k⌉₊ := Nat.le_ceil _
    have h2 : ((⌈|C| * L ^ k⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
    push_cast at h2
    linarith
  refine ⟨∏ p ∈ S, p ^ m, ?_, ?_⟩
  · rw [prod_pow]
    refine le_of_lt ?_
    calc N ≤ m := le_max_left _ _
      _ < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ P ^ m := by
        apply Nat.pow_le_pow_left
        obtain ⟨p, hp⟩ : S.Nonempty := card_pos.mp (by omega)
        exact (hS p hp).two_le.trans (Nat.le_of_dvd hP1 (dvd_prod_of_mem _ hp))
  · rw [sigma_zero_prod_pow hS, hSc, prod_pow]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hmr' : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    calc C * ((m : ℝ) * L) ^ k = C * L ^ k * (m : ℝ) ^ k := by ring
      _ ≤ |C| * L ^ k * (m : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_right _ hmk.le
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ < m * (m : ℝ) ^ k := mul_lt_mul_of_pos_right hmr hmk
      _ = (m : ℝ) ^ (k + 1) := by ring
      _ ≤ ((m : ℝ) + 1) ^ (k + 1) := by gcongr; linarith

/-- `n ↦ d(n)` is not `O((log n)^k)`. -/
theorem not_isBigO_sigma_zero (k : ℕ) :
    ¬ (fun n : ℕ => (σ 0 n : ℝ)) =O[atTop] fun n : ℕ => Real.log n ^ k := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨n, hn, hlt⟩ := exists_sigma_zero_gt k (N + 1) C
  have h1 := hN n (by omega)
  rw [Real.norm_natCast, Real.norm_eq_abs] at h1
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [abs_of_nonneg (by positivity)] at h1
  linarith

end LeanClassics.DivisorLogPower
