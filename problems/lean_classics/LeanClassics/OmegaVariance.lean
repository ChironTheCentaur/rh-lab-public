import LeanClassics.OmegaSum

/-!
# The variance of `ω(n)`: `∑_{n ≤ N} (ω(n) − log log N)² = O(N log log N)`

`sum_omega_sub_sq_le`: there is a constant `C` such that for every natural `N ≥ 3`,
`∑_{1 ≤ n ≤ N} (ω(n) − log log N)² ≤ C N (1 + log log N)`, where `ω(n)` is the number of
distinct prime factors (Mathlib's `ArithmeticFunction.cardDistinctFactors`). For `N ≥ 3`,
`log log N ≥ 0`.

`sum_omega_sq_le`: `∑_{n ≤ N} ω(n)² ≤ N S² + N S` with `S = ∑_{p ≤ N} 1/p`, for every `N`.

Proof. `ω(n)² = ∑_{p, q ≤ N} [p ∣ n][q ∣ n]` for `n ≤ N`, and `#{n ≤ N : p ∣ n, q ∣ n}` is
`⌊N/(pq)⌋` for `p ≠ q` and `⌊N/p⌋` for `p = q` (`card_dvd_dvd_le`). With
`N S − π(N) ≤ ∑_{n ≤ N} ω(n)` (`OmegaSum.sum_omega_eq`),
`∑ (ω(n) − L)² ≤ N (S − L)² + N S + 2 L π(N)` for `L = log log N ≥ 0`. Mertens' second theorem
with explicit error (`MertensSecond.sum_inv_prime_explicit`) bounds `S − L`, and
`π(N) ≤ (2 log 4 + 2) N / log N` (`OmegaSum.primeCounting_le`) with `L ≤ log N`.
-/

open Real Finset

noncomputable section

namespace LeanClassics.OmegaVariance

/-- For `1 ≤ n ≤ N`, `ω(n) = ∑_{p ≤ N} [p ∣ n]`. -/
lemma omega_eq_sum_primesLE {n N : ℕ} (hn : n ∈ Ioc 0 N) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) =
      ∑ p ∈ Nat.primesLE N, if p ∣ n then (1 : ℝ) else 0 := by
  obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
  rw [LeanClassics.OmegaSum.omega_eq_sum, ← sum_filter, ← sum_filter]
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_divisors, Nat.primesLE_eq_filter_Ioc_zero, mem_Ioc]
  constructor
  · rintro ⟨⟨hpn, -⟩, hp⟩
    exact ⟨⟨⟨hp.pos, (Nat.le_of_dvd hn0 hpn).trans hnN⟩, hp⟩, hpn⟩
  · rintro ⟨⟨-, hp⟩, hpn⟩
    exact ⟨⟨hpn, hn0.ne'⟩, hp⟩

/-- `#{1 ≤ n ≤ N : p ∣ n, q ∣ n} ≤ N/(pq) + [p = q] N/p` for primes `p`, `q`. -/
lemma card_dvd_dvd_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (N : ℕ) :
    ((#{n ∈ Ioc 0 N | p ∣ n ∧ q ∣ n} : ℕ) : ℝ) ≤
      (N : ℝ) / (p * q) + if p = q then (N : ℝ) / p else 0 := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq.pos
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    have hf : {n ∈ Ioc 0 N | p ∣ n ∧ p ∣ n} = {n ∈ Ioc 0 N | p ∣ n} := by
      ext n; simp
    rw [hf, Nat.Ioc_filter_dvd_card_eq_div]
    have h1 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
    have h2 : 0 ≤ (N : ℝ) / (p * p) := by positivity
    linarith
  · rw [if_neg hpq, add_zero]
    have hf : {n ∈ Ioc 0 N | p ∣ n ∧ q ∣ n} = {n ∈ Ioc 0 N | p * q ∣ n} := by
      ext n
      simp only [mem_filter]
      constructor
      · rintro ⟨h, hpn, hqn⟩
        exact ⟨h, Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq) hpn hqn⟩
      · rintro ⟨h, hpqn⟩
        exact ⟨h, (dvd_mul_right p q).trans hpqn, (dvd_mul_left q p).trans hpqn⟩
    rw [hf, Nat.Ioc_filter_dvd_card_eq_div]
    have h1 : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at h1
    exact h1

/-- `∑_{n ≤ N} ω(n)² ≤ N S² + N S`, `S = ∑_{p ≤ N} 1/p`. -/
theorem sum_omega_sq_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) ^ 2 ≤
      N * (∑ p ∈ Nat.primesLE N, (1 / p : ℝ)) ^ 2 + N * ∑ p ∈ Nat.primesLE N, (1 / p : ℝ) := by
  set P := Nat.primesLE N
  have h1 : ∀ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := fun n hn => by
    rw [omega_eq_sum_primesLE hn, sq, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ p ∈ P, ∑ n ∈ Ioc 0 N, ∑ q ∈ P, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
      ∑ q ∈ P, ((N : ℝ) / (p * q) + if p = q then (N : ℝ) / p else 0) := fun p hp => by
    rw [sum_comm]
    refine sum_le_sum fun q hq => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact card_dvd_dvd_le (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq) N
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sq, sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_add_distrib, sum_ite_eq P p, if_pos hp, mul_sum]
  congr 1
  · refine sum_congr rfl fun q _ => ?_
    ring
  · ring

/-- `N S − π(N) ≤ ∑_{n ≤ N} ω(n)`. -/
lemma sum_omega_ge (N : ℕ) :
    N * ∑ p ∈ Nat.primesLE N, (1 / p : ℝ) - (Nat.primeCounting N : ℝ) ≤
      ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) := by
  rw [LeanClassics.OmegaSum.sum_omega_eq, ← Nat.primesLE_card_eq_primeCounting, mul_sum]
  have h : ∀ p ∈ Nat.primesLE N, (N : ℝ) * (1 / p) - 1 ≤ ((N / p : ℕ) : ℝ) := fun p hp => by
    have hp0 : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
    have := Nat.lt_div_mul_add (a := N) hp0
    have h3 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
    have e : (N : ℝ) * (1 / p) = (N : ℝ) / p := by ring
    rw [e, div_sub_one hpr.ne', div_le_iff₀ hpr]
    linarith
  have := sum_le_sum h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at this
  exact this

theorem sum_omega_sub_sq_le : ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N →
    ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log N)) ^ 2 ≤
      C * N * (1 + Real.log (Real.log N)) := by
  obtain ⟨B, K, hK0, hK⟩ := LeanClassics.MertensSecond.sum_inv_prime_explicit
  set c := 2 * Real.log 4 + 2
  refine ⟨(|B| + K) ^ 2 + |B| + K + 2 * c + 1, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlN1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hlN0 : 0 < Real.log N := by linarith
  set L := Real.log (Real.log N)
  have hL0 : 0 ≤ L := Real.log_nonneg hlN1
  have hLl : L ≤ Real.log N := by
    have := Real.log_le_sub_one_of_pos hlN0
    linarith
  set P := Nat.primesLE N
  set S := ∑ p ∈ P, (1 / p : ℝ)
  have hM := hK N (by exact_mod_cast (show 2 ≤ N by omega))
  rw [Nat.floor_natCast, ← Nat.primesLE_eq_filter_Icc_zero] at hM
  have hSL : |S - L| ≤ |B| + K := by
    have hKl : K / Real.log N ≤ K := div_le_self hK0 hlN1
    calc |S - L| = |(S - L - B) + B| := by ring_nf
      _ ≤ |S - L - B| + |B| := abs_add_le _ _
      _ ≤ |B| + K := by linarith
  have hS0 : 0 ≤ S := sum_nonneg fun p _ => by positivity
  have hS : S ≤ L + (|B| + K) := by linarith [le_abs_self (S - L)]
  have hπ := LeanClassics.OmegaSum.primeCounting_le (show 2 ≤ N by omega)
  have hπ0 : (0 : ℝ) ≤ Nat.primeCounting N := Nat.cast_nonneg _
  have hLπ : L * (Nat.primeCounting N : ℝ) ≤ c * N := by
    calc L * (Nat.primeCounting N : ℝ) ≤ Real.log N * (c * N / Real.log N) :=
          mul_le_mul hLl hπ hπ0 hlN0.le
      _ = c * N := by field_simp
  have hsq := sum_omega_sq_le N
  have hlin := sum_omega_ge N
  have hexp : ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.cardDistinctFactors n : ℝ) - L) ^ 2 =
      ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) ^ 2 -
        2 * L * ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) + N * L ^ 2 := by
    have e : ∀ n ∈ Ioc 0 N, ((ArithmeticFunction.cardDistinctFactors n : ℝ) - L) ^ 2 =
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ^ 2 -
          2 * L * (ArithmeticFunction.cardDistinctFactors n : ℝ) + L ^ 2 := fun n _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ioc,
      nsmul_eq_mul]
    simp only [tsub_zero]
  rw [hexp]
  have hsq' : (S - L) ^ 2 ≤ (|B| + K) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hSL 2
  have h2L : 2 * L * (N * S - (Nat.primeCounting N : ℝ)) ≤
      2 * L * ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) :=
    mul_le_mul_of_nonneg_left hlin (by positivity)
  have key : ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) ^ 2 -
      2 * L * ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) + N * L ^ 2 ≤
      N * (S - L) ^ 2 + N * S + 2 * (L * (Nat.primeCounting N : ℝ)) := by
    nlinarith
  have hNsq : (N : ℝ) * (S - L) ^ 2 ≤ N * (|B| + K) ^ 2 := mul_le_mul_of_nonneg_left hsq' hN0.le
  have hNS : (N : ℝ) * S ≤ N * (L + (|B| + K)) := mul_le_mul_of_nonneg_left hS hN0.le
  have hB0 : 0 ≤ |B| + K := by positivity
  have hfin : N * (|B| + K) ^ 2 + N * (L + (|B| + K)) + 2 * (c * N) ≤
      ((|B| + K) ^ 2 + |B| + K + 2 * c + 1) * N * (1 + L) := by
    have hc : 0 ≤ c := by positivity
    nlinarith [mul_nonneg hN0.le hL0, mul_nonneg (mul_nonneg hN0.le hL0) (sq_nonneg (|B| + K)),
      mul_nonneg (mul_nonneg hN0.le hL0) hB0, mul_nonneg (mul_nonneg hN0.le hL0) hc]
  linarith

end LeanClassics.OmegaVariance
