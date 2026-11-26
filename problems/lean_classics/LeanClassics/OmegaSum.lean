import LeanClassics.RatioSums
import LeanClassics.MertensSecond

/-!
# `∑_{n ≤ N} ω(n) = N log log N + B N + O(N / log N)`

`abs_sum_omega_sub_le`: there are constants `B` and `K ≥ 0` such that for every natural `N ≥ 2`,
`|∑_{1 ≤ n ≤ N} ω(n) − N log log N − B N| ≤ K N / log N`, where `ω(n)` is the number of distinct
prime factors (Mathlib's `ArithmeticFunction.cardDistinctFactors`). `B` is the constant of
`MertensSecond.sum_inv_prime_explicit`.

Proof. `ω(n) = ∑_{d ∣ n} [d prime]`, so `∑_{n ≤ N} ω(n) = ∑_{p ≤ N} ⌊N/p⌋`
(`RatioSums.sum_sum_divisors`). This is `N ∑_{p ≤ N} 1/p` up to at most `π(N)`, and
`π(N) ≤ (2 log 4 + 2) N / log N` (`primeCounting_le`, from Mathlib's
`Chebyshev.pi_le_log4_mul_div`). Mertens' second theorem with explicit error
(`MertensSecond.sum_inv_prime_explicit`) finishes.
-/

open Real Finset

noncomputable section

namespace LeanClassics.OmegaSum

/-- `ω(n) = ∑_{d ∣ n} [d prime]`. -/
lemma omega_eq_sum (n : ℕ) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) =
      ∑ d ∈ n.divisors, if d.Prime then (1 : ℝ) else 0 := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors,
    sum_boole]
  congr 2
  ext p
  simp only [mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
  tauto

/-- `∑_{n ≤ N} ω(n) = ∑_{p ≤ N} ⌊N/p⌋`. -/
lemma sum_omega_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) := by
  rw [sum_congr rfl fun n _ => omega_eq_sum n, LeanClassics.RatioSums.sum_sum_divisors,
    Nat.primesLE_eq_filter_Ioc_zero, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- `π(N) ≤ (2 log 4 + 2) N / log N` for `N ≥ 2`. -/
lemma primeCounting_le {N : ℕ} (hN : 2 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ (2 * Real.log 4 + 2) * N / Real.log N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN1
  have h := Chebyshev.pi_le_log4_mul_div hN1
  rw [Nat.floor_natCast, Real.log_sqrt hN0.le] at h
  have hs : √(N : ℝ) * Real.log N ≤ 2 * N := by
    have hs0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
    have h1 := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hN0.le] at h1
    have h2 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
    nlinarith
  have hs' : √(N : ℝ) ≤ 2 * N / Real.log N := by
    rw [le_div_iff₀ hl]
    exact hs
  have e : Real.log 4 * N / (Real.log N / 2) = 2 * Real.log 4 * N / Real.log N := by
    field_simp
  rw [e] at h
  calc (Nat.primeCounting N : ℝ) ≤ 2 * Real.log 4 * N / Real.log N + √(N : ℝ) := h
    _ ≤ 2 * Real.log 4 * N / Real.log N + 2 * N / Real.log N := by linarith
    _ = (2 * Real.log 4 + 2) * N / Real.log N := by ring

theorem abs_sum_omega_sub_le : ∃ B K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
    |∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) -
        N * Real.log (Real.log N) - B * N| ≤ K * N / Real.log N := by
  obtain ⟨B, K, hK0, hK⟩ := LeanClassics.MertensSecond.sum_inv_prime_explicit
  refine ⟨B, K + (2 * Real.log 4 + 2), by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN1
  have hM := hK N (by exact_mod_cast hN)
  rw [Nat.floor_natCast, ← Nat.primesLE_eq_filter_Icc_zero] at hM
  set P := Nat.primesLE N
  set T := ∑ p ∈ P, (1 / p : ℝ)
  have hE : |∑ p ∈ P, ((N / p : ℕ) : ℝ) - N * T| ≤ (Nat.primeCounting N : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ p ∈ P, |((N / p : ℕ) : ℝ) - N * (1 / p : ℝ)| ≤ 1 := fun p hp => by
      have hp0 : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
      have h1 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
      have h2 : (N : ℝ) / p - 1 < ((N / p : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add (a := N) hp0
        have h3 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
        rw [div_sub_one hpr.ne', div_lt_iff₀ hpr]
        linarith
      have e : (N : ℝ) * (1 / p : ℝ) = (N : ℝ) / p := by ring
      rw [e, abs_le]
      constructor <;> linarith
    refine (sum_le_sum hb).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
  have hπ := primeCounting_le hN
  rw [sum_omega_eq]
  have e : ∑ p ∈ P, ((N / p : ℕ) : ℝ) - N * Real.log (Real.log N) - B * N =
      (∑ p ∈ P, ((N / p : ℕ) : ℝ) - N * T) + N * (T - Real.log (Real.log N) - B) := by ring
  rw [e]
  have h2 : |(N : ℝ) * (T - Real.log (Real.log N) - B)| ≤ K * N / Real.log N := by
    rw [abs_mul, abs_of_pos hN0]
    calc (N : ℝ) * |T - Real.log (Real.log N) - B| ≤ N * (K / Real.log N) :=
          mul_le_mul_of_nonneg_left hM hN0.le
      _ = K * N / Real.log N := by ring
  calc |(∑ p ∈ P, ((N / p : ℕ) : ℝ) - N * T) + N * (T - Real.log (Real.log N) - B)|
      ≤ |∑ p ∈ P, ((N / p : ℕ) : ℝ) - N * T| + |(N : ℝ) * (T - Real.log (Real.log N) - B)| :=
        abs_add_le _ _
    _ ≤ (2 * Real.log 4 + 2) * N / Real.log N + K * N / Real.log N :=
        add_le_add (hE.trans hπ) h2
    _ = (K + (2 * Real.log 4 + 2)) * N / Real.log N := by ring

end LeanClassics.OmegaSum
