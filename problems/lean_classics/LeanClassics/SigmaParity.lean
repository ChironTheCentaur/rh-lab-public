import LeanClassics.DivisorParity

/-!
# `σ(n)` is odd exactly when `n` is a square or twice a square

`odd_sigma_one_iff`: for natural `n ≠ 0`, `σ(n) = ∑_{d ∣ n} d` (Mathlib's
`ArithmeticFunction.sigma 1`) is odd if and only if `n = k²` or `n = 2k²` for some natural `k`.

`odd_sigma_one_iff_even_factorization`: for `n ≠ 0`, `σ(n)` is odd if and only if every odd prime
occurs in `n` to an even power.

Proof. `σ` is multiplicative, so `σ(n) = ∏_{p ∣ n} σ(p^{a_p})` is odd exactly when every
`σ(p^{a_p}) = 1 + p + ⋯ + p^{a_p}` is odd (`DivisorParity.odd_prod_iff`). For `p = 2` it always is;
for odd `p` it has the parity of `a_p + 1` (`geom_sum_mod_two`). Then compare exponents with `k²`
and `2k²` (`DivisorParity.isSquare_iff_even_factorization`).
-/

open Finset

namespace LeanClassics.SigmaParity

/-- `(1 + p + ⋯ + p^{k−1}) mod 2 = k mod 2` for odd `p`. -/
lemma geom_sum_mod_two {p : ℕ} (hp : p % 2 = 1) (k : ℕ) :
    (∑ i ∈ range k, p ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

/-- `1 + 2 + ⋯ + 2^k` is odd. -/
lemma geom_sum_two_mod_two (k : ℕ) : (∑ i ∈ range (k + 1), 2 ^ i) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, pow_succ, Nat.mul_mod_left]

/-- `σ(p^a)` is odd iff `p = 2` or `a` is even, for a prime `p`. -/
lemma odd_sigma_prime_pow_iff {p : ℕ} (hp : p.Prime) (a : ℕ) :
    Odd (ArithmeticFunction.sigma 1 (p ^ a)) ↔ p = 2 ∨ Even a := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.odd_iff]
  rcases hp.eq_two_or_odd with rfl | hodd
  · simp [geom_sum_two_mod_two]
  · rw [geom_sum_mod_two hodd, Nat.even_iff]
    have h2 : p ≠ 2 := by rintro rfl; simp at hodd
    simp only [h2, false_or]
    omega

/-- `σ(n)` is odd iff every odd prime has even exponent in `n`, for `n ≠ 0`. -/
theorem odd_sigma_one_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
    Odd (ArithmeticFunction.sigma 1 n) ↔ ∀ p, p ≠ 2 → Even (n.factorization p) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn,
    Nat.prod_factorization_eq_prod_primeFactors, LeanClassics.DivisorParity.odd_prod_iff]
  constructor
  · intro h p hp2
    by_cases hp : p ∈ n.primeFactors
    · exact ((odd_sigma_prime_pow_iff (Nat.prime_of_mem_primeFactors hp) _).mp
        (h p hp)).resolve_left hp2
    · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
      exact ⟨0, rfl⟩
  · intro h p hp
    rw [odd_sigma_prime_pow_iff (Nat.prime_of_mem_primeFactors hp)]
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · exact Or.inr (h p hp2)

/-- `σ(n)` is odd iff `n = k²` or `n = 2k²`, for `n ≠ 0`. -/
theorem odd_sigma_one_iff {n : ℕ} (hn : n ≠ 0) :
    Odd (ArithmeticFunction.sigma 1 n) ↔ (∃ k, n = k ^ 2) ∨ ∃ k, n = 2 * k ^ 2 := by
  rw [odd_sigma_one_iff_even_factorization hn]
  constructor
  · intro h
    by_cases h2 : Even (n.factorization 2)
    · left
      have hsq : IsSquare n := (LeanClassics.DivisorParity.isSquare_iff_even_factorization hn).mpr
        fun p => by
          by_cases hp : p = 2
          · rw [hp]; exact h2
          · exact h p hp
      obtain ⟨k, hk⟩ := hsq
      exact ⟨k, by rw [hk, sq]⟩
    · right
      have hpos : n.factorization 2 ≠ 0 := by rintro h0; exact h2 (h0 ▸ ⟨0, rfl⟩)
      have hdvd : 2 ∣ n := Nat.dvd_of_factorization_pos hpos
      have hm : n / 2 ≠ 0 := by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
        omega
      have hsq : IsSquare (n / 2) :=
        (LeanClassics.DivisorParity.isSquare_iff_even_factorization hm).mpr fun p => by
          rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.Prime.factorization Nat.prime_two]
          by_cases hp : p = 2
          · subst hp
            rw [Finsupp.single_eq_same]
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp h2
            exact ⟨r, by omega⟩
          · rw [Finsupp.single_eq_of_ne hp, Nat.sub_zero]
            exact h p hp
      obtain ⟨k, hk⟩ := hsq
      refine ⟨k, ?_⟩
      rw [← Nat.mul_div_cancel' hdvd, hk, sq]
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) p hp
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    · have hk : k ≠ 0 := by rintro rfl; exact hn (by simp)
      rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hk), Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp, zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _

end LeanClassics.SigmaParity
