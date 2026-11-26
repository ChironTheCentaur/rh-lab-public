import Mathlib

/-!
# `n ≤ 2 φ(n)²`, so `φ(n) ≥ √(n/2)`

`le_two_mul_totient_sq`: for every natural `n`, `n ≤ 2 φ(n)²` (Mathlib's `Nat.totient`).

`sqrt_half_le_totient`: for every natural `n`, `√(n/2) ≤ φ(n)`.

Proof. `φ²` is multiplicative and `n = ∏_{p ∣ n} p^{a_p}`. For an odd prime `p` and `a ≥ 1`,
`p^a ≤ φ(p^a)² = p^{2a−2} (p − 1)²` since `(p − 1)² ≥ p` (`odd_prime_pow_le`); for `p = 2`,
`2^a ≤ 2 φ(2^a)² = 2^{2a−1}` (`two_pow_le`). Only the prime `2` costs the factor `2`.
-/

open Finset

noncomputable section

namespace LeanClassics.TotientLower

/-- `p^a ≤ φ(p^a)²` for a prime `p ≥ 3`. -/
lemma odd_prime_pow_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (a : ℕ) :
    p ^ a ≤ (p ^ a).totient ^ 2 := by
  rcases a with _ | b
  · simp
  rw [Nat.totient_prime_pow_succ hp]
  have hsq : p ≤ (p - 1) ^ 2 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
    rw [show q + 3 - 1 = q + 2 by omega]
    nlinarith
  have hb : 1 ≤ p ^ b := Nat.one_le_pow _ _ hp.pos
  calc p ^ (b + 1) = p ^ b * p := pow_succ p b
    _ ≤ p ^ b * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hsq
    _ ≤ p ^ b * p ^ b * (p - 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hb)
    _ = (p ^ b * (p - 1)) ^ 2 := by ring

/-- `2^a ≤ 2 φ(2^a)²`. -/
lemma two_pow_le (a : ℕ) : 2 ^ a ≤ 2 * (2 ^ a).totient ^ 2 := by
  rcases a with _ | b
  · simp
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  calc 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    _ ≤ 2 * (2 ^ b * 2 ^ b) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hb)
    _ = 2 * (2 ^ b * (2 - 1)) ^ 2 := by ring

/-- `n ≤ 2 φ(n)²`. -/
theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmul := Nat.multiplicative_factorization (fun m => m.totient ^ 2)
    (fun x y hxy => by rw [Nat.totient_mul hxy, mul_pow]) (by simp) hn
  rw [hmul, Nat.prod_factorization_eq_prod_primeFactors]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  have hc : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤
      (if p = 2 then 2 else 1) * (p ^ n.factorization p).totient ^ 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    split_ifs with h
    · subst h; exact two_pow_le _
    · rw [one_mul]
      exact odd_prime_pow_le hpp (by have := hpp.two_le; omega) _
  have h2 : ∏ p ∈ n.primeFactors, (if p = 2 then 2 else 1) ≤ 2 := by
    rw [prod_ite_eq']
    split_ifs <;> simp
  calc ∏ p ∈ n.primeFactors, p ^ n.factorization p
      ≤ ∏ p ∈ n.primeFactors, ((if p = 2 then 2 else 1) * (p ^ n.factorization p).totient ^ 2) :=
        prod_le_prod' hc
    _ = (∏ p ∈ n.primeFactors, (if p = 2 then 2 else 1)) *
          ∏ p ∈ n.primeFactors, (p ^ n.factorization p).totient ^ 2 := prod_mul_distrib
    _ ≤ 2 * ∏ p ∈ n.primeFactors, (p ^ n.factorization p).totient ^ 2 :=
        Nat.mul_le_mul_right _ h2

/-- `√(n/2) ≤ φ(n)`. -/
theorem sqrt_half_le_totient (n : ℕ) : Real.sqrt ((n : ℝ) / 2) ≤ n.totient := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  have h : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq n
  linarith

end LeanClassics.TotientLower
