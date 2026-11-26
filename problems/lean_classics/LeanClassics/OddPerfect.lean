import LeanClassics.SigmaParity

/-!
# The shape of an odd perfect number: `n = q^a m²` with `q ≡ a ≡ 1 (mod 4)`

`odd_perfect_eq`: if `n` is odd and `σ(n) = 2n` (Mathlib's `ArithmeticFunction.sigma 1`), then
`n = q^a m²` for a prime `q` with `q ≡ 1 (mod 4)`, an exponent `a ≡ 1 (mod 4)`, and a natural
`m` not divisible by `q`. Nothing is claimed about whether odd perfect numbers exist.

Proof. `σ(n) = ∏_{p ∣ n} σ(p^{a_p})` and `2n ≡ 2 (mod 4)`, so the 2-adic exponents of the
factors sum to `1` (Mathlib's `Nat.factorization_prod`): exactly one factor `σ(q^{a_q})` is even
and it is `≡ 2 (mod 4)`. An odd factor `σ(p^{a_p})` forces `a_p` even
(`SigmaParity.geom_sum_mod_two`). For odd `q`, `1 + q + ⋯ + q^a` is `≡ 0 (mod 4)` when
`q ≡ 3 (mod 4)` and `a` is odd (`geom_sum_mod_four_of_three`), and `≡ a + 1 (mod 4)` when
`q ≡ 1 (mod 4)` (`geom_sum_mod_four_of_one`).
-/

open Finset

namespace LeanClassics.OddPerfect

/-- `(1 + q + ⋯ + q^{k−1}) mod 4 = k mod 4` for `q ≡ 1 (mod 4)`. -/
lemma geom_sum_mod_four_of_one {q : ℕ} (hq : q % 4 = 1) (k : ℕ) :
    (∑ i ∈ range k, q ^ i) % 4 = k % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hq, one_pow]
    omega

/-- `4 ∣ 1 + q + ⋯ + q^{2j−1}` for `q ≡ 3 (mod 4)`. -/
lemma geom_sum_mod_four_of_three {q : ℕ} (hq : q % 4 = 3) (j : ℕ) :
    (∑ i ∈ range (2 * j), q ^ i) % 4 = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, add_assoc,
      show q ^ (2 * j) + q ^ (2 * j + 1) = q ^ (2 * j) * (1 + q) by ring, Nat.add_mod, ih,
      Nat.mul_mod]
    have h : (1 + q) % 4 = 0 := by omega
    rw [h]
    simp

theorem odd_perfect_eq {n : ℕ} (hodd : Odd n) (hperf : ArithmeticFunction.sigma 1 n = 2 * n) :
    ∃ q a m : ℕ, q.Prime ∧ q % 4 = 1 ∧ a % 4 = 1 ∧ ¬ q ∣ m ∧ n = q ^ a * m ^ 2 := by
  have hn : n ≠ 0 := by rintro rfl; simp at hodd
  set P := n.primeFactors
  set s : ℕ → ℕ := fun p => ArithmeticFunction.sigma 1 (p ^ n.factorization p)
  have hs0 : ∀ p ∈ P, s p ≠ 0 := fun p hp => by
    have := ArithmeticFunction.sigma_pos 1 (p ^ n.factorization p)
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    simp only [s]; omega
  have hodd_p : ∀ p ∈ P, p % 2 = 1 := fun p hp => by
    have hpn := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with h2 | h1
    · exact absurd (h2 ▸ hpn) (Nat.odd_iff.mp hodd |> fun h => by omega)
    · exact h1
  have hprod : 2 * n = ∏ p ∈ P, s p := by
    rw [← hperf, ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn,
      Nat.prod_factorization_eq_prod_primeFactors]
  -- the 2-adic exponents of the factors sum to 1
  have hv : ∑ p ∈ P, (s p).factorization 2 = 1 := by
    have h := congrArg (fun x => x.factorization 2) hprod
    rw [Nat.factorization_prod hs0, Finsupp.finsetSum_apply] at h
    rw [← h, Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    have : n.factorization 2 = 0 :=
      (Nat.factorization_eq_zero_iff _ _).mpr (Or.inr (Or.inl (by
        intro h2; obtain ⟨k, hk⟩ := hodd; omega)))
    rw [this]
  obtain ⟨q, hqP, hq0⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hv]; norm_num :
    ∑ p ∈ P, (s p).factorization 2 ≠ 0)
  have hq1 : (s q).factorization 2 = 1 := by
    have := single_le_sum (fun p _ => Nat.zero_le ((s p).factorization 2)) hqP
    omega
  have hrest : ∀ p ∈ P.erase q, (s p).factorization 2 = 0 := by
    have h := add_sum_erase P (fun p => (s p).factorization 2) hqP
    rw [hv, hq1] at h
    exact sum_eq_zero_iff.mp (by omega)
  have hqq := Nat.prime_of_mem_primeFactors hqP
  have hqodd := hodd_p q hqP
  set a := n.factorization q
  -- the even factor is `≡ 2 (mod 4)`
  have hsq : s q % 4 = 2 := by
    have h2 : 2 ∣ s q := Nat.dvd_of_factorization_pos (by omega)
    have h4 : ¬ 4 ∣ s q := by
      intro h4
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (hs0 q hqP)).mp
        (by norm_num; exact h4 : 2 ^ 2 ∣ s q)
      omega
    omega
  have hsq' : (∑ i ∈ range (a + 1), q ^ i) % 4 = 2 := by
    rw [← ArithmeticFunction.sigma_one_apply_prime_pow hqq]; exact hsq
  have ha_odd : (a + 1) % 2 = 0 := by
    have := LeanClassics.SigmaParity.geom_sum_mod_two hqodd (a + 1)
    omega
  have hq4 : q % 4 = 1 := by
    rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h | h
    · exact h
    · obtain ⟨j, hj⟩ : ∃ j, a + 1 = 2 * j := ⟨(a + 1) / 2, by omega⟩
      have := geom_sum_mod_four_of_three h j
      rw [← hj] at this
      omega
  have ha4 : a % 4 = 1 := by
    have := geom_sum_mod_four_of_one hq4 (a + 1)
    omega
  -- the other exponents are even
  have heven : ∀ p ∈ P.erase q, n.factorization p % 2 = 0 := fun p hp => by
    have hpP := mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hpP
    have hnd : ¬ 2 ∣ s p := by
      intro h2
      have := (Nat.factorization_eq_zero_iff _ _).mp (hrest p hp)
      rcases this with h | h | h
      · exact h Nat.prime_two
      · exact h h2
      · exact hs0 p hpP h
    have h := LeanClassics.SigmaParity.geom_sum_mod_two (hodd_p p hpP) (n.factorization p + 1)
    rw [← ArithmeticFunction.sigma_one_apply_prime_pow hpp] at h
    have h' : s p % 2 = (n.factorization p + 1) % 2 := h
    omega
  refine ⟨q, a, ∏ p ∈ P.erase q, p ^ (n.factorization p / 2), hqq, hq4, ha4, ?_, ?_⟩
  · intro hdvd
    obtain ⟨p, hp, hpd⟩ := (Nat.Prime.prime hqq).dvd_finsetProd_iff _ |>.mp hdvd
    have hpp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
    have := (Nat.prime_dvd_prime_iff_eq hqq hpp).mp (hqq.dvd_of_dvd_pow hpd)
    exact (ne_of_mem_erase hp) this.symm
  · conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    rw [← mul_prod_erase P (fun p => p ^ n.factorization p) hqP, ← prod_pow]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    have := heven p hp
    omega

end LeanClassics.OddPerfect
