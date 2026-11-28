import RefactorableFC.Defs

/-!
# Zelinsky's Conjecture 32 (2002) in formal-conjectures' wording

FC (`FormalConjectures/Wikipedia/RefactorableNumber.lean`, `ea8e3e19`, category research open):

    ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable → ∃ n : ℕ, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m]

Proof. Take a prime `q ≡ 1 (mod m)` with `q > n₀` (Mathlib, `Nat.exists_prime_gt_modEq_one`) and
`n = n₀ · q^(q-1)`. Since `q ∤ n₀`, `d(n) = d(n₀) · q`, which divides `n₀ · q^(q-1)`; and `q^(q-1) ≡ 1 (mod m)`.
-/

namespace RefactorableFC

lemma card_divisors_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) : (q ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]

/-- The construction: `n₀ · q^(q-1)` is refactorable when `n₀` is and `q` is a prime not dividing `n₀`. -/
theorem isRefactorable_mul_prime_pow {n₀ q : ℕ} (h : n₀.IsRefactorable) (hq : q.Prime) (hqn : ¬ q ∣ n₀) :
    (n₀ * q ^ (q - 1)).IsRefactorable := by
  obtain ⟨h1, hd⟩ := h
  have hcop : n₀.Coprime (q ^ (q - 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqn))
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (pow_ne_zero _ hq.ne_zero)), ?_⟩
  rw [Nat.Coprime.card_divisors_mul hcop, card_divisors_prime_pow hq, Nat.sub_add_cancel hq.one_lt.le]
  refine Nat.mul_dvd_mul hd ?_
  exact dvd_pow_self q (by have := hq.two_le; omega)

/-- **Zelinsky's Conjecture 32**, FC's exact statement (FC's `Nat.IsRefactorable` copied
verbatim in `RefactorableFC.Defs`). -/
theorem zelinsky_refactorable_progression_conjecture :
    ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable →
      ∃ n : ℕ, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m] := by
  intro m n₀ hm h
  obtain ⟨q, hq, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one n₀ (by omega : m ≠ 0)
  have hqn : ¬ q ∣ n₀ := fun hd => by
    have := Nat.le_of_dvd h.1 hd; omega
  refine ⟨n₀ * q ^ (q - 1), ?_, isRefactorable_mul_prime_pow h hq hqn, ?_⟩
  · have h1 : 1 < q ^ (q - 1) := Nat.one_lt_pow (by have := hq.two_le; omega) hq.one_lt
    have := h.1
    nlinarith
  · calc n₀ * q ^ (q - 1) ≡ n₀ * 1 ^ (q - 1) [MOD m] := Nat.ModEq.mul_left _ (hmod.pow _)
      _ = n₀ := by simp

end RefactorableFC
