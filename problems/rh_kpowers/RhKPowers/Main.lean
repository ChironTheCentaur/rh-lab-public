module

public import RhKPowers.Large
public import RhKPowers.Certs.Finite

/-!
# A prime between `n ^ 2.9` and `(n + 1) ^ 2.9` for every `n ≥ 1`, assuming the Riemann Hypothesis

* `n ≥ 9000000`: `RhKPowers.exists_prime_of_RH_of_ge` (explicit ψ bound under RH, cryptids' 7/8).
* `1 ≤ n < 9000000`: `RhKPowers.Certs.exists_prime_of_lt`, no hypothesis: one kernel-checked
  Pocklington certificate per `n`.

The `k = 3` case (consecutive cubes) is Caldwell–Cheng (2005, Lemma 5) under RH, formalised in
ryankalfus/rh-mills-cubes-lean; this file follows its method.
-/

@[expose] public section

namespace RhKPowers

/-- **Integer form.** Under RH, for every `n ≥ 1` there is a prime `p` with
`n ^ 29 < p ^ 10 < (n + 1) ^ 29`. -/
theorem exists_prime_pow_between_of_RH (hRH : RiemannHypothesis) (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 29 < p ^ 10 ∧ p ^ 10 < (n + 1) ^ 29 := by
  rcases Nat.lt_or_ge n 9000000 with h | h
  · exact Certs.exists_prime_of_lt n hn h
  · exact exists_prime_of_RH_of_ge hRH h

/-- `(a ^ 2.9) ^ 10 = a ^ 29` for `a ≥ 0`. -/
private lemma rpow_pow_ten {a : ℝ} (ha : 0 ≤ a) : (a ^ (29 / 10 : ℝ)) ^ 10 = a ^ 29 := by
  rw [← Real.rpow_natCast (a ^ (29 / 10 : ℝ)), ← Real.rpow_mul ha]
  norm_num

/-- **A prime between consecutive 2.9-th powers, assuming RH.** For every `n ≥ 1` there is a prime
`p` with `n ^ 2.9 < p < (n + 1) ^ 2.9` (real powers). -/
theorem exists_prime_between_rpow_of_RH (hRH : RiemannHypothesis) (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (29 / 10 : ℝ) < p ∧ (p : ℝ) < ((n : ℝ) + 1) ^ (29 / 10 : ℝ) := by
  obtain ⟨p, hp, h1, h2⟩ := exists_prime_pow_between_of_RH hRH n hn
  refine ⟨p, hp, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (Nat.cast_nonneg p) hle 10
    rw [rpow_pow_ten (Nat.cast_nonneg n)] at this
    have h1' : ((n ^ 29 : ℕ) : ℝ) < ((p ^ 10 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1'
    linarith
  · by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hle 10
    rw [rpow_pow_ten (by positivity)] at this
    have h2' : ((p ^ 10 : ℕ) : ℝ) < (((n + 1) ^ 29 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2'
    linarith

end RhKPowers
