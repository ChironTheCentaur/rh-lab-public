import CARatiosFC
/-! PLANTED CONTROL: lines 7 and 10 must fail to compile; everything else must pass: the true use of the
three-primes corollary, and formal-conjectures' own `2 is CA`, `3 is not CA` and `AE-CA ⇒ CA` proofs (copied, Apache-2.0,
The Formal Conjectures Authors) compiled against our copies of the definitions, so they are neither empty nor everything. -/
open CARatiosFC

theorem plant1 (x : ℝ) : ∃ k : ℤ, x = k := int_of_three_primes_rpow_rat Nat.prime_two Nat.prime_three Nat.prime_five (by decide) (by decide) (by decide) ⟨1, by simp⟩ ⟨1, by simp⟩ ⟨1, by simp⟩

-- two primes only (the open Alaoglu-Erdos rational prime-powers conjecture): must not typecheck
theorem plant2 (x : ℝ) (h₁ : ∃ a : ℚ, (2 : ℝ) ^ x = a) (h₂ : ∃ b : ℚ, (3 : ℝ) ^ x = b) : ∃ k : ℤ, x = k := int_of_three_primes_rpow_rat Nat.prime_two Nat.prime_three Nat.prime_five (by decide) (by decide) (by decide) h₁ h₂

theorem true_use (x : ℝ) (h₁ : ∃ a : ℚ, ((2 : ℕ) : ℝ) ^ x = a) (h₂ : ∃ b : ℚ, ((3 : ℕ) : ℝ) ^ x = b)
    (h₃ : ∃ c : ℚ, ((5 : ℕ) : ℝ) ^ x = c) : ∃ k : ℤ, x = k :=
  int_of_three_primes_rpow_rat Nat.prime_two Nat.prime_three Nat.prime_five (by decide) (by decide) (by decide) h₁ h₂ h₃

open scoped ArithmeticFunction.sigma

/-- formal-conjectures proof, copied. -/
theorem IsAlaogluErdosColossallyAbundant.isColossallyAbundant {n : ℕ}
    (h : IsAlaogluErdosColossallyAbundant n) : IsColossallyAbundant n := by
  rcases h with ⟨hn, ε, hε, hlt, hgt⟩
  refine ⟨hn, ε, hε, fun k hk => ?_⟩
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · exact (hlt k (by omega) hkn).le
  · exact le_rfl
  · exact hgt k hnk

/-- formal-conjectures proof, copied. -/
theorem isColossallyAbundant_two : IsColossallyAbundant 2 := by
  refine ⟨by norm_num, 1, zero_lt_one, fun k hk => ?_⟩
  have hsub : k.divisors ⊆ Finset.range (k + 1) := fun d hd =>
    Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)))
  have hsig_le : σ 1 k ≤ ∑ i ∈ Finset.range (k + 1), i := by
    simpa [ArithmeticFunction.sigma_apply] using Finset.sum_le_sum_of_subset (f := id) hsub
  have hsum : (∑ i ∈ Finset.range (k + 1), i) * 2 = (k + 1) * k :=
    Finset.sum_range_id_mul_two (k + 1)
  have hquad_real : (4 : ℝ) * (σ 1 k : ℝ) ≤ 3 * ((k : ℝ) * (k : ℝ)) := by
    exact_mod_cast (by nlinarith : 4 * σ 1 k ≤ 3 * (k * k))
  rw [show σ 1 2 = 3 by decide, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  refine (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_
  push_cast
  nlinarith

/-- formal-conjectures proof, copied. -/
theorem not_isColossallyAbundant_of_two_mul_sigma_le {m : ℕ} (hm : 2 < m)
    (hsig : 2 * σ 1 m ≤ 3 * m) : ¬ IsColossallyAbundant m := by
  rintro ⟨_, ε, hε, hmax⟩
  have hle := hmax 2 (by norm_num)
  rw [show σ 1 2 = 3 by decide] at hle
  push_cast at hle
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by norm_num) _
  have hpm : (0 : ℝ) < (m : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by positivity) _
  replace hle := (div_le_div_iff₀ hp2 hpm).mp hle
  have hm_gt : (1 : ℝ) < (m : ℝ) / 2 := by
    have : (2 : ℝ) < m := by exact_mod_cast hm
    linarith
  have hpow := Real.rpow_lt_rpow_of_exponent_lt hm_gt (by linarith : (1 : ℝ) < 1 + ε)
  rw [Real.rpow_one, Real.div_rpow (by positivity) (by norm_num), lt_div_iff₀ hp2] at hpow
  have hsigR : (2 : ℝ) * (σ 1 m : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hsig
  nlinarith

theorem not_isColossallyAbundant_three : ¬ IsColossallyAbundant 3 :=
  not_isColossallyAbundant_of_two_mul_sigma_le (by decide) (by decide)
