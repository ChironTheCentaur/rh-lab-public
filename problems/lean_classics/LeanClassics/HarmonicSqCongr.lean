import LeanClassics.CentralBinomCube

/-!
# `p ∣ ∑_{k = 1}^{p − 1} ((p − 1)!/k)²` for primes `p ≥ 5`

`dvd_sum_factorial_div_sq`: for every prime `p ≥ 5`, `p` divides
`∑_{k = 1}^{p − 1} ((p − 1)!/k)²`, the numerator of `∑_{k = 1}^{p − 1} 1/k²` over the common
denominator `((p − 1)!)²`.

Proof. In `ℤ/pℤ`, `(p − 1)!/k = (p − 1)! k^{p − 2}` since `k^{p − 1} = 1`, so the sum is
`((p − 1)!)² ∑_{k = 1}^{p − 1} k^{p − 3}` and `∑_{k = 1}^{p − 1} k^{p − 3} ≡ 0 (mod p)`
(`CentralBinomCube.sum_pow_zmod`).
-/

open Finset

namespace LeanClassics.HarmonicSqCongr

open LeanClassics.CentralBinomCube (sum_pow_zmod)

/-- `p ∣ ∑_{k = 1}^{p − 1} ((p − 1)!/k)²` for primes `p ≥ 5`. -/
theorem dvd_sum_factorial_div_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ ∑ i ∈ range (p - 1), ((p - 1).factorial / (i + 1)) ^ 2 := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  have e : ∀ i ∈ range (p - 1), ((((p - 1).factorial / (i + 1)) ^ 2 : ℕ) : ZMod p) =
      (((p - 1).factorial : ℕ) : ZMod p) ^ 2 * ((i + 1 : ℕ) : ZMod p) ^ (p - 3) := fun i hi => by
    have hi' := mem_range.mp hi
    have hne : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
    have hpow : ((i + 1 : ℕ) : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
    have hd : i + 1 ∣ (p - 1).factorial := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
    have hc : (((p - 1).factorial / (i + 1) : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p) =
        (((p - 1).factorial : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
    refine mul_right_cancel₀ (pow_ne_zero 2 hne) ?_
    rw [Nat.cast_pow, ← mul_pow, hc, mul_assoc, ← pow_add, show p - 3 + 2 = p - 1 by omega, hpow,
      mul_one]
  rw [sum_congr rfl e, ← mul_sum, sum_pow_zmod hp (by omega) (by omega), mul_zero]

end LeanClassics.HarmonicSqCongr
