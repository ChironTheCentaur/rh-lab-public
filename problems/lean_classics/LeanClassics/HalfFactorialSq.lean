import Mathlib
import LeanClassics.FactMulFactPrime

/-!
# `((p − 1)/2)!² ≡ (−1)^((p + 1)/2) (mod p)`

`half_factorial_sq`: for every prime `p`, `((p − 1)/2)!² = (−1)^((p + 1)/2)` in `ℤ/pℤ` (natural
division; for `p = 2` both sides are `1`).

`half_factorial_sq_of_mod_four_eq_one`: for a prime `p ≡ 1 (mod 4)`, `((p − 1)/2)!² = −1` in
`ℤ/pℤ`, so `((p − 1)/2)!` is a square root of `−1` mod `p`.

`half_factorial_of_mod_four_eq_three`: for a prime `p ≡ 3 (mod 4)`, `((p − 1)/2)! = 1` or
`((p − 1)/2)! = −1` in `ℤ/pℤ`. Which sign occurs is not decided here.

Proof. For odd `p`, take `k = (p + 1)/2` in `LeanClassics.FactMulFactPrime.fact_mul_fact`:
`k − 1 = p − k = (p − 1)/2`. In the field `ℤ/pℤ`, `x² = 1` gives `x = ±1` (Mathlib's
`mul_self_eq_one_iff`).
-/

namespace LeanClassics.HalfFactorialSq

/-- `((p − 1)/2)!² ≡ (−1)^((p + 1)/2) (mod p)` for every prime `p`. -/
theorem half_factorial_sq {p : ℕ} (hp : p.Prime) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = (-1) ^ ((p + 1) / 2) := by
  rcases hp.eq_two_or_odd' with rfl | ⟨h, rfl⟩
  · decide
  · have := LeanClassics.FactMulFactPrime.fact_mul_fact (k := h + 1) hp (by omega) (by omega)
    rw [show 2 * h + 1 - (h + 1) = h by omega, Nat.add_sub_cancel] at this
    rw [show (2 * h + 1 - 1) / 2 = h by omega, show (2 * h + 1 + 1) / 2 = h + 1 by omega, sq,
      ← this, Nat.cast_mul]

/-- For a prime `p ≡ 1 (mod 4)`, `((p − 1)/2)!² ≡ −1 (mod p)`. -/
theorem half_factorial_sq_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = -1 := by
  rw [half_factorial_sq hp]
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  rw [show (4 * m + 1 + 1) / 2 = 2 * m + 1 by omega, pow_succ, pow_mul]
  simp

/-- For a prime `p ≡ 3 (mod 4)`, `((p − 1)/2)! ≡ ±1 (mod p)`. -/
theorem half_factorial_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) = 1 ∨ (((p - 1) / 2).factorial : ZMod p) = -1 := by
  have := Fact.mk hp
  have h := half_factorial_sq hp
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  rw [show (4 * m + 3 + 1) / 2 = 2 * (m + 1) by omega, pow_mul] at h
  rw [neg_one_sq, one_pow, sq] at h
  exact mul_self_eq_one_iff.mp h

end LeanClassics.HalfFactorialSq
