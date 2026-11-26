import Mathlib
import LeanClassics.ChoosePredPrime

/-!
# `(k − 1)! (p − k)! ≡ (−1)^k (mod p)`

`fact_mul_fact`: for a prime `p` and `1 ≤ k ≤ p`, `(k − 1)! · (p − k)! = (−1)^k` in `ℤ/pℤ`.

Proof. `C(p − 1, k − 1) · (k − 1)! · (p − k)! = (p − 1)!` (Mathlib's
`Nat.choose_mul_factorial_mul_factorial`), `(p − 1)! = −1` (Mathlib's `ZMod.wilsons_lemma`), and
`C(p − 1, k − 1) = (−1)^(k − 1)` (`LeanClassics.ChoosePredPrime.choose_sub_one`).
-/

namespace LeanClassics.FactMulFactPrime

/-- `(k − 1)! (p − k)! ≡ (−1)^k (mod p)` for a prime `p` and `1 ≤ k ≤ p`. -/
theorem fact_mul_fact {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    (((k - 1).factorial * (p - k).factorial : ℕ) : ZMod p) = (-1) ^ k := by
  have := Fact.mk hp
  have hc := Nat.choose_mul_factorial_mul_factorial (n := p - 1) (k := k - 1) (by omega)
  rw [show p - 1 - (k - 1) = p - k by omega] at hc
  have hw : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  rw [← hc, Nat.mul_assoc, Nat.cast_mul,
    LeanClassics.ChoosePredPrime.choose_sub_one hp (by omega)] at hw
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hw ⊢
  rw [pow_succ]
  have h1 : ((-1 : ZMod p) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : ZMod p) ^ j * hw + (-((((j.factorial * (p - (j + 1)).factorial : ℕ)
    : ZMod p)))) * h1

end LeanClassics.FactMulFactPrime
