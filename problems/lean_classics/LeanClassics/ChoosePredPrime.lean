import Mathlib

/-!
# `C(p − 1, k) ≡ (−1)^k` and `C(p − 2, k) ≡ (−1)^k (k + 1) (mod p)`

`choose_sub_one`: for a prime `p` and `k ≤ p − 1`, `C(p − 1, k) = (−1)^k` in `ℤ/pℤ`.

`choose_sub_two`: for a prime `p` and `k ≤ p − 2`, `C(p − 2, k) = (−1)^k (k + 1)` in `ℤ/pℤ`.

Proof. Pascal's rule `C(n + 1, k + 1) = C(n, k) + C(n, k + 1)` and `p ∣ C(p, k)` for `0 < k < p`
(Mathlib's `Nat.Prime.dvd_choose_self`), by induction on `k`.
-/

namespace LeanClassics.ChoosePredPrime

/-- `C(p − 1, k) ≡ (−1)^k (mod p)` for `k ≤ p − 1`. -/
theorem choose_sub_one {p k : ℕ} (hp : p.Prime) (hk : k ≤ p - 1) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.choose_succ_succ' (p - 1) k
    rw [Nat.sub_add_cancel hp.one_le] at h
    have h0 : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
    rw [h, Nat.cast_add, ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

/-- `C(p − 2, k) ≡ (−1)^k (k + 1) (mod p)` for `k ≤ p − 2`. -/
theorem choose_sub_two {p k : ℕ} (hp : p.Prime) (hk : k ≤ p - 2) :
    (((p - 2).choose k : ℕ) : ZMod p) = (-1) ^ k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.choose_succ_succ' (p - 2) k
    rw [show p - 2 + 1 = p - 1 by have := hp.two_le; omega] at h
    have h1 := choose_sub_one hp (k := k + 1) (by omega)
    rw [h, Nat.cast_add, ih (by omega)] at h1
    push_cast
    rw [pow_succ]
    linear_combination h1

end LeanClassics.ChoosePredPrime
