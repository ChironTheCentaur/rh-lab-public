import LeanClassics.CentralBinomCube

/-!
# `C(2p, p) ≡ 2 (mod p³)` for primes `p ≥ 5`

`choose_two_mul_modEq_cube`: for every prime `p ≥ 5`, `C(2p, p) ≡ 2 (mod p³)`.

`choose_two_mul_modEq_sq`: for every prime `p ≥ 3`, `C(2p, p) ≡ 2 (mod p²)`.

Proof. `C(2p, p) = 2 C(2p − 1, p − 1)` (Mathlib's `Nat.add_one_mul_choose_eq`), then
`CentralBinomCube.choose_two_mul_sub_one_modEq_cube` and
`CentralBinomCongr.choose_two_mul_sub_one_modEq`.
-/

namespace LeanClassics.CentralBinomTwo

lemma choose_two_mul_eq {p : ℕ} (hp : 1 ≤ p) :
    (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
  have h := Nat.add_one_mul_choose_eq (2 * p - 1) (p - 1)
  rw [show 2 * p - 1 + 1 = 2 * p by omega, show p - 1 + 1 = p by omega] at h
  refine Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) ?_
  rw [mul_comm p ((2 * p).choose p), ← h]
  ring

/-- `C(2p, p) ≡ 2 (mod p³)` for primes `p ≥ 5`. -/
theorem choose_two_mul_modEq_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (2 * p).choose p ≡ 2 [MOD p ^ 3] := by
  rw [choose_two_mul_eq hp.one_le]
  simpa using (LeanClassics.CentralBinomCube.choose_two_mul_sub_one_modEq_cube hp hp5).mul_left 2

/-- `C(2p, p) ≡ 2 (mod p²)` for primes `p ≥ 3`. -/
theorem choose_two_mul_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (2 * p).choose p ≡ 2 [MOD p ^ 2] := by
  rw [choose_two_mul_eq hp.one_le]
  simpa using (LeanClassics.CentralBinomCongr.choose_two_mul_sub_one_modEq hp hp3).mul_left 2

end LeanClassics.CentralBinomTwo
