import Mathlib

/-!
# `q(ab) ≡ q(a) + q(b)` and `q(aⁿ) ≡ n q(a) (mod p)` for `q(a) = (a^{p − 1} − 1)/p`

For a prime `p` and `a` not divisible by `p`, `q a = (a^{p − 1} − 1)/p` (the file's own `q`,
natural-number division, exact because `p ∣ a^{p − 1} − 1`).

`dvd_pow_sub_one`: `p ∣ a^{p − 1} − 1` when `p ∤ a`.

`q_mul_modEq`: `q(ab) ≡ q(a) + q(b) (mod p)` when `p ∤ a` and `p ∤ b`.

`q_pow_modEq`: `q(aⁿ) ≡ n q(a) (mod p)` when `p ∤ a`.

Proof. With `a^{p − 1} = 1 + px` and `b^{p − 1} = 1 + py`,
`(ab)^{p − 1} − 1 = p(x + y + pxy)`; induct on `n` for powers.
-/

namespace LeanClassics.PowSubOneQuotient

/-- `q p a = (a^{p − 1} − 1)/p`. -/
def q (p a : ℕ) : ℕ := (a ^ (p - 1) - 1) / p

/-- `p ∣ a^{p − 1} − 1` for a prime `p` not dividing `a`. -/
theorem dvd_pow_sub_one {p a : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) : p ∣ a ^ (p - 1) - 1 := by
  have := Fact.mk hp
  have h1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun h => ha (h ▸ dvd_zero p))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one,
    ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff]), sub_self]

lemma pow_eq {p a : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) : a ^ (p - 1) = 1 + p * q p a := by
  have h1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun h => ha (h ▸ dvd_zero p))
  rw [q, Nat.mul_div_cancel' (dvd_pow_sub_one hp ha)]
  omega

/-- `q(ab) ≡ q(a) + q(b) (mod p)` for `p ∤ a`, `p ∤ b`. -/
theorem q_mul_modEq {p a b : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) (hb : ¬p ∣ b) :
    q p (a * b) ≡ q p a + q p b [MOD p] := by
  have e : q p (a * b) = q p a + q p b + p * (q p a * q p b) := by
    have hab := pow_eq hp ha
    have hbb := pow_eq hp hb
    rw [q, mul_pow, hab, hbb]
    have : (1 + p * q p a) * (1 + p * q p b) - 1 =
        p * (q p a + q p b + p * (q p a * q p b)) := by
      rw [Nat.sub_eq_of_eq_add]; ring
    rw [this, Nat.mul_div_cancel_left _ hp.pos]
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

/-- `q(aⁿ) ≡ n q(a) (mod p)` for `p ∤ a`. -/
theorem q_pow_modEq {p a : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) (n : ℕ) :
    q p (a ^ n) ≡ n * q p a [MOD p] := by
  induction n with
  | zero =>
    simp only [pow_zero, q, one_pow, Nat.sub_self, Nat.zero_div, zero_mul]
    rfl
  | succ n ih =>
    have han : ¬p ∣ a ^ n := fun h => ha (hp.dvd_of_dvd_pow h)
    rw [pow_succ]
    refine (q_mul_modEq hp han ha).trans ?_
    rw [add_one_mul]
    exact ih.add_right _

end LeanClassics.PowSubOneQuotient
