import Mathlib

/-!
# The units of `ℤ/p^kℤ` multiply to `−1` for an odd prime `p`

`sq_eq_one`: for an odd prime `p` and every `k`, if `y² = 1` in `ℤ/p^kℤ`, then `y = 1` or `y = −1`.

`prod_units_eq_neg_one`: for an odd prime `p` and every `k`, the product of all units of
`ℤ/p^kℤ` is `−1` (stated with Mathlib's `[NeZero (p ^ k)]`, which always holds here). The case
`k = 1` is Mathlib's `FiniteField.prod_univ_units_id_eq_neg_one` for `ZMod p`.

Proof. If `y = a` with `p^k ∣ (a − 1)(a + 1)`, `p` cannot divide both factors (it would divide
`2`), so `p^k` divides one of them (Mathlib's `Prime.pow_dvd_of_dvd_mul_left`). Pair every other
unit with its inverse (Mathlib's `Finset.prod_involution`).
-/

open Finset

namespace LeanClassics.UnitsProdPrimePow

/-- `y² = 1` in `ℤ/p^kℤ` (`p` an odd prime) forces `y = ±1`. -/
theorem sq_eq_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {y : ZMod (p ^ k)} (hy : y * y = 1) :
    y = 1 ∨ y = -1 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set a : ℤ := (y.val : ℤ)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hya : y = (a : ZMod (p ^ k)) := by
    simp only [a, Int.cast_natCast]
    exact (ZMod.natCast_zmod_val y).symm
  have h0 : (((a - 1) * (a + 1) : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    rw [← hya]
    linear_combination hy
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  push_cast at h0
  have hboth : ¬((p : ℤ) ∣ a - 1 ∧ (p : ℤ) ∣ a + 1) := by
    rintro ⟨h1, h2⟩
    have h3 : (p : ℤ) ∣ 2 := by
      have := dvd_sub h2 h1
      ring_nf at this
      exact this
    have h4 : p ∣ 2 := by exact_mod_cast h3
    have := Nat.le_of_dvd (by norm_num) h4
    have := hp.two_le
    omega
  by_cases h1 : (p : ℤ) ∣ a - 1
  · have h2 : ¬(p : ℤ) ∣ a + 1 := fun h2 => hboth ⟨h1, h2⟩
    have := hpz.pow_dvd_of_dvd_mul_right k h2 h0
    left
    rw [hya]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) (p ^ k)).mpr (by exact_mod_cast this)
    push_cast at hz
    linear_combination hz
  · have := hpz.pow_dvd_of_dvd_mul_left k h1 h0
    right
    rw [hya]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + 1) (p ^ k)).mpr (by exact_mod_cast this)
    push_cast at hz
    linear_combination hz

/-- The product of all units of `ℤ/p^kℤ` is `−1` for an odd prime `p`. -/
theorem prod_units_eq_neg_one {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hp2 : p ≠ 2) :
    ∏ x : (ZMod (p ^ k))ˣ, x = -1 := by
  classical
  have h : ∏ x ∈ (univ : Finset (ZMod (p ^ k))ˣ).erase (-1), x = 1 := by
    refine prod_involution (fun x _ => x⁻¹) (fun a _ => mul_inv_cancel a) (fun a ha h1 => ?_)
      (fun a ha => ?_) (fun a _ => inv_inv a)
    · intro hinv
      have haa : ((a : ZMod (p ^ k)) * (a : ZMod (p ^ k))) = 1 := by
        rw [← Units.val_mul]
        nth_rewrite 1 [← hinv]
        rw [inv_mul_cancel, Units.val_one]
      rcases sq_eq_one hp hp2 haa with h | h
      · exact h1 (Units.ext h)
      · exact (mem_erase.mp ha).1 (Units.ext (by rw [h, Units.val_neg, Units.val_one]))
    · refine mem_erase.mpr ⟨fun h => (mem_erase.mp ha).1 ?_, mem_univ _⟩
      rw [← inv_inv a, h, inv_neg, inv_one]
  rw [← insert_erase (mem_univ (-1 : (ZMod (p ^ k))ˣ)), prod_insert (notMem_erase _ _), h,
    mul_one]

end LeanClassics.UnitsProdPrimePow
