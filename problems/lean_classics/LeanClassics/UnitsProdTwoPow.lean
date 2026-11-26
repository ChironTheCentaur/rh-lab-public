import Mathlib

/-!
# The units of `ℤ/2^kℤ` multiply to `1` for `k ≥ 3`

`sq_eq_one`: for `k ≥ 3`, if `y² = 1` in `ℤ/2^kℤ`, then `y` is one of `1`, `−1`, `2^(k−1) + 1`,
`−(2^(k−1) + 1)`.

`prod_units_eq_one`: for `k ≥ 3`, the product of all units of `ℤ/2^kℤ` is `1`. (For odd prime
powers the product is `−1`: `LeanClassics.UnitsProdPrimePow.prod_units_eq_neg_one`.)

Proof. Write `y = 2u + 1`; `2^k ∣ 4u(u + 1)` gives `2^(k−2) ∣ u(u + 1)`, and the odd one of
`u`, `u + 1` is coprime to `2^(k−2)`, so `2^(k−2)` divides the other. Pair every unit outside the
four square roots of `1` with its inverse (Mathlib's `Finset.prod_involution`); the four multiply
to `(2^(k−1) + 1)² = 1`.
-/

open Finset

namespace LeanClassics.UnitsProdTwoPow

/-- `y² = 1` in `ℤ/2^kℤ` (`k ≥ 3`) forces `y ∈ {1, −1, 2^(k−1) + 1, −(2^(k−1) + 1)}`. -/
theorem sq_eq_one {k : ℕ} (hk : 3 ≤ k) {y : ZMod (2 ^ k)} (hy : y * y = 1) :
    y = 1 ∨ y = -1 ∨ y = 2 ^ (k - 1) + 1 ∨ y = -(2 ^ (k - 1) + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rw [show j + 3 - 1 = j + 2 by omega]
  have : NeZero (2 ^ (j + 3)) := ⟨by positivity⟩
  have h2k : (2 : ZMod (2 ^ (j + 3))) ^ (j + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (j + 3))
  set a := y.val
  have hya : y = (a : ZMod (2 ^ (j + 3))) := (ZMod.natCast_zmod_val y).symm
  have h1 : ((a * a : ℕ) : ZMod (2 ^ (j + 3))) = ((1 : ℕ) : ZMod (2 ^ (j + 3))) := by
    push_cast
    rw [← hya]
    exact hy
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have ha0 : 1 ≤ a * a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at h1
      have := Nat.ModEq.dvd h1
      norm_num at this
      have h8 : (2 : ℤ) ^ (j + 3) = 8 * 2 ^ j := by ring
      have hp : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have := Int.le_of_dvd (by norm_num) this
      omega
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h.ne' h.ne')
  have hdvd : 2 ^ (j + 3) ∣ a * a - 1 := (Nat.modEq_iff_dvd' ha0).mp h1.symm
  have h8 : 2 ^ (j + 3) = 4 * 2 ^ (j + 1) := by ring
  obtain ⟨u, hm | hu⟩ := Nat.even_or_odd' a
  · exfalso
    have e : a * a = 4 * (u * u) := by rw [hm]; ring
    rw [e, h8] at hdvd
    have := dvd_trans (⟨2 * 2 ^ (j + 1), by ring⟩ : 2 ∣ 4 * 2 ^ (j + 1)) hdvd
    omega
  have e : a * a - 1 = 4 * (u * (u + 1)) := by
    have : a * a = 4 * (u * (u + 1)) + 1 := by rw [hu]; ring
    omega
  rw [e, h8] at hdvd
  have hd : 2 ^ (j + 1) ∣ u * (u + 1) := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
  have hyu : y = 2 * (u : ZMod (2 ^ (j + 3))) + 1 := by rw [hya, hu]; push_cast; ring
  rcases Nat.even_or_odd u with hue | huo
  · have hco : Nat.Coprime (2 ^ (j + 1)) (u + 1) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hue.add_one)
    obtain ⟨t, ht⟩ := hco.dvd_of_dvd_mul_right hd
    have htc : (u : ZMod (2 ^ (j + 3))) = 2 ^ (j + 1) * t := by rw [ht]; push_cast; ring
    obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' t
    · left
      rw [hyu, htc, hs]
      push_cast
      linear_combination (s : ZMod (2 ^ (j + 3))) * h2k
    · right; right; left
      rw [hyu, htc, hs]
      push_cast
      linear_combination (s : ZMod (2 ^ (j + 3))) * h2k
  · have hco : Nat.Coprime (2 ^ (j + 1)) u :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr huo)
    obtain ⟨t, ht⟩ := hco.dvd_of_dvd_mul_left hd
    have htc : (u : ZMod (2 ^ (j + 3))) + 1 = 2 ^ (j + 1) * t := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2 ^ (j + 3))) ht
    obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' t
    · right; left
      rw [hyu]
      rw [hs] at htc
      push_cast at htc
      linear_combination 2 * htc + (s : ZMod (2 ^ (j + 3))) * h2k
    · right; right; right
      rw [hyu]
      rw [hs] at htc
      push_cast at htc
      linear_combination 2 * htc + ((s : ZMod (2 ^ (j + 3))) + 1) * h2k

/-- The product of all units of `ℤ/2^kℤ` is `1` for `k ≥ 3`. -/
theorem prod_units_eq_one {k : ℕ} [NeZero (2 ^ k)] (hk : 3 ≤ k) :
    ∏ x : (ZMod (2 ^ k))ˣ, x = 1 := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have h2k : (2 : ZMod (2 ^ (j + 3))) ^ (j + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (j + 3))
  have hcc : ((2 : ZMod (2 ^ (j + 3))) ^ (j + 2) + 1) * (2 ^ (j + 2) + 1) = 1 := by
    linear_combination ((2 : ZMod (2 ^ (j + 3))) ^ (j + 1) + 1) * h2k
  let C : (ZMod (2 ^ (j + 3)))ˣ := ⟨2 ^ (j + 2) + 1, 2 ^ (j + 2) + 1, hcc, hcc⟩
  have hCv : (C : ZMod (2 ^ (j + 3))) = 2 ^ (j + 2) + 1 := rfl
  have hCC : C * C = 1 := Units.ext hcc
  let F : Finset (ZMod (2 ^ (j + 3)))ˣ := {1, -1, C, -C}
  have hFsq : ∀ x ∈ F, x * x = 1 := by
    intro x hx
    simp only [F, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mul 1
    · simp
    · exact hCC
    · rw [neg_mul_neg]; exact hCC
  have hF : ∀ x : (ZMod (2 ^ (j + 3)))ˣ, x * x = 1 → x ∈ F := by
    intro x hx
    have := sq_eq_one (k := j + 3) (by omega) (y := (x : ZMod (2 ^ (j + 3))))
      (by rw [← Units.val_mul, hx, Units.val_one])
    rw [show j + 3 - 1 = j + 2 by omega] at this
    simp only [F, mem_insert, mem_singleton, Units.ext_iff, Units.val_neg, Units.val_one, hCv]
    exact this
  have hrest : ∏ x ∈ univ \ F, x = 1 := by
    refine prod_involution (fun x _ => x⁻¹) (fun a _ => mul_inv_cancel a)
      (fun a ha _ hinv => ?_) (fun a ha => ?_) (fun a _ => inv_inv a)
    · have haa : a * a = 1 := by nth_rewrite 1 [← hinv]; exact inv_mul_cancel a
      exact (mem_sdiff.mp ha).2 (hF a haa)
    · refine mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp ha).2 (hF a ?_)⟩
      have := hFsq _ h
      rw [← mul_inv] at this
      exact inv_eq_one.mp this
  -- the four square roots of `1` are distinct
  have hnz : ∀ n : ℕ, 0 < n → n < 2 ^ (j + 3) → (n : ZMod (2 ^ (j + 3))) ≠ 0 := by
    intro n h0 hlt
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0 hlt
  have e3 : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
  have e2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have n1 : (2 : ZMod (2 ^ (j + 3))) ≠ 0 := by exact_mod_cast hnz 2 (by norm_num) (by omega)
  have n2 : (2 : ZMod (2 ^ (j + 3))) ^ (j + 2) ≠ 0 := by
    exact_mod_cast hnz (2 ^ (j + 2)) (by positivity) (by omega)
  have n3 : (2 : ZMod (2 ^ (j + 3))) ^ (j + 2) + 2 ≠ 0 := by
    exact_mod_cast hnz (2 ^ (j + 2) + 2) (by positivity) (by omega)
  rw [← prod_sdiff (subset_univ F), hrest, one_mul]
  simp only [F]
  rw [prod_insert, prod_insert, prod_insert, prod_singleton]
  · rw [mul_neg, hCC, neg_mul_neg, one_mul, one_mul]
  · simp only [mem_singleton, Units.ext_iff, Units.val_neg, hCv]
    intro h
    exact n1 (by linear_combination h - h2k)
  · simp only [mem_insert, mem_singleton, not_or, Units.ext_iff, Units.val_neg, Units.val_one, hCv]
    exact ⟨fun h => n3 (by linear_combination -h), fun h => n2 (by linear_combination h)⟩
  · simp only [mem_insert, mem_singleton, not_or, Units.ext_iff, Units.val_neg, Units.val_one, hCv]
    exact ⟨fun h => n1 (by linear_combination h), fun h => n2 (by linear_combination -h),
      fun h => n3 (by linear_combination h)⟩

end LeanClassics.UnitsProdTwoPow
