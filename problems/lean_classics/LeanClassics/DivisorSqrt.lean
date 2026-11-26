import Mathlib

/-!
# `d(n) ≤ 2√n`

`sigma_zero_le_two_mul_sqrt`: for every natural `n`, `d(n) ≤ 2 ⌊√n⌋` (Mathlib's `Nat.sqrt`),
where `d(n)` is the number of divisors (Mathlib's `ArithmeticFunction.sigma 0`).

`sigma_zero_le_two_mul_real_sqrt`: the same bound with the real square root, `d(n) ≤ 2√n`.

Proof. Every divisor `d` of `n` has `d ≤ ⌊√n⌋` or `n/d ≤ ⌊√n⌋`, and the divisors up to `⌊√n⌋`
lie in `[1, ⌊√n⌋]`.
-/

open Finset

namespace LeanClassics.DivisorSqrt

/-- `d(n) ≤ 2 ⌊√n⌋`. -/
theorem sigma_zero_le_two_mul_sqrt (n : ℕ) : ArithmeticFunction.sigma 0 n ≤ 2 * Nat.sqrt n := by
  rw [ArithmeticFunction.sigma_zero_apply]
  set A := {d ∈ n.divisors | d ≤ Nat.sqrt n}
  have hsub : n.divisors ⊆ A ∪ A.image (n / ·) := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    rcases le_or_gt d (Nat.sqrt n) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, h⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨n / d, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdn, hn0⟩
      · rw [Nat.le_sqrt]
        have hdd : n < d * d := by
          have := Nat.sqrt_lt'.mp h
          rwa [sq] at this
        have hed : n / d * d = n := Nat.div_mul_cancel hdn
        have hlt : n / d < d := by
          by_contra hc
          have hc' := not_lt.mp hc
          nlinarith
        calc n / d * (n / d) ≤ n / d * d := Nat.mul_le_mul_left _ hlt.le
          _ = n := hed
      · exact Nat.div_div_self hdn hn0
  have hA : #A ≤ Nat.sqrt n := by
    calc #A ≤ #(Icc 1 (Nat.sqrt n)) := card_le_card fun d hd => by
          obtain ⟨hd, hds⟩ := mem_filter.mp hd
          exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hds⟩
      _ = Nat.sqrt n := by simp
  calc #n.divisors ≤ #(A ∪ A.image (n / ·)) := card_le_card hsub
    _ ≤ #A + #(A.image (n / ·)) := card_union_le _ _
    _ ≤ #A + #A := Nat.add_le_add_left card_image_le _
    _ ≤ 2 * Nat.sqrt n := by omega

/-- `d(n) ≤ 2√n`. -/
theorem sigma_zero_le_two_mul_real_sqrt (n : ℕ) :
    (ArithmeticFunction.sigma 0 n : ℝ) ≤ 2 * Real.sqrt n := by
  have h : (ArithmeticFunction.sigma 0 n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    exact_mod_cast sigma_zero_le_two_mul_sqrt n
  linarith [Real.nat_sqrt_le_real_sqrt (a := n)]

end LeanClassics.DivisorSqrt
