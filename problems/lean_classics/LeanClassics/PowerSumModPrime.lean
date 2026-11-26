import Mathlib

/-!
# `∑_{k = 1}^{p − 1} k^m (mod p)`

`sum_pow_modEq`: for a prime `p` and `m ≥ 1`, `∑_{k = 1}^{p − 1} k^m ≡ p − 1 (mod p)` if
`p − 1 ∣ m`, and `≡ 0 (mod p)` otherwise.

Proof. In `ℤ/pℤ` the sum is `∑_x x^m` over all of `ℤ/pℤ` (the term `0^m` vanishes), hence over
the units, and Mathlib's `FiniteField.sum_pow_units` gives `−1` or `0`; `p − 1 = −1` in `ℤ/pℤ`.
-/

open Finset

namespace LeanClassics.PowerSumModPrime

/-- `∑_{k = 1}^{p − 1} k^m ≡ (p − 1)[p − 1 ∣ m] (mod p)` for a prime `p` and `m ≥ 1`. -/
theorem sum_pow_modEq {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ∑ i ∈ range (p - 1), (i + 1) ^ m ≡ (if p - 1 ∣ m then p - 1 else 0) [MOD p] := by
  classical
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  -- all of `ℤ/pℤ`
  have h1 : ∑ k ∈ range p, ((k : ℕ) : ZMod p) ^ m = ∑ x : ZMod p, x ^ m := by
    refine sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) (fun _ _ => mem_univ _)
      (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun k hk => ?_)
      (fun x _ => ZMod.natCast_zmod_val x) fun _ _ => rfl
    exact ZMod.val_natCast_of_lt (mem_range.mp hk)
  have hr : range p = range (p - 1 + 1) := by congr 1; have := hp.two_le; omega
  rw [hr, sum_range_succ', Nat.cast_zero, zero_pow (by omega), add_zero] at h1
  have h1' : ∑ i ∈ range (p - 1), ((i : ZMod p) + 1) ^ m = ∑ x : ZMod p, x ^ m := by
    rw [← h1]
    push_cast
    rfl
  -- the units
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hφ : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  have h2 : ∑ x : ZMod p, x ^ m = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ m) := by
    rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow (by omega),
      add_zero]
    simp [φ, ← hφ, univ.sum_map φ]
  rw [h1', h2, FiniteField.sum_pow_units, ZMod.card]
  split_ifs
  · rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · rfl

end LeanClassics.PowerSumModPrime
