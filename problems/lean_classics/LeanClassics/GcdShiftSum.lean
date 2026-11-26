import Mathlib

/-!
# `∑_{k mod n, gcd(k, n) = 1} gcd(k − 1, n) = φ(n) d(n)`

`sum_units_gcd_sub_one`: for `n ≥ 1`, summing over the units `u` of `ℤ/nℤ`,
`∑_u gcd(u − 1, n) = φ(n) d(n)`, where `u − 1` is taken in `ℤ/nℤ` and represented by its value
in `[0, n)` (`ZMod.val`), and `d(n)` is the number of divisors (Mathlib's
`ArithmeticFunction.sigma 0`).

Proof. `gcd(x, n) = ∑_{d ∣ n, d ∣ x} φ(d)` (Mathlib's `Nat.sum_totient`). For `d ∣ n`, the units
`u` with `d ∣ u − 1` are the kernel of the reduction map `(ℤ/nℤ)ˣ → (ℤ/dℤ)ˣ`, which is onto
(Mathlib's `ZMod.unitsMap_surjective`), so there are `φ(n)/φ(d)` of them
(`Subgroup.card_mul_index`, `ZMod.card_units_eq_totient`). Each `d ∣ n` thus contributes `φ(n)`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

noncomputable section

namespace LeanClassics.GcdShiftSum

lemma gcd_eq_sum {n : ℕ} (hn : n ≠ 0) (x : ℕ) :
    x.gcd n = ∑ d ∈ n.divisors with d ∣ x, d.totient := by
  have hg : x.gcd n ≠ 0 := Nat.gcd_ne_zero_right hn
  conv_lhs => rw [← Nat.sum_totient (x.gcd n)]
  congr 1
  ext d
  simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
  tauto

lemma dvd_iff_unitsMap {n d : ℕ} [NeZero n] (hd : d ∣ n) (u : (ZMod n)ˣ) :
    d ∣ ((u : ZMod n) - 1).val ↔ ZMod.unitsMap hd u = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Units.ext_iff, ZMod.unitsMap_def, Units.coe_map,
    Units.val_one]
  have e : ((((u : ZMod n) - 1).val : ℕ) : ZMod d) =
      ZMod.castHom hd (ZMod d) ((u : ZMod n) - 1) := by
    rw [← map_natCast (ZMod.castHom hd (ZMod d)), ZMod.natCast_zmod_val]
  rw [e, map_sub, map_one, sub_eq_zero]
  rfl

lemma card_ker_mul {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    #{u : (ZMod n)ˣ | ZMod.unitsMap hd u = 1} * d.totient = n.totient := by
  have hd0 : NeZero d := ⟨fun h => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  set f := ZMod.unitsMap hd
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective f (ZMod.unitsMap_surjective hd),
    Subgroup.card_top] at h1
  simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h1
  rw [← h1]
  congr 1
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => MonoidHom.mem_ker)

/-- `∑_{u ∈ (ℤ/nℤ)ˣ} gcd(u − 1, n) = φ(n) d(n)` for `n ≥ 1`. -/
theorem sum_units_gcd_sub_one (n : ℕ) [NeZero n] :
    ∑ u : (ZMod n)ˣ, ((u : ZMod n) - 1).val.gcd n = n.totient * σ 0 n := by
  have hn : n ≠ 0 := NeZero.ne n
  simp only [gcd_eq_sum hn, sum_filter]
  rw [sum_comm, sigma_zero_apply, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  rw [← sum_filter, sum_const, smul_eq_mul, ← card_ker_mul hdn]
  congr 1
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  exact dvd_iff_unitsMap hdn u

end LeanClassics.GcdShiftSum
