import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Erdős's sum-free subset theorem

Every nonempty finite set `A` of nonzero integers has a sum-free subset `B` (no `a + b = c` with
`a, b, c ∈ B`) of more than `|A| / 3` elements (Erdős 1965): `Finset.exists_sumFree_subset`.

## Proof

Take a prime `p = 3k + 2` above every `|a|`. In `ZMod p` the middle third `M = {k+1, …, 2k+1}` is
sum-free and has `k + 1` elements. For each `a ∈ A` exactly `k + 1` nonzero `x` have `x a ∈ M`, so
some `x ≠ 0` has `x a ∈ M` for at least `(k+1)|A| / (3k+1) > |A| / 3` elements `a`, and those `a`
form a sum-free set. Primes `≡ 2 (mod 3)` above any bound exist by Euclid's argument applied to
`3 · N! - 1`.
-/

open Finset

namespace GraphClassics.SumFree

lemma prod_mod_three {l : List ℕ} (h : ∀ q ∈ l, q % 3 = 1) : l.prod % 3 = 1 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.prod_cons, Nat.mul_mod, h q List.mem_cons_self,
      ih fun r hr => h r (List.mem_cons_of_mem _ hr)]

/-- There are primes `≡ 2 (mod 3)` above any bound. -/
lemma exists_prime_gt_mod_three (N : ℕ) : ∃ p, p.Prime ∧ N < p ∧ p % 3 = 2 := by
  set m := 3 * (N + 1).factorial - 1 with hm
  have hf : 1 ≤ (N + 1).factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hm2 : m % 3 = 2 := by omega
  have hm0 : m ≠ 0 := by omega
  by_contra hcon
  push Not at hcon
  have hall : ∀ q ∈ m.primeFactorsList, q % 3 = 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hqm := Nat.dvd_of_mem_primeFactorsList hq
    have hle : N + 1 < q ∨ q ≤ N + 1 := lt_or_ge (N + 1) q
    rcases hle with hlt | hle
    · have h3 : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).1 h3q
        subst this
        have : 3 ∣ m := hqm
        omega
      have h2 : q % 3 ≠ 2 := fun h2 => by
        have := hcon q hqp (by omega)
        exact this h2
      omega
    · exfalso
      have h1 : q ∣ 3 * (N + 1).factorial := (Nat.dvd_factorial hqp.pos hle).mul_left 3
      have h2 : q ∣ 3 * (N + 1).factorial - m := Nat.dvd_sub h1 hqm
      rw [show 3 * (N + 1).factorial - m = 1 by omega] at h2
      exact hqp.one_lt.ne' (Nat.dvd_one.1 h2)
  have := prod_mod_three hall
  rw [Nat.prod_primeFactorsList hm0] at this
  omega

end GraphClassics.SumFree

open GraphClassics.SumFree in
/-- **Erdős's sum-free subset theorem** (1965): a nonempty finite set of nonzero integers has a
sum-free subset with more than a third of its elements. -/
theorem Finset.exists_sumFree_subset (A : Finset ℤ) (hA : A.Nonempty) (h0 : (0 : ℤ) ∉ A) :
    ∃ B ⊆ A, #A < 3 * #B ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B := by
  obtain ⟨p, hp, hpN, hp3⟩ := exists_prime_gt_mod_three (∑ a ∈ A, a.natAbs)
  have := Fact.mk hp
  set k := p / 3
  have hpk : p = 3 * k + 2 := by omega
  -- the middle third
  let M : Finset (ZMod p) := (Icc (k + 1) (2 * k + 1)).image (fun i : ℕ => (i : ZMod p))
  have hcast : ∀ i j : ℕ, i < p → j < p → (i : ZMod p) = j → i = j := by
    intro i j hi hj h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact h
  have hMcard : #M = k + 1 := by
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj h
      simp only [coe_Icc, Set.mem_Icc] at hi hj
      exact hcast i j (by omega) (by omega) h
  have hM0 : (0 : ZMod p) ∉ M := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.1 h
    rw [mem_Icc] at hi
    have := hcast i 0 (by omega) (by omega) (by rw [he, Nat.cast_zero])
    omega
  have hMfree : ∀ u ∈ M, ∀ v ∈ M, u + v ∉ M := by
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    obtain ⟨l, hl, he⟩ := mem_image.1 huv
    rw [mem_Icc] at hi hj hl
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show l < p by omega)] at he
    by_cases hij : i + j < p
    · rw [Nat.mod_eq_of_lt hij] at he; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
  -- elements of `A` are nonzero mod `p`
  have hAz : ∀ a ∈ A, (a : ZMod p) ≠ 0 := by
    intro a ha h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hle : a.natAbs ≤ ∑ a ∈ A, a.natAbs := single_le_sum (fun _ _ => Nat.zero_le _) ha
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by rw [Int.natAbs_natCast]; omega)
    exact h0 (this ▸ ha)
  -- each `a` lands in `M` for exactly `k + 1` multipliers `x`
  have hcount : ∀ a ∈ A, #((univ.erase (0 : ZMod p)).filter (fun x => x * (a : ZMod p) ∈ M)) =
      k + 1 := by
    intro a ha
    have e1 : (univ.erase (0 : ZMod p)).filter (fun x => x * (a : ZMod p) ∈ M) =
        univ.filter (fun x => x * (a : ZMod p) ∈ M) := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨fun hx => hM0 ?_, h⟩
        rw [hx, zero_mul] at h; exact h
    have e2 : univ.filter (fun x => x * (a : ZMod p) ∈ M) = M.image (fun y => y * (a : ZMod p)⁻¹) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        exact ⟨x * a, h, by rw [mul_assoc, mul_inv_cancel₀ (hAz a ha), mul_one]⟩
      · rintro ⟨y, hy, rfl⟩
        rwa [mul_assoc, inv_mul_cancel₀ (hAz a ha), mul_one]
    rw [e1, e2, card_image_of_injective _ (mul_left_injective₀ (inv_ne_zero (hAz a ha))), hMcard]
  have hsum : ∑ x ∈ univ.erase (0 : ZMod p), #(A.filter (fun a : ℤ => x * (a : ZMod p) ∈ M)) =
      #A * (k + 1) := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    rw [sum_congr rfl hcount, sum_const, smul_eq_mul]
  have hcard : #(univ.erase (0 : ZMod p)) = 3 * k + 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega
  obtain ⟨x, -, hx⟩ := exists_le_of_sum_le (s := univ.erase (0 : ZMod p))
    ⟨1, mem_erase.2 ⟨one_ne_zero, mem_univ _⟩⟩
    (f := fun _ => #A * (k + 1)) (g := fun x => (3 * k + 1) * #(A.filter (fun a : ℤ => x * (a : ZMod p) ∈ M)))
    (by rw [sum_const, smul_eq_mul, hcard, ← mul_sum, hsum])
  refine ⟨A.filter (fun a : ℤ => x * (a : ZMod p) ∈ M), filter_subset _ _, ?_, ?_⟩
  · have hA1 : 1 ≤ #A := card_pos.2 hA
    by_contra hlt
    push Not at hlt
    nlinarith
  · intro a ha b hb hab
    simp only [mem_filter] at ha hb hab
    have := hMfree _ ha.2 _ hb.2
    rw [Int.cast_add, mul_add] at hab
    exact this hab.2
