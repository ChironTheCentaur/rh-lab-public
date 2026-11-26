import Mathlib

/-!
# `C(2p − 1, p − 1) ≡ 1 (mod p²)` for primes `p ≥ 3`

`choose_two_mul_sub_one_modEq`: for every prime `p ≥ 3`, `C(2p − 1, p − 1) ≡ 1 (mod p²)`.

Proof. `C(2p − 1, p − 1) (p − 1)! = ∏_{k = 1}^{p − 1} (p + k)` (Mathlib's
`choose_mul_factorial_mul_factorial` and `factorial_mul_ascFactorial`). In `ℤ/p²ℤ` each `k` is a
unit `u_k`, and `p² = 0`, so `∏ (k + p) = ∏ k · ∏ (1 + p u_k⁻¹) = ∏ k · (1 + p ∑ u_k⁻¹)`
(`prod_one_add`). Reducing mod `p`,
`∑ u_k⁻¹ ↦ ∑_{k = 1}^{p − 1} k^{p − 2} = ∑_{x ∈ ℤ/pℤ} x^{p − 2} = 0`
(Mathlib's `FiniteField.sum_pow_lt_card_sub_one`, as `p − 2 < p − 1`), so `p ∑ u_k⁻¹ = 0` in
`ℤ/p²ℤ`; cancel the unit `(p − 1)!`.
-/

open Finset

namespace LeanClassics.CentralBinomCongr

lemma choose_mul_factorial {p : ℕ} (hp : 1 ≤ p) :
    (2 * p - 1).choose (p - 1) * (p - 1).factorial = ∏ i ∈ range (p - 1), (p + 1 + i) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * p - 1) (k := p - 1) (by omega)
  have h2 := Nat.factorial_mul_ascFactorial p (p - 1)
  rw [show 2 * p - 1 - (p - 1) = p by omega] at h1
  rw [show p + (p - 1) = 2 * p - 1 by omega, ← h1] at h2
  rw [← Nat.ascFactorial_eq_prod_range]
  have hpf : 0 < p.factorial := Nat.factorial_pos p
  nlinarith [h2]

lemma prod_one_add {R : Type*} [CommRing R] (P : R) (hP : P ^ 2 = 0) (x : ℕ → R) (s : Finset ℕ) :
    ∏ i ∈ s, (1 + P * x i) = 1 + P * ∑ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    linear_combination (x a * ∑ i ∈ s, x i) * hP

lemma coprime_sq {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) : k.Coprime (p ^ 2) :=
  Nat.Coprime.pow_right 2 ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
    (Nat.not_dvd_of_pos_of_lt hk0 hkp))))

lemma sum_pow_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ZMod p) ^ (p - 2) = 0 := by
  have := Fact.mk hp
  have h0 : ∑ x : ZMod p, x ^ (p - 2) = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) (p - 2) (by rw [ZMod.card]; omega)
  have h1 : ∑ k ∈ range p, ((k : ℕ) : ZMod p) ^ (p - 2) = ∑ x : ZMod p, x ^ (p - 2) := by
    refine sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) (fun _ _ => mem_univ _)
      (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun k hk => ?_)
      (fun x _ => ZMod.natCast_zmod_val x)
      fun _ _ => rfl
    exact ZMod.val_natCast_of_lt (mem_range.mp hk)
  have hr : range p = range (p - 1 + 1) := by congr 1; omega
  rw [hr, sum_range_succ'] at h1
  rw [← h0, ← h1]
  have hz : ((0 : ℕ) : ZMod p) ^ (p - 2) = 0 := by
    rw [Nat.cast_zero, zero_pow (by omega)]
  rw [hz, add_zero]

/-- `C(2p − 1, p − 1) ≡ 1 (mod p²)` for primes `p ≥ 3`. -/
theorem choose_two_mul_sub_one_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 2] := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  set R := ZMod (p ^ 2)
  have hP : (p : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  set u : ℕ → Rˣ := fun i => if h : i < p - 1 then
    ZMod.unitOfCoprime (i + 1) (coprime_sq hp (Nat.succ_pos i) (by omega)) else 1
  have hu : ∀ i ∈ range (p - 1), ((u i : Rˣ) : R) = ((i + 1 : ℕ) : R) := fun i hi => by
    simp only [u, dif_pos (mem_range.mp hi), ZMod.coe_unitOfCoprime]
  have hprod : (((∏ i ∈ range (p - 1), (p + 1 + i) : ℕ)) : R) =
      (((p - 1).factorial : ℕ) : R) *
        (1 + (p : R) * ∑ i ∈ range (p - 1), (((u i)⁻¹ : Rˣ) : R)) := by
    rw [← prod_one_add (p : R) hP, ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [mul_add, mul_one, mul_left_comm, ← hu i hi, Units.mul_inv, mul_one, hu i hi]
    push_cast
    ring
  have hsum : (p : R) * ∑ i ∈ range (p - 1), (((u i)⁻¹ : Rˣ) : R) = 0 := by
    set y := ∑ i ∈ range (p - 1), (((u i)⁻¹ : Rˣ) : R)
    have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    set f := ZMod.castHom hdvd (ZMod p)
    have himg : f y = 0 := by
      rw [map_sum, ← sum_pow_zmod hp hp3]
      refine sum_congr rfl fun i hi => ?_
      have hne : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by have := mem_range.mp hi; omega)
      have h1 : f (((u i)⁻¹ : Rˣ) : R) * ((i + 1 : ℕ) : ZMod p) = 1 := by
        rw [← map_natCast f, ← map_mul, ← hu i hi, Units.inv_mul, map_one]
      have h2 : ((i + 1 : ℕ) : ZMod p) ^ (p - 2) * ((i + 1 : ℕ) : ZMod p) = 1 := by
        rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hne
      exact mul_right_cancel₀ hne (h1.trans h2.symm)
    have hval : p ∣ y.val := by
      rw [← ZMod.natCast_eq_zero_iff, ← himg, ← ZMod.natCast_zmod_val y, map_natCast,
        ZMod.natCast_zmod_val]
    obtain ⟨m, hm⟩ := hval
    rw [← ZMod.natCast_zmod_val y, hm, Nat.cast_mul, ← mul_assoc, ← sq, hP, zero_mul]
  have hfu : IsUnit (((p - 1).factorial : ℕ) : R) :=
    (ZMod.unitOfCoprime _ (Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.Prime.dvd_factorial hp |>.not.mpr
        (by omega)))))).isUnit
  have hmain := choose_mul_factorial (p := p) (by omega)
  have hc := congrArg (fun n : ℕ => (n : R)) hmain
  rw [Nat.cast_mul] at hc
  rw [hprod, hsum, add_zero, mul_one, mul_comm] at hc
  have := hfu.mul_left_cancel (hc.trans (mul_one _).symm)
  rw [this, Nat.cast_one]

end LeanClassics.CentralBinomCongr
