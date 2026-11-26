import LeanClassics.CentralBinomCube

/-!
# `C(np − 1, p − 1) ≡ 1` and `C(np, p) ≡ n (mod p³)` for primes `p ≥ 5`

`choose_mul_sub_one_modEq_cube`: for every prime `p ≥ 5` and every `n ≥ 1`,
`C(np − 1, p − 1) ≡ 1 (mod p³)`.

`choose_mul_modEq_cube`: for every prime `p ≥ 5` and every `n ≥ 1`, `C(np, p) ≡ n (mod p³)`.

The case `n = 2` is `CentralBinomCube.choose_two_mul_sub_one_modEq_cube`.

Proof. `C(np − 1, p − 1) (p − 1)! = ∏_{k = 1}^{p − 1} (np − k)` (Mathlib's
`Nat.descFactorial_eq_factorial_mul_choose`). In `ℤ/p³ℤ`, with `w_k = k⁻¹` and `P = −np`,
`np − k = −k (1 + P w_k)`, and `p − 1` is even, so the product is `(p − 1)! ∏ (1 + P w_k)`. Then
`2 ∏ (1 + P w_k) = 2 + 2P S₁ + P² (S₁² − S₂)` (`CentralBinomCube.two_mul_prod_one_add`),
`S₁ = ∑ w_k`, `S₂ = ∑ w_k²`, and `p S₁ = 0`, `p² S₂ = 0` exactly as in `CentralBinomCube`.
`C(np, p) = n C(np − 1, p − 1)` (Mathlib's `Nat.add_one_mul_choose_eq`).
-/

open Finset

namespace LeanClassics.ChooseMulPrime

open LeanClassics.CentralBinomCongr (coprime_sq)
open LeanClassics.CentralBinomCube (two_mul_prod_one_add sum_pow_zmod exists_eq_mul)

/-- `C(np − 1, p − 1) ≡ 1 (mod p³)` for primes `p ≥ 5` and `n ≥ 1`. -/
theorem choose_mul_sub_one_modEq_cube {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    (n * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  have := Fact.mk hp
  have hnp : p ≤ n * p := Nat.le_mul_of_pos_left p hn
  rw [← ZMod.natCast_eq_natCast_iff]
  set R := ZMod (p ^ 3)
  have hP : (p : R) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hdvd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  set f := ZMod.castHom hdvd (ZMod p)
  have hcop : ∀ i, i < p - 1 → (i + 1).Coprime (p ^ 3) := fun i hi =>
    Nat.Coprime.pow_right 3 (Nat.Coprime.coprime_dvd_right (dvd_pow_self p two_ne_zero)
      (coprime_sq hp (Nat.succ_pos i) (by omega)))
  set u : ℕ → Rˣ := fun i => if h : i < p - 1 then ZMod.unitOfCoprime (i + 1) (hcop i h) else 1
  set w : ℕ → R := fun i => ((u i)⁻¹ : Rˣ)
  have hu : ∀ i, i < p - 1 → ((u i : Rˣ) : R) = ((i + 1 : ℕ) : R) := fun i hi => by
    simp only [u, dif_pos hi, ZMod.coe_unitOfCoprime]
  have hw : ∀ i, i < p - 1 → w i * ((i + 1 : ℕ) : R) = 1 := fun i hi => by
    simp only [w]; rw [← hu i hi, Units.inv_mul]
  have hne : ∀ i, i < p - 1 → ((i + 1 : ℕ) : ZMod p) ≠ 0 := fun i hi => by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have hfw : ∀ i, i < p - 1 → f (w i) * ((i + 1 : ℕ) : ZMod p) = 1 := fun i hi => by
    rw [← map_natCast f, ← map_mul, hw i hi, map_one]
  have hpow : ∀ i, i < p - 1 → ((i + 1 : ℕ) : ZMod p) ^ (p - 1) = 1 := fun i hi =>
    ZMod.pow_card_sub_one_eq_one (hne i hi)
  -- `p² S₂ = 0`
  have hS2 : (p : R) ^ 2 * ∑ i ∈ range (p - 1), w i ^ 2 = 0 := by
    obtain ⟨z, hz⟩ := exists_eq_mul (p := p) (a := 3) (by norm_num) (∑ i ∈ range (p - 1), w i ^ 2)
      (by
        rw [map_sum, ← sum_pow_zmod hp (m := p - 3) (by omega) (by omega)]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        refine mul_right_cancel₀ (pow_ne_zero 2 (hne i hi')) ?_
        rw [map_pow, ← mul_pow, hfw i hi', one_pow, ← pow_add,
          show p - 3 + 2 = p - 1 by omega, hpow i hi'])
    rw [hz, ← mul_assoc, ← pow_succ, hP, zero_mul]
  -- `p S₁ = 0`
  have hpair : ∀ i, i < p - 1 → w i + w (p - 1 - 1 - i) = p * (w i * w (p - 1 - 1 - i)) :=
    fun i hi => by
      have hj : p - 1 - 1 - i < p - 1 := by omega
      have hsum : ((i + 1 : ℕ) : R) + ((p - 1 - 1 - i + 1 : ℕ) : R) = p := by
        rw [← Nat.cast_add, show i + 1 + (p - 1 - 1 - i + 1) = p by omega]
      calc w i + w (p - 1 - 1 - i)
          = w i * (w (p - 1 - 1 - i) * ((p - 1 - 1 - i + 1 : ℕ) : R)) +
            w (p - 1 - 1 - i) * (w i * ((i + 1 : ℕ) : R)) := by rw [hw _ hj, hw _ hi]; ring
        _ = (w i * w (p - 1 - 1 - i)) * (((i + 1 : ℕ) : R) + ((p - 1 - 1 - i + 1 : ℕ) : R)) := by
          ring
        _ = p * (w i * w (p - 1 - 1 - i)) := by rw [hsum]; ring
  have hu2 : IsUnit (2 : R) := by
    have h := (ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right 3 ((Nat.coprime_primes
      Nat.prime_two hp).mpr (by omega)))).isUnit
    simpa using h
  have hS1 : (p : R) * ∑ i ∈ range (p - 1), w i = 0 := by
    have h2S : 2 * ∑ i ∈ range (p - 1), w i =
        p * ∑ i ∈ range (p - 1), w i * w (p - 1 - 1 - i) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [← sum_range_reflect]
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i hi => hpair i (mem_range.mp hi)
    obtain ⟨z, hz⟩ := exists_eq_mul (p := p) (a := 3) (by norm_num)
      (∑ i ∈ range (p - 1), w i * w (p - 1 - 1 - i))
      (by
        rw [map_sum]
        have hs := sum_pow_zmod hp (m := p - 3) (by omega) (by omega)
        rw [← neg_eq_zero, ← sum_neg_distrib] at hs
        rw [← hs]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        have hj : p - 1 - 1 - i < p - 1 := by omega
        have hneg : ((p - 1 - 1 - i + 1 : ℕ) : ZMod p) = -((i + 1 : ℕ) : ZMod p) := by
          rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show p - 1 - 1 - i + 1 + (i + 1) = p by
            omega, ZMod.natCast_self]
        refine mul_right_cancel₀ (mul_ne_zero (hne i hi') (hne _ hj)) ?_
        rw [map_mul, mul_mul_mul_comm, hfw i hi', hfw _ hj, one_mul, hneg]
        have h3 := hpow i hi'
        rw [show p - 1 = p - 3 + 1 + 1 by omega, pow_succ, pow_succ] at h3
        linear_combination -h3)
    have h2 : (2 : R) * ((p : R) * ∑ i ∈ range (p - 1), w i) = 0 := by
      rw [mul_left_comm, h2S, hz, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, hP, zero_mul]
    exact (hu2.mul_right_eq_zero).mp h2
  -- the product
  set P : R := -((n : R) * p)
  have hP3 : P ^ 3 = 0 := by
    simp only [P]; rw [neg_pow, mul_pow, hP, mul_zero, mul_zero]
  have hev : Even (p - 1) := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact ⟨(p - 1) / 2, by omega⟩
  have hprod : (((∏ i ∈ range (p - 1), (n * p - 1 - i) : ℕ)) : R) =
      (((p - 1).factorial : ℕ) : R) * ∏ i ∈ range (p - 1), (1 + P * w i) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Nat.cast_prod]
    have e : ∀ i ∈ range (p - 1), (((n * p - 1 - i : ℕ)) : R) =
        (-1) * (((i + 1 : ℕ) : R) * (1 + P * w i)) := fun i hi => by
      have hi' := mem_range.mp hi
      rw [show n * p - 1 - i = n * p - (i + 1) by omega, Nat.cast_sub (by omega), Nat.cast_mul]
      simp only [P]
      have := hw i hi'
      push_cast [Nat.cast_mul] at this ⊢
      linear_combination (-((n : R) * p)) * this
    rw [prod_congr rfl e, prod_mul_distrib, prod_const, card_range, hev.neg_one_pow, one_mul,
      prod_mul_distrib]
  have hmain : 2 * (((∏ i ∈ range (p - 1), (n * p - 1 - i) : ℕ)) : R) =
      2 * (((p - 1).factorial : ℕ) : R) := by
    rw [hprod, mul_left_comm, two_mul_prod_one_add P hP3 w]
    have h1 : P * ∑ i ∈ range (p - 1), w i = 0 := by
      simp only [P]; rw [neg_mul, mul_assoc, hS1, mul_zero, neg_zero]
    have h2 : P ^ 2 * ((∑ i ∈ range (p - 1), w i) ^ 2 - ∑ i ∈ range (p - 1), w i ^ 2) = 0 := by
      rw [mul_sub, ← mul_pow, h1, zero_pow two_ne_zero, zero_sub, neg_eq_zero]
      simp only [P]; rw [neg_sq, mul_pow, mul_assoc, hS2, mul_zero]
    rw [mul_assoc 2 P, h1, h2]
    ring
  have hfu : IsUnit (((p - 1).factorial : ℕ) : R) :=
    (ZMod.unitOfCoprime _ (Nat.Coprime.pow_right 3 (Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.Prime.dvd_factorial hp |>.not.mpr
        (by omega)))))).isUnit
  have hc : (n * p - 1).choose (p - 1) * (p - 1).factorial =
      ∏ i ∈ range (p - 1), (n * p - 1 - i) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hc' : (2 : R) * ((((n * p - 1).choose (p - 1) : ℕ) : R) * (((p - 1).factorial : ℕ) : R)) =
      2 * (((∏ i ∈ range (p - 1), (n * p - 1 - i) : ℕ)) : R) := by
    rw [← Nat.cast_mul, hc]
  have h1 := hu2.mul_left_cancel ((hc'.trans hmain).trans (by ring) :
    (2 : R) * (((n * p - 1).choose (p - 1) : ℕ) * (((p - 1).factorial : ℕ) : R)) =
      2 * (1 * (((p - 1).factorial : ℕ) : R)))
  rw [hfu.mul_right_cancel h1, Nat.cast_one]

/-- `C(np, p) ≡ n (mod p³)` for primes `p ≥ 5` and `n ≥ 1`. -/
theorem choose_mul_modEq_cube {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    (n * p).choose p ≡ n [MOD p ^ 3] := by
  have hnp : p ≤ n * p := Nat.le_mul_of_pos_left p hn
  have h := Nat.add_one_mul_choose_eq (n * p - 1) (p - 1)
  rw [show n * p - 1 + 1 = n * p by omega, show p - 1 + 1 = p by omega] at h
  have e : (n * p).choose p = n * (n * p - 1).choose (p - 1) := by
    refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
    rw [mul_comm p ((n * p).choose p), ← h]
    ring
  rw [e]
  simpa using (choose_mul_sub_one_modEq_cube hp hp5 hn).mul_left n

end LeanClassics.ChooseMulPrime
