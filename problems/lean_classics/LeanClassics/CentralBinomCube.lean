import LeanClassics.CentralBinomCongr

/-!
# `C(2p − 1, p − 1) ≡ 1 (mod p³)` for primes `p ≥ 5`

`choose_two_mul_sub_one_modEq_cube`: for every prime `p ≥ 5`, `C(2p − 1, p − 1) ≡ 1 (mod p³)`.

Proof. As in `CentralBinomCongr`, `C(2p − 1, p − 1) (p − 1)! = ∏_{k = 1}^{p − 1} (k + p)`. In
`ℤ/p³ℤ`, with `w_k = k⁻¹`, `2 ∏ (1 + p w_k) = 2 + 2p S₁ + p² (S₁² − S₂)`, `S₁ = ∑ w_k`,
`S₂ = ∑ w_k²` (`two_mul_prod_one_add`). Pairing `k` with `p − k`,
`w_k + w_{p − k} = p w_k w_{p − k}`, so `2 S₁ = p ∑ w_k w_{p − k}`; mod `p`,
`w_k w_{p − k} ↦ −k^{p − 3}` and `w_k² ↦ k^{p − 3}`, and
`∑_{k = 1}^{p − 1} k^{p − 3} ≡ 0 (mod p)` (Mathlib's `FiniteField.sum_pow_lt_card_sub_one`). Hence
`p S₁ = 0` and `p² S₂ = 0` in `ℤ/p³ℤ`, and `2` and `(p − 1)!` are units there.
-/

open Finset

namespace LeanClassics.CentralBinomCube

open LeanClassics.CentralBinomCongr (choose_mul_factorial coprime_sq)

lemma two_mul_prod_one_add {R : Type*} [CommRing R] (P : R) (hP : P ^ 3 = 0) (x : ℕ → R)
    (s : Finset ℕ) :
    2 * ∏ i ∈ s, (1 + P * x i) =
      2 + 2 * P * ∑ i ∈ s, x i + P ^ 2 * ((∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, mul_left_comm, ih]
    linear_combination (x a * ((∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2)) * hP

lemma sum_pow_zmod {p : ℕ} (hp : p.Prime) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < p - 1) :
    ∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ZMod p) ^ m = 0 := by
  have := Fact.mk hp
  have h0 : ∑ x : ZMod p, x ^ m = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) m (by rw [ZMod.card]; omega)
  have h1 : ∑ k ∈ range p, ((k : ℕ) : ZMod p) ^ m = ∑ x : ZMod p, x ^ m := by
    refine sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) (fun _ _ => mem_univ _)
      (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun k hk => ?_)
      (fun x _ => ZMod.natCast_zmod_val x) fun _ _ => rfl
    exact ZMod.val_natCast_of_lt (mem_range.mp hk)
  have hr : range p = range (p - 1 + 1) := by congr 1; omega
  rw [hr, sum_range_succ'] at h1
  rw [← h0, ← h1]
  have hz : ((0 : ℕ) : ZMod p) ^ m = 0 := by rw [Nat.cast_zero, zero_pow (by omega)]
  rw [hz, add_zero]

/-- In `ℤ/p^aℤ`, an element that vanishes mod `p` is `p` times something. -/
lemma exists_eq_mul {p a : ℕ} [NeZero (p ^ a)] (ha : 1 ≤ a) (y : ZMod (p ^ a))
    (hy : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) y = 0) :
    ∃ z : ZMod (p ^ a), y = p * z := by
  have hval : p ∣ y.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← hy, ← ZMod.natCast_zmod_val y, map_natCast,
      ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := hval
  exact ⟨m, by rw [← ZMod.natCast_zmod_val y, hm, Nat.cast_mul]⟩

/-- `C(2p − 1, p − 1) ≡ 1 (mod p³)` for primes `p ≥ 5`. -/
theorem choose_two_mul_sub_one_modEq_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  have := Fact.mk hp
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
  -- `p S₂ ∈ p² R`: `S₂ ↦ ∑ k^{p − 3} = 0`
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
  -- `2 S₁ = p ∑ w_k w_{p − k}` and `∑ w_k w_{p − k} ∈ p R`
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
    have hu2 : IsUnit (2 : R) := by
      have h := (ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right 3 ((Nat.coprime_primes
        Nat.prime_two hp).mpr (by omega)))).isUnit
      simpa using h
    exact (hu2.mul_right_eq_zero).mp h2
  -- assemble
  have hprod : 2 * (((∏ i ∈ range (p - 1), (p + 1 + i) : ℕ)) : R) =
      2 * (((p - 1).factorial : ℕ) : R) := by
    have e1 : (((∏ i ∈ range (p - 1), (p + 1 + i) : ℕ)) : R) =
        (((p - 1).factorial : ℕ) : R) * ∏ i ∈ range (p - 1), (1 + (p : R) * w i) := by
      rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Nat.cast_prod,
        ← prod_mul_distrib]
      refine prod_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [mul_add, mul_one, mul_left_comm, mul_comm ((i + 1 : ℕ) : R) (w i), hw i hi', mul_one]
      push_cast
      ring
    rw [e1, mul_left_comm, two_mul_prod_one_add (p : R) hP w, mul_assoc 2, hS1]
    have : (p : R) ^ 2 * ((∑ i ∈ range (p - 1), w i) ^ 2 - ∑ i ∈ range (p - 1), w i ^ 2) = 0 := by
      rw [mul_sub, hS2, sub_zero, ← mul_pow, hS1, zero_pow two_ne_zero]
    rw [this]
    ring
  have hfu : IsUnit (((p - 1).factorial : ℕ) : R) :=
    (ZMod.unitOfCoprime _ (Nat.Coprime.pow_right 3 (Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.Prime.dvd_factorial hp |>.not.mpr
        (by omega)))))).isUnit
  have hu2 : IsUnit (2 : R) := by
    have h := (ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right 3 ((Nat.coprime_primes
      Nat.prime_two hp).mpr (by omega)))).isUnit
    simpa using h
  have hmain := choose_mul_factorial (p := p) (by omega)
  have hc := congrArg (fun n : ℕ => (2 : R) * (n : R)) hmain
  rw [Nat.cast_mul] at hc
  have h1 := hu2.mul_left_cancel (hc.trans hprod)
  have h2 := hfu.mul_right_cancel (h1.trans (one_mul _).symm)
  rw [h2, Nat.cast_one]

end LeanClassics.CentralBinomCube
