import LeanClassics.CentralBinomCube

/-!
# `p² ∣ ∑_{k = 1}^{p − 1} (p − 1)!/k` for primes `p ≥ 5`

`sq_dvd_sum_factorial_div`: for every prime `p ≥ 5`, `p²` divides
`∑_{k = 1}^{p − 1} (p − 1)!/k`, the numerator of `H(p − 1) = ∑_{k = 1}^{p − 1} 1/k` over the
common denominator `(p − 1)!`.

Proof. In `ℤ/p²ℤ`, with `w_k = k⁻¹`, pairing `k` with `p − k` gives
`w_k + w_{p − k} = p w_k w_{p − k}`, so `2 ∑ w_k = p ∑ w_k w_{p − k}`. Mod `p`,
`w_k w_{p − k} ↦ −k^{p − 3}` and `∑_{k = 1}^{p − 1} k^{p − 3} ≡ 0 (mod p)`
(`CentralBinomCube.sum_pow_zmod`), so `2 ∑ w_k = 0`, and `2` is a unit. Finally
`(p − 1)!/k = (p − 1)! w_k` in `ℤ/p²ℤ`.
-/

open Finset

namespace LeanClassics.HarmonicCongr

open LeanClassics.CentralBinomCongr (coprime_sq)
open LeanClassics.CentralBinomCube (sum_pow_zmod exists_eq_mul)

/-- `p² ∣ ∑_{k = 1}^{p − 1} (p − 1)!/k` for primes `p ≥ 5`. -/
theorem sq_dvd_sum_factorial_div {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 2 ∣ ∑ i ∈ range (p - 1), (p - 1).factorial / (i + 1) := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  set R := ZMod (p ^ 2)
  have hP : (p : R) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
  set f := ZMod.castHom hdvd (ZMod p)
  have hcop : ∀ i, i < p - 1 → (i + 1).Coprime (p ^ 2) := fun i hi =>
    Nat.Coprime.pow_right 2 (Nat.Coprime.coprime_dvd_right (dvd_pow_self p two_ne_zero)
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
  have hS1 : ∑ i ∈ range (p - 1), w i = 0 := by
    have h2S : 2 * ∑ i ∈ range (p - 1), w i =
        p * ∑ i ∈ range (p - 1), w i * w (p - 1 - 1 - i) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [← sum_range_reflect]
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i hi => hpair i (mem_range.mp hi)
    obtain ⟨z, hz⟩ := exists_eq_mul (p := p) (a := 2) (by norm_num)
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
    have h2 : (2 : R) * ∑ i ∈ range (p - 1), w i = 0 := by
      rw [h2S, hz, ← mul_assoc, ← pow_two, hP, zero_mul]
    have hu2 : IsUnit (2 : R) := by
      have h := (ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right 2 ((Nat.coprime_primes
        Nat.prime_two hp).mpr (by omega)))).isUnit
      simpa using h
    exact (hu2.mul_right_eq_zero).mp h2
  rw [Nat.cast_sum]
  have e : ∀ i ∈ range (p - 1), (((p - 1).factorial / (i + 1) : ℕ) : R) =
      (((p - 1).factorial : ℕ) : R) * w i := fun i hi => by
    have hi' := mem_range.mp hi
    have hd : i + 1 ∣ (p - 1).factorial := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
    have hc : (((p - 1).factorial / (i + 1) : ℕ) : R) * ((i + 1 : ℕ) : R) =
        (((p - 1).factorial : ℕ) : R) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
    rw [← hc, mul_assoc, mul_comm ((i + 1 : ℕ) : R), hw i hi', mul_one]
  rw [sum_congr rfl e, ← mul_sum, hS1, mul_zero]

end LeanClassics.HarmonicCongr
