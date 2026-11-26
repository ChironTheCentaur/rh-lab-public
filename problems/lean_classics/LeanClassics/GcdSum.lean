import LeanClassics.TotientLogSum
import LeanClassics.CoprimePairs

/-!
# `∑_{a, b ≤ N} gcd(a, b) = (6/π²) N² log N + O(N²)`

`abs_sum_gcd_sub_le`: there is a constant `C` such that for every natural `N ≥ 1`,
`|∑_{1 ≤ a, b ≤ N} gcd(a, b) − (6/π²) N² log N| ≤ C N²`.

Proof. `gcd(a, b) = ∑_{d ∣ gcd(a, b)} φ(d)` (Mathlib's `Nat.sum_totient`) gives
`∑_{a, b ≤ N} gcd(a, b) = ∑_{d ≤ N} φ(d) ⌊N/d⌋²` (`sum_gcd_eq`, with Mathlib's
`Ioc_filter_dvd_card_eq_div`). Each term is `N² φ(d)/d²` up to `φ(d) · 2N/d ≤ 2N`
(`CoprimePairs.sq_term_le`), and `TotientLogSum.abs_sum_totient_div_sq_sub_le` finishes.
-/

open Real Finset

noncomputable section

namespace LeanClassics.GcdSum

/-- `∑_{a, b ≤ N} gcd(a, b) = ∑_{d ≤ N} φ(d) ⌊N/d⌋²`. -/
lemma sum_gcd_eq (N : ℕ) :
    ∑ p ∈ Ioc 0 N ×ˢ Ioc 0 N, Nat.gcd p.1 p.2 = ∑ d ∈ Ioc 0 N, d.totient * (N / d) ^ 2 := by
  have h1 : ∀ p ∈ Ioc 0 N ×ˢ Ioc 0 N, Nat.gcd p.1 p.2 =
      ∑ d ∈ Ioc 0 N, if d ∣ p.1 ∧ d ∣ p.2 then d.totient else 0 := fun p hp => by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have ha' := mem_Ioc.mp ha
    have hg0 : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ ha'.1
    have hgN : Nat.gcd p.1 p.2 ≤ N := (Nat.gcd_le_left _ ha'.1).trans ha'.2
    rw [← sum_filter]
    have hf : {d ∈ Ioc 0 N | d ∣ p.1 ∧ d ∣ p.2} = (Nat.gcd p.1 p.2).divisors := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors, ← Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨h, hg0.ne'⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h hg0, (Nat.le_of_dvd hg0 h).trans hgN⟩, h⟩
    rw [hf, Nat.sum_totient]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, sq]
  congr 1
  have hp : {p ∈ Ioc 0 N ×ˢ Ioc 0 N | d ∣ p.1 ∧ d ∣ p.2} =
      {x ∈ Ioc 0 N | d ∣ x} ×ˢ {x ∈ Ioc 0 N | d ∣ x} := filter_product _ _
  rw [hp, card_product, Nat.Ioc_filter_dvd_card_eq_div]

theorem abs_sum_gcd_sub_le : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |(∑ p ∈ Ioc 0 N ×ˢ Ioc 0 N, Nat.gcd p.1 p.2 : ℝ) - 6 / π ^ 2 * (N : ℝ) ^ 2 * Real.log N|
      ≤ C * (N : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := LeanClassics.TotientLogSum.abs_sum_totient_div_sq_sub_le
  refine ⟨C + 2, fun N hN => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : (∑ p ∈ Ioc 0 N ×ˢ Ioc 0 N, Nat.gcd p.1 p.2 : ℝ) =
      ∑ d ∈ Ioc 0 N, (d.totient : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast sum_gcd_eq N
  rw [hS]
  set T := ∑ d ∈ Ioc 0 N, (d.totient : ℝ) / (d : ℝ) ^ 2
  have hE : |∑ d ∈ Ioc 0 N, (d.totient : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 * T| ≤
      2 * (N : ℝ) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ d ∈ Ioc 0 N, |(d.totient : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 -
        (N : ℝ) ^ 2 * ((d.totient : ℝ) / (d : ℝ) ^ 2)| ≤ 2 * N := fun d hd => by
      have hd0 : 0 < d := (mem_Ioc.mp hd).1
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
      have e : (d.totient : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 -
          (N : ℝ) ^ 2 * ((d.totient : ℝ) / (d : ℝ) ^ 2) =
          (d.totient : ℝ) * (((N / d : ℕ) : ℝ) ^ 2 - ((N : ℝ) / d) ^ 2) := by
        field_simp
      rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hφ : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      calc (d.totient : ℝ) * |((N / d : ℕ) : ℝ) ^ 2 - ((N : ℝ) / d) ^ 2|
          ≤ d * (2 * ((N : ℝ) / d)) :=
            mul_le_mul hφ (LeanClassics.CoprimePairs.sq_term_le hd0) (abs_nonneg _) hdr.le
        _ = 2 * N := by field_simp
    refine (sum_le_sum hb).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
    simp only [tsub_zero]
    ring
  have hT : |T - 6 / π ^ 2 * Real.log N| ≤ C := hC N hN
  have h2 : |(N : ℝ) ^ 2 * T - 6 / π ^ 2 * (N : ℝ) ^ 2 * Real.log N| ≤ C * (N : ℝ) ^ 2 := by
    have e : (N : ℝ) ^ 2 * T - 6 / π ^ 2 * (N : ℝ) ^ 2 * Real.log N =
        (N : ℝ) ^ 2 * (T - 6 / π ^ 2 * Real.log N) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hT (by positivity)
  calc |∑ d ∈ Ioc 0 N, (d.totient : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 -
          6 / π ^ 2 * (N : ℝ) ^ 2 * Real.log N|
      ≤ |∑ d ∈ Ioc 0 N, (d.totient : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 * T| +
        |(N : ℝ) ^ 2 * T - 6 / π ^ 2 * (N : ℝ) ^ 2 * Real.log N| := abs_sub_le _ _ _
    _ ≤ 2 * (N : ℝ) ^ 2 + C * (N : ℝ) ^ 2 := add_le_add hE h2
    _ = (C + 2) * (N : ℝ) ^ 2 := by ring

end LeanClassics.GcdSum
