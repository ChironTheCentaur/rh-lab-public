import LeanClassics.SquarefreeCount

/-!
# Coprime pairs: `#{(a, b) ∈ [1, N]² : gcd(a, b) = 1} = 6N²/π² + O(N log N)`

`abs_card_coprime_sub_le`: for `N ≥ 1`,
`|#{(a, b) : 1 ≤ a, b ≤ N, gcd(a, b) = 1} − 6N²/π²| ≤ N (2 log N + 3)`.

Proof. `∑_{d ∣ n} μ(d) = [n = 1]` (Mathlib's `moebius_mul_coe_zeta`) gives
`#{coprime pairs} = ∑_{d ≤ N} μ(d) ⌊N/d⌋²` (`card_coprime_eq`, with Mathlib's
`Ioc_filter_dvd_card_eq_div`). Each term is `μ(d) N²/d²` up to `2N/d`; the sum of these errors
is at most `2N (1 + log N)` (Mathlib's `harmonic_le_one_add_log`), and
`N² |6/π² − ∑_{d ≤ N} μ(d)/d²| ≤ N` (`SquarefreeCount.tail_le`).
-/

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.CoprimePairs

open LeanClassics.SquarefreeCount (tail_le)

/-- `∑_{d ∣ n} μ(d) = [n = 1]`. -/
lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  exact h

/-- `#{(a, b) ∈ [1, N]² : gcd(a, b) = 1} = ∑_{d ≤ N} μ(d) ⌊N/d⌋²`. -/
lemma card_coprime_eq (N : ℕ) :
    ((#{p ∈ Ioc 0 N ×ˢ Ioc 0 N | Nat.Coprime p.1 p.2} : ℕ) : ℤ) =
      ∑ d ∈ Ioc 0 N, (μ d : ℤ) * ((N / d : ℕ) : ℤ) ^ 2 := by
  rw [card_filter]
  push_cast
  have h1 : ∀ p ∈ Ioc 0 N ×ˢ Ioc 0 N, (if Nat.Coprime p.1 p.2 then (1 : ℤ) else 0) =
      ∑ d ∈ Ioc 0 N, if d ∣ p.1 ∧ d ∣ p.2 then (μ d : ℤ) else 0 := fun p hp => by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have ha' := mem_Ioc.mp ha
    have hb' := mem_Ioc.mp hb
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
    rw [hf, sum_moebius_divisors]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, sq]
  congr 1
  have hp : {p ∈ Ioc 0 N ×ˢ Ioc 0 N | d ∣ p.1 ∧ d ∣ p.2} =
      {x ∈ Ioc 0 N | d ∣ x} ×ˢ {x ∈ Ioc 0 N | d ∣ x} := filter_product _ _
  rw [hp, card_product, Nat.Ioc_filter_dvd_card_eq_div]
  push_cast
  ring

/-- `|K² − x²| ≤ 2x` for `K = ⌊x⌋`, `x = N/d`. -/
lemma sq_term_le {N d : ℕ} (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) ^ 2 - ((N : ℝ) / d) ^ 2| ≤ 2 * ((N : ℝ) / d) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have h2 : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := N) hd
    have h3 : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
    rw [div_sub_one hdr.ne', div_lt_iff₀ hdr]
    linarith
  have h0 : (0 : ℝ) ≤ ((N / d : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_card_coprime_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |(#{p ∈ Ioc 0 N ×ˢ Ioc 0 N | Nat.Coprime p.1 p.2} : ℝ) - 6 * (N : ℝ) ^ 2 / π ^ 2| ≤
      N * (2 * Real.log N + 3) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hC : (#{p ∈ Ioc 0 N ×ˢ Ioc 0 N | Nat.Coprime p.1 p.2} : ℝ) =
      ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (card_coprime_eq N)
    push_cast at this
    exact this
  set S := ∑ d ∈ Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2
  have hmain : |(#{p ∈ Ioc 0 N ×ˢ Ioc 0 N | Nat.Coprime p.1 p.2} : ℝ) - (N : ℝ) ^ 2 * S| ≤
      2 * N * (1 + Real.log N) := by
    rw [hC, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ d ∈ Ioc 0 N, |(μ d : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 -
        (N : ℝ) ^ 2 * ((μ d : ℝ) / (d : ℝ) ^ 2)| ≤ 2 * N * (1 / (d : ℝ)) := fun d hd => by
      have hd0 : 0 < d := (mem_Ioc.mp hd).1
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
      have e : (μ d : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 * ((μ d : ℝ) / (d : ℝ) ^ 2) =
          (μ d : ℝ) * (((N / d : ℕ) : ℝ) ^ 2 - ((N : ℝ) / d) ^ 2) := by
        field_simp
      rw [e, abs_mul]
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      calc |(μ d : ℝ)| * |((N / d : ℕ) : ℝ) ^ 2 - ((N : ℝ) / d) ^ 2|
          ≤ 1 * (2 * ((N : ℝ) / d)) := mul_le_mul hμ (sq_term_le hd0) (abs_nonneg _) zero_le_one
        _ = 2 * N * (1 / (d : ℝ)) := by ring
    refine (sum_le_sum hb).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hH : ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc, show Icc 1 N = Ioc 0 N by ext; simp; omega]
      push_cast
      simp [one_div]
    rw [hH]
    exact harmonic_le_one_add_log N
  have hT := tail_le hN
  have h2 : |(N : ℝ) ^ 2 * S - 6 * (N : ℝ) ^ 2 / π ^ 2| ≤ (N : ℝ) := by
    have e : (N : ℝ) ^ 2 * S - 6 * (N : ℝ) ^ 2 / π ^ 2 = -((N : ℝ) ^ 2 * (6 / π ^ 2 - S)) := by
      ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ) ^ 2 * |6 / π ^ 2 - S| ≤ (N : ℝ) ^ 2 * (1 / N) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = (N : ℝ) := by field_simp
  calc |(#{p ∈ Ioc 0 N ×ˢ Ioc 0 N | Nat.Coprime p.1 p.2} : ℝ) - 6 * (N : ℝ) ^ 2 / π ^ 2|
      ≤ |(#{p ∈ Ioc 0 N ×ˢ Ioc 0 N | Nat.Coprime p.1 p.2} : ℝ) - (N : ℝ) ^ 2 * S| +
        |(N : ℝ) ^ 2 * S - 6 * (N : ℝ) ^ 2 / π ^ 2| := abs_sub_le _ _ _
    _ ≤ 2 * N * (1 + Real.log N) + N := add_le_add hmain h2
    _ = N * (2 * Real.log N + 3) := by ring

end LeanClassics.CoprimePairs
