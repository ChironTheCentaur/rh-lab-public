import LeanClassics.TwoPowOmega
import LeanClassics.CoprimePairs

/-!
# `#{n ≤ N : gcd(n, m) = 1} = N φ(m)/m + O(2^{ω(m)})`

`abs_card_coprime_sub_le`: for every natural `m ≠ 0` and every natural `N`,
`|#{1 ≤ n ≤ N : gcd(n, m) = 1} − N φ(m)/m| ≤ 2^{ω(m)}`, where `φ` is `Nat.totient` and `ω(m)` the
number of distinct prime factors (Mathlib's `ArithmeticFunction.cardDistinctFactors`).

`card_coprime_eq`: `#{1 ≤ n ≤ N : gcd(n, m) = 1} = ∑_{d ∣ m} μ(d) ⌊N/d⌋` for `m ≠ 0`,
and `totient_eq_sum`: `φ(m) = ∑_{d ∣ m} μ(d) (m/d)` (the case `N = m`).

Proof. `[gcd(n, m) = 1] = ∑_{d ∣ gcd(n, m)} μ(d)` (`CoprimePairs.sum_moebius_divisors`);
swap the sums and count multiples of `d` (Mathlib's `Nat.Ioc_filter_dvd_card_eq_div`). Each
term then moves by at most `|μ(d)| ≤ μ(d)²`, and `∑_{d ∣ m} μ(d)² = 2^{ω(m)}`
(`TwoPowOmega.two_pow_omega_eq`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.CoprimeCount

/-- `#{1 ≤ n ≤ N : gcd(n, m) = 1} = ∑_{d ∣ m} μ(d) ⌊N/d⌋` for `m ≠ 0`. -/
lemma card_coprime_eq {m : ℕ} (hm : m ≠ 0) (N : ℕ) :
    ((#{n ∈ Ioc 0 N | n.Coprime m} : ℕ) : ℤ) = ∑ d ∈ m.divisors, (μ d : ℤ) * ((N / d : ℕ) : ℤ) := by
  rw [card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have h1 : ∀ n ∈ Ioc 0 N, (if n.Coprime m then (1 : ℤ) else 0) =
      ∑ d ∈ m.divisors, if d ∣ n then (μ d : ℤ) else 0 := fun n hn => by
    have hg0 : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left _ (mem_Ioc.mp hn).1
    rw [← sum_filter]
    have hf : {d ∈ m.divisors | d ∣ n} = (Nat.gcd n m).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdm, -⟩, hdn⟩
        exact ⟨⟨hdn, hdm⟩, hg0.ne'⟩
      · rintro ⟨⟨hdn, hdm⟩, -⟩
        exact ⟨⟨hdm, hm⟩, hdn⟩
    rw [hf, LeanClassics.CoprimePairs.sum_moebius_divisors]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

/-- `φ(m) = ∑_{d ∣ m} μ(d) (m/d)`. -/
lemma totient_eq_sum {m : ℕ} (hm : m ≠ 0) :
    ((m.totient : ℕ) : ℤ) = ∑ d ∈ m.divisors, (μ d : ℤ) * ((m / d : ℕ) : ℤ) := by
  rw [← card_coprime_eq hm m, ← Nat.filter_coprime_Ico_eq_totient m 1]
  congr 2
  ext n
  simp only [mem_filter, mem_Ico, mem_Ioc, Nat.coprime_comm]
  omega

lemma abs_moebius_le_sq (d : ℕ) : |(μ d : ℝ)| ≤ (μ d : ℝ) ^ 2 := by
  have h := abs_moebius_le_one (n := d)
  rw [abs_le] at h
  have : μ d = -1 ∨ μ d = 0 ∨ μ d = 1 := by omega
  rcases this with h | h | h <;> simp [h]

theorem abs_card_coprime_sub_le {m : ℕ} (hm : m ≠ 0) (N : ℕ) :
    |((#{n ∈ Ioc 0 N | n.Coprime m} : ℕ) : ℝ) - N * (m.totient : ℝ) / m| ≤
      (2 : ℝ) ^ cardDistinctFactors m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hc : ((#{n ∈ Ioc 0 N | n.Coprime m} : ℕ) : ℝ) =
      ∑ d ∈ m.divisors, (μ d : ℝ) * ((N / d : ℕ) : ℝ) := by
    have h := congrArg (fun x : ℤ => (x : ℝ)) (card_coprime_eq hm N)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at h
    exact h
  have ht : (N : ℝ) * (m.totient : ℝ) / m = ∑ d ∈ m.divisors, (μ d : ℝ) * ((N : ℝ) / d) := by
    have h := totient_eq_sum hm
    have h' : (m.totient : ℝ) = ∑ d ∈ m.divisors, (μ d : ℝ) * ((m / d : ℕ) : ℝ) := by
      have h2 := congrArg (fun x : ℤ => (x : ℝ)) h
      simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at h2
      exact h2
    rw [h', mul_sum, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
    field_simp
  rw [hc, ht, ← sum_sub_distrib, TwoPowOmega.two_pow_omega_eq hm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
  have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have h2 : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := N) hdpos
    have h3 : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
    rw [div_sub_one hdr.ne', div_lt_iff₀ hdr]
    linarith
  have e : (μ d : ℝ) * ((N / d : ℕ) : ℝ) - (μ d : ℝ) * ((N : ℝ) / d) =
      (μ d : ℝ) * (((N / d : ℕ) : ℝ) - N / d) := by ring
  have h4 : |((N / d : ℕ) : ℝ) - N / d| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  rw [e, abs_mul]
  calc |(μ d : ℝ)| * |((N / d : ℕ) : ℝ) - N / d| ≤ |(μ d : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ ≤ (μ d : ℝ) ^ 2 := by rw [mul_one]; exact abs_moebius_le_sq d

end LeanClassics.CoprimeCount
