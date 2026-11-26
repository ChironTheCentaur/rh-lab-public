import LeanClassics.Landau
import LeanClassics.LiouvilleLSeries

/-!
# `|∑_{n ≤ N} μ(n)/n| ≤ 1` and `∑_{d ≤ N} λ(d) ⌊N/d⌋ = ⌊√N⌋`

`abs_sum_moebius_div_le_one`: `|∑_{n ≤ N} μ(n)/n| ≤ 1` for every `N`.
`sum_liouville_floor`: `∑_{d ≤ N} λ(d) ⌊N/d⌋ = ⌊√N⌋` (`Nat.sqrt N`).

Proof. For `|f| ≤ 1`, `N ∑_{d ≤ N} f(d)/d − ∑_{d ≤ N} f(d)⌊N/d⌋ = ∑_{1 < d ≤ N} f(d)(N/d − ⌊N/d⌋)`
(the `d = 1` term vanishes), which is at most `N − 1` in absolute value. With `f = μ`,
`∑_{d ≤ N} μ(d)⌊N/d⌋ = 1` (`Landau.sum_moebius_floor`), so `|N m(N) − 1| ≤ N − 1`. For `λ`,
Mathlib's `sum_Ioc_mul_zeta_eq_sum` turns `∑_{d ≤ N} λ(d)⌊N/d⌋` into `∑_{n ≤ N} q(n)`,
`q = λ * 1` (`LiouvilleRH.q`), which is 1 on the squares and 0 elsewhere (`LiouvilleRH.q_support`,
`LiouvilleLSeries.q_sq`), so the sum counts the squares `e²`, `1 ≤ e ≤ ⌊√N⌋`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MoebiusBound

open LeanClassics.LiouvilleRH (q q_support)

lemma abs_frac_le (N d : ℕ) : |(N : ℝ) / d - ((N / d : ℕ) : ℝ)| ≤ 1 := by
  have hf : ((N / d : ℕ) : ℝ) = (⌊(N : ℝ) / d⌋₊ : ℝ) := by rw [Nat.floor_div_eq_div]
  have h0 : 0 ≤ (N : ℝ) / d := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((N : ℝ) / d)
  rw [hf, abs_le]; constructor <;> linarith

/-- For `|f| ≤ 1`: `|N ∑_{d ≤ N} f(d)/d − ∑_{d ≤ N} f(d)⌊N/d⌋| ≤ N − 1`. -/
lemma abs_sub_floor_le (f : ℕ → ℝ) (hf : ∀ d, |f d| ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ) * ∑ d ∈ Ioc 0 N, f d / d - ∑ d ∈ Ioc 0 N, f d * ((N / d : ℕ) : ℝ)| ≤ N - 1 := by
  have e : (N : ℝ) * ∑ d ∈ Ioc 0 N, f d / d - ∑ d ∈ Ioc 0 N, f d * ((N / d : ℕ) : ℝ)
      = ∑ d ∈ Ioc 1 N, f d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_Ioc_consecutive _ zero_le_one hN]
    have h1 : Ioc 0 1 = {1} := rfl
    rw [h1, sum_singleton]
    simp only [Nat.cast_one, div_one, Nat.div_one]
    rw [show (N : ℝ) * f 1 - f 1 * N = 0 by ring, zero_add]
    refine sum_congr rfl fun d _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Ioc 1 N, |f d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ ∑ d ∈ Ioc 1 N, (1 : ℝ) := by
        refine sum_le_sum fun d _ => ?_
        rw [abs_mul]
        nlinarith [hf d, abs_frac_le N d, abs_nonneg (f d),
          abs_nonneg ((N : ℝ) / d - ((N / d : ℕ) : ℝ))]
    _ = N - 1 := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]

/-- **`|∑_{n ≤ N} μ(n)/n| ≤ 1`** for every `N`. -/
theorem abs_sum_moebius_div_le_one (N : ℕ) : |∑ n ∈ Icc 1 N, (μ n : ℝ) / n| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  have h := abs_sub_floor_le (fun d => (μ d : ℝ)) Landau.abs_moebius_le hN
  rw [Landau.sum_moebius_floor hN] at h
  rw [hI]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h' : |(N : ℝ) * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d| ≤ N := by
    have := abs_sub_abs_le_abs_sub ((N : ℝ) * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d) 1
    rw [abs_one] at this
    linarith
  rw [abs_mul, abs_of_pos hN0] at h'
  exact le_of_mul_le_mul_left (by linarith) hN0

lemma sum_q (N : ℕ) : ∑ n ∈ Ioc 0 N, q n = (Nat.sqrt N : ℤ) := by
  set S := (Ioc 0 (Nat.sqrt N)).image fun e => e ^ 2 with hS
  have hq : ∀ n ∈ Ioc 0 N, q n = if n ∈ S then 1 else 0 := by
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.mp hn).1
    split_ifs with h
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h
      exact LiouvilleLSeries.q_sq (mem_Ioc.mp he).1.ne'
    · by_contra hne
      obtain ⟨e, rfl⟩ := (q_support n).2 hne
      refine h (mem_image.mpr ⟨e, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩)
      · rcases Nat.eq_zero_or_pos e with rfl | he
        · simp at hn0
        · exact he
      · rw [Nat.le_sqrt, ← sq]; exact (mem_Ioc.mp hn).2
  rw [sum_congr rfl hq, sum_boole]
  have hsub : (Ioc 0 N).filter (· ∈ S) = S := by
    ext n
    simp only [mem_filter, and_iff_right_iff_imp]
    intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    have he' := mem_Ioc.mp he
    refine mem_Ioc.mpr ⟨pow_pos he'.1 2, ?_⟩
    have := Nat.le_sqrt.mp he'.2
    rw [sq]; exact this
  rw [hsub, hS, card_image_of_injective _ (Nat.pow_left_injective two_ne_zero), Nat.card_Ioc,
    Nat.sub_zero]

/-- **`∑_{d ≤ N} λ(d) ⌊N/d⌋ = ⌊√N⌋`.** -/
theorem sum_liouville_floor (N : ℕ) :
    ∑ d ∈ Icc 1 N, (liouville d : ℤ) * ((N / d : ℕ) : ℤ) = (Nat.sqrt N : ℤ) := by
  have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hI, ← sum_q N, ← sum_Ioc_mul_zeta_eq_sum]
  rfl

end LeanClassics.MoebiusBound
