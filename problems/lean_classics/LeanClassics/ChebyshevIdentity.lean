import LeanClassics.RatioSums

/-!
# Chebyshev's identity `∑_{d ≤ N} Λ(d) ⌊N/d⌋ = log N!`

`sum_vonMangoldt_floor`: for every natural `N`, `∑_{1 ≤ d ≤ N} Λ(d) ⌊N/d⌋ = log N!`.

`abs_sum_vonMangoldt_floor_sub_le`: for `N ≥ 1`, `|∑_{d ≤ N} Λ(d) ⌊N/d⌋ − N log N| ≤ N`.

`sub_one_le_sum_vonMangoldt_div`: for `N ≥ 1`, `log N − 1 ≤ ∑_{d ≤ N} Λ(d)/d` (a one-sided bound
only).

Proof. `∑_{d ∣ n} Λ(d) = log n` (Mathlib's `vonMangoldt_sum`) and `RatioSums.sum_sum_divisors`
give the identity. `N! ≤ N^N` (Mathlib's `Nat.factorial_le_pow`) and `N^N/N! ≤ e^N`
(Mathlib's `Real.pow_div_factorial_le_exp`) give `N log N − N ≤ log N! ≤ N log N`. Since
`Λ ≥ 0` and `⌊N/d⌋ ≤ N/d`, `N ∑_{d ≤ N} Λ(d)/d ≥ log N!`.
-/

open Real Finset

noncomputable section

namespace LeanClassics.ChebyshevIdentity

/-- `log N! = ∑_{n ≤ N} log n`. -/
lemma log_factorial_eq (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Ioc 0 N, Real.log n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos N).ne'), ih, sum_Ioc_succ_top (Nat.zero_le N),
      add_comm]

/-- Chebyshev's identity: `∑_{d ≤ N} Λ(d) ⌊N/d⌋ = log N!`. -/
theorem sum_vonMangoldt_floor (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) =
      Real.log (N.factorial : ℝ) := by
  rw [← LeanClassics.RatioSums.sum_sum_divisors (fun d => ArithmeticFunction.vonMangoldt d),
    log_factorial_eq]
  exact sum_congr rfl fun n _ => ArithmeticFunction.vonMangoldt_sum

/-- `N log N − N ≤ log N! ≤ N log N` for `N ≥ 1`. -/
lemma log_factorial_bounds {N : ℕ} (hN : 1 ≤ N) :
    N * Real.log N - N ≤ Real.log (N.factorial : ℝ) ∧
      Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  constructor
  · have h := Real.pow_div_factorial_le_exp (N : ℝ) hNr.le N
    rw [div_le_iff₀ hf] at h
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h2
    linarith
  · have h : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have h2 := Real.log_le_log hf h
    rwa [Real.log_pow] at h2

theorem abs_sum_vonMangoldt_floor_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) - N * Real.log N|
      ≤ N := by
  rw [sum_vonMangoldt_floor]
  obtain ⟨h1, h2⟩ := log_factorial_bounds hN
  rw [abs_le]
  constructor <;> linarith

theorem sub_one_le_sum_vonMangoldt_div {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := (log_factorial_bounds hN).1
  rw [← sum_vonMangoldt_floor] at h1
  have h2 : ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) ≤
      N * ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hdr : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    calc ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) ≤
          ArithmeticFunction.vonMangoldt d * ((N : ℝ) / d) := mul_le_mul_of_nonneg_left hle hΛ
      _ = N * (ArithmeticFunction.vonMangoldt d / d) := by ring
  have h3 : (N : ℝ) * (Real.log N - 1) ≤
      N * ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d := by
    linarith
  exact le_of_mul_le_mul_left h3 hNr

end LeanClassics.ChebyshevIdentity
