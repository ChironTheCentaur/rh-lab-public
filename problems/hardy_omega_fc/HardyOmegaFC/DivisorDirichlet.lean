import HardyOmegaFC.Divisor
import LeanClassics.DivisorProblem

/-!
# Dirichlet's `O(√x)` bound for the divisor problem, in formal-conjectures' exact wording

The statement below is copied verbatim from google-deepmind/formal-conjectures,
`FormalConjectures/Wikipedia/DirichletDivisorProblem.lean` (commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`;
Apache-2.0, Copyright 2026 The Formal Conjectures Authors), under the same `open` line and namespace;
`divisorError` is FC's definition (copied in `HardyOmegaFC/Divisor.lean`).
`controls/hardy_omega_fc_fidelity.py` checks the statement, namespace and `open` line token for token.

Proof: the integer case is `LeanClassics.DivisorProblem.abs_sum_sigma_zero_sub_le` (hyperbola method,
`|∑_{n≤N} d(n) − N log N − (2γ−1)N| ≤ 10√N`, already in rh-lab); passing from `N = ⌊x⌋` to real `x` costs
`0 ≤ x log x − N log N ≤ log x + 1` and `|2γ−1|`. No hypothesis.
-/

open Filter Asymptotics Real

namespace DirichletDivisorProblem

namespace DirichletD0

/-- FC's `divisorSummatory` at `x` is the integer sum at `⌊x⌋₊`. -/
lemma divisorSummatory_eq (x : ℝ) :
    divisorSummatory x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) := by
  unfold divisorSummatory
  have e : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.sigma_zero_apply]

/-- `0 ≤ x log x − N log N ≤ log x + 1` for `1 ≤ N ≤ x < N + 1`. -/
lemma xlogx_sub_le {x : ℝ} {N : ℕ} (hN : 1 ≤ N) (hNx : (N : ℝ) ≤ x) (hxN : x < N + 1) :
    |x * Real.log x - N * Real.log N| ≤ Real.log x + 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < x := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hle : Real.log N ≤ Real.log x := Real.log_le_log hN0 hNx
  -- `log x − log N = log (x/N) ≤ x/N − 1`
  have hdiff : Real.log x - Real.log N ≤ x / N - 1 := by
    rw [← Real.log_div hx0.ne' hN0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hN' : (N : ℝ) * (Real.log x - Real.log N) ≤ x - N := by
    have := mul_le_mul_of_nonneg_left hdiff hN0.le
    have e2 : (N : ℝ) * (x / N - 1) = x - N := by field_simp
    linarith
  have e : x * Real.log x - N * Real.log N = (x - N) * Real.log x + N * (Real.log x - Real.log N) := by ring
  have h0 : 0 ≤ x * Real.log x - N * Real.log N := by
    rw [e]; have := mul_nonneg (sub_nonneg.mpr hNx) hlogx
    have := mul_nonneg hN0.le (sub_nonneg.mpr hle); linarith
  rw [abs_of_nonneg h0, e]
  have h1 : (x - N) * Real.log x ≤ Real.log x := by
    have : x - N ≤ 1 := by linarith
    nlinarith
  linarith

/-- `log x ≤ 2 √x` for `x > 0`. -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  rw [show Real.log x = 2 * Real.log √x by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num]
  have := Real.log_le_sub_one_of_pos hs
  linarith

/-- **Explicit form.** For `x ≥ 1`, `|Δ(x)| ≤ (13 + |2γ − 1|) √x`. -/
theorem abs_divisorError_le {x : ℝ} (hx : 1 ≤ x) :
    |divisorError x| ≤ (13 + |2 * eulerMascheroniConstant - 1|) * √x := by
  set N : ℕ := ⌊x⌋₊ with hNdef
  set c : ℝ := 2 * eulerMascheroniConstant - 1 with hc
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hx0 : 0 < x := by linarith
  have hsx : 1 ≤ √x := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hx
  have hsN : √(N : ℝ) ≤ √x := Real.sqrt_le_sqrt hNx
  have hI := LeanClassics.DivisorProblem.abs_sum_sigma_zero_sub_le hN
  have hL := xlogx_sub_le hN hNx hxN
  have hlog := log_le_two_sqrt hx0
  have hxNc : |c * N - c * x| ≤ |c| := by
    rw [← mul_sub, abs_mul]
    have : |(N : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg c]
  have e : divisorError x =
      (∑ n ∈ Finset.Ioc 0 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) - ((N : ℝ) * Real.log N + c * N))
        - (x * Real.log x - N * Real.log N) + (c * N - c * x) := by
    unfold divisorError; rw [divisorSummatory_eq]; ring
  rw [e]
  calc _ ≤ |∑ n ∈ Finset.Ioc 0 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) - ((N : ℝ) * Real.log N + c * N)|
          + |x * Real.log x - N * Real.log N| + |c * N - c * x| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ 10 * √(N : ℝ) + (Real.log x + 1) + |c| := by gcongr
    _ ≤ (13 + |c|) * √x := by nlinarith [abs_nonneg c]

end DirichletD0

/-- Dirichlet's bound [Di49]: $\Delta(x) = O(x^{1/2})$. -/
theorem divisor_error_dirichlet :
    divisorError =O[atTop] fun x => Real.sqrt x := by
  refine IsBigO.of_bound (13 + |2 * eulerMascheroniConstant - 1|) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  exact DirichletD0.abs_divisorError_le hx

end DirichletDivisorProblem
