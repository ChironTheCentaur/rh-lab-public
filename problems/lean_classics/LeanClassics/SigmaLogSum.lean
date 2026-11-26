import LeanClassics.TotientLogSum

/-!
# `∑_{n ≤ N} σ(n)/n² = (π²/6) log N + O(1)`

`abs_sum_sigma_div_sq_sub_le`: there is a constant `C` such that for every natural `N ≥ 1`,
`|∑_{1 ≤ n ≤ N} σ(n)/n² − (π²/6) log N| ≤ C`, where `σ(n) = ∑_{d ∣ n} d` is Mathlib's
`ArithmeticFunction.sigma 1`.

Proof. `σ(n)/n² = ∑_{d ∣ n} (1/d²)(1/(n/d))` (`RatioSums.sigma_div_eq`), so
`∑_{n ≤ N} σ(n)/n² = ∑_{d ≤ N} (1/d²) H(⌊N/d⌋)` with `H` the harmonic numbers (Mathlib's
`sum_Ioc_mul_eq_sum_sum`). Then `TotientLogSum.harmonic_sub_log_le`,
`TotientLogSum.summable_log_div_sq` and `SigmaSum.tail_le` finish as in `TotientLogSum`.
The constant is `π²/6 + 1 + ∑' log d/d²`.
-/

open Real Finset

noncomputable section

namespace LeanClassics.SigmaLogSum

open LeanClassics.TotientLogSum (G harmonic_sub_log_le summable_log_div_sq)

/-- `1/d²` as an arithmetic function over `ℝ`. -/
def F : ArithmeticFunction ℝ := ⟨fun d => 1 / (d : ℝ) ^ 2, by simp⟩

lemma FG_apply {n : ℕ} (hn : 0 < n) :
    (F * G) n = (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ 2 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := LeanClassics.RatioSums.sigma_div_eq hn
  have e : (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ 2 =
      (ArithmeticFunction.sigma 1 n : ℝ) / n * (1 / n) := by
    field_simp
  rw [e, h, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  change 1 / (d : ℝ) ^ 2 * (1 / ((n / d : ℕ) : ℝ)) = _
  rw [Nat.cast_div hdn hd0.ne']
  field_simp

/-- `∑_{n ≤ N} σ(n)/n² = ∑_{d ≤ N} (1/d²) H(⌊N/d⌋)`. -/
lemma sum_sigma_div_sq_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ 2 =
      ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 * (harmonic (N / d) : ℝ) := by
  rw [← sum_congr rfl fun n hn => FG_apply (mem_Ioc.mp hn).1,
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun d _ => ?_
  change 1 / (d : ℝ) ^ 2 * ∑ m ∈ Ioc 0 (N / d), 1 / (m : ℝ) = _
  congr 1
  rw [harmonic_eq_sum_Icc, show Icc 1 (N / d) = Ioc 0 (N / d) by ext; simp; omega]
  push_cast
  simp [one_div]

theorem abs_sum_sigma_div_sq_sub_le : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |∑ n ∈ Ioc 0 N, (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ 2 - π ^ 2 / 6 * Real.log N|
      ≤ C := by
  set L := ∑' d : ℕ, Real.log d / (d : ℝ) ^ 2
  refine ⟨π ^ 2 / 6 + 1 + L, fun N hN => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rw [sum_sigma_div_sq_eq]
  set S := ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2
  set R := ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 * Real.log d
  have hsplit : ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 * Real.log ((N : ℝ) / d) =
      Real.log N * S - R := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hdr : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    rw [Real.log_div hNr.ne' hdr.ne']
    ring
  -- harmonic numbers versus logarithms
  have h1 : |∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 * (harmonic (N / d) : ℝ) - (Real.log N * S - R)|
      ≤ π ^ 2 / 6 := by
    rw [← hsplit, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ d ∈ Ioc 0 N, |1 / (d : ℝ) ^ 2 * (harmonic (N / d) : ℝ) -
        1 / (d : ℝ) ^ 2 * Real.log ((N : ℝ) / d)| ≤ 1 / (d : ℝ) ^ 2 := fun d hd => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2)]
      calc 1 / (d : ℝ) ^ 2 * |(harmonic (N / d) : ℝ) - Real.log ((N : ℝ) / d)| ≤
            1 / (d : ℝ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (harmonic_sub_log_le hd) (by positivity)
        _ = 1 / (d : ℝ) ^ 2 := mul_one _
    refine (sum_le_sum hb).trans ?_
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ fun d _ => by positivity
  -- the log-weighted sum
  have h2 : |R| ≤ L := by
    have hR0 : 0 ≤ R := sum_nonneg fun d hd => by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Ioc.mp hd).1
      exact mul_nonneg (by positivity) (Real.log_nonneg hd1)
    rw [abs_of_nonneg hR0]
    have e : R = ∑ d ∈ Ioc 0 N, Real.log d / (d : ℝ) ^ 2 :=
      sum_congr rfl fun d _ => by ring
    rw [e]
    refine summable_log_div_sq.sum_le_tsum _ fun d _ => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (by positivity)
  -- the tail of `∑ 1/d²`
  have h3 : |Real.log N * S - π ^ 2 / 6 * Real.log N| ≤ 1 := by
    have e : Real.log N * S - π ^ 2 / 6 * Real.log N = -(Real.log N * (π ^ 2 / 6 - S)) := by
      ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg hlog]
    have hT := LeanClassics.SigmaSum.tail_le hN
    have hlN : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hNr).trans (by linarith)
    calc Real.log N * |π ^ 2 / 6 - S| ≤ Real.log N * (1 / N) :=
          mul_le_mul_of_nonneg_left hT hlog
      _ = Real.log N / N := by ring
      _ ≤ 1 := (div_le_one hNr).mpr hlN
  calc |∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 * (harmonic (N / d) : ℝ) - π ^ 2 / 6 * Real.log N|
      ≤ |∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 * (harmonic (N / d) : ℝ) - (Real.log N * S - R)| +
        |-R| + |Real.log N * S - π ^ 2 / 6 * Real.log N| := by
        refine le_of_eq_of_le ?_ (abs_add_three _ _ _)
        congr 1
        ring
    _ ≤ π ^ 2 / 6 + L + 1 := by
        rw [abs_neg]
        linarith
    _ = π ^ 2 / 6 + 1 + L := by ring

end LeanClassics.SigmaLogSum
