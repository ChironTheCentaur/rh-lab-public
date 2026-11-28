import WashingtonYang.Finite.Rows.All

/-!
# W3: the Washington–Yang odd inequality on the finite range, unconditionally

For every odd `n ≥ c₀` with `log n < 100000`, `σ(n) < (e^γ/2) n log log n`. No RH: 30 generated
`OddRow`s (`WashingtonYang/Finite/Rows/`, `scripts/w3_gen.py`) chain `log n` from a rational below
`log c₀` to above `100000`, each checked by `decide +kernel` and made sound by
`OddRowChecks.sound`.
-/

namespace WashingtonYang

open Finite Robin1984

/-- `oddRowsLo ≤ log c₀`. -/
theorem oddRowsLo_le_log_c0 : (oddRowsLo : ℝ) ≤ Real.log (c0 : ℝ) := by
  have h2 : (2 : ℚ) ^ 93 ≤ (18565284664427130919514350125 : ℚ) := by norm_num
  have hb := (robin_log_scaled_bounds 93 20 h2).1
  have hle : oddRowsLo ≤ robinLogScaledLower (18565284664427130919514350125 : ℚ) 93 20 := by
    decide +kernel
  rw [c0_eq]
  have hle' : (oddRowsLo : ℝ) ≤
      (robinLogScaledLower (18565284664427130919514350125 : ℚ) 93 20 : ℝ) := by exact_mod_cast hle
  simpa using hle'.trans hb

theorem oddRowsHi_gt : (100000 : ℝ) < (oddRowsHi : ℝ) := by
  have : (100000 : ℚ) < oddRowsHi := by decide +kernel
  exact_mod_cast this

/-- **W3.** The odd inequality for `c₀ ≤ n`, `log n` below the last row (`> 105729`). -/
theorem oddIneq_of_finite_rows {n : ℕ} (hodd : Odd n) (hc : c0 ≤ n)
    (hH : Real.log (n : ℝ) < (oddRowsHi : ℝ)) : OddIneq n := by
  have hc0 : (0 : ℝ) < (c0 : ℝ) := by
    have : 0 < c0 := by rw [c0_eq]; norm_num
    exact_mod_cast this
  have hLog : Real.log (c0 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hc0 (by exact_mod_cast hc)
  exact oddIneq_of_cover oddRows_cover oddRows_checks hodd
    (oddRowsLo_le_log_c0.trans hLog) hH

/-- **W3**, the notes's form: unconditional for odd `c₀ ≤ n` with `log n < 100000`. -/
theorem oddIneq_of_finite {n : ℕ} (hodd : Odd n) (hc : c0 ≤ n)
    (hH : Real.log (n : ℝ) < 100000) : OddIneq n :=
  oddIneq_of_finite_rows hodd hc (hH.trans oddRowsHi_gt)

end WashingtonYang
