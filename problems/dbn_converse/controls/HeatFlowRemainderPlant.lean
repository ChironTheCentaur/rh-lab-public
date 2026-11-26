import DbnConverse
-- Control for HeatFlowRemainder: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Remainder DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Phase
open DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. the leading coefficient below its true value 0.02820
example : P0 * Real.sqrt π * κ0 ≤ 0.0281 := lead_le -- FAIL
-- 2. HB's 9^U factor with 1.2 (true factor ~1.32)
example {κ t σ : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hσ : |σ| ≤ 4) : GE κ (Real.log 9) t σ ≤ 1.2 * Real.exp (Real.log 9 * σ) := GE_log9_le hk0 hk ht0 ht hσ -- FAIL
-- 3. HB's 2^{−U} factor with 1.02 (true factor ~1.0247)
example {κ t σ : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hσ : |σ| ≤ 4) : GE κ (-Real.log 2) t σ ≤ 1.02 * Real.exp (-Real.log 2 * σ) := GE_log2_le hk0 hk ht0 ht hσ -- FAIL
-- 4. the constant-mode Gaussian factor equal to 1 (it exceeds 1)
example {κ t σ : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hσ : |σ| ≤ 4) : GE κ 0 t σ ≤ 1 := GE_zero_le hk0 hk ht0 ht hσ -- FAIL
-- 5. the projection inequality for an arbitrary centre (needs ‖c‖ ≤ 1/2)
example (z c : ℂ) : ‖z - proj z‖ ≤ ‖z - c‖ := norm_sub_proj_le z c -- FAIL
-- 6. Γ(k/2) ≤ k^k (false at k = 1: Γ(1/2) = √π)
example (k : ℕ) (hk : 1 ≤ k) : Real.Gamma (k / 2) ≤ (k : ℝ) ^ k := Gamma_half_le k hk -- FAIL
-- 7. RemainderR without Arias de Reyna's bounds
example : RemainderR := remainderFromArias -- FAIL
-- 8. ApproxDisk with only two of the three remaining Props
example (hRS : RSFormula) (hRes : RSResidues) : Assembly.ApproxDisk PointBounds.X := approxDisk_of_props''''' hRS hRes -- FAIL
-- passing controls
example : P0 * Real.sqrt π * κ0 ≤ 0.0285 := lead_le
example : RemainderFromArias := remainderFromArias
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) : Assembly.ApproxDisk PointBounds.X := approxDisk_of_props''''' hRS hRes hAr
