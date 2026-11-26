import DbnConverse
-- Control for HeatFlowAriasNorm: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.AriasNorm DbnConverse.HeatFlow.Remainder DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Phase
open DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. the corrected (eps) below 1/50 (its maximum on −3 ≤ σ ≤ 4, a ≥ 60000 is about 0.0328)
example {σ a : ℝ} (hσ : σ ∈ Icc (-3 : ℝ) 4) (ha : 60000 ≤ a) : epsB' σ a < 1 / 50 := epsB'_lt hσ ha -- FAIL
-- 2. RemainderR' with no hypothesis
example : RemainderR' := remainderR'_of_ariasNorm -- FAIL
-- 3. the corrected remainder does not give HB's original (eps)
example (h : RemainderR') : RemainderR := h -- FAIL
-- 4. the projection bound from a weaker radius bound 1/2 + 2B
example {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ‖z‖ ≤ 1 / 2 + 2 * B) : ‖z - proj z‖ ≤ B := norm_sub_proj_le_of hB h -- FAIL
-- 5. ariasB' nonnegative from 0 ≤ a only
example {a u : ℝ} (ha : 0 ≤ a) : 0 ≤ ariasB' a u := ariasB'_nonneg ha -- FAIL
-- 6. ApproxDisk with AriasNorm dropped
example (hRS : RSFormula) (hRes : RSResidues) : Assembly.ApproxDisk PointBounds.X := approxDisk_of_ariasNorm hRS hRes -- FAIL
-- 7. epsB'_lt on a wider σ range
example {σ a : ℝ} (hσ : σ ∈ Icc (-3 : ℝ) 5) (ha : 60000 ≤ a) : epsB' σ a < 1 / 25 := epsB'_lt hσ ha -- FAIL
-- 8. AriasNorm in place of the (false) AriasRS
example (h : AriasNorm) : AriasRS := h -- FAIL
-- passing controls
example {σ a : ℝ} (hσ : σ ∈ Icc (-3 : ℝ) 4) (ha : 60000 ≤ a) : epsB' σ a < 1 / 25 := epsB'_lt hσ ha
example : AriasNorm → RemainderR' := remainderR'_of_ariasNorm
example (hRS : RSFormula) (hRes : RSResidues) (hAN : AriasNorm) : Assembly.ApproxDisk PointBounds.X := approxDisk_of_ariasNorm hRS hRes hAN
