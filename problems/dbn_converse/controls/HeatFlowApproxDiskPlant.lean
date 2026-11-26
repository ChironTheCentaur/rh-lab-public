import DbnConverse
-- Control for HeatFlowApproxDisk: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.ApproxDiskX DbnConverse.HeatFlow DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.AriasNorm
open DbnConverse.HeatFlow.NormIneq DbnConverse.HeatFlow.NormLarge
-- 1. ApproxDisk at a different X
example : Assembly.ApproxDisk (PointBounds.X + 1) := approxDisk_X -- FAIL
-- 2. AriasRS (false as stated) is not what was proved
example : AriasRS := ariasNorm -- FAIL
-- 3. RemainderR (false as stated) is not provided
example : RemainderR := approxDisk_X -- FAIL
-- 4. the Lambda bound without the row hypotheses
example : DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_rows' -- FAIL
-- 5. a sharper Lambda bound
example {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8) (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma PointBounds.X) (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) : DeBruijnNewman.deBruijnNewmanConstant ≤ ((13962 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_rows' hb1 hb2 hb hhead hs hk -- FAIL
-- 6. RSFormula is not RSResidues
example : RSResidues := RSForm.rsFormula -- FAIL
-- 7. AriasNormSmall does not give AriasNorm
example : AriasNorm := ariasNormSmall -- FAIL
-- 8. AriasNormLarge does not give AriasNorm
example : AriasNorm := ariasNormLarge -- FAIL
-- passing controls
example : Assembly.ApproxDisk PointBounds.X := approxDisk_X
example : AriasNorm := ariasNorm
example : RSFormula := RSForm.rsFormula
example : RSResidues := Residues.rsResidues
example {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8) (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma PointBounds.X) (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) : DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_rows' hb1 hb2 hb hhead hs hk
