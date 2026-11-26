import DbnConverse
-- Control for HeatFlowRows + HeatFlowRowTable: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Rows DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.Perturb DbnConverse.HeatFlow.Comparison DbnConverse.HeatFlow.Danskin
-- Eight planted defects (FAIL lines 6, 8, ..., 20), then passing controls.
-- 1. the closed-form tail at k = 3 (tailPoly is only the k ≤ 2 integral)
example {u8 : ℝ} (hu : 81 / 40 ≤ u8) : tailPart u8 65536 3 ≤ tailVal u8 3 := tailPart_le_tailVal hu (by norm_num) -- FAIL
-- 2. row 19 (C margin 6.3e-6) with ψ raised by 5e-5: C* < C_19
example : RowArith 19 { rowNums 19 with ψ := 0.270598338364 } := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [rowNums, CRow, GRow, DbnConverse.HeatFlow.Certificate.C19, DbnConverse.HeatFlow.Certificate.G19, e0R, e1R, e2R, ε0R, ε1R, ε2R, c1, c2, κs] -- FAIL
-- 3. row 21 (C margin 1.07e-5) with ψ raised by 3e-5
example : RowArith 21 { rowNums 21 with ψ := 0.253385429145 } := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [rowNums, CRow, GRow, DbnConverse.HeatFlow.Certificate.C21, DbnConverse.HeatFlow.Certificate.G21, e0R, e1R, e2R, ε0R, ε1R, ε2R, c1, c2, κs] -- FAIL
-- 4. row 22 (G margin 1.0e-4) with ψ₂ raised by 5e-4: G* > G_22
example : RowArith 22 { rowNums 22 with ψ2 := 0.284277810738 } := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [rowNums, CRow, GRow, DbnConverse.HeatFlow.Certificate.C22, DbnConverse.HeatFlow.Certificate.G22, e0R, e1R, e2R, ε0R, ε1R, ε2R, c1, c2, κs] -- FAIL
-- 5. row 5's time off by 1e-5
example : tRow 5 = 1 / 40 + 1 / 100000 := by simp only [tRow, Finset.sum_range_succ, Finset.sum_range_zero, dRow]; norm_num -- FAIL
-- 6. a 25th row
example (happ : ApproxDisk X) (hs : RowScalarsAll) : ∀ i < 25, DbnConverse.HeatFlow.LogDeriv.TwoDensity X i := twoDensity_all happ hs -- FAIL
-- 7. row 1's numbers claimed at row 0's times
example (hs : RowScalarsAll) : RowScalars (rowTm 0) (rowTp 0) (rowNums 1) := hs 0 (by norm_num) -- FAIL
-- 8. the budget e₀ without its 10⁻⁶ floor: ε₀ below Z·(δ₀ + ρ₀)
example : ε0R (rowNums 0) < (rowNums 0).z * ((rowNums 0).f0 + (rowNums 0).g0 + (rowNums 0).r0) := by norm_num [ε0R, e0R, rowNums] -- FAIL
-- passing controls
example : RowArith 19 (rowNums 19) := rowArith_19
example (happ : ApproxDisk X) (hs : RowScalarsAll) : ∀ i < 24, DbnConverse.HeatFlow.LogDeriv.TwoDensity X i := twoDensity_all happ hs
example : tRow 5 = 1 / 40 := by rw [(tRow_vals 5 (by norm_num)).1]; norm_num [rowTm]
