import DbnConverse
-- Control for HeatFlowApprox: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.Normalizer DeBruijnNewman
open Set
-- 1. (eps) below 1/30 instead of 1/25
example {σ a : ℝ} (hσ : σ ∈ Icc (-3 : ℝ) 4) (ha : 60000 ≤ a) : epsB σ a < 1 / 30 := epsB_lt hσ ha -- FAIL
-- 2. d(x) < 10⁻¹¹
example {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : dX x < 1 / 10 ^ 11 := (dX_lt hx).2 -- FAIL
-- 3. the decomposition without the reflected remainder R*_{t,N}(w)
example (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.re ≠ 0) (N : ℕ) : H t z = ∑ n ∈ Finset.Icc 1 N, rt t n (vOf z) + ∑ n ∈ Finset.Icc 1 N, starF (rt t n) (wOf z) + Rt t N (vOf z) := decomp39 hRS hRes hG ht hz N -- FAIL
-- 4. Lemma approx with 10⁻⁹
example (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) {z : ℂ} (hz : Band z) : ‖Eerr t (Nz t z.re) z‖ ≤ 1 / 10 ^ 9 := approx hRS hRes hG hAr hRA hNo hS hW ht hz -- FAIL
-- 5. ApproxDisk without the frozen-cutoff weights
example (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) : ApproxDisk X := approxDisk_of_props hRS hRes hG hAr hRA hNo hS hW -- FAIL
-- 6. the two remainders below 2/Q instead of 2.16/Q
example (hR : RemainderR) (hNo : NormaliseR) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 5)) {z : ℂ} (hz : Band z) : ‖(Rt t (Nz t z.re) (vOf z) + starF (Rt t (Nz t z.re)) (wOf z)) / Bt t z‖ ≤ 2 / (z.re / (4 * Real.pi)) := remainder_le hR hNo ht hz -- FAIL
-- 7. the t > 0 form used at t = 0
example (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) {z : ℂ} (hz : Band z) : ‖Eerr t (Nz t z.re) z‖ ≤ 2 / 10 ^ 8 := approx_pos hRS hRes hG hAr hRA hNo hS hW ht hz -- FAIL
-- 8. N ≥ 70000 at x = 6·10¹⁰ (true floor is 69098)
example {t x : ℝ} (ht : 0 ≤ t) (hx : 6 * 10 ^ 10 ≤ x) : 70000 ≤ Nz t x := Nz_ge60 ht hx -- FAIL
-- passing controls
example {σ a : ℝ} (hσ : σ ∈ Icc (-3 : ℝ) 4) (ha : 60000 ≤ a) : epsB σ a < 1 / 25 := epsB_lt hσ ha
example {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : dX x < 1 / 10 ^ 10 := (dX_lt hx).2
example (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) (hF : FrozenWeights) : ApproxDisk X := approxDisk_of_props hRS hRes hG hAr hRA hNo hS hW hF
