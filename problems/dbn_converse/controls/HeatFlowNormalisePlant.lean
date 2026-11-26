import DbnConverse
-- Control for HeatFlowNormalise: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Normalise DbnConverse.HeatFlow.Summand DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Assembly
open DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow Real Complex Set
-- 1. the key inequality without the log 2 allowance
example {t x σ L a b c d G0 P : ℝ} (ht0 : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x) (hσ0 : 0 ≤ σ) (hσ7 : σ ≤ 7 / 2) (hL1 : 1 ≤ L) (hLx : L / x ≤ 1) (ha : L / 2 - 3 / x ≤ a) (hb : |b| ≤ 8 / 5) (hc : L / 2 - 3 / x ≤ c) (hd : |d| ≤ 8 / 5) (hΨre : -(32 / x) ≤ P) : t * π ^ 2 / 64 + G0 ≤ (-(σ * L / 2) + -(t * L ^ 2 / 16) + (G0 + P + (σ * a + π * t / 8 * b)) + t * (c ^ 2 - d ^ 2) / 4) := key_ineq ht0 ht5 hx hσ0 hσ7 hL1 hLx ha hb hc hd hΨre -- FAIL
-- 2. Re α ≥ L/2 − 1/x
example {s : ℂ} {x : ℝ} (hx : 4 * π ≤ x) (him : x / 2 ≤ s.im) : Lq x / 2 - 1 / x ≤ (α s).re := re_α_ge_of_im hx him -- FAIL
-- 3. ‖α'‖ ≤ 1/(2x)
example {s : ℂ} {x : ℝ} (hx : 0 < x) (him : x / 2 ≤ s.im) : ‖α₁ s‖ ≤ 1 / (2 * x) := norm_α₁_of_im hx him -- FAIL
-- 4. Taylor with half the constant
example {s0 Δ : ℂ} {x : ℝ} (hx : 0 < x) (him : ∀ τ ∈ Icc (0 : ℝ) 1, x / 2 ≤ (s0 + τ * Δ).im) : ‖GM (s0 + Δ) - GM s0 - Δ * α s0‖ ≤ ‖Δ‖ ^ 2 * (1 / (2 * x)) := GM_taylor hx him -- FAIL
-- 5. L ≥ 30 (L ≈ 22.2 at x = 6·10¹⁰)
example {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : 30 ≤ Lq x := one_le_Lq hx -- FAIL
-- 6. ApproxDisk without RemainderFromArias
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) : ApproxDisk X := approxDisk_of_props'''' hRS hRes hAr -- FAIL
-- 7. NormaliseR on 0 ≤ t ≤ 1/2
example : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x : ℝ, 6 * 10 ^ 10 ≤ x → ∀ y ∈ Icc (3 : ℝ) 6, Real.exp (t * π ^ 2 / 64) * ‖M0 (Tp t x * I)‖ ≤ 2 * (x / (4 * π)) ^ (-((1 + y) / 4)) * Real.exp (-(t * Lq x ^ 2 / 16)) * ‖Mt t (((1 + y) / 2 : ℝ) + (x / 2 : ℝ) * I)‖ := normaliseR -- FAIL
-- 8. ‖M₀‖ with √(2π)/8
example {s : ℂ} (h : s.im ≠ 0) : ‖M0 s‖ = Real.sqrt (2 * π) / 8 * Real.exp (GM s).re := norm_M0_eq h -- FAIL
-- passing controls
example : NormaliseR := normaliseR
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias) : ApproxDisk X := approxDisk_of_props'''' hRS hRes hAr hRA
example : ∀ t ∈ Icc (0 : ℝ) (1 / 5), ∀ x : ℝ, 6 * 10 ^ 10 ≤ x → ∀ y ∈ Icc (3 : ℝ) 6, Real.exp (t * π ^ 2 / 64) * ‖M0 (Tp t x * I)‖ ≤ 2 * (x / (4 * π)) ^ (-((1 + y) / 4)) * Real.exp (-(t * Lq x ^ 2 / 16)) * ‖Mt t (((1 + y) / 2 : ℝ) + (x / 2 : ℝ) * I)‖ := normaliseR
