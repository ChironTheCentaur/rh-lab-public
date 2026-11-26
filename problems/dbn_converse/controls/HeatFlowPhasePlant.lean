import DbnConverse
-- Control for HeatFlowPhase: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Phase DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Normalizer
open DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. ‖e₀‖ ≤ 1/T' (true constant is 3/2)
example {T' : ℝ} (hT : 0 < T') : ‖e0 T'‖ ≤ 1 / (2 * T') := norm_e0_le hT -- FAIL
-- 2. the phase of R0 on the line with the wrong sign
example {T' : ℝ} (hT : 0 < T') (N : ℕ) (U : ℝ) : R0 N ((U : ℂ) + T' * I) = ωN N T' * M0 ((T' : ℂ) * I) * cexp (-((π * U / 4 : ℝ) * I)) * cexp (Eexp T' U) * Qr N T' U := R0_line hT N U -- FAIL
-- 3. HB's exponent bound with A = T (no −3) and x ≥ 1
example {T' x : ℝ} (hx : 1 ≤ x) (hTx : x / 2 ≤ T') (U : ℝ) : ‖Eexp T' U‖ ≤ (U ^ 2 + 1) / (x / 2 - 3) := norm_Eexp_le_A hx hTx U -- FAIL
-- 4. the exponent bound without the U² term
example {T' x : ℝ} (hx : 100 ≤ x) (hTx : x / 2 ≤ T') (U : ℝ) : ‖Eexp T' U‖ ≤ (|U| + 1) / (x / 2 - 3) := norm_Eexp_le_A hx hTx U -- FAIL
-- 5. the ratio display with e^{−iπσ/4}
example {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {x : ℝ} (hx : 4 ≤ x) : Rt t N (σ + (x / 2 : ℝ) * I) = ωN N (Tp t x) * cexp ((-(π * σ / 4) : ℝ) * I) * (Real.exp (t * π ^ 2 / 64) : ℂ) * M0 ((Tp t x : ℂ) * I) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (cexp (Eexp (Tp t x) (σ + Real.sqrt t * v)) * Qr N (Tp t x) (σ + Real.sqrt t * v))) := Rt_ratio ht N σ hx -- FAIL
-- 6. the ratio display without e^{tπ²/64}
example {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {x : ℝ} (hx : 4 ≤ x) : Rt t N (σ + (x / 2 : ℝ) * I) = ωN N (Tp t x) * cexp ((π * σ / 4 : ℝ) * I) * M0 ((Tp t x : ℂ) * I) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (cexp (Eexp (Tp t x) (σ + Real.sqrt t * v)) * Qr N (Tp t x) (σ + Real.sqrt t * v))) := Rt_ratio ht N σ hx -- FAIL
-- 7. α(iT') = log a + iπ/2 + e₀ (wrong quarter turn)
example {T' : ℝ} (hT : 0 < T') : 1 / 2 * Complex.log ((T' : ℂ) * I / (2 * Real.pi)) = (Real.log (aOf T') : ℂ) + π / 2 * I := half_log_iT hT -- FAIL
-- 8. 𝓜 on the line without the θ term
example {T' : ℝ} (hT : 0 < T') (U : ℝ) : Mcal ((T' : ℂ) * I + U) = M0 ((T' : ℂ) * I) * cexp (α ((T' : ℂ) * I) * U + Summand.Φ ((T' : ℂ) * I) U) := Mcal_line hT U -- FAIL
-- passing controls
example {T' : ℝ} (hT : 0 < T') : ‖e0 T'‖ ≤ 3 / (2 * T') := norm_e0_le hT
example {T' x : ℝ} (hx : 100 ≤ x) (hTx : x / 2 ≤ T') (U : ℝ) : ‖Eexp T' U‖ ≤ (U ^ 2 + 1) / (x / 2 - 3) := norm_Eexp_le_A hx hTx U
example (N : ℕ) (T' : ℝ) : ωN N T' ≠ 0 := ωN_ne N T'
