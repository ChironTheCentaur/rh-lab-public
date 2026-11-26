import DbnConverse
-- Control for HeatFlowMellin: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Mellin DbnConverse.HeatFlow.Mordell DbnConverse.HeatFlow.Residues
open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. the Mellin step with a plus sign in front of the Gaussian piece
example {s : ℂ} (hs : 1 < s.re) : Gamma s * IN 0 s = Gamma s * riemannZeta s + om ^ s * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Bk x := gamma_mul_IN_eq hs -- FAIL
-- 2. the Mellin step claimed for Re s > 0
example {s : ℂ} (hs : 0 < s.re) : Gamma s * IN 0 s = Gamma s * riemannZeta s - om ^ s * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Bk x := gamma_mul_IN_eq hs -- FAIL
-- 3. the complex Gamma integral with c^a in place of (1/c)^a
example {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(c * t)) = c ^ a * Gamma a := integral_cpow_mul_exp_neg_cmul_Ioi ha hc -- FAIL
-- 4. the complex Gamma integral without Re c > 0
example {a c : ℂ} (ha : 0 < a.re) : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(c * t)) = (1 / c) ^ a * Gamma a := integral_cpow_mul_exp_neg_cmul_Ioi ha -- FAIL
-- 5. the omega power identity with c^s
example {c : ℂ} (hc0 : c ≠ 0) (hc : arg c ≤ π / 2) (hre : 0 < (om * c).re) (s : ℂ) : om ^ s * (1 / (om * c)) ^ s = c ^ s := om_cpow_inv hc0 hc hre s -- FAIL
-- 6. the Fubini step without the factor ω^s
example {s : ℂ} (hs : 0 < s.re) : Gamma s * IN 0 s = ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Fm 0 (-((x : ℂ) * om)) := gamma_mul_IN hs -- FAIL
-- 7. Re(ωu) = √2/2 on the line (it is √2/4)
example (τ : ℝ) : (om * wL 0 τ).re = hh := om_wL_re τ -- FAIL
-- 8. the Mellin step passed off as the Riemann-Siegel formula
example : RSFormula := gamma_mul_IN_eq -- FAIL
-- passing controls
example {s : ℂ} (hs : 1 < s.re) : Gamma s * IN 0 s = Gamma s * riemannZeta s - om ^ s * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Bk x := gamma_mul_IN_eq hs
example {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(c * t)) = (1 / c) ^ a * Gamma a := integral_cpow_mul_exp_neg_cmul_Ioi ha hc
