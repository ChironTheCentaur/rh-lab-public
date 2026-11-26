import DbnConverse
-- Control for HeatFlowRSShift + HeatFlowRSFormula: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.RSForm DbnConverse.HeatFlow.RSShift DbnConverse.HeatFlow.Mellin DbnConverse.HeatFlow.Mordell
open DbnConverse.HeatFlow.Residues DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. R3 with a plus sign between the two ray phases
example {s : ℂ} (hs : s.re < -1) : IN 0 s = -om * (cexp (-(π / 4 * I) * s) + cexp (3 * π / 4 * I * s)) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s) * hK (om * x) := IN_ray hs -- FAIL
-- 2. R3 claimed for Re s < 0 (the shift is proved for Re s < -1 only)
example {s : ℂ} (hs : s.re < 0) : IN 0 s = -om * (cexp (-(π / 4 * I) * s) - cexp (3 * π / 4 * I * s)) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s) * hK (om * x) := IN_ray hs -- FAIL
-- 3. the shifted line without the minus sign
example {s : ℂ} (hs : s.re < -1) : IN 0 s = ∫ x : ℝ, Residues.G s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := IN_eq_real hs -- FAIL
-- 4. the conjugated term with e^{-3iπs/4}
example {s : ℂ} (hs : 2 < s.re) : starF (IN 0) (1 - s) = (cexp (-(π / 4 * I) * s) + cexp (-(3 * π / 4 * I * s))) * ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * kR y := starF_IN hs -- FAIL
-- 5. the reflection formula with cos(πs) in place of cos(πs/2)
example {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) : Mcal s * (2 * (π : ℂ)) ^ s = Mcal (1 - s) * (2 * Complex.cos (π * s)) * Gamma s := Mcal_reflect hs -- FAIL
-- 6. the Mellin rescaling without the factor (2π)^s
example (s : ℂ) : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Bk x = ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * kR y := integral_Bk s -- FAIL
-- 7. the Riemann-Siegel formula at every s, integers included, from rsFormula
example (s : ℂ) : DeBruijnNewman.xi s / 8 = R0 0 s + starF (R0 0) (1 - s) := rsFormula s -- FAIL
-- 8. the formula with R0 0 s alone (no reflected term)
example {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) : DeBruijnNewman.xi s / 8 = R0 0 s := rsFormula s hs -- FAIL
-- passing controls
example : RSFormula := rsFormula
example {s : ℂ} (hs : s.re < -1) : IN 0 s = -om * (cexp (-(π / 4 * I) * s) - cexp (3 * π / 4 * I * s)) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s) * hK (om * x) := IN_ray hs
example {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) : Mcal s * (2 * (π : ℂ)) ^ s = Mcal (1 - s) * (2 * Complex.cos (π * s / 2)) * Gamma s := Mcal_reflect hs
