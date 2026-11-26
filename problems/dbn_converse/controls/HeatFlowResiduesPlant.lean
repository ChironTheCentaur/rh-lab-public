import DbnConverse
-- Control for HeatFlowResidues: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Residues DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Approx
open DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. one strip with the wrong sign
example (s : ℂ) (n : ℕ) : IN n s - IN (n + 1) s = -(((n + 1 : ℕ) : ℂ) ^ (-s)) := IN_step s n -- FAIL
-- 2. one strip with exponent +s
example (s : ℂ) (n : ℕ) : IN n s - IN (n + 1) s = ((n + 1 : ℕ) : ℂ) ^ s := IN_step s n -- FAIL
-- 3. the telescoped sum starting at k = 0
example (s : ℂ) (N : ℕ) : IN 0 s = ∑ k ∈ Finset.Icc 0 N, (k : ℂ) ^ (-s) + IN N s := IN_zero_eq s N -- FAIL
-- 4. the residue without the factor 2
example (s : ℂ) (m : ℕ) : Gnum s (pole m) / (π * I * om * (2 * (-1) ^ m)) = (m : ℂ) ^ (-s) / (π * I) := residue_value s m -- FAIL
-- 5. the far bound from |x| ≥ |y| + 1
example (s : ℂ) {x y : ℝ} (hy : 1 / 3 ≤ |y|) (hx : |y| + 1 ≤ |x|) : ‖G s ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (π * |s.im| + |s.re| * (Real.log 3 + |y|) + π * y ^ 2) * Real.exp (|s.re| * |x| - π * x ^ 2) := norm_G_far s hy hx -- FAIL
-- 6. the rotated line at the wrong height
example (N : ℕ) (x : ℝ) : om * ((x : ℂ) + (-(yL N) : ℂ) * I) = wL N (x + yL N) := om_mul_line N x -- FAIL
-- 7. the line integral without the minus sign
example (N : ℕ) (s : ℂ) : IN N s = ∫ x : ℝ, G s ((x : ℂ) + (yL N : ℂ) * I) := IN_eq_line N s -- FAIL
-- 8. the residue expansion passed off as the Riemann-Siegel formula
example : RSFormula := rsResidues -- FAIL
-- passing controls
example : RSResidues := rsResidues
example (s : ℂ) (n : ℕ) : IN n s - IN (n + 1) s = ((n + 1 : ℕ) : ℂ) ^ (-s) := IN_step s n
example (s : ℂ) (N : ℕ) : IN 0 s = ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s) + IN N s := IN_zero_eq s N
