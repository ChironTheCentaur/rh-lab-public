import DbnConverse
-- Control for HeatFlowMordell: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Mordell DbnConverse.HeatFlow.Residues DbnConverse.HeatFlow.SubGaussian
open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. the closed form with the Gaussian term's sign flipped
example (z : ℂ) : Fm 0 z * (1 - cexp z) = cexp z + cexp (I * z ^ 2 / (4 * π) + z / 2) := mordell_closed z -- FAIL
-- 2. the closed form with 1/(2π) in the Gaussian exponent
example (z : ℂ) : Fm 0 z * (1 - cexp z) = cexp z - cexp (I * z ^ 2 / (2 * π) + z / 2) := mordell_closed z -- FAIL
-- 3. the residue step with e^{-(n+1)z}
example (z : ℂ) (n : ℕ) : Fm n z - Fm (n + 1) z = cexp (-(z * ((n + 1 : ℕ) : ℂ))) := Fm_step z n -- FAIL
-- 4. the translation without the factor e^z
example (z : ℂ) : Fm 1 z = Fm 0 (z + 2 * π * I) := Fm_one z -- FAIL
-- 5. the translation by πi instead of 2πi
example (z : ℂ) : Fm 1 z = cexp z * Fm 0 (z + π * I) := Fm_one z -- FAIL
-- 6. the Gaussian difference with + z/2
example (z : ℂ) : Fm 0 z - Fm 0 (z + 2 * π * I) = cexp (I * z ^ 2 / (4 * π) + z / 2) := Fm_sub_shift z -- FAIL
-- 7. h(u+1) = h(u) (periodicity, false)
example (u : ℂ) : hK (u + 1) = hK u := hK_add_one u -- FAIL
-- 8. the Mordell closed form passed off as the Riemann-Siegel formula
example : RSFormula := mordell_closed -- FAIL
-- passing controls
example (z : ℂ) : Fm 0 z * (1 - cexp z) = cexp z - cexp (I * z ^ 2 / (4 * π) + z / 2) := mordell_closed z
example (z : ℂ) : Fm 1 z = cexp z * Fm 0 (z + 2 * π * I) := Fm_one z
example (z : ℂ) : Fm 0 z - Fm 0 (z + 2 * π * I) = cexp (I * z ^ 2 / (4 * π) - z / 2) := Fm_sub_shift z
