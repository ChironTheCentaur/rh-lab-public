import LeanClassics.Hecke.CellGen
open HeckeInfType Complex
-- Planted control for H-23 rung 5a-5c: the four wrong statements must be rejected (errors at lines 7, 10, 13, 16);
-- the four retyped true statements after them must be accepted.
-- wrong weight: (I π)^(l+1)
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) : (-Real.pi * x : ℂ) ^ l * cellTheta lam mu a b l x = ((x * lam * mu : ℝ) : ℂ)⁻¹ * (I * Real.pi) ^ (l + 1) * cellThetaHat lam mu a b l x⁻¹ :=
  cellTheta_feq lam mu a b hlam hmu l hx
-- dual evaluated at x instead of 1/x
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) : (-Real.pi * x : ℂ) ^ l * cellTheta lam mu a b l x = ((x * lam * mu : ℝ) : ℂ)⁻¹ * (I * Real.pi) ^ l * cellThetaHat lam mu a b l x :=
  cellTheta_feq lam mu a b hlam hmu l hx
-- 1-D law without the Gaussian factor
example (a : ℝ) {u : ℝ} (hu : 0 < u) (c : ℂ) : ∑' n : ℤ, cthetaTerm a u c n = 1 / (u : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, cthetaDualTerm a u c n :=
  ctheta_feq a hu c
-- coefficient extraction with the wrong power
example {ι : Type*} (A B : ι → ℂ) (hA : ∀ R : ℝ, Summable fun i => ‖A i‖ * Real.exp (‖B i‖ * R)) (k : ℕ) : iteratedDeriv k (fun t => ∑' i, A i * cexp (B i * t)) 0 = ∑' i, A i * B i ^ (k + 1) :=
  iteratedDeriv_tsum_coeff_zero A B hA k
-- true statements, retyped
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) : (-Real.pi * x : ℂ) ^ l * cellTheta lam mu a b l x = ((x * lam * mu : ℝ) : ℂ)⁻¹ * (I * Real.pi) ^ l * cellThetaHat lam mu a b l x⁻¹ :=
  cellTheta_feq lam mu a b hlam hmu l hx
-- true
example (a : ℝ) {u : ℝ} (hu : 0 < u) (c : ℂ) : ∑' n : ℤ, cthetaTerm a u c n = 1 / (u : ℂ) ^ (1 / 2 : ℂ) * cexp (c ^ 2 / (4 * Real.pi * u)) * ∑' n : ℤ, cthetaDualTerm a u c n :=
  ctheta_feq a hu c
-- true
example {ι : Type*} (A B : ι → ℂ) (hA : ∀ R : ℝ, Summable fun i => ‖A i‖ * Real.exp (‖B i‖ * R)) (k : ℕ) : iteratedDeriv k (fun t => ∑' i, A i * cexp (B i * t)) 0 = ∑' i, A i * B i ^ k :=
  iteratedDeriv_tsum_coeff_zero A B hA k
-- true
example (lam mu a b x : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 < x) (t : ℂ) : ∑' mn, cellGauss lam mu a b x mn * cexp (-Real.pi * x * cellZ lam mu a b mn * t) = ((x * lam * mu : ℝ) : ℂ)⁻¹ * ∑' mn, cellDualGauss lam mu a b x⁻¹ mn * cexp (I * Real.pi * cellZeta lam mu mn * t) :=
  cell_generating lam mu a b x hlam hmu hx t
