import LeanClassics.Hecke.CellPair
open HeckeInfType Complex Filter
-- Planted control for H-23 rung 5d: the four wrong statements must be rejected (errors at lines 7, 10, 13, 16);
-- the four retyped true statements after them must be accepted.
-- wrong root-number phase: I^l instead of (-I)^l
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) : cellTheta lam mu a b l (1 / x) = (((lam * mu : ℝ) : ℂ)⁻¹ * I ^ l * ((x ^ ((1 : ℝ) + l) : ℝ) : ℂ)) * cellThetaHat lam mu a b l x :=
  cellTheta_inv lam mu a b hlam hmu l hx
-- wrong weight: x^l instead of x^(1+l)
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) : cellTheta lam mu a b l (1 / x) = (((lam * mu : ℝ) : ℂ)⁻¹ * (-I) ^ l * ((x ^ (l : ℝ) : ℝ) : ℂ)) * cellThetaHat lam mu a b l x :=
  cellTheta_inv lam mu a b hlam hmu l hx
-- wrong pair weight
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) : (cellFEPair lam mu a b hlam hmu l hl).k = l :=
  cellFEPair_k lam mu a b hlam hmu l hl
-- decay claimed for l = 0 (false: the z = 0 term gives Θ_0 → 1 on an integral cell)
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ) : cellTheta lam mu a b 0 =O[atTop] (· ^ r) :=
  isBigO_cellTheta lam mu a b hlam hmu (l := 0) (by norm_num) r
-- true statements, retyped
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) : cellTheta lam mu a b l (1 / x) = (((lam * mu : ℝ) : ℂ)⁻¹ * (-I) ^ l * ((x ^ ((1 : ℝ) + l) : ℝ) : ℂ)) * cellThetaHat lam mu a b l x :=
  cellTheta_inv lam mu a b hlam hmu l hx
-- true
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) : (cellFEPair lam mu a b hlam hmu l hl).k = 1 + l :=
  cellFEPair_k lam mu a b hlam hmu l hl
-- true
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ) : cellTheta lam mu a b 1 =O[atTop] (· ^ r) :=
  isBigO_cellTheta lam mu a b hlam hmu (l := 1) (by norm_num) r
-- true
example (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) : Differentiable ℂ (cellFEPair lam mu a b hlam hmu l hl).Λ :=
  differentiable_cellFEPair_Λ lam mu a b hlam hmu l hl
