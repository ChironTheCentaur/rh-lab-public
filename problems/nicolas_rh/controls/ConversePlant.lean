import NicolasRH.Converse
open Real Filter NicolasRH NicolasRH.Converse
-- PLANTED: each example states a mutated claim and must FAIL; errors expected at lines {7, 13, 19, 23, 26, 27}.
-- 1. `θ` across a gap of length 2 (false: θ(3) − θ(1) = log 6 > log 3)
example : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ y + 2 → 1 ≤ x →
    Chebyshev.theta x - Chebyshev.theta y ≤ log x :=
  fun x y h0 h1 h2 h3 => theta_sub_le h0 h1 (by linarith) h3
-- 2. the turning-point bound without the `2 log x` term
example {b x h : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx : 4 ≤ x) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hL : Robin1984.nicolasK (x - h) - (x - h) ^ (-b) ≤ Robin1984.nicolasK x - x ^ (-b))
    (hR : Robin1984.nicolasK (x + h) - (x + h) ^ (-b) ≤ Robin1984.nicolasK x - x ^ (-b)) :
    |Chebyshev.theta x - x| ≤ 4 * b * x * x ^ (-b) * log x :=
  abs_thetaError_le_of_max hb0 hb1 hx hh0 hh1 hL hR
-- 3. the turning-point bound with step `h ≤ 2` (one prime gap no longer controls `θ`)
example {b x h : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx : 4 ≤ x) (hh0 : 0 < h) (hh1 : h ≤ 2)
    (hL : Robin1984.nicolasK (x - h) - (x - h) ^ (-b) ≤ Robin1984.nicolasK x - x ^ (-b))
    (hR : Robin1984.nicolasK (x + h) - (x + h) ^ (-b) ≤ Robin1984.nicolasK x - x ^ (-b)) :
    |Chebyshev.theta x - x| ≤ 2 * log x + 4 * b * x * x ^ (-b) * log x :=
  abs_thetaError_le_of_max hb0 hb1 hx hh0 hh1 hL hR
-- 4. the ¬RH half from a zero ON the critical line (Re ρ = 1/2 allowed)
example {rho : ℂ} (h0 : riemannZeta rho = 0) (h : (1 / 2 : ℝ) ≤ rho.re) :
    ∃ᶠ x : ℝ in atTop, 1 < NicolasRH.nicolasFunction x :=
  frequently_one_lt_nicolasFunction_of_zero h0 h
-- 5. the criterion with the sides swapped in sign
example : RiemannHypothesis ↔ ¬ NicolasStatement :=
  ⟨fun h => Converse.not_nicolasStatement_of_not_riemannHypothesis h,
   fun h => nicolasStatement_of_riemannHypothesis h⟩
