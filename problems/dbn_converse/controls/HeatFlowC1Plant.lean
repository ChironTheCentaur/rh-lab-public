import DbnConverse
-- Control for HeatFlowC1: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.C1 DbnConverse.HeatFlow.C0 DbnConverse.HeatFlow.Approx
open DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. C1 with (u − 1/2) in place of (1/2 − u)
example (ρ u : ℝ) : C1int ρ u = deriv (deriv (deriv C0int)) ρ / (12 * π ^ 2) + (u - 1 / 2) * deriv C0int ρ / (2 * π * I) := C1int_eq_deriv ρ u -- FAIL
-- 2. C1 with 1/(24π²) on the third derivative
example (ρ u : ℝ) : C1int ρ u = deriv (deriv (deriv C0int)) ρ / (24 * π ^ 2) + (1 / 2 - u) * deriv C0int ρ / (2 * π * I) := C1int_eq_deriv ρ u -- FAIL
-- 3. the moment recursion without the (k/2) M_{k−1} term
example (k : ℕ) (ρ : ℝ) : HasDerivAt (Mom k) (2 * π * I * Mom (k + 1) ρ) ρ := hasDerivAt_Mom k ρ -- FAIL
-- 4. C0' = πi M1 (factor 2 dropped)
example (ρ : ℝ) : HasDerivAt C0int (π * I * Mom 1 ρ) ρ := hasDerivAt_C0int ρ -- FAIL
-- 5. C1 from the moments with +u M1
example (ρ u : ℝ) : C1int ρ u = (u : ℂ) * Mom 1 ρ - 2 * π * I / 3 * Mom 3 ρ := C1int_eq_moments ρ u -- FAIL
-- 6. B = +M1
example (ρ : ℝ) : B1 ρ = Mom 1 ρ := B1_eq ρ -- FAIL
-- 7. affine form with u A + B swapped
example (ρ u : ℝ) : C1int ρ u = u * A1 ρ + B1 ρ := C1int_affine ρ u -- FAIL
-- 8. the C0f form without the cos hypothesis
example (ρ u : ℝ) : C1int ρ u = deriv (deriv (deriv C0f)) ρ / (12 * π ^ 2) + (1 / 2 - u) * deriv C0f ρ / (2 * π * I) := C1int_eq_C0f (ρ := ρ) u -- FAIL
-- passing controls
example (ρ u : ℝ) : C1int ρ u = deriv (deriv (deriv C0int)) ρ / (12 * π ^ 2) + (1 / 2 - u) * deriv C0int ρ / (2 * π * I) := C1int_eq_deriv ρ u
example (k : ℕ) (ρ : ℝ) : HasDerivAt (Mom k) (2 * π * I * Mom (k + 1) ρ + (k / 2 : ℂ) * Mom (k - 1) ρ) ρ := hasDerivAt_Mom k ρ
example (ρ u : ℝ) : C1int ρ u = A1 ρ + u * B1 ρ := C1int_affine ρ u
example (ρ : ℝ) : B1 ρ = -Mom 1 ρ := B1_eq ρ
example {ρ : ℝ} (h : Real.cos (π * ρ) ≠ 0) (u : ℝ) : C1int ρ u = deriv (deriv (deriv C0f)) ρ / (12 * π ^ 2) + (1 / 2 - u) * deriv C0f ρ / (2 * π * I) := C1int_eq_C0f h u
example {ρ : ℝ} (h : Real.cos (π * ρ) ≠ 0) (u : ℝ) : C1int ρ u = C0d3 ρ / (12 * π ^ 2) + (1 / 2 - u) * C0d1 ρ / (2 * π * I) := C1int_closed h u
