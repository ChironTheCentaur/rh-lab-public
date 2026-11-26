import DbnConverse
-- Control for HeatFlowC0: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.C0 DbnConverse.HeatFlow.Approx
open DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. C0int = −C0f
example (ρ : ℝ) (h : Real.cos (π * ρ) ≠ 0) : C0int ρ = -C0f ρ := C0int_eq_C0f h -- FAIL
-- 2. |C0f| ≤ 0.49 (false: = 1/2 at ρ = ±1)
example {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) : ‖C0f ρ‖ ≤ 0.49 := norm_C0f_le hρ -- FAIL
-- 3. |C0f| ≤ 1/2 on [−2, 2]
example {ρ : ℝ} (hρ : ρ ∈ Icc (-2 : ℝ) 2) : ‖C0f ρ‖ ≤ 1 / 2 := norm_C0f_le hρ -- FAIL
-- 4. |C0int| ≤ 0.49
example {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) : ‖C0int ρ‖ ≤ 0.49 := norm_C0int_le hρ -- FAIL
-- 5. the closed form without the −1
example (p : ℂ) : Fq 0 p * (1 + cexp p) = cexp p * (gq p + gq (p + 2 * π * I)) := Fq_closed p -- FAIL
-- 6. the residue step without the (−1)^{n+1}
example (p : ℂ) : Fq 0 p - Fq (0 + 1) p = cexp (p * ((0 + 1 : ℕ) : ℂ)) := Fq_step p 0 -- FAIL
-- 7. the closed form of C0 with + i√2 cos(πρ/2)
example (ρ : ℝ) : C0int ρ * (2 * (Real.cos (π * ρ) : ℂ)) = cexp (π * I * (ρ ^ 2 / 2 + 3 / 8)) + I * (Real.sqrt 2 : ℂ) * (Real.cos (π * ρ / 2) : ℂ) := C0int_mul_cos ρ -- FAIL
-- 8. the sine product lemma with |y| ≤ π/2
example {x y : ℝ} (hx : |x| ≤ π / 8) (hy : |y| ≤ π / 2) : 2 * |x| * |y| ≤ π * |Real.sin x| * |Real.sin y| := two_mul_le_pi_sin hx hy -- FAIL
-- passing controls
example (ρ : ℝ) (h : Real.cos (π * ρ) ≠ 0) : C0int ρ = C0f ρ := C0int_eq_C0f h
example {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) : ‖C0f ρ‖ ≤ 1 / 2 := norm_C0f_le hρ
example {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) : ‖C0int ρ‖ ≤ 1 / 2 := norm_C0int_le hρ
example (p : ℂ) : Fq 0 p * (1 + cexp p) = cexp p * (gq p + gq (p + 2 * π * I) - 1) := Fq_closed p
example (ρ : ℝ) : C0int ρ * (2 * (Real.cos (π * ρ) : ℂ)) = cexp (π * I * (ρ ^ 2 / 2 + 3 / 8)) - I * (Real.sqrt 2 : ℂ) * (Real.cos (π * ρ / 2) : ℂ) := C0int_mul_cos ρ
