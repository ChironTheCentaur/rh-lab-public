import Littlewood.Defs

/-! # One linear factor: `lhs (· - ρ) = 2π (Re ρ − a)` for `ρ` inside the rectangle -/

open Complex Real intervalIntegral

namespace Littlewood

lemma log_norm_eq (w : ℂ) : Real.log ‖w‖ = Real.log (w.re ^ 2 + w.im ^ 2) / 2 := by
  rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg w), Complex.normSq_apply]
  ring_nf

/-- Antiderivative of `s ↦ log (x² + s²) / 2` for `x ≠ 0`. -/
lemma hasDerivAt_P {x : ℝ} (hx : x ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => s * Real.log (x ^ 2 + s ^ 2) / 2 - s + x * Real.arctan (s / x))
      (Real.log (x ^ 2 + s ^ 2) / 2) s := by
  have hpos : 0 < x ^ 2 + s ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).const_add (x ^ 2))
  have h2 := ((hasDerivAt_id s).mul (h1.log hpos.ne')).div_const 2
  have h3 := (((hasDerivAt_id s).div_const x).arctan).const_mul x
  refine ((h2.sub (hasDerivAt_id s)).add h3).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring


/-- Antiderivative of `y ↦ D (y − A) / (y² + D²)` for `D ≠ 0`. -/
lemma hasDerivAt_Q {A D : ℝ} (hD : D ≠ 0) (y : ℝ) :
    HasDerivAt (fun y => D * Real.log (y ^ 2 + D ^ 2) / 2 - A * Real.arctan (y / D))
      (D * (y - A) / (y ^ 2 + D ^ 2)) y := by
  have hpos : 0 < y ^ 2 + D ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + D ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).add_const (D ^ 2))
  have h2 := ((h1.log hpos.ne').const_mul D).div_const 2
  have h3 := (((hasDerivAt_id y).div_const D).arctan).const_mul A
  refine (h2.sub h3).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- Antiderivative of `s ↦ B / (B² + s²)` for `B ≠ 0`. -/
lemma hasDerivAt_R {B : ℝ} (hB : B ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => Real.arctan (s / B)) (B / (B ^ 2 + s ^ 2)) s := by
  refine (((hasDerivAt_id s).div_const B).arctan).congr_deriv ?_
  simp only [id_eq]
  field_simp

lemma logDeriv_sub_const (ρ z : ℂ) : logDeriv (fun z => z - ρ) z = (z - ρ)⁻¹ := by
  rw [logDeriv_apply]
  simp

/-- **One linear factor.** For `ρ` in the open rectangle, `lhs (· − ρ) = 2π (Re ρ − a)`. -/
theorem lhs_sub_const (ρ : ℂ) {a b c d : ℝ} (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im)
    (hd : ρ.im < d) : lhs (fun z => z - ρ) a b c d = 2 * π * (ρ.re - a) := by
  have hA : a - ρ.re ≠ 0 := by linarith
  have hB : b - ρ.re ≠ 0 := by linarith
  have hC : c - ρ.im ≠ 0 := by linarith
  have hD : d - ρ.im ≠ 0 := by linarith
  -- the two vertical log integrals
  have hV : ∀ x : ℝ, x - ρ.re ≠ 0 → (∫ t in c..d, Real.log ‖(x : ℂ) + t * I - ρ‖) =
      ((d - ρ.im) * Real.log ((x - ρ.re) ^ 2 + (d - ρ.im) ^ 2) / 2 - (d - ρ.im)
        + (x - ρ.re) * Real.arctan ((d - ρ.im) / (x - ρ.re)))
      - ((c - ρ.im) * Real.log ((x - ρ.re) ^ 2 + (c - ρ.im) ^ 2) / 2 - (c - ρ.im)
        + (x - ρ.re) * Real.arctan ((c - ρ.im) / (x - ρ.re))) := by
    intro x hx
    rw [intervalIntegral.integral_congr (g := fun t : ℝ =>
      Real.log ((x - ρ.re) ^ 2 + (t - ρ.im) ^ 2) / 2) (fun t _ => by
        simp only [log_norm_eq]; simp)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t - ρ.im) * Real.log ((x - ρ.re) ^ 2 + (t - ρ.im) ^ 2) / 2 - (t - ρ.im)
        + (x - ρ.re) * Real.arctan ((t - ρ.im) / (x - ρ.re)))]
    · intro t _
      exact (hasDerivAt_P hx (t - ρ.im)).comp_sub_const t ρ.im
    · apply Continuous.intervalIntegrable
      have : ∀ t : ℝ, (x - ρ.re) ^ 2 + (t - ρ.im) ^ 2 ≠ 0 := fun t => by positivity
      fun_prop (disch := exact this _)
  -- the right-edge log-derivative integral
  have hR : (∫ t in c..d, (((b : ℂ) + t * I - ρ)⁻¹).re) =
      Real.arctan ((d - ρ.im) / (b - ρ.re)) - Real.arctan ((c - ρ.im) / (b - ρ.re)) := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ =>
      (b - ρ.re) / ((b - ρ.re) ^ 2 + (t - ρ.im) ^ 2)) (fun t _ => by
        simp [Complex.inv_re, Complex.normSq_apply]; ring)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Real.arctan ((t - ρ.im) / (b - ρ.re)))]
    · intro t _
      exact (hasDerivAt_R hB (t - ρ.im)).comp_sub_const t ρ.im
    · apply Continuous.intervalIntegrable
      have : ∀ t : ℝ, (b - ρ.re) ^ 2 + (t - ρ.im) ^ 2 ≠ 0 := fun t => by positivity
      fun_prop (disch := exact this _)
  -- the two horizontal weighted integrals
  have hH : ∀ y : ℝ, y - ρ.im ≠ 0 → (∫ x in a..b, (x - a) * (((x : ℂ) + y * I - ρ)⁻¹).im) =
      -(((y - ρ.im) * Real.log ((b - ρ.re) ^ 2 + (y - ρ.im) ^ 2) / 2
          - (a - ρ.re) * Real.arctan ((b - ρ.re) / (y - ρ.im)))
        - ((y - ρ.im) * Real.log ((a - ρ.re) ^ 2 + (y - ρ.im) ^ 2) / 2
          - (a - ρ.re) * Real.arctan ((a - ρ.re) / (y - ρ.im)))) := by
    intro y hy
    rw [intervalIntegral.integral_congr (g := fun x : ℝ =>
      -((y - ρ.im) * ((x - ρ.re) - (a - ρ.re)) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2))) (fun x _ => by
        simp [Complex.inv_im, Complex.normSq_apply]; ring)]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (y - ρ.im) * Real.log ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2) / 2
        - (a - ρ.re) * Real.arctan ((x - ρ.re) / (y - ρ.im)))]
    · intro x _
      exact (hasDerivAt_Q (A := a - ρ.re) hy (x - ρ.re)).comp_sub_const x ρ.re
    · apply Continuous.intervalIntegrable
      have : ∀ x : ℝ, (x - ρ.re) ^ 2 + (y - ρ.im) ^ 2 ≠ 0 := fun x => by positivity
      fun_prop (disch := exact this _)
  simp only [lhs, logDeriv_sub_const]
  rw [hV a hA, hV b hB, hR, hH d hD, hH c hC]
  have e1 : Real.arctan ((d - ρ.im) / (a - ρ.re)) = -(π / 2) - Real.arctan ((a - ρ.re) / (d - ρ.im)) := by
    rw [← inv_div]; exact Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (by linarith) (by linarith))
  have e2 : Real.arctan ((c - ρ.im) / (a - ρ.re)) = π / 2 - Real.arctan ((a - ρ.re) / (c - ρ.im)) := by
    rw [← inv_div]; exact Real.arctan_inv_of_pos (div_pos_of_neg_of_neg (by linarith) (by linarith))
  have e3 : Real.arctan ((d - ρ.im) / (b - ρ.re)) = π / 2 - Real.arctan ((b - ρ.re) / (d - ρ.im)) := by
    rw [← inv_div]; exact Real.arctan_inv_of_pos (div_pos (by linarith) (by linarith))
  have e4 : Real.arctan ((c - ρ.im) / (b - ρ.re)) = -(π / 2) - Real.arctan ((b - ρ.re) / (c - ρ.im)) := by
    rw [← inv_div]; exact Real.arctan_inv_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith))
  linear_combination (a - ρ.re) * e1 - (a - ρ.re) * e2 - (a - ρ.re) * e3 + (a - ρ.re) * e4

end Littlewood
