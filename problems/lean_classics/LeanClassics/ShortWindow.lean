/-
Zeros in a unit window: N(T + 1) − N(T) = O(log T), where N(T) counts the zeros of ζ in the
critical strip with 0 < Im ρ ≤ T, with multiplicity.

Proof. Riemann–von Mangoldt gives |N(T) − F(T)| ≤ C log T with F(T) = (T/2π)log(T/2π) − T/2π, and
F(T + 1) − F(T) = ((T + 1)log(T + 1) − T log T − log 2π − 1)/2π ≤ log(T + 1)/2π because
T log(1 + 1/T) ≤ 1. For T ≥ 2, log(T + 1) ≤ 2 log T.
-/
import LeanClassics.RiemannVonMangoldt

open Real

noncomputable section

namespace LeanClassics.ShortWindow

lemma F_step {T : ℝ} (hT : 2 ≤ T) :
    ((T + 1) / (2 * π) * Real.log ((T + 1) / (2 * π)) - (T + 1) / (2 * π))
      - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π)) ≤ Real.log (T + 1) := by
  have hpi : 0 < 2 * π := by positivity
  have hT0 : 0 < T := by linarith
  have hlpi : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
  rw [Real.log_div (by linarith) hpi.ne', Real.log_div hT0.ne' hpi.ne']
  have hstep : T * (Real.log (T + 1) - Real.log T) ≤ 1 := by
    rw [← Real.log_div (by linarith) hT0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (T + 1) / T by positivity)
    rw [show (T + 1) / T - 1 = 1 / T by field_simp; ring] at this
    calc T * Real.log ((T + 1) / T) ≤ T * (1 / T) := mul_le_mul_of_nonneg_left this hT0.le
      _ = 1 := by field_simp
  have hl1 : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
  have e : (T + 1) / (2 * π) * (Real.log (T + 1) - Real.log (2 * π)) - (T + 1) / (2 * π)
      - (T / (2 * π) * (Real.log T - Real.log (2 * π)) - T / (2 * π))
      = (T * (Real.log (T + 1) - Real.log T) + Real.log (T + 1) - Real.log (2 * π) - 1) / (2 * π) := by
    field_simp; ring
  rw [e, div_le_iff₀ hpi]
  have h2pi : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_left h2pi hl1]

/-- **N(T + 1) − N(T) = O(log T)**: the number of zeros (with multiplicity) with `T < Im ρ ≤ T + 1`
in the critical strip is at most `C log T` for large `T`. -/
theorem zeroCount_add_one_sub_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1},
        (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ)
      - ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ)
      ≤ C * Real.log T := by
  obtain ⟨C, T₀, h⟩ := RvM.riemann_von_mangoldt
  refine ⟨2 + 3 * |C|, max T₀ 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  have hT0 : T₀ ≤ T := le_of_max_le_left hT
  have h1 := (abs_le.mp (h (T + 1) (by linarith))).2
  have h0 := (abs_le.mp (h T hT0)).1
  have hF := F_step hT2
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : Real.log (T + 1) ≤ 2 * Real.log T := by
    rw [← Real.log_rpow (by linarith), show ((2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hC1 : C * Real.log (T + 1) ≤ |C| * (2 * Real.log T) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.log_nonneg (by linarith))).trans
      (mul_le_mul_of_nonneg_left hl2 (abs_nonneg C))
  have hC0 : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hlT
  have e : (2 + 3 * |C|) * Real.log T = 2 * Real.log T + 3 * (|C| * Real.log T) := by ring
  rw [e]
  linarith

end LeanClassics.ShortWindow
