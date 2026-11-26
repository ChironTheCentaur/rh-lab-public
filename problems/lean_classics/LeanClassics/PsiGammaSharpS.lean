/-
**The sharp Γ-term for the septic-ramp test function** (θ sharpening S1d).

`PsiGammaSharp.gamma_term_sharp` and `integral_norm_k_sharp` restated for `VonKochS.k a η` (septic ramp); the
generic three-range integral bound, `L0` and the digamma bounds are reused from `PsiGammaSharp`.
-/
import LeanClassics.PsiGammaSharp
import LeanClassics.VonKochSSharp

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKochS

noncomputable section

namespace LeanClassics.PsiGammaSharpS

open LeanClassics.PsiGammaSharp

section kq

variable {a η : ℝ}

/-- **`‖k‖₁ ≤ 2M`** (`|F u| ≤ e^{u/2}` on `[0, a + η]`). -/
lemma integral_norm_k_sharp (hη : 0 < η) (ha : 0 ≤ a) : ∫ u, ‖k a η u‖ ≤ 2 * M a η := by
  have hbound : ∀ u, ‖k a η u‖ ≤ (Icc 0 (a + η)).indicator (fun u => Real.exp (u / 2)) u := fun u => by
    simp only [k, Complex.norm_real, Real.norm_eq_abs]
    by_cases hu : u ∈ Icc 0 (a + η)
    · rw [indicator_of_mem hu]
      have h := abs_mul3_le (le_of_eq (abs_of_pos (E_pos u))) (abs_P_le u) (abs_Q_le a η u)
      simpa [F, E] using h
    · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).1, abs_zero]
  have hint : Integrable ((Icc 0 (a + η)).indicator (fun u => Real.exp (u / 2))) :=
    ((Real.continuous_exp.comp (continuous_id.div_const 2)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hle := integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg (k a η u)) hint
    (Eventually.of_forall hbound)
  refine hle.trans ?_
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_div (fun u => Real.exp u) (by norm_num : (2 : ℝ) ≠ 0),
    integral_exp]
  have : 0 < Real.exp (0 / 2) := Real.exp_pos _
  simp only [smul_eq_mul, M]
  nlinarith [Real.exp_pos (0 / 2 : ℝ)]

/-- **The sharp Γ-term bound** for `k a η`, any `R ≥ 1`, given `|γB r| ≤ c₁ log(2 + |r|) + c₀`. -/
theorem gamma_term_sharp {c₁ c₀ R : ℝ} (hη : 0 < η) (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R)
    (hγ : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ c₁ * Real.log (2 + |r|) + c₀) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖
      ≤ (1 / Real.pi) * ((∫ u, ‖k a η u‖) * L0 c₁ c₀
        + (∫ u, ‖deriv (k a η) u‖) * (L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2)
        + (∫ u, ‖deriv (deriv (k a η)) u‖) * ((L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R)) := by
  set f : ℝ → ℂ := fun r => Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ) with hf
  have hnf : ∀ r : ℝ, ‖f r‖ = ‖Zeta23.paperFT (k a η) r‖ * |Zeta23.EF.gammaBracket r| := fun r => by
    simp only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hg0 : ∀ r : ℝ, 0 ≤ c₁ * Real.log (2 + |r|) + c₀ := fun r => by
    have := Real.log_nonneg (by linarith [abs_nonneg r] : (1 : ℝ) ≤ 2 + |r|); positivity
  have him : ∀ r : ℝ, (r : ℂ).im = 0 := fun r => Complex.ofReal_im r
  have hA0 : 0 ≤ ∫ u, ‖k a η u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI10 : 0 ≤ ∫ u, ‖deriv (k a η) u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI20 : 0 ≤ ∫ u, ‖deriv (deriv (k a η)) u‖ := integral_nonneg fun _ => norm_nonneg _
  have key := norm_integral_le_three (f := f) hc₁ hc₀ hR hA0 hI10 hI20
    (fun r => by
      rw [hnf]
      exact mul_le_mul (norm_h_le (a := a) hη (r : ℂ) (him r)) (hγ r) (abs_nonneg _) hA0)
    (fun r => by
      rw [hnf, mul_right_comm]
      have h := norm_h_mul_le (a := a) hη (r : ℂ) (him r)
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      exact mul_le_mul h (hγ r) (abs_nonneg _) hI10)
    (fun r => by
      rw [hnf, mul_right_comm]
      have h := norm_h_mul_sq_le (a := a) hη (r : ℂ) (him r)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      exact mul_le_mul h (hγ r) (abs_nonneg _) hI20)
  rw [norm_mul]
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hc]
  have hpi := Real.pi_pos
  calc 1 / (2 * Real.pi) * ‖∫ r, f r‖ ≤ 1 / (2 * Real.pi) * (2 * _) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp
end kq

end LeanClassics.PsiGammaSharpS
