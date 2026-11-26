import LeanClassics.SelbergAux
import LeanClassics.NymanPlancherel

/-!
# Selberg's mean square under RH: the Γ-integral in mean square

In the Weil explicit formula the archimedean term is `(1/2π) ∫ h(r) gB(r) dr`, with
`gB(r) = Re ψ(1/4 + ir/2) − log π` (zeta23's `gammaBracket`). For the window kernels of `Selberg`
`h(r) = x^{1/2 + ir} ĝ(r)`, so the term is `√x · H(log x)` with

  `H(v) = (1/2π) ∫ ĝ(r) gB(r) e^{irv} dr`,

the Fourier transform of `φ = ĝ · gB`. `integral_norm_sq_Hz_le`: if `ĝ` is continuous,
`|ĝ(r)| ≤ M'/(1 + r²)` and `|ĝ(r)|² ≤ M δ²/(1 + δ²r²)`, then `|H|²` is integrable and

  `∫ |H(v)|² dv = (1/2π) ∫ |φ|² ≤ (1/2π) M Cd² (2π + 2 Jc) δ (log(1/δ) + 1)²`

(Plancherel, `Nyman.Plancherel.integral_norm_sq_fourier`; `|gB(r)| ≤ Cd log(2 + |r|)`). A pointwise
bound on the Γ-term would lose a factor `log²` here; the mean square does not.
-/

open Complex Real Set MeasureTheory Filter Topology FourierTransform

noncomputable section

namespace LeanClassics.Selberg

/-- The digamma function is continuous on `Re s > 0`. -/
lemma continuousOn_digamma : ContinuousOn Complex.digamma {s : ℂ | 0 < s.re} := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s (fun m h => by
      have := congrArg Complex.re h; simp at this hs; linarith [this ▸ hs,
        (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).differentiableWithinAt
  have hd' := (hd.deriv ho).continuousOn
  rw [Complex.digamma_def]
  exact hd'.div hd.continuousOn fun s hs => Complex.Gamma_ne_zero_of_re_pos hs

lemma continuous_gammaBracket : Continuous Zeta23.EF.gammaBracket := by
  unfold Zeta23.EF.gammaBracket
  refine Continuous.sub (Complex.continuous_re.comp ?_) continuous_const
  exact continuousOn_digamma.comp_continuous (by fun_prop) (fun r => by simp)

variable (gh : ℝ → ℂ)

/-- `φ = ĝ · gB`. -/
def φg (r : ℝ) : ℂ := gh r * (Zeta23.EF.gammaBracket r : ℂ)

/-- `H(v) = (1/2π) ∫ φ(r) e^{irv} dr`. -/
def Hz (v : ℝ) : ℂ := (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, φg gh r * cexp (I * r * v)

lemma Hz_eq_fourier (v : ℝ) : Hz gh v = (1 / (2 * Real.pi) : ℂ) * 𝓕 (φg gh) (-(1 / (2 * Real.pi)) * v) := by
  rw [Hz, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

variable {gh} {M' Cd : ℝ} (hgh : Continuous gh) (hM' : ∀ r, ‖gh r‖ ≤ M' / (1 + r ^ 2))
  (hCd : 0 < Cd) (hG : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|))
include hgh hM' hCd hG

omit hM' hCd hG in
lemma continuous_φg : Continuous (φg gh) := by
  unfold φg; have := continuous_gammaBracket; fun_prop

omit hgh in
lemma norm_φg_le (r : ℝ) :
    ‖φg gh r‖ ≤ M' * Cd * (Real.log (|r| + 3) ^ 2 / (1 + r ^ 2)) := by
  rw [φg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hL := one_le_log_add_three r
  have hl : Real.log (2 + |r|) ≤ Real.log (|r| + 3) ^ 2 := by
    have := Real.log_le_log (by positivity) (show 2 + |r| ≤ |r| + 3 by linarith)
    nlinarith
  have hM'0 : 0 ≤ M' := by
    have h1 := hM' 0; have h2 := norm_nonneg (gh 0); simp at h1; linarith
  calc ‖gh r‖ * |Zeta23.EF.gammaBracket r| ≤ (M' / (1 + r ^ 2)) * (Cd * Real.log (|r| + 3) ^ 2) :=
        mul_le_mul (hM' r) ((hG r).trans (mul_le_mul_of_nonneg_left hl hCd.le)) (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma integrable_φg : Integrable (φg gh) :=
  (integrable_hfun.const_mul (M' * Cd)).mono' (continuous_φg hgh).aestronglyMeasurable
    (Eventually.of_forall (norm_φg_le hM' hCd hG))

lemma memLp_φg : MemLp (φg gh) 2 := by
  have hm : AEStronglyMeasurable (φg gh) volume := (continuous_φg hgh).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hM'0 : 0 ≤ M' := by
    have h1 := hM' 0; have h2 := norm_nonneg (gh 0); simp at h1; linarith
  refine ((integrable_φg hgh hM' hCd hG).norm.const_mul (M' * Cd * 64)).mono'
    (hm.norm.pow 2) (Eventually.of_forall fun r => ?_)
  have h1 := norm_φg_le hM' hCd hG r
  have h2 : Real.log (|r| + 3) ^ 2 / (1 + r ^ 2) ≤ 64 := by
    refine (hfun_le r).trans ?_
    have : (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by rw [div_one]; linarith [abs_nonneg r]) (by norm_num)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  calc ‖φg gh r‖ * ‖φg gh r‖ ≤ (M' * Cd * 64) * ‖φg gh r‖ :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (norm_nonneg _)
    _ = _ := rfl

/-- **The Γ-integral in mean square.** -/
theorem integral_norm_sq_Hz_le {δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM0 : 0 ≤ M)
    (hM : ∀ r, ‖gh r‖ ^ 2 ≤ M * (δ ^ 2 / (1 + δ ^ 2 * r ^ 2))) :
    Continuous (Hz gh) ∧ Integrable (fun v => ‖Hz gh v‖ ^ 2) ∧
      ∫ v, ‖Hz gh v‖ ^ 2 ≤ 1 / (2 * Real.pi) * (M * Cd ^ 2 * ((2 * Real.pi + 2 * Jc) * δ
        * (Real.log (1 / δ) + 1) ^ 2)) := by
  have hi := integrable_φg hgh hM' hCd hG
  have hm := memLp_φg hgh hM' hCd hG
  have hP := Nyman.Plancherel.integral_norm_sq_fourier hi hm
  have hFc : Continuous (𝓕 (φg gh)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi
  have hsq : Integrable fun r => ‖φg gh r‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hm
  have hFi : Integrable fun ξ => ‖𝓕 (φg gh) ξ‖ ^ 2 := by
    by_contra hni
    have h0 : ∫ x, ‖φg gh x‖ ^ 2 = 0 := by rw [← hP, integral_undef hni]
    have hae : (fun x => ‖φg gh x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hsq).mp h0
    have hz : ∀ ξ, 𝓕 (φg gh) ξ = 0 := fun ξ => by
      rw [Real.fourier_real_eq]
      have : (fun v : ℝ => 𝐞 (-(v * ξ)) • φg gh v) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hae] with v hv
        have : φg gh v = 0 := by simpa using hv
        rw [this, smul_zero]
      rw [integral_congr_ae this, integral_zero]
    exact hni (by simp_rw [hz]; simp)
  set c : ℝ := -(1 / (2 * Real.pi)) with hc
  have hc0 : c ≠ 0 := by rw [hc]; have := Real.pi_pos; exact neg_ne_zero.mpr (by positivity)
  have hHc : Continuous (Hz gh) := by
    have e : Hz gh = fun v => (1 / (2 * Real.pi) : ℂ) * 𝓕 (φg gh) (c * v) :=
      funext (Hz_eq_fourier gh)
    rw [e]; fun_prop
  have hnorm : ∀ v, ‖Hz gh v‖ ^ 2 = (1 / (2 * Real.pi)) ^ 2 * ‖𝓕 (φg gh) (c * v)‖ ^ 2 := fun v => by
    rw [Hz_eq_fourier, norm_mul, mul_pow]
    congr 2
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hHi : Integrable fun v => ‖Hz gh v‖ ^ 2 := by
    simp_rw [hnorm]; exact (hFi.comp_mul_left' hc0).const_mul _
  refine ⟨hHc, hHi, ?_⟩
  have hval : ∫ v, ‖Hz gh v‖ ^ 2 = 1 / (2 * Real.pi) * ∫ r, ‖φg gh r‖ ^ 2 := by
    simp_rw [hnorm]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun ξ => ‖𝓕 (φg gh) ξ‖ ^ 2) c, hP,
      smul_eq_mul, hc]
    have := Real.pi_pos
    rw [abs_of_neg (by rw [inv_neg]; exact neg_neg_of_pos (by positivity))]
    field_simp
  rw [hval]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hJ := integral_wJ_le hδ hδ1
  have hpt : ∀ r, ‖φg gh r‖ ^ 2 ≤ M * Cd ^ 2 * wJ δ r := fun r => by
    rw [φg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hg2 := hM r
    have hgB : Zeta23.EF.gammaBracket r ^ 2 ≤ Cd ^ 2 * Real.log (|r| + 3) ^ 2 := by
      have h1 := hG r
      have hl : Real.log (2 + |r|) ≤ Real.log (|r| + 3) :=
        Real.log_le_log (by positivity) (by linarith)
      have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
      have : |Zeta23.EF.gammaBracket r| ≤ Cd * Real.log (|r| + 3) :=
        h1.trans (mul_le_mul_of_nonneg_left hl hCd.le)
      have h0 : 0 ≤ Cd * Real.log (|r| + 3) := le_trans (abs_nonneg _) this
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    calc ‖gh r‖ ^ 2 * Zeta23.EF.gammaBracket r ^ 2
        ≤ (M * (δ ^ 2 / (1 + δ ^ 2 * r ^ 2))) * (Cd ^ 2 * Real.log (|r| + 3) ^ 2) :=
          mul_le_mul hg2 hgB (sq_nonneg _) (by positivity)
      _ = M * Cd ^ 2 * wJ δ r := by unfold wJ; ring
  calc ∫ r, ‖φg gh r‖ ^ 2 ≤ ∫ r, M * Cd ^ 2 * wJ δ r :=
        integral_mono hsq (hJ.1.const_mul _) hpt
    _ = M * Cd ^ 2 * ∫ r, wJ δ r := integral_const_mul _ _
    _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left hJ.2 (by positivity)

end LeanClassics.Selberg
