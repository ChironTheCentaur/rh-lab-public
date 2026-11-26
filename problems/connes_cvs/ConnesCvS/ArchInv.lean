import ConnesCvS.WeilEntries

/-!
# Chain step L3c, part 2a: Fourier inversion and the Poisson kernel in zeta23's convention

`paperFT f r = ∫ f(u) e^{iru} du` (zeta23). From Mathlib's inversion theorem:
* `inv_paperFT`: `∫ paperFT f r · e^{−irv} dr = 2π f(v)` for integrable `f` with integrable `paperFT f`, at continuity
  points `v`;
* `paperFT_expAbs`: the transform of `e^{−b|u|}` is the Poisson kernel `2b/(b² + r²)`;
* `integral_paperFT_mul_poisson`: `∫ paperFT k r · 2b/(b² + r²) dr = 2π ∫ k(v) e^{−b|v|} dv` (Fubini);
* `integral_paperFT`: `∫ paperFT k r dr = 2π k(0)`.
These turn the archimedean integral of `literatureRHS` into time-domain integrals (chain step L3c, part 2b).
-/

open Real MeasureTheory Set Complex

namespace ConnesCvS.ArchInv

open scoped FourierTransform

lemma paperFT_eq_fourier (f : ℝ → ℂ) (r : ℝ) : Zeta23.paperFT f r = 𝓕 f (-(r / (2 * π))) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold Zeta23.paperFT
  congr 1; funext v
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast; field_simp

/-- **Fourier inversion, zeta23 convention.** -/
theorem inv_paperFT {f : ℝ → ℂ} (hf : Integrable f) (hF : Integrable (fun r : ℝ => Zeta23.paperFT f r)) {v : ℝ}
    (hv : ContinuousAt f v) :
    ∫ r : ℝ, Zeta23.paperFT f r * cexp (-(I * r * v)) = 2 * π * f v := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hFF : ∀ ξ : ℝ, 𝓕 f ξ = Zeta23.paperFT f ((-(2 * π) * ξ : ℝ) : ℂ) := by
    intro ξ; rw [paperFT_eq_fourier]; congr 1; field_simp
  have hF' : Integrable (𝓕 f) := by
    have : Integrable (fun ξ : ℝ => Zeta23.paperFT f ((-(2 * π) * ξ : ℝ) : ℂ)) :=
      hF.comp_mul_left' (by simpa using hπ)
    exact this.congr (Filter.Eventually.of_forall fun ξ => (hFF ξ).symm)
  have hinv := hf.fourierInv_fourier_eq hF' hv
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  set g : ℝ → ℂ := fun r => Zeta23.paperFT f r * cexp (-(I * r * v)) with hgdef
  have hsub : (∫ ξ : ℝ, g (-(2 * π) * ξ)) = |(-(2 * π))⁻¹| • ∫ r : ℝ, g r := Measure.integral_comp_mul_left g (-(2 * π))
  have hg : ∀ ξ : ℝ, g (-(2 * π) * ξ) = cexp (↑(-2 * π * ξ * -v) * I) • 𝓕 f ξ := by
    intro ξ
    rw [hFF ξ, smul_eq_mul, mul_comm (cexp _)]
    simp only [hgdef]
    congr 2; push_cast; ring
  have hL : (∫ ξ : ℝ, g (-(2 * π) * ξ)) = f v := by
    rw [← hinv]; exact integral_congr_ae (Filter.Eventually.of_forall hg)
  have habs : |(-(2 * π))⁻¹| = (2 * π)⁻¹ := by
    rw [abs_inv, abs_neg, abs_of_pos (by positivity)]
  rw [hL, habs, Complex.real_smul] at hsub
  have h2 : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ
  change ∫ r : ℝ, g r = _
  rw [hsub]; push_cast; field_simp

/-- `e^{−b|u|}` as a complex function. -/
noncomputable def expAbs (b : ℝ) : ℝ → ℂ := fun u => (Real.exp (-(b * |u|)) : ℂ)

lemma continuous_expAbs (b : ℝ) : Continuous (expAbs b) := by unfold expAbs; fun_prop

lemma integrable_expAbs {b : ℝ} (hb : 0 < b) : Integrable (expAbs b) := by
  have h : Integrable (fun u : ℝ => Real.exp (-(b * |u|))) := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(b * |u|))) (Iic 0) :=
      (integrableOn_exp_mul_Iic hb 0).congr_fun (fun u hu => by
        rw [abs_of_nonpos (show u ≤ 0 from hu)]; ring_nf) measurableSet_Iic
    have h2 : IntegrableOn (fun u : ℝ => Real.exp (-(b * |u|))) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun (fun u hu => by
        rw [abs_of_pos (show 0 < u from hu)]; ring_nf) measurableSet_Ioi
    have := h1.union h2
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  exact h.ofReal

/-- The transform of `e^{−b|u|}` is the Poisson kernel `2b/(b² + r²)`. -/
theorem paperFT_expAbs {b : ℝ} (hb : 0 < b) (r : ℝ) :
    Zeta23.paperFT (expAbs b) r = ((2 * b / (b ^ 2 + r ^ 2) : ℝ) : ℂ) := by
  unfold Zeta23.paperFT expAbs
  have hint : Integrable (fun u : ℝ => (Real.exp (-(b * |u|)) : ℂ) * cexp (I * r * u)) := by
    refine ((integrable_expAbs hb).mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun u => ?_))
    rw [show I * (r : ℂ) * u = ((r * u : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn]
  have h1 : ∫ u in Iic (0 : ℝ), (Real.exp (-(b * |u|)) : ℂ) * cexp (I * r * u) =
      ∫ u in Iic (0 : ℝ), cexp ((b + I * r) * u) := by
    refine setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
    rw [abs_of_nonpos hu, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : ∫ u in Ioi (0 : ℝ), (Real.exp (-(b * |u|)) : ℂ) * cexp (I * r * u) =
      ∫ u in Ioi (0 : ℝ), cexp ((-b + I * r) * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [abs_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2, integral_exp_mul_complex_Iic (by simpa using hb) 0,
    integral_exp_mul_complex_Ioi (by simpa using hb) 0]
  have hp : (b : ℂ) + I * r ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hm : -(b : ℂ) + I * r ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hq : ((b ^ 2 + r ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < b ^ 2 + r ^ 2 := by positivity
    exact_mod_cast this.ne'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [div_add_div _ _ hp hm]
  have hq' : (b : ℂ) ^ 2 + (r : ℂ) ^ 2 ≠ 0 := by push_cast at hq; exact hq
  push_cast
  rw [div_eq_div_iff (mul_ne_zero hp hm) hq']
  linear_combination (-2 * (b : ℂ) * (r : ℂ) ^ 2) * Complex.I_sq

/-- `∫ (2b/(b² + r²)) e^{−irv} dr = 2π e^{−b|v|}`. -/
theorem integral_poisson_exp {b : ℝ} (hb : 0 < b) (v : ℝ) :
    ∫ r : ℝ, ((2 * b / (b ^ 2 + r ^ 2) : ℝ) : ℂ) * cexp (-(I * r * v)) = 2 * π * (Real.exp (-(b * |v|)) : ℂ) := by
  have hF : Integrable (fun r : ℝ => Zeta23.paperFT (expAbs b) r) := by
    simp_rw [paperFT_expAbs hb]
    refine Integrable.ofReal ?_
    have h := (integrable_inv_one_add_sq.comp_div (by positivity : b ≠ 0)).const_mul (2 / b)
    refine h.congr (Filter.Eventually.of_forall fun r => ?_)
    have hb0 : b ≠ 0 := hb.ne'
    have hq : b ^ 2 + r ^ 2 ≠ 0 := by positivity
    show 2 / b * (1 + (r / b) ^ 2)⁻¹ = 2 * b / (b ^ 2 + r ^ 2)
    rw [div_pow, one_add_div (pow_ne_zero 2 hb0), inv_div]
    field_simp
  have := inv_paperFT (integrable_expAbs hb) hF (continuous_expAbs b).continuousAt (v := v)
  simp_rw [paperFT_expAbs hb] at this
  rw [this]; rfl

/-- `∫ paperFT k = 2π k(0)`. -/
theorem integral_paperFT {k : ℝ → ℂ} (hk : Integrable k) (hF : Integrable (fun r : ℝ => Zeta23.paperFT k r))
    (hc : ContinuousAt k 0) : ∫ r : ℝ, Zeta23.paperFT k r = 2 * π * k 0 := by
  have := inv_paperFT hk hF hc
  simpa using this

/-- The Poisson kernel `2b/(b² + r²)` is integrable. -/
lemma integrable_poisson {b : ℝ} (hb : 0 < b) : Integrable (fun r : ℝ => ((2 * b / (b ^ 2 + r ^ 2) : ℝ) : ℂ)) := by
  have h := (paperFT_expAbs hb)
  have hF : Integrable (fun r : ℝ => Zeta23.paperFT (expAbs b) r) := by
    simp_rw [paperFT_expAbs hb]
    refine Integrable.ofReal ?_
    have h := (integrable_inv_one_add_sq.comp_div (by positivity : b ≠ 0)).const_mul (2 / b)
    refine h.congr (Filter.Eventually.of_forall fun r => ?_)
    have hb0 : b ≠ 0 := hb.ne'
    show 2 / b * (1 + (r / b) ^ 2)⁻¹ = 2 * b / (b ^ 2 + r ^ 2)
    rw [div_pow, one_add_div (pow_ne_zero 2 hb0), inv_div]
    field_simp
  simpa [paperFT_expAbs hb] using hF

/-- **Poisson kernel against a transform (Fubini):** `∫ paperFT k r · 2b/(b² + r²) dr = 2π ∫ k(v) e^{−b|v|} dv`. -/
theorem integral_paperFT_mul_poisson {k : ℝ → ℂ} (hk : Integrable k) {b : ℝ} (hb : 0 < b) :
    ∫ r : ℝ, Zeta23.paperFT k r * ((2 * b / (b ^ 2 + r ^ 2) : ℝ) : ℂ) =
      2 * π * ∫ v : ℝ, k v * (Real.exp (-(b * |v|)) : ℂ) := by
  set P : ℝ → ℂ := fun r => ((2 * b / (b ^ 2 + r ^ 2) : ℝ) : ℂ) with hPdef
  have hP := integrable_poisson hb
  have hprod : Integrable (fun z : ℝ × ℝ => k z.2 * cexp (I * z.1 * z.2) * P z.1) (volume.prod volume) := by
    have h0 := hP.mul_prod hk
    refine h0.mono ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine (hk.aestronglyMeasurable.comp_snd.mul ?_).mul ?_
      · exact (by fun_prop : Continuous fun z : ℝ × ℝ => cexp (I * z.1 * z.2)).aestronglyMeasurable
      · have hc : Continuous fun z : ℝ × ℝ => ((2 * b / (b ^ 2 + z.1 ^ 2) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun z => by positivity)
        exact hc.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul,
        show I * (z.1 : ℂ) * z.2 = ((z.1 * z.2 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp only [mul_one, P]; rw [mul_comm]
  have e1 : ∀ r : ℝ, Zeta23.paperFT k r * P r = ∫ v : ℝ, k v * cexp (I * r * v) * P r := by
    intro r; unfold Zeta23.paperFT; rw [integral_mul_const]
  simp_rw [show ∀ r : ℝ, Zeta23.paperFT k r * ((2 * b / (b ^ 2 + r ^ 2) : ℝ) : ℂ) = Zeta23.paperFT k r * P r
    from fun r => rfl, e1]
  rw [integral_integral_swap hprod, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hv := integral_poisson_exp hb (-v)
  simp only [abs_neg] at hv
  have e2 : ∀ r : ℝ, k v * cexp (I * r * v) * P r = k v * (P r * cexp (-(I * r * (-v : ℝ)))) := by
    intro r; push_cast; ring_nf
  simp_rw [e2]
  rw [integral_const_mul]
  simp only [P]; rw [hv]; ring

end ConnesCvS.ArchInv
