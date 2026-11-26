import LeanClassics.S1Local

/-!
# Littlewood's `S₁(T)`: the horizontal arg changes, integrated in `t`

`H(t) = ∫_{1/2}^{2} Im ζ'/ζ(σ + it) dσ` is the change of `arg ζ` along the horizontal segment at
height `t`. Since `∂ₜ log‖ζ(σ + it)‖ = −Im ζ'/ζ(σ + it)` wherever `ζ ≠ 0`, Fubini on
`[1/2, 2] × [0, T]` gives

  `∫₀ᵀ H(t) dt = ∫_{1/2}^{2} (log‖ζ(σ)‖ − log‖ζ(σ + iT)‖) dσ`.

The FTC in `t` is used for every `σ` outside the finite set of real parts of zeros in the
rectangle (and `σ = 1`); `ζ'/ζ` is integrable on the rectangle by `S1Local`.
-/

open Complex Real Set MeasureTheory Filter Metric Topology
open LeanClassics.Volchkov.Green

noncomputable section

namespace LeanClassics.S1

/-- The integrand `Im ζ'/ζ(σ + it)`. -/
def F (σ t : ℝ) : ℝ := (logDeriv riemannZeta (σ + t * I)).im

lemma continuousAt_logDeriv_riemannZeta {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have ha : AnalyticAt ℂ riemannZeta s := Zeta23.RvM.analyticOnNhd_riemannZeta
    (S := {s}) (by simpa [eq_comm] using hs1) s rfl
  have : ContinuousAt (fun z => deriv riemannZeta z / riemannZeta z) s :=
    ha.deriv.continuousAt.div ha.continuousAt hz
  exact this

/-- `t ↦ log‖ζ(σ + it)‖` has derivative `−Im ζ'/ζ(σ + it)` where `ζ(σ + it) ≠ 0`, `σ + it ≠ 1`. -/
lemma hasDerivAt_log_norm_vertical {σ t : ℝ} (hs1 : (σ : ℂ) + t * I ≠ 1)
    (hz : riemannZeta (σ + t * I) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log ‖riemannZeta (σ + u * I)‖) (-F σ t) t := by
  have hd : DifferentiableAt ℂ riemannZeta (σ + t * I) := differentiableAt_riemannZeta hs1
  have h := hasDerivAt_line (p := (σ : ℂ)) (v := I) (τ := t) (hasFDerivAt_log_norm hd hz)
  convert h using 1
  simp [F]

/-- The FTC on one vertical line avoiding the zeros and the pole. -/
lemma integral_F_eq {σ T : ℝ} (hT : 0 ≤ T) (hσ1 : σ ≠ 1)
    (hz : ∀ t ∈ Icc 0 T, riemannZeta (σ + t * I) ≠ 0) :
    ∫ t in (0 : ℝ)..T, F σ t =
      Real.log ‖riemannZeta σ‖ - Real.log ‖riemannZeta (σ + T * I)‖ := by
  have hne1 : ∀ t : ℝ, (σ : ℂ) + t * I ≠ 1 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    exact hσ1 this
  have hu : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  have hderiv : ∀ t ∈ uIcc 0 T, HasDerivAt (fun u : ℝ => Real.log ‖riemannZeta (σ + u * I)‖)
      (-F σ t) t := fun t ht => hasDerivAt_log_norm_vertical (hne1 t) (hz t (hu ▸ ht))
  have hcont : ContinuousOn (fun t => -F σ t) (uIcc 0 T) := by
    intro t ht
    have hc := continuousAt_logDeriv_riemannZeta (hne1 t) (hz t (hu ▸ ht))
    have hl : Continuous (fun u : ℝ => (σ : ℂ) + u * I) := by fun_prop
    exact ((Complex.continuous_im.continuousAt.comp
      (ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun u : ℝ => (σ : ℂ) + u * I) (x := t)
        hc hl.continuousAt)).neg).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_neg] at h
  simp only [ofReal_zero, zero_mul, add_zero] at h
  linarith

/-- The finite exceptional set of real parts: `1` and the real parts of the zeros in the
rectangle `[1/2, 2] × [0, T]`. -/
def badSigma (T : ℝ) : Set ℝ :=
  insert 1 (Complex.re '' ((Icc (1 / 2 : ℝ) 2 ×ℂ Icc 0 T) ∩
    {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}))

lemma badSigma_finite (T : ℝ) : (badSigma T).Finite :=
  ((Zeta23.RvM.riemannZeta_zeros_finite_of_isCompact
    (isCompact_Icc.reProdIm isCompact_Icc)).image _).insert 1

lemma integral_F_eq_of_not_mem {σ T : ℝ} (hT : 0 ≤ T) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (hbad : σ ∉ badSigma T) :
    ∫ t in (0 : ℝ)..T, F σ t =
      Real.log ‖riemannZeta σ‖ - Real.log ‖riemannZeta (σ + T * I)‖ := by
  have hσ1 : σ ≠ 1 := fun h => hbad (h ▸ mem_insert _ _)
  refine integral_F_eq hT hσ1 fun t ht h0 => hbad (mem_insert_of_mem _ ⟨σ + t * I, ⟨?_, ?_, h0⟩, ?_⟩)
  · rw [mem_reProdIm]; simpa using ⟨⟨by linarith [hσ.1], hσ.2⟩, ht⟩
  · intro h; have := congrArg Complex.re h; simp at this; exact hσ1 this
  · simp

/-- `F` is integrable on `(1/2, 2] × (0, T]`. -/
lemma integrable_F (T : ℝ) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (1 / 2 : ℝ) 2)).prod (volume.restrict (Ioc 0 T))) := by
  rw [Measure.prod_restrict]
  have h := (integrableOn_logDeriv_riemannZeta_rect (1 / 2) 2 0 T).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact h.im

/-- **Fubini.** `∫₀ᵀ ∫_{1/2}^2 Im ζ'/ζ(σ+it) dσ dt = ∫_{1/2}^2 (log‖ζ(σ)‖ − log‖ζ(σ+iT)‖) dσ`. -/
theorem integral_H_eq {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (∫ σ in (1 / 2 : ℝ)..2, F σ t) =
      ∫ σ in (1 / 2 : ℝ)..2,
        (Real.log ‖riemannZeta σ‖ - Real.log ‖riemannZeta (σ + T * I)‖) := by
  have h12 : (1 / 2 : ℝ) ≤ 2 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le h12]
  rw [← integral_integral_swap (integrable_F T)]
  refine integral_congr_ae ?_
  have hnull : volume (badSigma T) = 0 := (badSigma_finite T).measure_zero _
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with σ hσ hbad
  rw [← intervalIntegral.integral_of_le hT]
  exact integral_F_eq_of_not_mem hT (Ioc_subset_Icc_self hσ) hbad

/-- `t ↦ ∫_{1/2}^2 Im ζ'/ζ(σ+it) dσ` is integrable on `[0, T]`. -/
theorem intervalIntegrable_H {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => ∫ σ in (1 / 2 : ℝ)..2, F σ t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
  exact (integrable_F T).integral_prod_right

/-- For almost every `t ∈ (0, T]`, `σ ↦ ζ'/ζ(σ + it)` is integrable on `[1/2, 2]`. -/
theorem ae_intervalIntegrable_horizontal (T : ℝ) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Ioc 0 T)),
      IntervalIntegrable (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) volume
        (1 / 2) 2 := by
  have h := (integrableOn_logDeriv_riemannZeta_rect (1 / 2) 2 0 T).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  filter_upwards [h.prod_left_ae] with t ht
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr ht

end LeanClassics.S1
