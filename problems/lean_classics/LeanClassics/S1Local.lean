import LeanClassics.VolGreen
import Zeta23.RvM.LocalCount

/-!
# Littlewood's `S₁(T)`: local integrability of `ζ'/ζ`

`logDeriv riemannZeta` is integrable on every compact subset of `ℂ` (planar Lebesgue measure),
and on every rectangle `[a, b] × [c, d]` written in real coordinates. Near a zero `ρ` of order
`n`, `ζ'/ζ = n/(s − ρ) + (holomorphic)`; near the pole, `ζ = ζ₁/(s − 1)` with Mathlib's entire
`riemannZeta₁`; and `1/s` is integrable near `0` in the plane (`integrableOn_ball_of_norm_le_rpow`).
-/

open Complex Real Set MeasureTheory Filter Metric Topology
open LeanClassics.Volchkov.Green

noncomputable section

namespace LeanClassics.S1

/-- `c/(s − ρ)` is integrable on every ball about `ρ`. -/
lemma integrableOn_div_sub (c ρ : ℂ) (r : ℝ) :
    IntegrableOn (fun s : ℂ => c / (s - ρ)) (ball ρ r) := by
  have h0 : IntegrableOn (fun s : ℂ => c / s) (ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := ‖c‖) (α := 1)
      (by rw [Complex.finrank_real_complex]; norm_num)
      (by rw [Complex.finrank_real_complex]; norm_num) ?_ ?_
    · refine Eventually.of_forall fun s => ?_
      rw [norm_div, Real.rpow_neg_one, div_eq_mul_inv]
    · exact (measurable_const.mul measurable_inv).aestronglyMeasurable.congr
        (Eventually.of_forall fun s => (div_eq_mul_inv c s).symm)
  have hmp := measurePreserving_sub_right (volume : Measure ℂ) ρ
  have := (hmp.integrableOn_comp_preimage (measurableEmbedding_subRight ρ)
    (f := fun s : ℂ => c / s) (s := ball 0 r)).mpr h0
  have hpre : (fun s : ℂ => s - ρ) ⁻¹' ball 0 r = ball ρ r := by
    ext s; simp [dist_eq_norm]
  rw [hpre] at this
  exact this

/-- `c/(s − ρ)` is integrable on every bounded set. -/
lemma integrableOn_div_sub_of_isBounded (c ρ : ℂ) {K : Set ℂ} (hK : Bornology.IsBounded K) :
    IntegrableOn (fun s : ℂ => c / (s - ρ)) K := by
  obtain ⟨r, hr⟩ := hK.subset_ball ρ
  exact (integrableOn_div_sub c ρ r).mono_set hr

/-- `logDeriv f` is integrable on a compact set on whose neighbourhood `f` is analytic, provided no
zero in the set has infinite order. -/
lemma integrableOn_logDeriv {f : ℂ → ℂ} {R : Set ℂ} (hRc : IsCompact R)
    (hf : AnalyticOnNhd ℂ f R) (htop : ∀ ρ ∈ R, f ρ = 0 → analyticOrderAt f ρ ≠ ⊤) :
    IntegrableOn (logDeriv f) R := by
  have hloc : LocallyIntegrableOn (logDeriv f) R := by
    intro x hx
    refine IntegrableAtFilter.filter_mono nhdsWithin_le_nhds ?_
    by_cases hx0 : f x = 0
    · obtain ⟨ε, hε, h, hP⟩ := local_factor (hf x hx) (htop x hx hx0)
      refine ⟨ball x (ε / 2), ball_mem_nhds x (by positivity), ?_⟩
      have i1 : IntegrableOn (fun s => (analyticOrderNatAt f x : ℂ) / (s - x)) (ball x (ε / 2)) :=
        integrableOn_div_sub _ x _
      have hsub : closedBall x (ε / 2) ⊆ ball x ε := closedBall_subset_ball (by linarith)
      have hc : ContinuousOn (logDeriv h) (closedBall x (ε / 2)) := by
        intro s hs
        obtain ⟨h1, h2, -⟩ := hP s (hsub hs)
        have : ContinuousAt (fun z => deriv h z / h z) s :=
          h1.deriv.continuousAt.div h1.continuousAt h2
        exact this.continuousWithinAt
      have i2 : IntegrableOn (logDeriv h) (ball x (ε / 2)) :=
        (hc.integrableOn_compact (isCompact_closedBall x (ε / 2))).mono_set ball_subset_closedBall
      refine (i1.add i2).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with s hs hsx
      exact (local_logDeriv hP (ball_subset_ball (by linarith) hs) hsx).symm
    · have hev : ∀ᶠ s in 𝓝 x, AnalyticAt ℂ f s ∧ f s ≠ 0 :=
        (hf x hx).eventually_analyticAt.and ((hf x hx).continuousAt.eventually_ne hx0)
      obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff_ball.mp hev
      refine ⟨closedBall x (ε / 2), closedBall_mem_nhds x (by positivity), ?_⟩
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall x (ε / 2)) ?_
      intro s hs
      obtain ⟨h1, h2⟩ := hεP s (closedBall_subset_ball (by linarith) hs)
      have : ContinuousAt (fun z => deriv f z / f z) s :=
        h1.deriv.continuousAt.div h1.continuousAt h2
      exact this.continuousWithinAt
  exact hloc.integrableOn_isCompact hRc

lemma analyticOnNhd_riemannZeta₁ : AnalyticOnNhd ℂ riemannZeta₁ univ :=
  fun z _ => differentiable_riemannZeta₁.analyticAt z

lemma riemannZeta₁_two_ne_zero : riemannZeta₁ 2 ≠ 0 := by
  have h := riemannZeta_eq_inv_sub_mul (s := 2) (by norm_num)
  intro h0
  rw [h0, mul_zero] at h
  exact riemannZeta_ne_zero_of_one_lt_re (s := 2) (by norm_num) h

lemma analyticOrderAt_riemannZeta₁_ne_top (z : ℂ) : analyticOrderAt riemannZeta₁ z ≠ ⊤ := by
  refine analyticOnNhd_riemannZeta₁.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ 2) (mem_univ z) ?_
  rw [((analyticOnNhd_riemannZeta₁) 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr
    riemannZeta₁_two_ne_zero]
  exact ENat.zero_ne_top

/-- Away from `1` and the zeros, `ζ'/ζ = ζ₁'/ζ₁ − 1/(s − 1)`. -/
lemma logDeriv_riemannZeta_eq {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv riemannZeta₁ s - 1 / (s - 1) := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ := riemannZeta_eq_inv_sub_mul hs1
  have h1 : riemannZeta₁ s ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hζ; exact hz hζ
  rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, hζ]
  field_simp
  ring

/-- **`ζ'/ζ` is integrable on every compact set** (planar Lebesgue measure). -/
theorem integrableOn_logDeriv_riemannZeta {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (logDeriv riemannZeta) K := by
  have i1 : IntegrableOn (logDeriv riemannZeta₁) K :=
    integrableOn_logDeriv hK (analyticOnNhd_riemannZeta₁.mono (subset_univ _))
      (fun ρ _ _ => analyticOrderAt_riemannZeta₁_ne_top ρ)
  have i2 : IntegrableOn (fun s : ℂ => 1 / (s - 1)) K :=
    integrableOn_div_sub_of_isBounded 1 1 hK.isBounded
  have hfin := Zeta23.RvM.riemannZeta_zeros_finite_of_isCompact hK
  have hnull : volume (insert (1 : ℂ) (K ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0})) = 0 :=
    (hfin.insert 1).measure_zero _
  refine (i1.sub i2).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem₀ hK.measurableSet.nullMeasurableSet,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with s hsK hs
  simp only [mem_insert_iff, mem_inter_iff, mem_setOf_eq, not_or, not_and] at hs
  exact (logDeriv_riemannZeta_eq hs.1 (hs.2 hsK hs.1)).symm

/-- The same on a rectangle in real coordinates: `(σ, t) ↦ ζ'/ζ(σ + it)` is integrable on
`[a, b] × [c, d]`. -/
theorem integrableOn_logDeriv_riemannZeta_rect (a b c d : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => logDeriv riemannZeta (p.1 + p.2 * I))
      (Icc a b ×ˢ Icc c d) := by
  have hK : IsCompact (Icc a b ×ℂ Icc c d) := isCompact_Icc.reProdIm isCompact_Icc
  have H := integrableOn_logDeriv_riemannZeta hK
  rw [← (volume_preserving_equiv_real_prod.symm _).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _)] at H
  have e1 : (fun p : ℝ × ℝ => logDeriv riemannZeta (p.1 + p.2 * I)) =
      logDeriv riemannZeta ∘ measurableEquivRealProd.symm := by
    funext p; simp [Complex.mk_eq_add_mul_I]
  have e2 : Icc a b ×ˢ Icc c d = measurableEquivRealProd.symm ⁻¹' (Icc a b ×ℂ Icc c d) := by
    ext p; simp only [mem_prod, mem_preimage, mem_reProdIm]; simp
  rw [e1, e2]
  exact H

end LeanClassics.S1
