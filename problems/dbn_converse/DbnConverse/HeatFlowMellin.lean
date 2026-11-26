import DbnConverse.HeatFlowMordell

/-!
# Heat-flow rung D4d-8b, step R2: the Mellin step towards the Riemann–Siegel formula

Route: `heatflow-r1-2026-11-12/d4d/SCOPE_D4d8b.md` (own; Arias de Reyna, arXiv:2406.02403, does not reprove the
formula). With `ω = e^{iπ/4}`, `u = 1/2 + ωτ` on the line `0 ↙ 1` and `F = Mordell.Fm 0` (D4d-8b R1):

* `integral_cpow_mul_exp_neg_cmul_Ioi` — the Gamma integral with a **complex** rate: `Re a > 0`, `Re c > 0` ⇒
  `∫_0^∞ t^{a−1}e^{−ct} dt = (1/c)^a Γ(a)` (Mathlib has only real `c`; here holomorphy in `c` + identity theorem).
* `gamma_mul_IN` — for `Re s > 0`: `Γ(s) I_0(s) = ω^s ∫_0^∞ x^{s−1} F(−xω) dx` (Fubini; `Re(ωu) = √2/4 > 0` on the line
  and `ω^s (1/(ωu))^s = u^{−s}` because `arg ω ∈ [0, π/2]`, `arg u ≤ π/2`).
* `gamma_mul_IN_eq` — for `Re s > 1`, with `q = e^{−xω}` and Riemann's closed form (R1):
  `Γ(s) I_0(s) = Γ(s) ζ(s) − ω^s ∫_0^∞ x^{s−1} e^{iz²/4π + z/2}/(1 − e^z) dx` at `z = −xω`
  (the geometric piece `q/(1−q) = Σ_{n≥1} e^{−nωx}` integrates term by term to `Γ(s) ω^{−s} ζ(s)`).

No hypotheses, standard axioms. Steps R3 (line through 0) and R4 (Gamma bookkeeping, continuation) remain.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Mellin

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Residues
  DbnConverse.HeatFlow.Mordell DbnConverse.HeatFlow

/-! ### R2a: the Gamma integral with a complex rate -/

/-- integrand -/
abbrev gI (a c : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (a - 1) * cexp (-(c * t))

lemma norm_gI {a c : ℂ} {t : ℝ} (ht : 0 < t) : ‖gI a c t‖ = t ^ (a.re - 1) * Real.exp (-(c.re * t)) := by
  simp only [gI]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

lemma integrableOn_gI {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) : IntegrableOn (gI a c) (Ioi 0) := by
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a.re - 1) (p := 1) (b := c.re) (by linarith)
    one_pos hc
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact continuous_ofReal.continuousAt.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.2 ht)
    · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_gI ht, Real.rpow_one]; ring_nf; exact le_rfl

/-- the Gamma integral is holomorphic in the rate on `Re c > 0`. -/
lemma hasDerivAt_gInt {a c₀ : ℂ} (ha : 0 < a.re) (hc : 0 < c₀.re) :
    HasDerivAt (fun c => ∫ t in Ioi (0 : ℝ), gI a c t) (∫ t in Ioi (0 : ℝ), -(t : ℂ) * gI a c₀ t) c₀ := by
  set ε := c₀.re / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hball : ∀ c ∈ Metric.ball c₀ ε, ε < c.re := by
    intro c hc'
    have h1 := Complex.abs_re_le_norm (c - c₀)
    rw [Metric.mem_ball, dist_eq_norm] at hc'
    rw [sub_re] at h1
    have := neg_abs_le (c.re - c₀.re)
    linarith
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a.re) (p := 1) (b := ε) (by linarith) one_pos hε0
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun c t => gI a c t) (F' := fun c t => -(t : ℂ) * gI a c t) (x₀ := c₀)
    (bound := fun t : ℝ => t ^ a.re * Real.exp (-ε * t ^ (1 : ℝ)))
    (Metric.ball_mem_nhds c₀ hε0)
    (Eventually.of_forall fun c => ?_) (integrableOn_gI ha hc) ?_ ?_ hb ?_
  · exact key.2
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact continuous_ofReal.continuousAt.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.2 ht)
    · fun_prop
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.mul
    · exact continuous_ofReal.continuousAt.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.2 ht)
    · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht c hc'
    have ht' : 0 < t := ht
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht'.le, norm_gI ht', Real.rpow_one]
    have hcε := hball c hc'
    have e1 : t * (t ^ (a.re - 1)) = t ^ a.re := by
      rw [mul_comm, ← Real.rpow_add_one ht'.ne']; ring_nf
    calc t * (t ^ (a.re - 1) * Real.exp (-(c.re * t))) = t ^ a.re * Real.exp (-(c.re * t)) := by
          rw [← mul_assoc, e1]
      _ ≤ t ^ a.re * Real.exp (-ε * t) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht'.le _)
          apply Real.exp_le_exp.2; nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht c _
    have h1 : HasDerivAt (fun c : ℂ => -(c * t)) (-(t : ℂ)) c := by
      have h := ((hasDerivAt_id' c).mul_const (t : ℂ)).neg
      rw [one_mul] at h; exact h
    have := (h1.cexp).const_mul ((t : ℂ) ^ (a - 1))
    convert this using 1
    simp only [gI]; ring

/-- **The Gamma integral with a complex rate**: for `Re a > 0`, `Re c > 0`,
`∫_0^∞ t^{a−1} e^{−ct} dt = (1/c)^a Γ(a)`. -/
theorem integral_cpow_mul_exp_neg_cmul_Ioi {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(c * t)) = (1 / c) ^ a * Gamma a := by
  set U : Set ℂ := {c : ℂ | 0 < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (fun c => ∫ t in Ioi (0 : ℝ), gI a c t) U := by
    refine DifferentiableOn.analyticOnNhd (fun c hc' => ?_) hU
    exact (hasDerivAt_gInt ha hc').differentiableAt.differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun c : ℂ => (1 / c) ^ a * Gamma a) U := by
    refine DifferentiableOn.analyticOnNhd (fun c hc' => ?_) hU
    have hc0 : c ≠ 0 := fun h => by simp [U, h] at hc'
    have hslit : 1 / c ∈ slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      rw [one_div, inv_re]; exact div_pos hc' (normSq_pos.2 hc0)
    apply DifferentiableAt.differentiableWithinAt
    exact ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hc0).cpow (differentiableAt_const a) hslit
      |>.mul_const _
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ c in 𝓝[≠] (1 : ℂ), (∫ t in Ioi (0 : ℝ), gI a c t) = (1 / c) ^ a * Gamma a := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp)) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using hr
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr
    simpa [gI] using integral_cpow_mul_exp_neg_mul_Ioi ha hr
  have := hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected h1 hfreq hc
  simpa [gI] using this


/-! ### Powers of `ω` -/

lemma om_ne_zero : om ≠ 0 := Complex.exp_ne_zero _

lemma om_re : om.re = hh := by rw [om_eq]; simp

lemma om_im : om.im = hh := by rw [om_eq]; simp

lemma arg_om_nonneg : 0 ≤ arg om := Complex.arg_nonneg_iff.2 (by rw [om_im]; exact hh_pos.le)

lemma arg_om_le : arg om ≤ π / 2 := Complex.arg_le_pi_div_two_iff.2 (Or.inl (by rw [om_re]; exact hh_pos.le))

/-- `ω^s (1/(ωc))^s = c^{−s}` when `arg c ≤ π/2` and `Re(ωc) > 0`. -/
lemma om_cpow_inv {c : ℂ} (hc0 : c ≠ 0) (hc : arg c ≤ π / 2) (hre : 0 < (om * c).re) (s : ℂ) :
    om ^ s * (1 / (om * c)) ^ s = c ^ (-s) := by
  have hoc : om * c ≠ 0 := mul_ne_zero om_ne_zero hc0
  have harg : arg (om * c) ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.1 h).1; linarith
  have hlog : log (om * c) = log om + log c :=
    (Complex.log_mul_eq_add_log_iff om_ne_zero hc0).2
      ⟨by linarith [arg_om_nonneg, Complex.neg_pi_lt_arg c], by linarith [arg_om_le]⟩
  rw [one_div, cpow_def_of_ne_zero om_ne_zero, cpow_def_of_ne_zero (inv_ne_zero hoc),
    cpow_def_of_ne_zero hc0, Complex.log_inv _ harg, hlog, ← Complex.exp_add]
  congr 1; ring

/-! ### On the line `0 ↙ 1` -/

lemma om_wL_re (τ : ℝ) : (om * wL 0 τ).re = hh / 2 := by
  rw [om_mul_re, wL_re, wL_im]; push_cast; ring

lemma arg_wL_le (τ : ℝ) : arg (wL 0 τ) ≤ π / 2 := by
  apply Complex.arg_le_pi_div_two_iff.2
  rcases le_or_gt 0 τ with h | h
  · left; rw [wL_re]; have := hh_pos; push_cast; nlinarith
  · right; rw [wL_im]; exact mul_neg_of_pos_of_neg hh_pos h

/-- `Γ(s) u^{−s} = ω^s ∫_0^∞ x^{s−1} e^{−ωux} dx` on the line. -/
lemma gamma_line {s : ℂ} (hs : 0 < s.re) (τ : ℝ) :
    Gamma s * (wL 0 τ) ^ (-s) = om ^ s * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-((om * wL 0 τ) * x)) := by
  rw [integral_cpow_mul_exp_neg_cmul_Ioi hs (by rw [om_wL_re]; have := hh_pos; positivity), ← mul_assoc,
    om_cpow_inv (wL_ne_zero 0 τ) (arg_wL_le τ) (by rw [om_wL_re]; have := hh_pos; positivity)]
  ring

lemma rsKer_eq (s u : ℂ) : rsKer s u = u ^ (-s) * hK u := by
  unfold rsKer hK; ring

lemma continuous_hK_line : Continuous fun τ : ℝ => hK (wL 0 τ) := by
  unfold hK
  exact Continuous.div (by fun_prop) (by fun_prop) (den_line_ne 0)

lemma norm_hK_line (τ : ℝ) : ‖hK (wL 0 τ)‖ ≤ 1 / 2 * prof π τ := by
  unfold hK
  rw [norm_div]
  have h2 := norm_exp_wL 0 τ
  have h3 := norm_den_ge 0 τ
  push_cast at h2
  calc _ ≤ Real.exp (-π * τ ^ 2 + 2 * π * (1 / 2) * |τ|) / 2 :=
        div_le_div₀ (Real.exp_pos _).le (by simpa using h2) (by norm_num) h3
    _ = _ := by simp only [prof]; ring_nf

/-! ### Fubini: `Γ(s) I_0(s) = ω^s ∫_0^∞ x^{s−1} F(−xω) dx` -/

/-- The double integrand `x^{s−1} e^{−xωu} h(u)` at `u = 1/2 + ωτ`. -/
abbrev fI (s : ℂ) (τ x : ℝ) : ℂ := (x : ℂ) ^ (s - 1) * mk (-((x : ℂ) * om)) (wL 0 τ)

lemma norm_fI (s : ℂ) (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖fI s τ x‖ ≤ (1 / 2 * prof π τ) * (x ^ (s.re - 1) * Real.exp (-(hh / 2) * x ^ (1 : ℝ))) := by
  unfold fI Mordell.mk
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, Real.rpow_one]
  have hre : (-((x : ℂ) * om) * wL 0 τ).re = -(hh / 2) * x := by
    rw [show -((x : ℂ) * om) * wL 0 τ = -((x : ℂ) * (om * wL 0 τ)) by ring, neg_re, Complex.re_ofReal_mul,
      om_wL_re]; ring
  rw [hre, sub_re, one_re]
  have := norm_hK_line τ
  have h0 : 0 ≤ x ^ (s.re - 1) * Real.exp (-(hh / 2) * x) := by positivity
  calc x ^ (s.re - 1) * (Real.exp (-(hh / 2) * x) * ‖hK (wL 0 τ)‖)
      = (x ^ (s.re - 1) * Real.exp (-(hh / 2) * x)) * ‖hK (wL 0 τ)‖ := by ring
    _ ≤ (x ^ (s.re - 1) * Real.exp (-(hh / 2) * x)) * (1 / 2 * prof π τ) := mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

lemma measurable_fI (s : ℂ) : Measurable (Function.uncurry (fI s)) := by
  unfold fI Mordell.mk
  have h1 : Measurable fun z : ℝ × ℝ => ((z.2 : ℂ)) ^ (s - 1) :=
    (Complex.measurable_ofReal.comp measurable_snd).pow_const _
  have h2 : Measurable fun z : ℝ × ℝ => cexp (-((z.2 : ℂ) * om) * wL 0 z.1) :=
    (Continuous.measurable (by fun_prop))
  have h3 : Measurable fun z : ℝ × ℝ => hK (wL 0 z.1) :=
    (continuous_hK_line.comp continuous_fst).measurable
  exact h1.mul (h2.mul h3)

lemma integrable_fI {s : ℂ} (hs : 0 < s.re) :
    Integrable (Function.uncurry (fI s)) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hg1 : Integrable (fun τ : ℝ => 1 / 2 * prof π τ) := (integrable_prof π).const_mul _
  have hg2 : Integrable (fun x : ℝ => x ^ (s.re - 1) * Real.exp (-(hh / 2) * x ^ (1 : ℝ)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (by have := hh_pos; positivity)
  refine (hg1.mul_prod hg2).mono' (measurable_fI s).aestronglyMeasurable ?_
  have hm : (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
      ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi 0) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hm]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with z hz
  exact norm_fI s z.1 hz.2

/-- **Mellin step, `Re s > 0`**: `Γ(s) I_0(s) = ω^s ∫_0^∞ x^{s−1} F(−xω) dx`. -/
theorem gamma_mul_IN {s : ℂ} (hs : 0 < s.re) :
    Gamma s * IN 0 s = om ^ s * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Fm 0 (-((x : ℂ) * om)) := by
  have hswap := integral_integral_swap (integrable_fI hs)
  have hin : ∀ τ : ℝ, Gamma s * rsKer s (wL 0 τ) = om ^ s * ∫ x in Ioi (0 : ℝ), fI s τ x := by
    intro τ
    rw [rsKer_eq, ← mul_assoc, gamma_line hs τ, mul_assoc, ← integral_mul_const]
    congr 2; funext x
    unfold fI Mordell.mk
    rw [show -((om * wL 0 τ) * (x : ℂ)) = -((x : ℂ) * om) * wL 0 τ by ring]; ring
  have hout : ∀ x : ℝ, (x : ℂ) ^ (s - 1) * Fm 0 (-((x : ℂ) * om)) = -om * ∫ τ : ℝ, fI s τ x := by
    intro x
    unfold Fm fI
    rw [integral_const_mul]; ring
  unfold IN
  rw [show Gamma s * (-cexp (π / 4 * I) * ∫ τ : ℝ, rsKer s (wL 0 τ)) =
      -om * ∫ τ : ℝ, Gamma s * rsKer s (wL 0 τ) by rw [integral_const_mul]; ring]
  simp_rw [hin, hout]
  rw [integral_const_mul, hswap, integral_const_mul]; ring

/-! ### `Re s > 1`: splitting off the geometric piece -/

lemma norm_q (x : ℝ) : ‖cexp (-((x : ℂ) * om))‖ = Real.exp (-(hh * x)) := by
  rw [Complex.norm_exp, neg_re, Complex.re_ofReal_mul, om_re]; ring_nf

lemma q_ne_one {x : ℝ} (hx : 0 < x) : cexp (-((x : ℂ) * om)) ≠ 1 := fun h => by
  have := norm_q x; rw [h, norm_one] at this
  have : Real.exp (-(hh * x)) < 1 := Real.exp_lt_one_iff.2 (by have := hh_pos; nlinarith)
  linarith

/-- `e^{−a}/(1 − e^{−a}) ≤ e^{−a/2}/a` for `a > 0` (from `a/2 ≤ sinh(a/2)`). -/
lemma geom_le {a : ℝ} (ha : 0 < a) : Real.exp (-a) / (1 - Real.exp (-a)) ≤ Real.exp (-(a / 2)) / a := by
  set E := Real.exp (a / 2) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 < E := by have := Real.add_one_lt_exp (x := a / 2) (by linarith); linarith
  have h1 : Real.exp (-a) = 1 / E ^ 2 := by
    rw [hEdef, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]; congr 1; push_cast; ring
  have h2 : Real.exp (-(a / 2)) = 1 / E := by rw [one_div, ← Real.exp_neg]
  have hs : a / 2 ≤ (E - 1 / E) / 2 := by
    have := Real.self_le_sinh_iff.2 (by linarith : 0 ≤ a / 2)
    rwa [Real.sinh_eq, h2] at this
  have hlt : 1 / E ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  rw [h1, h2, div_le_div_iff₀ (by linarith) ha]
  have hEi : 1 / E * E = 1 := by field_simp
  have e1 : 1 / E ^ 2 = 1 / E * (1 / E) := by field_simp
  rw [e1] at hlt ⊢
  have hEinv : 0 < 1 / E := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs (le_of_lt (mul_pos hEinv hEinv))]

/-- The geometric piece `x^{s−1} q/(1 − q)`, `q = e^{−xω}`. -/
abbrev Ak (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (s - 1) * (cexp (-((x : ℂ) * om)) / (1 - cexp (-((x : ℂ) * om))))

/-- The Gaussian piece: `e^{iz²/4π + z/2}/(1 − e^z)` at `z = −xω`. -/
abbrev Bk (x : ℝ) : ℂ :=
  cexp (I * (-((x : ℂ) * om)) ^ 2 / (4 * π) + -((x : ℂ) * om) / 2) / (1 - cexp (-((x : ℂ) * om)))

lemma norm_one_sub_q (x : ℝ) : 1 - Real.exp (-(hh * x)) ≤ ‖1 - cexp (-((x : ℂ) * om))‖ := by
  have := norm_sub_norm_le (1 : ℂ) (cexp (-((x : ℂ) * om)))
  rw [norm_one, norm_q] at this; exact this

lemma integrableOn_Ak {s : ℂ} (hs : 1 < s.re) : IntegrableOn (Ak s) (Ioi 0) := by
  have hb := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re - 2) (p := 1) (b := hh / 2) (by linarith)
    one_pos (by have := hh_pos; positivity)).const_mul (1 / hh)
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact continuous_ofReal.continuousAt.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.2 hx)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (Ne.symm (q_ne_one hx)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have ha : 0 < hh * x := mul_pos hh_pos hx'
    have hden := norm_one_sub_q x
    have hden0 : 0 < 1 - Real.exp (-(hh * x)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
    unfold Ak
    rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hx', norm_q, sub_re, one_re, Real.rpow_one]
    have hg := geom_le ha
    calc x ^ (s.re - 1) * (Real.exp (-(hh * x)) / ‖1 - cexp (-((x : ℂ) * om))‖)
        ≤ x ^ (s.re - 1) * (Real.exp (-(hh * x)) / (1 - Real.exp (-(hh * x)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le hden0 hden)
            (Real.rpow_nonneg hx'.le _)
      _ ≤ x ^ (s.re - 1) * (Real.exp (-(hh * x / 2)) / (hh * x)) :=
          mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hx'.le _)
      _ = 1 / hh * (x ^ (s.re - 2) * Real.exp (-(hh / 2) * x)) := by
          have hx1 : x ^ (s.re - 1) = x ^ (s.re - 2) * x := by
            rw [← Real.rpow_add_one hx'.ne']; ring_nf
          rw [hx1]; field_simp

/-- `Σ_{n≥0} x^{s−1} e^{−(n+1)ωx} = x^{s−1} q/(1 − q)`. -/
lemma hasSum_Ak (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => (x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℂ) * om * x))) (Ak s x) := by
  set q := cexp (-((x : ℂ) * om))
  have hq : ‖q‖ < 1 := by rw [norm_q]; exact Real.exp_lt_one_iff.2 (by have := hh_pos; nlinarith)
  have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left q
  have e : ∀ n : ℕ, cexp (-(((n + 1 : ℕ) : ℂ) * om * x)) = q * q ^ n := by
    intro n
    rw [← pow_succ', ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [e]
  unfold Ak
  rw [div_eq_mul_inv]
  exact hg.mul_left _

/-- `∫_0^∞ x^{s−1} q/(1−q) dx = Γ(s) ω^{−s} ζ(s)`, written as `ω^s · (…) = Γ(s) ζ(s)`. -/
lemma om_mul_integral_Ak {s : ℂ} (hs : 1 < s.re) :
    om ^ s * ∫ x in Ioi (0 : ℝ), Ak s x = Gamma s * riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  set F : ℕ → ℝ → ℂ := fun n x => (x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℂ) * om * x))
  have hc : ∀ n : ℕ, 0 < (((n + 1 : ℕ) : ℂ) * om).re := by
    intro n; rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, om_re]; have := hh_pos; positivity
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    have := integral_cpow_mul_exp_neg_cmul_Ioi hs0 (hc n)
    refine Integrable.of_integral_ne_zero ?_
    rw [this]
    exact mul_ne_zero (by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not
      intro h; simp only [one_div, inv_eq_zero] at h
      exact absurd h (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) om_ne_zero)) (Complex.Gamma_ne_zero_of_re_pos hs0)
  have hnorm : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), ‖F n x‖ =
      (1 / (((n + 1 : ℕ) : ℝ) * hh)) ^ s.re * Real.Gamma s.re := by
    intro n
    have hr : 0 < ((n + 1 : ℕ) : ℝ) * hh := by have := hh_pos; positivity
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hr]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : 0 < x := hx
    simp only [F]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx', Complex.norm_exp, sub_re, one_re]
    congr 2
    simp [Complex.mul_re, Complex.mul_im, om_re, om_im]
  have hsum : Summable fun n : ℕ => ∫ x in Ioi (0 : ℝ), ‖F n x‖ := by
    simp_rw [hnorm]
    refine Summable.mul_right _ ?_
    have hh0 := hh_pos
    have h1 := (Real.summable_one_div_nat_add_rpow 1 s.re).2 hs
    refine (h1.mul_left ((1 / hh) ^ s.re)).congr (fun n => ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos hn]; push_cast
    rw [← one_div_mul_one_div, Real.mul_rpow (by positivity) (by positivity), Real.div_rpow zero_le_one hn.le,
      Real.one_rpow]; ring
  have hint := integral_tsum_of_summable_integral_norm hF_int hsum
  have hAk : ∫ x in Ioi (0 : ℝ), Ak s x = ∫ x in Ioi (0 : ℝ), ∑' n, F n x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    exact ((hasSum_Ak s hx).tsum_eq).symm
  rw [hAk, ← hint, ← tsum_mul_left, zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← tsum_mul_left]
  congr 1; funext n
  simp only [F]
  rw [integral_cpow_mul_exp_neg_cmul_Ioi hs0 (hc n), ← mul_assoc, mul_comm (((n + 1 : ℕ) : ℂ)) om,
    om_cpow_inv (c := ((n + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero n)
      (by rw [Complex.natCast_arg]; positivity) (by rw [mul_comm]; exact hc n), Complex.cpow_neg]
  push_cast; ring

/-- `x^{s−1} F(−xω) = x^{s−1}q/(1−q) − x^{s−1} B(x)` for `x > 0` (Riemann's closed form, R1). -/
lemma Fm_split (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (s - 1) * Fm 0 (-((x : ℂ) * om)) = Ak s x - (x : ℂ) ^ (s - 1) * Bk x := by
  rw [mordell_eq _ (q_ne_one hx)]
  unfold Ak Bk; ring

/-- **Mellin step, `Re s > 1`**:
`Γ(s) I_0(s) = Γ(s) ζ(s) − ω^s ∫_0^∞ x^{s−1} e^{iz²/4π + z/2}/(1 − e^z) dx`, `z = −xω`. -/
theorem gamma_mul_IN_eq {s : ℂ} (hs : 1 < s.re) :
    Gamma s * IN 0 s = Gamma s * riemannZeta s -
      om ^ s * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Bk x := by
  have hs0 : 0 < s.re := by linarith
  have hFint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * Fm 0 (-((x : ℂ) * om))) (Ioi 0) := by
    have h := ((integrable_fI hs0).integral_prod_right).const_mul (-om)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry_apply_pair]
    unfold Fm fI
    rw [integral_const_mul]; ring
  have hA := integrableOn_Ak hs
  have hB : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * Bk x) (Ioi 0) := by
    refine (hA.sub hFint).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; rw [Fm_split s hx]; ring
  rw [gamma_mul_IN hs0, setIntegral_congr_fun measurableSet_Ioi (fun x hx => Fm_split s hx),
    integral_sub hA hB, mul_sub, om_mul_integral_Ak hs]

end DbnConverse.HeatFlow.Mellin
