/-
**A sharp bound for the Γ-term of the Weil explicit formula** (explicit-PNT E3b S4a).

`PsiExplicit.gamma_term_bound_explicit` bounds the Γ-term `(1/2π) ∫ h(r) γB(r) dr` by
`Kg/θ² (‖k‖₁ + ‖k'‖₁^{1−θ} ‖k''‖₁^θ)`, `Kg = 832`; for the quintic-ramp test function this costs ~`3000·M`, which
closes the explicit ψ budget only from `x ~ 1e16` (epnt e3/e3_model6.out). Here the decay of `h` is used in three
ranges, `|h(r)| ≤ min(‖k‖₁, ‖k'‖₁/|r|, ‖k''‖₁/r²)`, against `|γB(r)| ≤ c₁ log(2 + |r|) + c₀` (constants as
parameters: `PsiExplicit.gammaBracket_le` gives `c₁ = 13, c₀ = 0`):

    ‖(1/2π) ∫ h γB‖ ≤ (1/π) (A L₀ + I₁ (L₀ log R + c₁ (log R)²/2) + I₂ (L₀ + c₁ (log R + 1))/R),
    L₀ = c₁ log 3 + c₀,  for any R ≥ 1  (`gamma_term_sharp`).

Also `integral_norm_k_sharp`: `‖k‖₁ ≤ 2M` (VonKochQ has `M (a + η)`).
-/
import LeanClassics.VonKochQSharp
import LeanClassics.PsiExplicit

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKochQ

noncomputable section

namespace LeanClassics.PsiGammaSharp

/-! ### The three-range integral, for any function -/

section three

variable {c₁ c₀ A I₁ I₂ R : ℝ}

/-- `L₀ = c₁ log 3 + c₀`. -/
def L0 (c₁ c₀ : ℝ) : ℝ := c₁ * Real.log 3 + c₀

/-- The majorant on `t > 0`. -/
def G (c₁ c₀ A I₁ I₂ R : ℝ) (t : ℝ) : ℝ :=
  (Ioc 0 1).indicator (fun _ => A * L0 c₁ c₀) t
    + (Ioc 1 R).indicator (fun t => I₁ * ((L0 c₁ c₀ + c₁ * Real.log t) / t)) t
    + (Ioi R).indicator (fun t => I₂ * ((L0 c₁ c₀ + c₁ * Real.log t) / t ^ 2)) t

lemma log_two_add_le {t : ℝ} (ht : 1 ≤ t) : Real.log (2 + t) ≤ Real.log 3 + Real.log t := by
  rw [← Real.log_mul (by norm_num) (by linarith)]
  exact Real.log_le_log (by linarith) (by linarith)

/-- The antiderivative on `[1, R]`. -/
lemma integral_mid (hR : 1 ≤ R) :
    ∫ t in (1 : ℝ)..R, (L0 c₁ c₀ + c₁ * Real.log t) / t
      = L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2 := by
  have hd : ∀ t ∈ uIcc (1 : ℝ) R, HasDerivAt (fun t => L0 c₁ c₀ * Real.log t + c₁ * Real.log t ^ 2 / 2)
      ((L0 c₁ c₀ + c₁ * Real.log t) / t) t := by
    intro t ht
    rw [uIcc_of_le hR] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl := Real.hasDerivAt_log ht0
    have := ((hl.const_mul (L0 c₁ c₀)).add ((hl.pow 2).const_mul c₁ |>.div_const 2))
    convert this using 1
    field_simp
    push_cast
    ring
  have hc : ContinuousOn (fun t => (L0 c₁ c₀ + c₁ * Real.log t) / t) (uIcc 1 R) := by
    rw [uIcc_of_le hR]
    refine ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul ?_)) continuousOn_id ?_
    · exact Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)
    · intro t ht; exact ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
  simp [Real.log_one]

/-- The antiderivative on `(R, ∞)`. -/
lemma tail_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -((L0 c₁ c₀ + c₁) + c₁ * Real.log t) / t)
      ((L0 c₁ c₀ + c₁ * Real.log t) / t ^ 2) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have hN : HasDerivAt (fun x => -((L0 c₁ c₀ + c₁) + c₁ * Real.log x)) (-(c₁ * t⁻¹)) t :=
    ((hl.const_mul c₁).const_add (L0 c₁ c₀ + c₁)).neg
  have := hN.div (hasDerivAt_id' t) ht.ne'
  convert this using 1
  field_simp
  ring

lemma tail_tendsto :
    Tendsto (fun t : ℝ => -((L0 c₁ c₀ + c₁) + c₁ * Real.log t) / t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.log t ^ 1 / (1 * t + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun t : ℝ => (L0 c₁ c₀ + c₁) * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (L0 c₁ c₀ + c₁)
  have h3 := (h2.add (h1.const_mul c₁)).neg
  simp only [add_zero, mul_zero, neg_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [pow_one, one_mul, add_zero]
  field_simp

lemma tail_nonneg (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R) {t : ℝ} (ht : t ∈ Ioi R) :
    0 ≤ (L0 c₁ c₀ + c₁ * Real.log t) / t ^ 2 := by
  have : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.out])
  have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  unfold L0; positivity

lemma tail_integrable (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R) :
    IntegrableOn (fun t => (L0 c₁ c₀ + c₁ * Real.log t) / t ^ 2) (Ioi R) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t ht => tail_deriv (by linarith [ht.out]))
    (fun t ht => tail_nonneg hc₁ hc₀ hR ht) tail_tendsto

lemma integral_tail (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R) :
    ∫ t in Ioi R, (L0 c₁ c₀ + c₁ * Real.log t) / t ^ 2 = (L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t ht => tail_deriv (by linarith [ht.out]))
    (fun t ht => tail_nonneg hc₁ hc₀ hR ht) tail_tendsto]
  have : R ≠ 0 := by linarith
  field_simp
  ring

lemma mid_integrableOn (hR : 1 ≤ R) :
    IntegrableOn (fun t => (L0 c₁ c₀ + c₁ * Real.log t) / t) (Ioc 1 R) := by
  have hc : ContinuousOn (fun t => (L0 c₁ c₀ + c₁ * Real.log t) / t) (Icc 1 R) := by
    refine ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul ?_)) continuousOn_id ?_
    · exact Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)
    · intro t ht; exact ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)
  exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma pieces_integrable (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R) :
    IntegrableOn ((Ioc (0 : ℝ) 1).indicator (fun _ : ℝ => A * L0 c₁ c₀)) (Ioi 0)
    ∧ IntegrableOn ((Ioc 1 R).indicator (fun t => I₁ * ((L0 c₁ c₀ + c₁ * Real.log t) / t))) (Ioi 0)
    ∧ IntegrableOn ((Ioi R).indicator
        (fun t => I₂ * ((L0 c₁ c₀ + c₁ * Real.log t) / t ^ 2))) (Ioi 0) :=
  ⟨Integrable.integrableOn (IntegrableOn.integrable_indicator (μ := volume) ((continuous_const.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self) measurableSet_Ioc),
    Integrable.integrableOn (IntegrableOn.integrable_indicator (μ := volume) (Integrable.const_mul (mid_integrableOn hR) I₁) measurableSet_Ioc),
    Integrable.integrableOn (IntegrableOn.integrable_indicator (μ := volume) (Integrable.const_mul (tail_integrable hc₁ hc₀ hR) I₂) measurableSet_Ioi)⟩

lemma G_integrableOn (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R) :
    IntegrableOn (G c₁ c₀ A I₁ I₂ R) (Ioi 0) := by
  obtain ⟨i1, i2, i3⟩ := pieces_integrable (A := A) (I₁ := I₁) (I₂ := I₂) hc₁ hc₀ hR
  exact (i1.add i2).add i3

lemma integral_G (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R) :
    ∫ t in Ioi 0, G c₁ c₀ A I₁ I₂ R t
      = A * L0 c₁ c₀ + I₁ * (L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2)
        + I₂ * ((L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R) := by
  obtain ⟨i1, i2, i3⟩ := pieces_integrable (A := A) (I₁ := I₁) (I₂ := I₂) hc₁ hc₀ hR
  unfold G
  have e1 := integral_add (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2]
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
    setIntegral_indicator measurableSet_Ioi]
  rw [inter_eq_right.mpr (Ioc_subset_Ioi_self), inter_eq_right.mpr (fun t ht => by
      simp only [mem_Ioi]; linarith [ht.1] : Ioc 1 R ⊆ Ioi 0),
    inter_eq_right.mpr (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ R))]
  rw [setIntegral_const, integral_const_mul, integral_const_mul, integral_tail hc₁ hc₀ hR,
    ← intervalIntegral.integral_of_le hR, integral_mid hR]
  simp [Real.volume_real_Ioc_of_le zero_le_one]

/-- **The three-range bound** for `∫ f` over `ℝ`, given `|f r| ≤ A·g`, `|f r||r| ≤ I₁·g`, `|f r| r² ≤ I₂·g` with
`g = c₁ log(2 + |r|) + c₀`. -/
theorem norm_integral_le_three {f : ℝ → ℂ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂)
    (h0 : ∀ r, ‖f r‖ ≤ A * (c₁ * Real.log (2 + |r|) + c₀))
    (h1 : ∀ r, ‖f r‖ * |r| ≤ I₁ * (c₁ * Real.log (2 + |r|) + c₀))
    (h2 : ∀ r, ‖f r‖ * r ^ 2 ≤ I₂ * (c₁ * Real.log (2 + |r|) + c₀)) :
    ‖∫ r, f r‖ ≤ 2 * (A * L0 c₁ c₀ + I₁ * (L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2)
        + I₂ * ((L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R)) := by
  set g := G c₁ c₀ A I₁ I₂ R with hg
  have hGi := G_integrableOn (A := A) (I₁ := I₁) (I₂ := I₂) hc₁ hc₀ hR
  -- the majorant `g |r|` is integrable on ℝ
  have hint : Integrable (fun r => g |r|) := by
    have hIoi : IntegrableOn (fun r => g |r|) (Ioi 0) :=
      hGi.congr_fun (fun r hr => by rw [abs_of_pos hr]) measurableSet_Ioi
    have hIic : IntegrableOn (fun r => g |r|) (Iic 0) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
      exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
    have := hIic.union hIoi
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  have hL3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hpt : ∀ᵐ r ∂volume, ‖f r‖ ≤ g |r| := by
    filter_upwards [Measure.ae_ne volume 0] with r hr0
    set t := |r| with ht
    have ht0 : 0 < t := abs_pos.mpr hr0
    have hg0 : 0 ≤ c₁ * Real.log (2 + t) + c₀ := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + t); positivity
    simp only [hg, G]
    by_cases t1 : t ≤ 1
    · have hm : t ∈ Ioc 0 1 := ⟨ht0, t1⟩
      have hn2 : t ∉ Ioc 1 R := fun h => absurd h.1 (not_lt.mpr t1)
      have hn3 : t ∉ Ioi R := fun h => absurd (lt_of_le_of_lt hR h.out) (not_lt.mpr t1)
      rw [indicator_of_mem hm, indicator_of_notMem hn2, indicator_of_notMem hn3, add_zero, add_zero]
      have hl : Real.log (2 + t) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      calc ‖f r‖ ≤ A * (c₁ * Real.log (2 + t) + c₀) := h0 r
        _ ≤ A * L0 c₁ c₀ := by unfold L0; gcongr
    · have t1' : 1 < t := lt_of_not_ge t1
      have hl := log_two_add_le t1'.le
      have hlt : 0 ≤ Real.log t := Real.log_nonneg t1'.le
      have hn1 : t ∉ Ioc 0 1 := fun h => t1 h.2
      rw [indicator_of_notMem hn1, zero_add]
      by_cases tR : t ≤ R
      · have hm : t ∈ Ioc 1 R := ⟨t1', tR⟩
        have hn3 : t ∉ Ioi R := fun h => absurd h.out (not_lt.mpr tR)
        rw [indicator_of_mem hm, indicator_of_notMem hn3, add_zero]
        have := h1 r
        rw [← ht] at this
        rw [mul_div_assoc', le_div_iff₀ ht0]
        calc ‖f r‖ * t ≤ I₁ * (c₁ * Real.log (2 + t) + c₀) := this
          _ ≤ I₁ * (L0 c₁ c₀ + c₁ * Real.log t) := by
              apply mul_le_mul_of_nonneg_left _ hI₁
              unfold L0; nlinarith [mul_le_mul_of_nonneg_left hl hc₁]
      · have hm : t ∈ Ioi R := lt_of_not_ge tR
        have hn2 : t ∉ Ioc 1 R := fun h => tR h.2
        rw [indicator_of_notMem hn2, indicator_of_mem hm, zero_add]
        have := h2 r
        rw [show r ^ 2 = t ^ 2 by rw [ht, sq_abs]] at this
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        calc ‖f r‖ * t ^ 2 ≤ I₂ * (c₁ * Real.log (2 + t) + c₀) := this
          _ ≤ I₂ * (L0 c₁ c₀ + c₁ * Real.log t) := by
              apply mul_le_mul_of_nonneg_left _ hI₂
              unfold L0; nlinarith [mul_le_mul_of_nonneg_left hl hc₁]
  calc ‖∫ r, f r‖ ≤ ∫ r, g |r| := norm_integral_le_of_norm_le hint hpt
    _ = 2 * ∫ t in Ioi 0, g t := integral_comp_abs
    _ = _ := by rw [hg, integral_G hc₁ hc₀ hR]

end three

/-! ### The quintic-ramp test function -/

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

/-- The repository's digamma bound in the form `gamma_term_sharp` takes (`c₁ = 13`, `c₀ = 0`). -/
lemma gammaBracket_le13 (r : ℝ) : |Zeta23.EF.gammaBracket r| ≤ 13 * Real.log (2 + |r|) + 0 := by
  have h := LeanClassics.PsiExplicit.gammaBracket_le r
  simp only [LeanClassics.PsiExplicit.Cd] at h
  linarith

end kq

end LeanClassics.PsiGammaSharp
