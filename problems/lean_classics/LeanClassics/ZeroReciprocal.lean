/-
The reciprocal sum over the zeros of ζ, a classical consequence of Riemann–von Mangoldt by partial
summation (textbook material, e.g. Davenport ch. 15; citation from memory): over the zeros ρ = β + iγ of ζ in the
critical strip with 0 < γ ≤ T, counted with multiplicity m_ρ,

  ∑ m_ρ / γ = (1/4π) log²(T/2π) + A + O(log T / T)

for a constant A, and the tail of the convergent sum ∑ m_ρ / γ²,

  ∑_{γ > T} m_ρ / γ² = (log(T/2π) + 1) / (2πT) + O(log T / T²).

Proof. Abel summation over a window: for φ C¹ on [c, T], ∑_{c<γ≤T} m_ρ φ(γ) = N(c,T) φ(T) −
∫_c^T N(c,t) φ′(t) dt (each φ(γ) = φ(T) − ∫_c^T 1_{t ≥ γ} φ′(t) dt, a finite sum). Then
Riemann–von Mangoldt, N(t) = F(t) + E(t) with F(t) = (t/2π)(log(t/2π) − 1) and |E(t)| ≤ C log t
(`LeanClassics.RvM.Ncount_zero_sub_F`). The F part integrates in closed form; the E part is
∫_c^∞ E(t) t^{-k} dt (absolutely convergent) minus a tail bounded by C ∫_T^∞ log t · t^{-k} dt.
-/
import LeanClassics.ZeroSums

open Filter Topology MeasureTheory Set
open Zeta23 Zeta23.RvM LeanClassics.RvM

noncomputable section

namespace LeanClassics.ZeroRecip

/-- ∫_c^T 1_{t ≥ γ} f(t) dt = ∫_γ^T f for c < γ ≤ T. -/
lemma integral_indicator_Ici {f : ℝ → ℝ} {c γ T : ℝ} (hcγ : c < γ) (hγT : γ ≤ T) :
    ∫ t in c..T, (Ici γ).indicator f t = ∫ t in γ..T, f t := by
  rw [intervalIntegral.integral_of_le (hcγ.le.trans hγT), intervalIntegral.integral_of_le hγT,
    integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hset : Ici γ ∩ Ioc c T = Icc γ T := by
    ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, lt_of_lt_of_le hcγ h1, h3⟩
  rw [hset]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

lemma intervalIntegrable_indicator {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (γ : ℝ) : IntervalIntegrable ((Ici γ).indicator f) volume a b :=
  ⟨hf.1.indicator measurableSet_Ici, hf.2.indicator measurableSet_Ici⟩

/-- **Abel summation over a window of zeros.** -/
theorem window_sum_eq {c T : ℝ} (hcT : c ≤ T) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc c T, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (Icc c T)) :
    W (fun ρ => (zeroMult ρ : ℝ) * φ ρ.im) c T
      = (Ncount c T : ℝ) * φ T - ∫ t in c..T, (Ncount c t : ℝ) * φ' t := by
  set S := (zerosIn_finite c T).toFinset with hS
  have hint' : IntervalIntegrable φ' volume c T := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hcT]
  have hmem : ∀ ρ ∈ S, c < ρ.im ∧ ρ.im ≤ T := fun ρ hρ => by
    rw [hS, Set.Finite.mem_toFinset] at hρ; exact ⟨hρ.2.1, hρ.2.2⟩
  -- φ(γ) = φ(T) − ∫_c^T 1_{t ≥ γ} φ′
  have hpt : ∀ ρ ∈ S, φ ρ.im = φ T - ∫ t in c..T, (Ici ρ.im).indicator φ' t := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hmem ρ hρ
    rw [integral_indicator_Ici h1 h2, intervalIntegral.integral_eq_sub_of_hasDerivAt]
    · ring
    · intro t ht; rw [uIcc_of_le h2] at ht; exact hφ t ⟨h1.le.trans ht.1, ht.2⟩
    · exact hint'.mono_set (by rw [uIcc_of_le h2, uIcc_of_le hcT]; exact Icc_subset_Icc h1.le le_rfl)
  -- the count as a finite sum of indicators
  have hcount : ∀ t ∈ uIcc c T, (Ncount c t : ℝ) * φ' t
      = ∑ ρ ∈ S, (zeroMult ρ : ℝ) * (Ici ρ.im).indicator φ' t := by
    intro t ht
    rw [uIcc_of_le hcT] at ht
    rw [Ncount_eq_sum, Finset.sum_mul]
    have hfilt : (zerosIn_finite c t).toFinset = S.filter (fun ρ => ρ.im ≤ t) := by
      ext ρ
      simp only [hS, Set.Finite.mem_toFinset, Finset.mem_filter, zerosIn, mem_setOf_eq]
      constructor
      · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1, h2.trans ht.2⟩, h2⟩
      · rintro ⟨⟨h0, h1, -⟩, h2⟩; exact ⟨h0, h1, h2⟩
    rw [hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ρ _
    simp only [indicator, mem_Ici]
    split_ifs <;> simp
  rw [intervalIntegral.integral_congr hcount, intervalIntegral.integral_finsetSum]
  · unfold W
    rw [Ncount_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp only []
    rw [hpt ρ hρ, intervalIntegral.integral_const_mul]
    ring
  · intro ρ _
    exact (intervalIntegrable_indicator hint' _).const_mul _


/-! ## Integrals of log t · t^{-k} -/

lemma hasDerivAt_logTail2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -(Real.log t + 1) / t) (Real.log t / t ^ 2) t := by
  have h := ((Real.hasDerivAt_log ht.ne').add_const 1).neg.div (hasDerivAt_id' t) ht.ne'
  refine HasDerivAt.congr_deriv h ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma tendsto_logTail2 : Tendsto (fun t : ℝ => -(Real.log t + 1) / t) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have : Tendsto (fun t : ℝ => -(Real.log t ^ 1 / (1 * t + 0) + t⁻¹)) atTop (𝓝 (-(0 + 0))) :=
    (h1.add h2).neg
  simp only [neg_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp

/-- ∫_a^∞ log t / t² dt = (log a + 1)/a for a ≥ 1, absolutely convergent. -/
lemma logTail2 {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t => Real.log t / t ^ 2) (Ioi a) ∧
      ∫ t in Ioi a, Real.log t / t ^ 2 = (Real.log a + 1) / a := by
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun t => -(Real.log t + 1) / t) (Real.log x / x ^ 2) x :=
    fun x hx => hasDerivAt_logTail2 (lt_of_lt_of_le one_pos (le_trans ha hx))
  have hpos : ∀ x ∈ Ioi a, 0 ≤ Real.log x / x ^ 2 := fun x hx =>
    div_nonneg (Real.log_nonneg (ha.trans (le_of_lt hx))) (sq_nonneg x)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos tendsto_logTail2, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos tendsto_logTail2]
  ring

/-! ## The main term -/

/-- H(t) = log²(t/2π)/(4π) − log(t/2π)/(2π), an antiderivative of F(t)/t². -/
def H1 (t : ℝ) : ℝ :=
  Real.log (t / (2 * Real.pi)) ^ 2 / (4 * Real.pi) - Real.log (t / (2 * Real.pi)) / (2 * Real.pi)

lemma hasDerivAt_logdiv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Real.log (t / (2 * Real.pi))) t⁻¹ t := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have h := ((hasDerivAt_id' t).div_const (2 * Real.pi)).log (by positivity)
  refine HasDerivAt.congr_deriv h ?_
  skip
  field_simp

lemma hasDerivAt_H1 {t : ℝ} (ht : 0 < t) : HasDerivAt H1 (F t / t ^ 2) t := by
  have h := hasDerivAt_logdiv ht
  have h2 := ((h.pow 2).div_const (4 * Real.pi)).sub (h.div_const (2 * Real.pi))
  unfold H1
  refine HasDerivAt.congr_deriv h2 ?_
  unfold LeanClassics.RvM.F
  simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one]
  have hπ : 0 < Real.pi := Real.pi_pos
  field_simp
  ring

lemma continuousOn_F_div {a b : ℝ} (ha : 0 < a) (k : ℕ) :
    ContinuousOn (fun t => F t / t ^ k) (Icc a b) := by
  refine (continuousOn_F ha).div (continuousOn_pow k) (fun t ht => ?_)
  exact pow_ne_zero _ (lt_of_lt_of_le ha ht.1).ne'

lemma measurable_F : Measurable F := by
  unfold LeanClassics.RvM.F
  exact (measurable_id.div_const _).mul
    ((Real.measurable_log.comp (measurable_id.div_const _)).sub_const _)

lemma monotone_N : Monotone (fun t : ℝ => (Ncount 0 t : ℝ)) := fun a b h => by
  simp only []
  exact_mod_cast Ncount_mono (le_refl (0 : ℝ)) h

lemma Ncount_sub {c t : ℝ} (hc : 0 ≤ c) (hct : c ≤ t) :
    (Ncount c t : ℝ) = Ncount 0 t - Ncount 0 c := by
  rw [Ncount_add hc hct]; push_cast; ring

/-- **The reciprocal sum, window form.** ∑_{0<γ≤T} m_ρ/γ = log²(T/2π)/(4π) + A + O(log T / T). -/
theorem W_inv_im : ∃ A C T₀ : ℝ, ∀ T ≥ T₀,
    |W (fun ρ => (zeroMult ρ : ℝ) * ρ.im⁻¹) 0 T
      - (Real.log (T / (2 * Real.pi)) ^ 2 / (4 * Real.pi) + A)| ≤ C * Real.log T / T := by
  obtain ⟨C₀, T₁, hR⟩ := Ncount_zero_sub_F
  set C : ℝ := |C₀| with hCdef
  have hC0 : 0 ≤ C := abs_nonneg _
  set c : ℝ := max T₁ 3 with hcdef
  have hc3 : 3 ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  set E : ℝ → ℝ := fun t => (Ncount 0 t : ℝ) - F t with hEdef
  have hE : ∀ t, c ≤ t → |E t| ≤ C * Real.log t := fun t ht =>
    (hR t ((le_max_left _ _).trans ht)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith)))
  have hEmeas : Measurable fun t => E t / t ^ 2 :=
    (monotone_N.measurable.sub measurable_F).div (measurable_id.pow_const 2)
  have hbound : ∀ a, c ≤ a → ∀ t ∈ Ioi a, ‖E t / t ^ 2‖ ≤ C * (Real.log t / t ^ 2) := by
    intro a ha t ht
    have hct : c ≤ t := ha.trans (le_of_lt ht)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hE t hct) (sq_nonneg t)
  have hEint : ∀ a, c ≤ a → IntegrableOn (fun t => E t / t ^ 2) (Ioi a) := fun a ha =>
    Integrable.mono' ((logTail2 (by linarith)).1.const_mul C) hEmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (hbound a ha))
  have hJ : ∀ T, c ≤ T → |∫ t in Ioi T, E t / t ^ 2| ≤ C * ((Real.log T + 1) / T) := by
    intro T hT
    rw [← (logTail2 (show (1:ℝ) ≤ T by linarith)).2, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((logTail2 (by linarith)).1.const_mul C)
      (ae_restrict_of_forall_mem measurableSet_Ioi (hbound T hT))
  set I : ℝ := ∫ t in Ioi c, E t / t ^ 2 with hIdef
  set N₀ : ℝ := ((Ncount 0 c : ℕ) : ℝ) with hN₀
  set A : ℝ := W (fun ρ => (zeroMult ρ : ℝ) * ρ.im⁻¹) 0 c - N₀ / c - H1 c + I - 1 / (2 * Real.pi)
    with hAdef
  refine ⟨A, 3 * C, c, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlog1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  -- Abel summation on (c, T]
  have habel := window_sum_eq (φ := fun t => t⁻¹) (φ' := fun t => -(t ^ 2)⁻¹) hT
    (fun t ht => hasDerivAt_inv (lt_of_lt_of_le hc0 ht.1).ne')
    (ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_pow 2)
      (fun t ht => pow_ne_zero _ (lt_of_lt_of_le hc0 ht.1).ne')))
  -- the integral, piece by piece
  have hpw : ∀ t ∈ uIcc c T, (Ncount c t : ℝ) * -(t ^ 2)⁻¹
      = N₀ * (t ^ 2)⁻¹ - (F t / t ^ 2 + E t / t ^ 2) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    rw [Ncount_sub hc0.le ht.1, hEdef]
    ring
  have hi1 : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume c T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact ContinuousOn.inv₀ (continuousOn_pow 2)
      (fun t ht => pow_ne_zero _ (lt_of_lt_of_le hc0 ht.1).ne')
  have hi2 : IntervalIntegrable (fun t => F t / t ^ 2) volume c T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact continuousOn_F_div hc0 2
  have hi3 : IntervalIntegrable (fun t => E t / t ^ 2) volume c T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 ((hEint c le_rfl).mono_set Ioc_subset_Ioi_self)
  have hint : ∫ t in c..T, (Ncount c t : ℝ) * -(t ^ 2)⁻¹
      = N₀ * (c⁻¹ - T⁻¹) - ((H1 T - H1 c) + (I - ∫ t in Ioi T, E t / t ^ 2)) := by
    rw [intervalIntegral.integral_congr hpw, intervalIntegral.integral_sub (hi1.const_mul _)
      (hi2.add hi3), intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 hi3]
    have e1 : ∫ t in c..T, (t ^ 2)⁻¹ = c⁻¹ - T⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -t⁻¹)]
      · ring
      · intro t ht
        rw [uIcc_of_le hT] at ht
        have h : HasDerivAt (fun y : ℝ => -y⁻¹) (-(-(t ^ 2)⁻¹)) t :=
          (hasDerivAt_inv (lt_of_lt_of_le hc0 ht.1).ne').neg
        simpa using h
      · exact hi1
    have e2 : ∫ t in c..T, F t / t ^ 2 = H1 T - H1 c := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
      · intro t ht
        rw [uIcc_of_le hT] at ht
        exact hasDerivAt_H1 (lt_of_lt_of_le hc0 ht.1)
      · exact hi2
    have e3 : ∫ t in c..T, E t / t ^ 2 = I - ∫ t in Ioi T, E t / t ^ 2 :=
      (intervalIntegral.integral_Ioi_sub_Ioi (hEint c le_rfl) hT).symm
    rw [e1, e2, e3]
  have hsplit := W_add (fun ρ => (zeroMult ρ : ℝ) * ρ.im⁻¹) (le_of_lt hc0) hT
  have hNT : (Ncount c T : ℝ) = (F T + E T) - N₀ := by rw [Ncount_sub hc0.le hT, hEdef]; ring
  have hFT : F T * T⁻¹ = (Real.log (T / (2 * Real.pi)) - 1) / (2 * Real.pi) := by
    unfold LeanClassics.RvM.F; field_simp
  have hmain : W (fun ρ => (zeroMult ρ : ℝ) * ρ.im⁻¹) 0 T
      - (Real.log (T / (2 * Real.pi)) ^ 2 / (4 * Real.pi) + A)
      = E T * T⁻¹ - ∫ t in Ioi T, E t / t ^ 2 := by
    rw [hsplit, habel, hint, hNT, hAdef]
    have hH : H1 T = Real.log (T / (2 * Real.pi)) ^ 2 / (4 * Real.pi)
        - Real.log (T / (2 * Real.pi)) / (2 * Real.pi) := rfl
    have hFT' : (F T + E T - N₀) * T⁻¹ = (Real.log (T / (2 * Real.pi)) - 1) / (2 * Real.pi)
        + E T * T⁻¹ - N₀ * T⁻¹ := by rw [← hFT]; ring
    rw [hFT', hH]
    have hc' : c ≠ 0 := hc0.ne'
    field_simp
    ring
  rw [hmain]
  have h1 : |E T * T⁻¹| ≤ C * Real.log T / T := by
    rw [abs_mul, abs_inv, abs_of_pos hT0, ← div_eq_mul_inv, mul_div_assoc]
    exact div_le_div_of_nonneg_right (hE T hT) hT0.le |>.trans_eq (by ring)
  have h2 := hJ T hT
  calc |E T * T⁻¹ - ∫ t in Ioi T, E t / t ^ 2|
      ≤ |E T * T⁻¹| + |∫ t in Ioi T, E t / t ^ 2| := abs_sub _ _
    _ ≤ C * Real.log T / T + C * ((Real.log T + 1) / T) := add_le_add h1 h2
    _ = (C * Real.log T + C * (Real.log T + 1)) / T := by ring
    _ ≤ 3 * C * Real.log T / T :=
        div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hlog1 hC0]) hT0.le

lemma finsum_eq_W (g : ℂ → ℝ) (T : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T}, g ρ)
      = W g 0 T := by
  have hset : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T}
      = zerosIn 0 T := by
    ext ρ
    simp only [zerosIn, IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
  rw [hset, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite 0 T)]
  rfl

/-- **The reciprocal sum over the zeros of ζ.** Over the zeros ρ of ζ in the critical strip with
0 < Im ρ ≤ T, counted with multiplicity, ∑ m_ρ / Im ρ = log²(T/2π)/(4π) + A + O(log T / T). -/
theorem sum_mult_div_im_eq : ∃ A C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im)
      - (Real.log (T / (2 * Real.pi)) ^ 2 / (4 * Real.pi) + A)| ≤ C * Real.log T / T := by
  obtain ⟨A, C, T₀, h⟩ := W_inv_im
  refine ⟨A, C, T₀, fun T hT => ?_⟩
  have hfun : (fun ρ : ℂ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im)
      = fun ρ => (zeroMult ρ : ℝ) * ρ.im⁻¹ := by
    funext ρ; rw [div_eq_mul_inv]; rfl
  rw [finsum_eq_W, hfun]
  exact h T hT

end LeanClassics.ZeroRecip
