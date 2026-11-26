/-
The tail of ∑ m_ρ / γ² over the zeros of ζ in the critical strip with γ > 0:

  ∑_{γ > T} m_ρ / γ² = (log(T/2π) + 1) / (2πT) + O(log T / T²).

Proof. As in `ZeroReciprocal`, with φ(t) = t^{-2}: Abel summation over (c, T] and Riemann–von
Mangoldt give ∑_{0<γ≤T} m_ρ/γ² = A − (log(T/2π) + 1)/(2πT) + O(log T / T²) for a constant A, and
A is the full sum because the left side tends to it (`summable_mult_div_im_sq`).
-/
import LeanClassics.ZeroReciprocal

open Filter Topology MeasureTheory Set
open Zeta23 Zeta23.RvM LeanClassics.RvM

noncomputable section

namespace LeanClassics.ZeroRecip

lemma hasDerivAt_logTail3 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -(2 * Real.log t + 1) / (4 * t ^ 2)) (Real.log t / t ^ 3) t := by
  have h := (((Real.hasDerivAt_log ht.ne').const_mul 2).add_const 1).neg.div
    ((hasDerivAt_pow 2 t).const_mul 4) (by positivity)
  refine HasDerivAt.congr_deriv h ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma tendsto_logTail3 :
    Tendsto (fun t : ℝ => -(2 * Real.log t + 1) / (4 * t ^ 2)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h3 : Tendsto (fun t : ℝ => -((2 * (Real.log t ^ 1 / (1 * t + 0)) + t⁻¹) * t⁻¹ / 4)) atTop
      (𝓝 (-((2 * 0 + 0) * 0 / 4))) :=
    ((((h1.const_mul 2).add h2).mul h2).div_const 4).neg
  simp only [mul_zero, add_zero, zero_mul, zero_div, neg_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  first | (field_simp; done) | (field_simp; ring)

/-- ∫_a^∞ log t / t³ dt = (2 log a + 1)/(4a²) for a ≥ 1, absolutely convergent. -/
lemma logTail3 {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t => Real.log t / t ^ 3) (Ioi a) ∧
      ∫ t in Ioi a, Real.log t / t ^ 3 = (2 * Real.log a + 1) / (4 * a ^ 2) := by
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun t => -(2 * Real.log t + 1) / (4 * t ^ 2))
      (Real.log x / x ^ 3) x :=
    fun x hx => hasDerivAt_logTail3 (lt_of_lt_of_le one_pos (le_trans ha hx))
  have hpos : ∀ x ∈ Ioi a, 0 ≤ Real.log x / x ^ 3 := fun x hx =>
    div_nonneg (Real.log_nonneg (ha.trans (le_of_lt hx)))
      (pow_nonneg (by linarith [mem_Ioi.1 hx]) 3)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos tendsto_logTail3, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos tendsto_logTail3]
  ring

/-- H₂(t) = −log(t/2π)/(2πt), an antiderivative of F(t)/t³. -/
def H2 (t : ℝ) : ℝ := -Real.log (t / (2 * Real.pi)) / (2 * Real.pi * t)

lemma hasDerivAt_H2 {t : ℝ} (ht : 0 < t) : HasDerivAt H2 (F t / t ^ 3) t := by
  have h := (hasDerivAt_logdiv ht).neg.div ((hasDerivAt_id' t).const_mul (2 * Real.pi))
    (by positivity)
  unfold H2
  refine HasDerivAt.congr_deriv h ?_
  unfold LeanClassics.RvM.F
  simp only [Pi.neg_apply]
  have hπ : 0 < Real.pi := Real.pi_pos
  field_simp
  ring_nf

/-- The window sum of m_ρ/γ² tends to the full sum. -/
lemma tendsto_W_inv_sq :
    Tendsto (fun T => W (fun ρ => (zeroMult ρ : ℝ) * (ρ.im ^ 2)⁻¹) 0 T) atTop
      (𝓝 (∑' ρ : UpperZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ 2)) := by
  have hs := summable_mult_div_im_sq.hasSum
  set p : ℂ → Prop := fun ρ => riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im
  set s : ℝ → Finset UpperZero := fun T => (zerosIn_finite 0 T).toFinset.subtype p with hs_def
  have hmono : Monotone s := by
    intro a b hab x hx
    simp only [hs_def, Finset.mem_subtype, Set.Finite.mem_toFinset] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2.trans hab⟩
  have hcov : ∀ x : UpperZero, ∃ T, x ∈ s T := fun x =>
    ⟨x.1.im, by
      simp only [hs_def, Finset.mem_subtype, Set.Finite.mem_toFinset]
      exact mem_zerosIn_of_upper x le_rfl⟩
  have hlim := hs.comp (tendsto_atTop_finset_of_monotone hmono hcov)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [Function.comp, hs_def, W]
  have hmap := Finset.sum_map ((zerosIn_finite 0 T).toFinset.subtype p) (Function.Embedding.subtype p)
    (fun ρ : ℂ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 2)
  rw [Finset.subtype_map] at hmap
  simp only [Function.Embedding.coe_subtype] at hmap
  rw [← hmap, Finset.filter_true_of_mem]
  · apply Finset.sum_congr rfl
    intro ρ _
    rw [div_eq_mul_inv]; rfl
  · intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    exact upper_of_mem_zerosIn le_rfl hρ

/-- **The tail of ∑ m_ρ/γ², window form.** -/
theorem tail_inv_im_sq : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑' ρ : UpperZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ 2)
      - W (fun ρ => (zeroMult ρ : ℝ) * (ρ.im ^ 2)⁻¹) 0 T
      - (Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T)| ≤ C * Real.log T / T ^ 2 := by
  obtain ⟨C₀, T₁, hR⟩ := Ncount_zero_sub_F
  set C : ℝ := |C₀| with hCdef
  have hC0 : 0 ≤ C := abs_nonneg _
  set c : ℝ := max T₁ 8 with hcdef
  have hc3 : 8 ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  set E : ℝ → ℝ := fun t => (Ncount 0 t : ℝ) - F t with hEdef
  have hE : ∀ t, c ≤ t → |E t| ≤ C * Real.log t := fun t ht =>
    (hR t ((le_max_left _ _).trans ht)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith)))
  have hEmeas : Measurable fun t => E t / t ^ 3 :=
    (monotone_N.measurable.sub measurable_F).div (measurable_id.pow_const 3)
  have hbound : ∀ a, c ≤ a → ∀ t ∈ Ioi a, ‖E t / t ^ 3‖ ≤ C * (Real.log t / t ^ 3) := by
    intro a ha t ht
    have hct : c ≤ t := ha.trans (le_of_lt ht)
    have ht0 : 0 ≤ t ^ 3 := pow_nonneg (by linarith) 3
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg ht0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hE t hct) ht0
  have hEint : ∀ a, c ≤ a → IntegrableOn (fun t => E t / t ^ 3) (Ioi a) := fun a ha =>
    Integrable.mono' ((logTail3 (by linarith)).1.const_mul C) hEmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (hbound a ha))
  have hJ : ∀ T, c ≤ T →
      |∫ t in Ioi T, E t / t ^ 3| ≤ C * ((2 * Real.log T + 1) / (4 * T ^ 2)) := by
    intro T hT
    rw [← (logTail3 (show (1:ℝ) ≤ T by linarith)).2, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((logTail3 (by linarith)).1.const_mul C)
      (ae_restrict_of_forall_mem measurableSet_Ioi (hbound T hT))
  set I : ℝ := ∫ t in Ioi c, E t / t ^ 3 with hIdef
  set N₀ : ℝ := ((Ncount 0 c : ℕ) : ℝ) with hN₀
  set w : ℂ → ℝ := fun ρ => (zeroMult ρ : ℝ) * (ρ.im ^ 2)⁻¹ with hw
  set A : ℝ := W w 0 c - N₀ * (c ^ 2)⁻¹ - 2 * H2 c + 2 * I with hAdef
  -- the window identity
  have hmain : ∀ T, c ≤ T → W w 0 T - (A - (Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T))
      = E T * (T ^ 2)⁻¹ - 2 * ∫ t in Ioi T, E t / t ^ 3 := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have habel := window_sum_eq (φ := fun t => (t ^ 2)⁻¹) (φ' := fun t => -(2 * (t ^ 3)⁻¹)) hT
      (fun t ht => by
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hc0 ht.1).ne'
        have h := (hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht0)
        refine HasDerivAt.congr_deriv h ?_
        field_simp
        ring)
      (ContinuousOn.neg (ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (continuousOn_pow 3)
        (fun t ht => pow_ne_zero _ (lt_of_lt_of_le hc0 ht.1).ne'))))
    have hpw : ∀ t ∈ uIcc c T, (Ncount c t : ℝ) * -(2 * (t ^ 3)⁻¹)
        = 2 * N₀ * (t ^ 3)⁻¹ - 2 * (F t / t ^ 3 + E t / t ^ 3) := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      rw [Ncount_sub hc0.le ht.1, hEdef]
      ring
    have hi1 : IntervalIntegrable (fun t : ℝ => (t ^ 3)⁻¹) volume c T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact ContinuousOn.inv₀ (continuousOn_pow 3)
        (fun t ht => pow_ne_zero _ (lt_of_lt_of_le hc0 ht.1).ne')
    have hi2 : IntervalIntegrable (fun t => F t / t ^ 3) volume c T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact continuousOn_F_div hc0 3
    have hi3 : IntervalIntegrable (fun t => E t / t ^ 3) volume c T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        ((hEint c le_rfl).mono_set Ioc_subset_Ioi_self)
    have hint : ∫ t in c..T, (Ncount c t : ℝ) * -(2 * (t ^ 3)⁻¹)
        = 2 * N₀ * (((c ^ 2)⁻¹ - (T ^ 2)⁻¹) / 2)
          - 2 * ((H2 T - H2 c) + (I - ∫ t in Ioi T, E t / t ^ 3)) := by
      rw [intervalIntegral.integral_congr hpw, intervalIntegral.integral_sub (hi1.const_mul _)
        ((hi2.add hi3).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 hi3]
      have e1 : ∫ t in c..T, (t ^ 3)⁻¹ = ((c ^ 2)⁻¹ - (T ^ 2)⁻¹) / 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -((t ^ 2)⁻¹) / 2)]
        · ring
        · intro t ht
          rw [uIcc_of_le hT] at ht
          have ht0 : t ≠ 0 := (lt_of_lt_of_le hc0 ht.1).ne'
          have h := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht0)).neg.div_const 2
          refine HasDerivAt.congr_deriv h ?_
          field_simp
          ring
        · exact hi1
      have e2 : ∫ t in c..T, F t / t ^ 3 = H2 T - H2 c := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
        · intro t ht
          rw [uIcc_of_le hT] at ht
          exact hasDerivAt_H2 (lt_of_lt_of_le hc0 ht.1)
        · exact hi2
      have e3 : ∫ t in c..T, E t / t ^ 3 = I - ∫ t in Ioi T, E t / t ^ 3 :=
        (intervalIntegral.integral_Ioi_sub_Ioi (hEint c le_rfl) hT).symm
      rw [e1, e2, e3]
    have hsplit := W_add w (le_of_lt hc0) hT
    have hNT : (Ncount c T : ℝ) = (F T + E T) - N₀ := by
      rw [Ncount_sub hc0.le hT, hEdef]; ring
    rw [hsplit, habel, hint, hNT, hAdef]
    unfold H2 LeanClassics.RvM.F
    have hπ : 0 < Real.pi := Real.pi_pos
    have hc' : c ≠ 0 := hc0.ne'
    have hT' : T ≠ 0 := hT0.ne'
    field_simp
    ring
  -- the error bound
  have herr : ∀ T, c ≤ T → |E T * (T ^ 2)⁻¹ - 2 * ∫ t in Ioi T, E t / t ^ 3|
      ≤ 3 * C * Real.log T / T ^ 2 := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hT2 : 0 < T ^ 2 := by positivity
    have hlog1 : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : |E T * (T ^ 2)⁻¹| ≤ C * Real.log T / T ^ 2 := by
      rw [abs_mul, abs_inv, abs_of_pos hT2, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hE T hT) hT2.le
    have h2 : |2 * ∫ t in Ioi T, E t / t ^ 3| ≤ 2 * (C * ((2 * Real.log T + 1) / (4 * T ^ 2))) := by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hJ T hT) (by norm_num)
    have h3 : 2 * (C * ((2 * Real.log T + 1) / (4 * T ^ 2))) ≤ 2 * C * Real.log T / T ^ 2 := by
      rw [show 2 * (C * ((2 * Real.log T + 1) / (4 * T ^ 2)))
          = C * (2 * Real.log T + 1) / (2 * T ^ 2) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) hT2]
      nlinarith [mul_le_mul_of_nonneg_left hlog1 hC0]
    calc |E T * (T ^ 2)⁻¹ - 2 * ∫ t in Ioi T, E t / t ^ 3|
        ≤ |E T * (T ^ 2)⁻¹| + |2 * ∫ t in Ioi T, E t / t ^ 3| := abs_sub _ _
      _ ≤ C * Real.log T / T ^ 2 + 2 * C * Real.log T / T ^ 2 := add_le_add h1 (h2.trans h3)
      _ = 3 * C * Real.log T / T ^ 2 := by ring
  -- A is the full sum
  have hA : (∑' ρ : UpperZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ 2) = A := by
    refine tendsto_nhds_unique tendsto_W_inv_sq ?_
    have hlt := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
    -- |W T − A| ≤ (log(T/2π) + 1)/(2πT) + 3C log T/T² ≤ K (log T / T + 1/T)
    have hK : Tendsto (fun T : ℝ => (1 / (2 * Real.pi) + 3 * C) * (Real.log T ^ 1 / (1 * T + 0))
        + (1 / (2 * Real.pi)) * T⁻¹) atTop (𝓝 ((1 / (2 * Real.pi) + 3 * C) * 0
          + (1 / (2 * Real.pi)) * 0)) :=
      (hlt.const_mul _).add (hinv.const_mul _)
    simp only [mul_zero, add_zero] at hK
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [eventually_ge_atTop c] with T hT
    have hT0 : 0 < T := by linarith
    have hT1 : 1 ≤ T := by linarith
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
    have hm := hmain T hT
    have he := herr T hT
    have hπ : 0 < Real.pi := Real.pi_pos
    have hl2 : Real.log (T / (2 * Real.pi)) ≤ Real.log T :=
      Real.log_le_log (by positivity) (div_le_self hT0.le (by linarith [Real.pi_gt_three]))
    have hl0 : 0 ≤ Real.log (T / (2 * Real.pi)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      linarith [hT, hc3, Real.pi_lt_four]
      all_goals skip
    rw [Real.norm_eq_abs]
    have hfrac : 0 ≤ (Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T) := by positivity
    have hfrac2 : (Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T)
        ≤ 1 / (2 * Real.pi) * (Real.log T ^ 1 / (1 * T + 0)) + 1 / (2 * Real.pi) * T⁻¹ := by
      rw [pow_one, one_mul, add_zero]
      rw [show 1 / (2 * Real.pi) * (Real.log T / T) + 1 / (2 * Real.pi) * T⁻¹
          = (Real.log T + 1) / (2 * Real.pi * T) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsq : 3 * C * Real.log T / T ^ 2 ≤ 3 * C * (Real.log T ^ 1 / (1 * T + 0)) := by
      rw [pow_one, one_mul, add_zero, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left hlogT hT0
      nlinarith
    have : W w 0 T - A = (E T * (T ^ 2)⁻¹ - 2 * ∫ t in Ioi T, E t / t ^ 3)
        - (Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T) := by linarith
    rw [this]
    calc |(E T * (T ^ 2)⁻¹ - 2 * ∫ t in Ioi T, E t / t ^ 3)
          - (Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T)|
        ≤ |E T * (T ^ 2)⁻¹ - 2 * ∫ t in Ioi T, E t / t ^ 3|
          + |(Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T)| := abs_sub _ _
      _ ≤ 3 * C * (Real.log T ^ 1 / (1 * T + 0))
          + (1 / (2 * Real.pi) * (Real.log T ^ 1 / (1 * T + 0)) + 1 / (2 * Real.pi) * T⁻¹) := by
          rw [abs_of_nonneg hfrac]; exact add_le_add (he.trans hsq) hfrac2
      _ = (1 / (2 * Real.pi) + 3 * C) * (Real.log T ^ 1 / (1 * T + 0))
          + 1 / (2 * Real.pi) * T⁻¹ := by ring
      _ = (1 / (2 * Real.pi) + 3 * C) * (Real.log T ^ 1 / (1 * T))
          + 1 / (2 * Real.pi) * T⁻¹ := by rw [add_zero]
  refine ⟨3 * C, c, fun T hT => ?_⟩
  rw [hA]
  have hm := hmain T hT
  have : A - W w 0 T - (Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T)
      = -(E T * (T ^ 2)⁻¹ - 2 * ∫ t in Ioi T, E t / t ^ 3) := by linarith
  rw [this, abs_neg]
  exact herr T hT

/-- **The tail of ∑ m_ρ / γ².** With S the (convergent) sum of m_ρ / (Im ρ)² over all zeros ρ of
ζ in the critical strip with Im ρ > 0, counted with multiplicity, the part with Im ρ > T is
S − ∑_{0 < Im ρ ≤ T} m_ρ/(Im ρ)² = (log(T/2π) + 1)/(2πT) + O(log T / T²). -/
theorem tsum_sub_sum_mult_div_im_sq : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im},
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ 2)
      - (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 2)
      - (Real.log (T / (2 * Real.pi)) + 1) / (2 * Real.pi * T)| ≤ C * Real.log T / T ^ 2 := by
  obtain ⟨C, T₀, h⟩ := tail_inv_im_sq
  refine ⟨C, T₀, fun T hT => ?_⟩
  have hfun : (fun ρ : ℂ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 2)
      = fun ρ => (zeroMult ρ : ℝ) * (ρ.im ^ 2)⁻¹ := by
    funext ρ; rw [div_eq_mul_inv]; rfl
  rw [finsum_eq_W, hfun]
  exact h T hT

end LeanClassics.ZeroRecip
