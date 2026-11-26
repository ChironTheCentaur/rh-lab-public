/-
Alcántara-Bode's criterion (1993). Let ρ(x) = {x} (fractional part) and let A be the integral
operator on L²(0, 1) with kernel ρ(θ/x):
  (A f)(θ) = ∫₀¹ {θ/x} f(x) dx.
Then RH holds iff A is injective.

Source: J. Alcántara-Bode, An integral equation formulation of the Riemann Hypothesis, Integral
Equations Operator Theory 17(2) (1993) 151–168, DOI 10.1007/BF01200216 (bibliographic data checked on
Crossref; the operator and its kernel as quoted in later citing work, "the integral operator on the
Hilbert space L²(0,1) having the kernel function defined by the fractional part of (y/x)").

The proof here is not the paper's (which studies the operator's spectral theory); it goes through
Nyman's criterion as proved in `Nyman.lean` and `NymanConverse.lean`.

* RH ⇒ A injective. Let f ∈ L²(0, 1) with A f = 0 a.e. on (0, 1). The map θ ↦ (A f)(θ) is continuous
  on (0, ∞) (dominated convergence; θ ↦ {θ/x} is continuous unless θ/x ∈ ℤ, a null set of x), so
  A f vanishes on all of (0, 1). Under RH Nyman gives g = ∑ c_k {θ_k/x} with ∑ c_k θ_k = 0 and
  ∫₀¹ |1 − g|² < ε. For 0 < a < 1 the dilate g_a(x) = ∑ c_k {a θ_k/x} equals g(x/a) on (0, a] and
  (a/x) ∑ c_k θ_k = 0 on (a, 1], and ∫₀¹ g_a f = ∑ c_k (A f)(a θ_k) = 0. Hence
  |∫₀^a f| = |∫₀¹ (1_{(0,a]} − g_a) f| ≤ (t a ∫₀¹|1 − g|² + t⁻¹ ∫₀¹|f|²)/2 for every t > 0, so
  ∫₀^a f = 0 for every a ∈ (0, 1), and f = 0 a.e. by the Lebesgue differentiation theorem
  (Mathlib's `IntervalIntegrable.ae_hasDerivAt_integral`).
* ¬RH ⇒ A not injective. Take a zero s of ζ with 1/2 < Re s < 1; Im s ≠ 0 (`RealZeros`). With
  u(x) = (1 − s) x^{s−1} ∈ L²(0, 1), Nyman's Mellin identity ∫₀¹ {θ/x} x^{s−1} dx = −θ/(1 − s) gives
  (A u)(θ) = −θ, a real number, so f = u − ū satisfies A f = 0 on (0, 1]; and ∫₀¹ f = z − z̄ with
  z = (1 − s)/s, whose imaginary part −Im s/|s|² is not 0, so f is not 0 a.e.
-/
import LeanClassics.NymanConverse
import LeanClassics.RealZeros

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace LeanClassics.AlcantaraBode

/-- Alcántara-Bode's operator `(A f)(θ) = ∫₀¹ {θ/x} f(x) dx`. -/
def A (f : ℝ → ℂ) (θ : ℝ) : ℂ := ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * f x

lemma measurable_fract_div (θ : ℝ) : Measurable fun x : ℝ => ((Int.fract (θ / x) : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))

lemma integrableOn_fract_mul {f : ℝ → ℂ} (hf : IntegrableOn f (Ioc 0 1)) (θ : ℝ) :
    IntegrableOn (fun x => ((Int.fract (θ / x) : ℝ) : ℂ) * f x) (Ioc 0 1) :=
  hf.norm.mono' ((measurable_fract_div θ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (Nyman.norm_fract_le _))

/-- `θ ↦ (A f)(θ)` is continuous at every `θ₀ > 0`. -/
lemma continuousAt_A {f : ℝ → ℂ} (hf : IntegrableOn f (Ioc 0 1)) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ContinuousAt (A f) θ₀ := by
  have hcount : (range fun n : ℤ => θ₀ / (n : ℝ)).Countable := countable_range _
  refine continuousAt_of_dominated (bound := fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun θ =>
      (measurable_fract_div θ).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact Eventually.of_forall fun θ => Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (Nyman.norm_fract_le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (hcount.ae_notMem volume)] with x hx hxc
    have hne : θ₀ / x ≠ ⌊θ₀ / x⌋ := by
      intro h
      apply hxc
      refine ⟨⌊θ₀ / x⌋, ?_⟩
      simp only
      rw [← h]
      field_simp [hx.1.ne', hθ₀.ne']
    have h1 : ContinuousAt (fun θ : ℝ => Int.fract (θ / x)) θ₀ :=
      (continuousAt_fract hne).comp (f := fun θ : ℝ => θ / x) (continuousAt_id.div_const x)
    exact (Complex.continuous_ofReal.continuousAt.comp h1).mul continuousAt_const

/-- If `A f = 0` a.e. on `(0, 1]`, then `A f = 0` everywhere on `(0, 1)`. -/
lemma A_eq_zero_of_ae {f : ℝ → ℂ} (hf : IntegrableOn f (Ioc 0 1))
    (hA : A f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    A f θ = 0 :=
  Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hA)
    isOpen_Ioo (fun _ ht => (continuousAt_A hf ht.1).continuousWithinAt) continuousOn_const hθ

/-- Under RH, a function `f ∈ L²(0, 1)` with `A f = 0` a.e. has `∫₀^a f = 0` for `0 < a < 1`. -/
lemma setIntegral_Ioc_eq_zero (hRH : RiemannHypothesis) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hA : A f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ x in Ioc (0 : ℝ) a, f x = 0 := by
  have hf1 : IntegrableOn f (Ioc 0 1) := hf.integrable one_le_two
  have hf2 : IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioc 0 1) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  set B : ℝ := ∫ x in Ioc (0 : ℝ) 1, ‖f x‖ ^ 2 with hB
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioc fun x _ => by positivity
  set I : ℂ := ∫ x in Ioc (0 : ℝ) a, f x with hI
  -- the key bound, for one Nyman approximant and one `t > 0`
  have key : ∀ (n : ℕ) (c : Fin n → ℂ) (θ : Fin n → ℝ), (∀ k, 0 < θ k ∧ θ k ≤ 1) →
      ∑ k, c k * (θ k : ℂ) = 0 → ∀ t : ℝ, 0 < t →
      ‖I‖ ≤ (t * (a * ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2) + B / t) / 2 := by
    intro n c θ hθ hsum t ht
    set g : ℝ → ℂ := fun u => ∑ k, c k * ((Int.fract (θ k / u) : ℝ) : ℂ) with hg
    set G : ℝ → ℂ := fun x => ∑ k, c k * ((Int.fract (θ k * a / x) : ℝ) : ℂ) with hG
    set h : ℝ → ℂ := (Ioc 0 a).indicator fun x => 1 - g (x / a) with hh
    have hgm : Measurable g :=
      Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (measurable_fract_div _)
    have hhm : Measurable h :=
      (measurable_const.sub (hgm.comp (measurable_id.div_const a))).indicator measurableSet_Ioc
    have hgb : ∀ u, ‖1 - g u‖ ≤ 1 + ∑ k, ‖c k‖ := fun u => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
    have hhb : ∀ x, ‖h x‖ ≤ 1 + ∑ k, ‖c k‖ := fun x => by
      by_cases hx : x ∈ Ioc 0 a
      · simp only [hh, indicator_of_mem hx]; exact hgb _
      · simp only [hh, indicator_of_notMem hx, norm_zero]; positivity
    -- pointwise: 1_{(0,a]} f = h f + G f on (0, 1]
    have hpt : EqOn (fun x => (Ioc 0 a).indicator f x) (fun x => h x * f x + G x * f x)
        (Ioc 0 1) := by
      intro x hx
      simp only
      by_cases hxa : x ∈ Ioc 0 a
      · have hG' : G x = g (x / a) := by
          simp only [hG, hg]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 3
          field_simp
        rw [indicator_of_mem hxa, hh, indicator_of_mem hxa, hG']
        ring
      · have hxa' : a < x := by
          by_contra hle
          exact hxa ⟨hx.1, not_lt.1 hle⟩
        have hG0 : G x = 0 := by
          have hk : ∀ k, c k * ((Int.fract (θ k * a / x) : ℝ) : ℂ) =
              c k * (θ k : ℂ) * ((a / x : ℝ) : ℂ) := fun k => by
            rw [Int.fract_eq_self.2 ⟨div_nonneg (mul_nonneg (hθ k).1.le ha0.le) hx.1.le, ?_⟩]
            · push_cast; ring
            · rw [div_lt_one hx.1]
              calc θ k * a ≤ 1 * a := by gcongr; exact (hθ k).2
                _ < x := by linarith
          simp only [hG]
          rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.sum_mul, hsum, zero_mul]
        rw [indicator_of_notMem hxa, hh, indicator_of_notMem hxa, hG0]
        ring
    have hGf : ∀ k, IntegrableOn
        (fun x => c k * (((Int.fract (θ k * a / x) : ℝ) : ℂ) * f x)) (Ioc 0 1) := fun k =>
      (integrableOn_fract_mul hf1 _).const_mul (c k)
    have hGfi : IntegrableOn (fun x => G x * f x) (Ioc 0 1) := by
      have : (fun x => G x * f x) =
          fun x => ∑ k, c k * (((Int.fract (θ k * a / x) : ℝ) : ℂ) * f x) := by
        ext x; simp only [hG, Finset.sum_mul, mul_assoc]
      rw [this]
      exact integrable_finsetSum _ fun k _ => hGf k
    have hGf0 : ∫ x in Ioc (0 : ℝ) 1, G x * f x = 0 := by
      have : (fun x => G x * f x) =
          fun x => ∑ k, c k * (((Int.fract (θ k * a / x) : ℝ) : ℂ) * f x) := by
        ext x; simp only [hG, Finset.sum_mul, mul_assoc]
      rw [this, integral_finsetSum _ fun k _ => hGf k]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_const_mul]
      have hAk := A_eq_zero_of_ae hf1 hA (θ := θ k * a)
        ⟨mul_pos (hθ k).1 ha0, by nlinarith [(hθ k).1, (hθ k).2]⟩
      simp only [A] at hAk
      rw [hAk, mul_zero]
    have hhf : IntegrableOn (fun x => h x * f x) (Ioc 0 1) :=
      hf1.norm.const_mul (1 + ∑ k, ‖c k‖) |>.mono' (hhm.aestronglyMeasurable.mul
        hf1.aestronglyMeasurable) (Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hhb x) (norm_nonneg _))
    have hIeq : I = ∫ x in Ioc (0 : ℝ) 1, h x * f x := by
      have h1 : I = ∫ x in Ioc (0 : ℝ) 1, (Ioc 0 a).indicator f x := by
        rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc]
        simp [min_eq_right ha1.le, hI]
      rw [h1, setIntegral_congr_fun measurableSet_Ioc hpt, integral_add hhf hGfi, hGf0, add_zero]
    -- ∫₀¹ |h|² = a ∫₀¹ |1 − g|²
    have hh2 : ∫ x in Ioc (0 : ℝ) 1, ‖h x‖ ^ 2 =
        a * ∫ x in Ioc (0 : ℝ) 1, ‖1 - g x‖ ^ 2 := by
      have hn : (fun x => ‖h x‖ ^ 2) = (Ioc 0 a).indicator fun x => ‖1 - g (x / a)‖ ^ 2 := by
        ext x
        by_cases hx : x ∈ Ioc 0 a
        · simp [hh, indicator_of_mem hx]
        · simp [hh, indicator_of_notMem hx]
      have hsub := intervalIntegral.integral_comp_div (a := 0) (b := a)
        (fun u => ‖1 - g u‖ ^ 2) ha0.ne'
      rw [hn, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc]
      simp only [max_self, min_eq_right ha1.le]
      rw [← intervalIntegral.integral_of_le ha0.le, hsub, zero_div, div_self ha0.ne',
        intervalIntegral.integral_of_le zero_le_one, smul_eq_mul]
    have hh2i : IntegrableOn (fun x => ‖h x‖ ^ 2) (Ioc 0 1) := by
      refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
        (hhm.norm.pow_const 2).aestronglyMeasurable (M := (1 + ∑ k, ‖c k‖) ^ 2) ?_
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hhb x) 2
    have hamgm : ∀ u v : ℝ, u * v ≤ (t * u ^ 2 + v ^ 2 / t) / 2 := fun u v => by
      have e : (t * u ^ 2 + v ^ 2 / t) / 2 - u * v = (t * u - v) ^ 2 / (2 * t) := by
        field_simp; ring
      have : 0 ≤ (t * u - v) ^ 2 / (2 * t) := by positivity
      linarith
    rw [hIeq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hR : IntegrableOn (fun x => (t * ‖h x‖ ^ 2 + ‖f x‖ ^ 2 / t) / 2) (Ioc 0 1) :=
      ((hh2i.const_mul t).add (hf2.div_const t)).div_const 2
    calc ∫ x in Ioc (0 : ℝ) 1, ‖h x * f x‖
        ≤ ∫ x in Ioc (0 : ℝ) 1, (t * ‖h x‖ ^ 2 + ‖f x‖ ^ 2 / t) / 2 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hR
            (Eventually.of_forall fun x => ?_)
          simp only
          rw [norm_mul]; exact hamgm _ _
      _ = (t * (a * ∫ x in Ioc (0 : ℝ) 1, ‖1 - g x‖ ^ 2) + B / t) / 2 := by
          rw [integral_div, integral_add (hh2i.const_mul t) (hf2.div_const t), integral_const_mul,
            integral_div, hh2]
  -- conclude: ‖I‖ < δ for every δ > 0
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) (norm_nonneg _))
  set t : ℝ := (B + 1) / δ with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨n, c, θ, hθ, hsum, hint⟩ :=
    Nyman.Converse.nyman_of_riemannHypothesis hRH (δ / (t * a)) (by positivity)
  have hk := key n c θ hθ hsum t ht0
  have h1 : t * (a * ∫ x in Ioc (0 : ℝ) 1,
      ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2) < δ := by
    have := mul_lt_mul_of_pos_left hint (mul_pos ht0 ha0)
    calc _ = t * a * ∫ x in Ioc (0 : ℝ) 1,
          ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 := by ring
      _ < t * a * (δ / (t * a)) := this
      _ = δ := by field_simp
  have h2 : B / t < δ := by
    rw [ht, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Alcántara-Bode, RH ⇒ injective.** Under RH, if `f ∈ L²(0, 1)` and `A f = 0` a.e. on `(0, 1]`,
then `f = 0` a.e. on `(0, 1]`. -/
theorem ae_eq_zero_of_riemannHypothesis (hRH : RiemannHypothesis) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hA : A f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0) :
    f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
  have hf1 : IntegrableOn f (Ioc 0 1) := hf.integrable one_le_two
  have hii : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hf1
  have hG : ∀ y ∈ Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..y, f t = 0 := fun y hy => by
    rw [intervalIntegral.integral_of_le hy.1.le]
    exact setIntegral_Ioc_eq_zero hRH hf hA hy.1 hy.2
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by simp [ae_iff, measure_singleton]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hii.ae_hasDerivAt_integral, h1] with x hx hx1 hxI
  have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx1⟩
  have hmem : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hxI
  have hd := hx hmem 0 (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.2 zero_le_one)
  have h0 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, f t) 0 x := by
    refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with y hy using hG y hy
  exact hd.unique h0

/-- **Alcántara-Bode, ¬RH ⇒ not injective.** If RH fails, there is `f ∈ L²(0, 1)`, not `0` a.e.,
with `(A f)(θ) = 0` for every `θ ∈ (0, 1]`. -/
theorem exists_kernel_of_not_riemannHypothesis (hRH : ¬RiemannHypothesis) :
    ∃ f : ℝ → ℂ, MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, A f θ = 0) ∧ ¬f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
  obtain ⟨s, hs, hs1, hz⟩ : ∃ s : ℂ, 1 / 2 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
    by_contra hcon
    push Not at hcon
    exact hRH (Nyman.riemannHypothesis_of_strip hcon)
  have hpos : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h => by simp [h] at hpos
  have h1s : (1 : ℂ) - s ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have him : s.im ≠ 0 := by
    intro him
    have hse : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [hse] at hz
    exact RealZeros.riemannZeta_ne_zero_of_mem_Ioo hpos hs1 hz
  set v : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) with hv
  set u : ℝ → ℂ := fun x => (1 - s) * v x with hu
  have hvm : Measurable v := Complex.measurable_ofReal.pow_const _
  have hvi : IntegrableOn v (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
  have hv2 : MemLp v 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (memLp_two_iff_integrable_sq_norm hvm.aestronglyMeasurable).2 ?_
    have hBint : IntegrableOn (fun x : ℝ => x ^ (2 * s.re - 2)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hBint.congr_fun (fun x hx => ?_) measurableSet_Ioc
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    simp only [Complex.sub_re, Complex.one_re, Nat.cast_ofNat]; ring_nf
  have hvint : ∫ x in Ioc (0 : ℝ) 1, v x = 1 / s := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl (by simp; linarith)), show s - 1 + 1 = s by ring]
    simp [Complex.zero_cpow hs0]
  have hfrac : ∀ θ : ℝ, IntegrableOn (fun x : ℝ => ((Int.fract (θ / x) : ℝ) : ℂ) * v x) (Ioc 0 1) :=
    fun θ => integrableOn_fract_mul hvi θ
  refine ⟨fun x => u x - conj (u x), ?_, ?_, ?_⟩
  · -- f ∈ L²
    refine (hv2.const_mul ((2 * ‖1 - s‖ : ℝ) : ℂ)).mono
      ((hvm.const_mul _).sub (Complex.continuous_conj.measurable.comp
        (hvm.const_mul _))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  · -- A f = 0 on (0, 1]
    intro θ hθ
    have hAu : ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * u x = -(θ : ℂ) := by
      have : (fun x => ((Int.fract (θ / x) : ℝ) : ℂ) * u x) =
          fun x => (1 - s) * (((Int.fract (θ / x) : ℝ) : ℂ) * v x) := by
        ext x; simp only [hu]; ring
      rw [this, integral_const_mul, Nyman.integral_fract_div_mul_cpow hθ.1 hθ.2 hpos hs1, hz]
      field_simp
      ring
    simp only [A]
    have hcj : (fun x => ((Int.fract (θ / x) : ℝ) : ℂ) * (u x - conj (u x))) =
        fun x => ((Int.fract (θ / x) : ℝ) : ℂ) * u x -
          conj (((Int.fract (θ / x) : ℝ) : ℂ) * u x) := by
      ext x; simp only [hu, map_mul, Complex.conj_ofReal]; ring
    have hui : IntegrableOn (fun x => ((Int.fract (θ / x) : ℝ) : ℂ) * u x) (Ioc 0 1) :=
      integrableOn_fract_mul (hvi.const_mul (1 - s)) θ
    rw [hcj, integral_sub hui (hui.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hui.1)
      (Eventually.of_forall fun x => by simp)), integral_conj, hAu]
    simp [Complex.conj_ofReal]
  · -- f is not 0 a.e.
    intro hf0
    have hint0 : ∫ x in Ioc (0 : ℝ) 1, (u x - conj (u x)) = 0 := by
      rw [integral_congr_ae hf0]; simp
    have hui : IntegrableOn u (Ioc 0 1) := hvi.const_mul (1 - s)
    rw [integral_sub hui (hui.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hui.1)
      (Eventually.of_forall fun x => by simp)), integral_conj] at hint0
    have hu1 : ∫ x in Ioc (0 : ℝ) 1, u x = (1 - s) * (1 / s) := by
      simp only [hu]; rw [integral_const_mul, hvint]
    rw [hu1] at hint0
    have hre := congrArg Complex.im hint0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at hre
    have hzim : ((1 - s) * (1 / s)).im = -s.im / Complex.normSq s := by
      rw [show (1 - s) * (1 / s) = s⁻¹ - 1 by field_simp]
      simp [Complex.inv_im]
    rw [hzim] at hre
    have hn : 0 < Complex.normSq s := Complex.normSq_pos.2 hs0
    have : s.im / Complex.normSq s = 0 := by rw [neg_div] at hre; linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact him h
    · exact hn.ne' h

/-- **Alcántara-Bode's criterion (1993)**, kernel form: RH holds iff the only `f ∈ L²(0, 1)` with
`(A f)(θ) = ∫₀¹ {θ/x} f(x) dx = 0` for a.e. `θ ∈ (0, 1)` is `f = 0` a.e. -/
theorem riemannHypothesis_iff_ker_eq_zero :
    RiemannHypothesis ↔ ∀ f : ℝ → ℂ, MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
      A f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 → f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
  refine ⟨fun hRH f hf hA => ae_eq_zero_of_riemannHypothesis hRH hf hA, fun h => ?_⟩
  by_contra hn
  obtain ⟨f, hf, hA, hne⟩ := exists_kernel_of_not_riemannHypothesis hn
  exact hne (h f hf ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hA)))

/-- `A` respects a.e. equality on `(0, 1]`. -/
lemma A_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] g) : A f = A g := by
  ext θ
  exact integral_congr_ae (h.mono fun x hx => by simp only; rw [hx])

/-- `A (f − g) = A f − A g` for integrable `f, g`. -/
lemma A_sub {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioc 0 1)) (hg : IntegrableOn g (Ioc 0 1)) :
    A (f - g) = A f - A g := by
  ext θ
  simp only [A, Pi.sub_apply, mul_sub]
  exact integral_sub (integrableOn_fract_mul hf θ) (integrableOn_fract_mul hg θ)

/-- **Alcántara-Bode's criterion (1993)**: RH holds iff the operator `A` on `L²(0, 1)`,
`(A f)(θ) = ∫₀¹ {θ/x} f(x) dx`, is injective (two `L²` classes with a.e.-equal images are equal). -/
theorem riemannHypothesis_iff_injective :
    RiemannHypothesis ↔ ∀ f g : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) 1)),
      A f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] A g → f = g := by
  rw [riemannHypothesis_iff_ker_eq_zero]
  constructor
  · intro h f g hfg
    have hf1 : IntegrableOn (f : ℝ → ℂ) (Ioc 0 1) := (Lp.memLp f).integrable one_le_two
    have hg1 : IntegrableOn (g : ℝ → ℂ) (Ioc 0 1) := (Lp.memLp g).integrable one_le_two
    have h0 := h (f - g) ((Lp.memLp f).sub (Lp.memLp g))
      (by rw [A_sub hf1 hg1]; exact hfg.mono fun x hx => by simp [hx])
    exact Lp.ext (h0.mono fun x hx => sub_eq_zero.1 hx)
  · intro h f hf hA
    have h0 := h (hf.toLp f) 0 (by
      rw [A_congr_ae hf.coeFn_toLp, A_congr_ae (Lp.coeFn_zero ℂ 2 _)]
      refine hA.trans (Eventually.of_forall fun θ => ?_)
      simp [A])
    have := hf.coeFn_toLp
    rw [h0] at this
    exact this.symm.trans (Lp.coeFn_zero ℂ 2 _)

end LeanClassics.AlcantaraBode
