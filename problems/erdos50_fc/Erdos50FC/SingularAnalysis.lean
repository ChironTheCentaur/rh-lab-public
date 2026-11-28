import Mathlib

/-!
# Erdős #50, rung R4b-1: the real-analysis half of `f' = 0` a.e.

No number theory here.

* `ae_zero_of_covers`: a function monotone on `[0,1]` whose derivative puts at least a fixed fraction `c`
  of its total integral (up to `ε`) on sets of Lebesgue measure `≤ ε`, for every `ε > 0`, has
  `derivWithin f (Icc 0 1) = 0` a.e. on `[0,1]` (absolute continuity of the integral of `f' ∈ L¹`).
* `cover_ineq`: for `F x = ∑ᵢ aᵢ G(x/hᵢ)` with `G` monotone and constant on `(1,∞)`, writing
  `B = ∫₀¹ G'`: `∫₀¹ F' = (∑ aᵢ) B`, and on `U = ⋃_{i ∈ good} (hᵢ(1-ηᵢ), hᵢ)`,
  `∫_U F' ≥ ∑_{i∈good} aᵢ (B - (G(1-ηᵢ) - G 0))`, with `vol U ≤ ∑_{i∈good} hᵢ ηᵢ`.
  The copies `G(·/hᵢ)` all carry the same share `B` of derivative mass, which is the whole point.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Erdos50
namespace Sing

/-! ### Part A: covers force `f' = 0` a.e. -/

lemma deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} (hmono : MonotoneOn f (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ deriv f x := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hmono.derivWithin_nonneg

lemma integrableOn_deriv {f : ℝ → ℝ} (hmono : MonotoneOn f (Icc 0 1)) :
    IntegrableOn (deriv f) (Ioo (0 : ℝ) 1) := by
  have h := (MonotoneOn.intervalIntegrable_deriv (a := 0) (b := 1)
    (by rwa [uIcc_of_le zero_le_one])).1
  exact h.mono_set Ioo_subset_Ioc_self

/-- **Covers force `f' = 0` a.e.** -/
theorem ae_zero_of_covers {f : ℝ → ℝ} (hmono : MonotoneOn f (Icc 0 1)) {c : ℝ} (hc : 0 < c)
    (hcov : ∀ ε > 0, ∃ U ⊆ Ioo (0 : ℝ) 1, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal ε ∧
      c * (∫ x in Ioo (0 : ℝ) 1, deriv f x) - ε ≤ ∫ x in U, deriv f x) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), derivWithin f (Icc 0 1) x = 0 := by
  have hint := integrableOn_deriv hmono
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx => deriv_nonneg_of_monotoneOn hmono hx
  set A := ∫ x in Ioo (0 : ℝ) 1, deriv f x with hA
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun x hx => deriv_nonneg_of_monotoneOn hmono hx
  -- absolute continuity: `c * A ≤ δ'` for every `δ' > 0`
  have hsmall : ∀ δ' > 0, c * A ≤ δ' := by
    intro δ' hδ'
    have hfin : ∫⁻ x, ‖deriv f x‖ₑ ∂(volume.restrict (Ioo (0 : ℝ) 1)) ≠ ∞ :=
      (hasFiniteIntegral_iff_enorm.mp hint.2).ne
    obtain ⟨δ, hδ0, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
      (ε := ENNReal.ofReal (δ' / 2)) (by simp [hδ'])
    obtain ⟨ε0, hε0, hε0δ⟩ : ∃ ε0 : ℝ, 0 < ε0 ∧ ENNReal.ofReal ε0 < δ := by
      obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ0
      exact ⟨r, ENNReal.ofReal_pos.mp hr0, hrδ⟩
    set ε := min ε0 (δ' / 2) with hε
    have hε0' : 0 < ε := lt_min hε0 (by linarith)
    obtain ⟨U, hUsub, hUm, hUvol, hUint⟩ := hcov ε hε0'
    have hμU : volume.restrict (Ioo (0 : ℝ) 1) U < δ := by
      rw [Measure.restrict_apply hUm]
      calc volume (U ∩ Ioo 0 1) ≤ volume U := measure_mono inter_subset_left
        _ ≤ ENNReal.ofReal ε := hUvol
        _ ≤ ENNReal.ofReal ε0 := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ < δ := hε0δ
    have hl := hδ U hμU
    rw [Measure.restrict_restrict hUm, inter_eq_left.mpr hUsub] at hl
    have hle : ∫ x in U, deriv f x ≤ δ' / 2 := by
      have h1 : ‖∫ x in U, deriv f x‖ ≤ (∫⁻ x in U, ENNReal.ofReal ‖deriv f x‖).toReal :=
        norm_integral_le_lintegral_norm _
      have h2 : ∫⁻ x in U, ENNReal.ofReal ‖deriv f x‖ = ∫⁻ x in U, ‖deriv f x‖ₑ := by
        congr 1; ext x; exact ofReal_norm _
      rw [h2] at h1
      have h3 : (∫⁻ x in U, ‖deriv f x‖ₑ).toReal ≤ δ' / 2 := by
        rw [← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ δ' / 2)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hl.le
      linarith [le_abs_self (∫ x in U, deriv f x), Real.norm_eq_abs (∫ x in U, deriv f x)]
    have : ε ≤ δ' / 2 := min_le_right _ _
    linarith
  have hcA : c * A ≤ 0 := le_of_forall_pos_le_add fun δ' hδ' => by simpa using hsmall δ' hδ'
  have hA' : A = 0 := le_antisymm (by nlinarith) hA0
  have hz : deriv f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp hA'
  rw [← restrict_Ioo_eq_restrict_Icc]
  have hmem : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hz, hmem] with x hx hxm
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxm.1 hxm.2)]
  exact hx

/-! ### Part B: the cover inequality for `F = ∑ᵢ aᵢ G(·/hᵢ)` -/

section PartB

variable {G : ℝ → ℝ}

lemma deriv_scale (G : ℝ → ℝ) (h x : ℝ) :
    deriv (fun y => G (y / h)) x = h⁻¹ * deriv G (x / h) := by
  have : (fun y => G (y / h)) = fun y => G (h⁻¹ * y) := by ext y; rw [div_eq_inv_mul]
  rw [this, deriv_comp_mul_left, smul_eq_mul, div_eq_inv_mul]

lemma mono_scale (hG : Monotone G) {h : ℝ} (hh : 0 < h) : Monotone fun y => G (y / h) :=
  fun _ _ hxy => hG (div_le_div_of_nonneg_right hxy hh.le)

lemma iint_deriv (hG : Monotone G) (u v : ℝ) : IntervalIntegrable (deriv G) volume u v :=
  (hG.monotoneOn _).intervalIntegrable_deriv

/-- `∫ᵤᵛ (G(·/h))' = ∫_{u/h}^{v/h} G'`. -/
lemma integral_deriv_scale (G : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (u v : ℝ) :
    ∫ x in u..v, deriv (fun y => G (y / h)) x = ∫ x in u / h..v / h, deriv G x := by
  simp_rw [deriv_scale]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (f := deriv G) hh.ne',
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

lemma deriv_eq_zero_of_gt_one (hG1 : ∀ x y : ℝ, 1 < x → 1 < y → G x = G y) {x : ℝ} (hx : 1 < x) :
    deriv G x = 0 := by
  have : G =ᶠ[𝓝 x] fun _ => G x :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy => hG1 y x hy hx
  rw [this.deriv_eq, deriv_const]

variable {ι : Type*} (I : Finset ι) (a h : ι → ℝ)

/-- a.e. derivative of `F = ∑ᵢ aᵢ G(·/hᵢ)`. -/
lemma deriv_F_ae (hG : Monotone G) (hh : ∀ i ∈ I, 0 < h i) :
    ∀ᵐ x, deriv (fun y => ∑ i ∈ I, a i * G (y / h i)) x =
      ∑ i ∈ I, a i * deriv (fun y => G (y / h i)) x := by
  have hall : ∀ᵐ x, ∀ i ∈ I, DifferentiableAt ℝ (fun y => G (y / h i)) x :=
    (eventually_all_finset I).mpr fun i hi => (mono_scale hG (hh i hi)).ae_differentiableAt
  filter_upwards [hall] with x hx
  rw [deriv_fun_sum (fun i hi => (hx i hi).const_mul (a i))]
  exact Finset.sum_congr rfl fun i hi => deriv_const_mul _ (hx i hi)

lemma iint_term (hG : Monotone G) {hi : ℝ} (hh : 0 < hi) (ai u v : ℝ) :
    IntervalIntegrable (fun x => ai * deriv (fun y => G (y / hi)) x) volume u v :=
  (((mono_scale hG hh).monotoneOn _).intervalIntegrable_deriv).const_mul ai

/-- **(i)** `∫₀¹ F' = (∑ aᵢ) ∫₀¹ G'`. -/
lemma integral_F (hG : Monotone G) (hG1 : ∀ x y : ℝ, 1 < x → 1 < y → G x = G y)
    (hh : ∀ i ∈ I, 0 < h i) (hh1 : ∀ i ∈ I, h i ≤ 1) :
    ∫ x in (0 : ℝ)..1, deriv (fun y => ∑ i ∈ I, a i * G (y / h i)) x =
      (∑ i ∈ I, a i) * ∫ x in (0 : ℝ)..1, deriv G x := by
  rw [intervalIntegral.integral_congr_ae ((deriv_F_ae I a h hG hh).mono fun x hx _ => hx),
    intervalIntegral.integral_finsetSum (fun i hi => iint_term hG (hh i hi) _ _ _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_const_mul, integral_deriv_scale G (hh i hi), zero_div]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (iint_deriv hG _ _) (iint_deriv hG _ _)]
  have h1 : 1 ≤ 1 / h i := by rw [le_div_iff₀ (hh i hi)]; simpa using hh1 i hi
  have hz : ∫ x in (1 : ℝ)..1 / h i, deriv G x = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIoo_of_le h1] at hx
    exact deriv_eq_zero_of_gt_one hG1 hx.1
  rw [hz, add_zero]

/-- The cover `U = ⋃_{i ∈ good} (hᵢ(1-ηᵢ), hᵢ)`. -/
def U (good : Finset ι) (h η : ι → ℝ) : Set ℝ := ⋃ i ∈ good, Ioo (h i * (1 - η i)) (h i)

lemma measurableSet_U (good : Finset ι) (h η : ι → ℝ) : MeasurableSet (U good h η) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo

lemma U_subset (good : Finset ι) (η : ι → ℝ) (hh : ∀ i ∈ good, 0 < h i) (hh1 : ∀ i ∈ good, h i ≤ 1)
    (hη : ∀ i ∈ good, η i < 1) : U good h η ⊆ Ioo 0 1 := by
  intro x hx
  simp only [U, mem_iUnion, mem_Ioo] at hx
  obtain ⟨i, hi, h1, h2⟩ := hx
  have := mul_pos (hh i hi) (sub_pos.mpr (hη i hi))
  exact ⟨by linarith, by linarith [hh1 i hi]⟩

lemma volume_U (good : Finset ι) (η : ι → ℝ) :
    volume (U good h η) ≤ ∑ i ∈ good, ENNReal.ofReal (h i * η i) := by
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Real.volume_Ioo]; apply le_of_eq; congr 1; ring

/-- **(ii)** the cover inequality. -/
lemma cover_ineq (hG : Monotone G) (hh : ∀ i ∈ I, 0 < h i) (hh1 : ∀ i ∈ I, h i ≤ 1)
    (ha : ∀ i ∈ I, 0 ≤ a i) (good : Finset ι) (hgood : good ⊆ I) (η : ι → ℝ)
    (hη0 : ∀ i ∈ good, 0 ≤ η i) (hη1 : ∀ i ∈ good, η i < 1) :
    ∑ i ∈ good, a i * ((∫ x in (0 : ℝ)..1, deriv G x) - (G (1 - η i) - G 0)) ≤
      ∫ x in U good h η, deriv (fun y => ∑ i ∈ I, a i * G (y / h i)) x := by
  have hUm := measurableSet_U good h η
  have hUs : U good h η ⊆ Icc 0 1 :=
    (U_subset h good η (fun i hi => hh i (hgood hi)) (fun i hi => hh1 i (hgood hi)) hη1).trans
      Ioo_subset_Icc_self
  have hInt : ∀ i ∈ I, IntegrableOn (fun x => a i * deriv (fun y => G (y / h i)) x) (Icc 0 1) := by
    intro i hi
    have := (iint_term hG (hh i hi) (a i) 0 1)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at this
    exact this
  have hnn : ∀ i ∈ I, ∀ x, 0 ≤ a i * deriv (fun y => G (y / h i)) x := fun i hi x =>
    mul_nonneg (ha i hi) (mono_scale hG (hh i hi)).deriv_nonneg
  rw [setIntegral_congr_ae hUm ((deriv_F_ae I a h hG hh).mono fun x hx _ => hx),
    integral_finsetSum _ (fun i hi => (hInt i hi).mono_set hUs)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hgood fun i hi _ =>
    setIntegral_nonneg hUm fun x _ => hnn i hi x)
  refine Finset.sum_le_sum fun i hi => ?_
  have hiI := hgood hi
  have hhi := hh i hiI
  have hJ : Ioo (h i * (1 - η i)) (h i) ⊆ U good h η := by
    intro x hx; simp only [U, mem_iUnion]; exact ⟨i, hi, hx⟩
  have hle : h i * (1 - η i) ≤ h i := by nlinarith [hη0 i hi]
  calc a i * ((∫ x in (0 : ℝ)..1, deriv G x) - (G (1 - η i) - G 0))
      ≤ a i * ∫ x in (1 - η i)..1, deriv G x := by
        apply mul_le_mul_of_nonneg_left _ (ha i hiI)
        rw [← intervalIntegral.integral_interval_sub_left (iint_deriv hG 0 1) (iint_deriv hG 0 (1 - η i))]
        have hmem := (hG.monotoneOn (uIcc 0 (1 - η i))).intervalIntegral_deriv_mem_uIcc
        have hGle : G 0 ≤ G (1 - η i) := hG (by linarith [hη1 i hi])
        rw [uIcc_of_le (by linarith)] at hmem
        linarith [hmem.2]
    _ = ∫ x in Ioo (h i * (1 - η i)) (h i), a i * deriv (fun y => G (y / h i)) x := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_const_mul, integral_deriv_scale G hhi, mul_div_cancel_left₀ _ hhi.ne',
          div_self hhi.ne']
    _ ≤ ∫ x in U good h η, a i * deriv (fun y => G (y / h i)) x :=
        setIntegral_mono_set ((hInt i hiI).mono_set hUs)
          (Eventually.of_forall fun x => hnn i hiI x) (Eventually.of_forall hJ)

end PartB

end Sing
end Erdos50
