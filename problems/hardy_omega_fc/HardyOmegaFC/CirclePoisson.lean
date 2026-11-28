import HardyOmegaFC.CircleReduction
import HardyOmegaFC.DiscFourier
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries

/-!
# Gauss circle problem, rung C2: Poisson summation for the radially smoothed count

Part 1 (`poisson_torus`): Poisson summation on `ℤᵈ ⊂ ℝᵈ` for a continuous `f` whose integer translates are locally
uniformly summable and whose Fourier transform is summable on `ℤᵈ`. Mathlib has the `d`-dimensional Fourier series
(`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`) but only the 1-D Poisson formula; this is the `d`-dimensional
version, proved the same way (periodise, descend to the torus, unfold the Fourier coefficients).
-/

open MeasureTheory ContinuousMap Topology Set UnitAddTorus TopologicalSpace Function

set_option linter.unusedSectionVars false

noncomputable section

namespace HardyC2

section Torus

variable {d : Type*}

/-- An integer vector as a real vector. -/
def iv (n : d → ℤ) : d → ℝ := fun i => (n i : ℝ)

theorem iv_add (m n : d → ℤ) : iv (m + n) = iv m + iv n := by
  ext i; simp [iv]

/-- The projection `ℝᵈ → (ℝ/ℤ)ᵈ`. -/
def qt : C(d → ℝ, UnitAddTorus d) :=
  ⟨fun x i => (x i : UnitAddCircle), continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i)⟩

theorem qt_apply (x : d → ℝ) : qt x = fun i => (x i : UnitAddCircle) := rfl

theorem isQuotientMap_qt : IsQuotientMap (qt : (d → ℝ) → UnitAddTorus d) :=
  (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

theorem qt_add_iv (x : d → ℝ) (n : d → ℤ) : qt (x + iv n) = qt x := by
  ext i
  simp only [qt_apply, Pi.add_apply, iv, AddCircle.coe_add]
  have : ((n i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨n i, by simp⟩
  rw [this, add_zero]

theorem qt_eq_iff (x y : d → ℝ) (h : qt x = qt y) : ∃ m : d → ℤ, x = y + iv m := by
  have hi : ∀ i, ∃ k : ℤ, x i = y i + k := by
    intro i
    have := congrFun h i
    simp only [qt_apply] at this
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp this)
    exact ⟨k, by simp at hk; linarith⟩
  choose m hm using hi
  exact ⟨m, funext fun i => by simp [iv, hm i]⟩

end Torus

section Periodise

variable {d : Type*} [Fintype d]

/-- The translate `x ↦ f (x + n)`. -/
def tr (f : C(d → ℝ, ℂ)) (n : d → ℤ) : C(d → ℝ, ℂ) := f.comp (ContinuousMap.addRight (iv n))

theorem tr_apply (f : C(d → ℝ, ℂ)) (n : d → ℤ) (x : d → ℝ) : tr f n x = f (x + iv n) := rfl

/-- The unit box `∏ (0, 1]` (the fundamental domain `mFourierCoeff_eq_integral` uses with `a = 0`). -/
def B : Set (d → ℝ) := {x | ∀ i, x i ∈ Ioc (0:ℝ) 1}

/-- The tile `B + n`. -/
def S (n : d → ℤ) : Set (d → ℝ) := {x | ∀ i, x i - n i ∈ Ioc (0:ℝ) 1}

/-- The closed unit box, a compact set containing `B`. -/
def Kc : Compacts (d → ℝ) := ⟨Icc 0 1, isCompact_Icc⟩

theorem B_sub_Kc : (B : Set (d → ℝ)) ⊆ ((Kc (d := d)) : Set (d → ℝ)) := fun x hx =>
  ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩

theorem measurableSet_S (n : d → ℤ) : MeasurableSet (S n) := by
  have : S n = ⋂ i, (fun x : d → ℝ => x i - n i) ⁻¹' Ioc (0:ℝ) 1 := by ext x; simp [S]
  rw [this]
  exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).sub_const _) measurableSet_Ioc

theorem measurableSet_B : MeasurableSet (B : Set (d → ℝ)) := by
  have : (B : Set (d → ℝ)) = ⋂ i, (fun x : d → ℝ => x i) ⁻¹' Ioc (0:ℝ) 1 := by ext x; simp [B]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc

theorem mem_S_iff (n : d → ℤ) (x : d → ℝ) : x ∈ S n ↔ ∀ i, ⌈x i⌉ = n i + 1 := by
  simp only [S, mem_ofPred_eq, mem_Ioc, Int.ceil_eq_iff]
  refine forall_congr' fun i => ?_
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem pairwise_disjoint_S : Pairwise (Disjoint on (S : (d → ℤ) → Set (d → ℝ))) := by
  intro m n hmn
  refine Set.disjoint_left.mpr fun x hm hn => hmn ?_
  rw [mem_S_iff] at hm hn
  funext i
  have := (hm i).symm.trans (hn i)
  omega

theorem iUnion_S : (⋃ n : d → ℤ, S n) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, ?_⟩
  rw [mem_S_iff]; intro i; ring

theorem S_sub_Icc (n : d → ℤ) : S n ⊆ Icc (iv n) (iv n + 1) := fun x hx =>
  ⟨fun i => by have := (hx i).1; simp [iv]; linarith, fun i => by have := (hx i).2; simp [iv]; linarith⟩

theorem preimage_S (n : d → ℤ) : (fun x => x + iv n) ⁻¹' S n = B := by
  ext x; simp [S, B, iv]

/-- Translating the box to the tile. -/
theorem setIntegral_B_add (n : d → ℤ) (G : (d → ℝ) → ℂ) :
    ∫ x in B, G (x + iv n) = ∫ y in S n, G y := by
  rw [← preimage_S n]
  exact (measurePreserving_add_right volume (iv n)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) G (S n)

theorem setIntegral_B_add_real (n : d → ℤ) (G : (d → ℝ) → ℝ) :
    ∫ x in B, G (x + iv n) = ∫ y in S n, G y := by
  rw [← preimage_S n]
  exact (measurePreserving_add_right volume (iv n)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) G (S n)

/-- The Fourier kernel `x ↦ e(-k·x)`, read off the torus. -/
noncomputable def ek (k : d → ℤ) : C(d → ℝ, ℂ) := (mFourier (-k)).comp qt

theorem ek_add (k n : d → ℤ) (x : d → ℝ) : ek k (x + iv n) = ek k x := by
  simp only [ek, ContinuousMap.comp_apply, qt_add_iv]

theorem norm_ek (k : d → ℤ) (x : d → ℝ) : ‖ek k x‖ = 1 := by
  simp only [ek, ContinuousMap.comp_apply, mFourier, ContinuousMap.coe_mk, norm_prod]
  exact Finset.prod_eq_one fun i _ => by simp [fourier_apply]

variable {f : C(d → ℝ, ℂ)}

theorem norm_setIntegral_B_le (n : d → ℤ) :
    ∫ x in B, ‖f (x + iv n)‖ ≤ ‖(tr f n).restrict (Kc (d := d))‖ * volume.real (B : Set (d → ℝ)) := by
  have hfin : volume (B : Set (d → ℝ)) < ⊤ :=
    (measure_mono B_sub_Kc).trans_lt (Kc (d := d)).isCompact.measure_lt_top
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => ‖f (x + iv n)‖) hfin
    (C := ‖(tr f n).restrict (Kc (d := d))‖) (fun x hx => by
      rw [norm_norm]
      exact ((tr f n).restrict _).norm_coe_le_norm (⟨x, B_sub_Kc hx⟩ : ((Kc (d := d)) : Set (d → ℝ))))
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)

variable (hf : ∀ K : Compacts (d → ℝ), Summable fun n : d → ℤ => ‖(tr f n).restrict K‖)
include hf

theorem summable_setIntegral_norm :
    Summable fun n : d → ℤ => ∫ x in B, ‖f (x + iv n)‖ :=
  Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
    (fun n => norm_setIntegral_B_le n) ((hf (Kc (d := d))).mul_right _)

theorem integrable_ek_mul (k : d → ℤ) : Integrable (fun x => ek k x * f x) := by
  have hc : Continuous fun x => ek k x * f x := (ek k).continuous.mul f.continuous
  have hU : IntegrableOn (fun x => ek k x * f x) (⋃ n : d → ℤ, S n) := by
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set (S_sub_Icc n)) ?_
    refine (summable_setIntegral_norm hf).congr fun n => ?_
    rw [← setIntegral_B_add_real n (fun y => ‖ek k y * f y‖)]
    simp only [norm_mul, norm_ek, one_mul]
  rwa [iUnion_S, integrableOn_univ] at hU

theorem summable_tr : Summable (tr f) := summable_of_locally_summable_norm hf

/-- The periodisation `x ↦ ∑ₙ f (x + n)`. -/
noncomputable def per : C(d → ℝ, ℂ) := ∑' n, tr f n

omit hf in
theorem per_def : per (f := f) = ∑' n, tr f n := rfl

theorem per_apply (x : d → ℝ) : per (f := f) x = ∑' n, f (x + iv n) := by
  rw [per_def, ← ContinuousMap.tsum_apply (summable_tr hf)]; rfl

theorem per_add (x : d → ℝ) (m : d → ℤ) : per (f := f) (x + iv m) = per (f := f) x := by
  rw [per_apply hf, per_apply hf, ← (Equiv.addLeft m).tsum_eq (fun n => f (x + iv n))]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addLeft, iv_add, add_assoc]

theorem factors : Function.FactorsThrough (per (f := f)) (qt : (d → ℝ) → UnitAddTorus d) := by
  intro a b h
  obtain ⟨m, rfl⟩ := qt_eq_iff a b h
  exact per_add hf b m

/-- The periodisation, as a continuous function on the torus. -/
noncomputable def perT : C(UnitAddTorus d, ℂ) := isQuotientMap_qt.lift (per (f := f)) (factors hf)

theorem perT_qt (x : d → ℝ) : perT hf (qt x) = per (f := f) x := by
  exact DFunLike.congr_fun (isQuotientMap_qt.lift_comp (per (f := f)) (factors hf)) x

/-- The Fourier coefficients of the periodisation are the Fourier transform of `f` at `ℤᵈ`. -/
theorem mFourierCoeff_perT (k : d → ℤ) : mFourierCoeff (perT hf) k = ∫ x, ek k x * f x := by
  rw [mFourierCoeff_eq_integral (perT hf) k 0]
  have h1 : ∀ x : d → ℝ, mFourier (-k) (fun i => (x i : UnitAddCircle)) • perT hf (fun i => (x i : UnitAddCircle))
      = ∑' n, ek k x * f (x + iv n) := by
    intro x
    rw [smul_eq_mul, ← qt_apply, perT_qt hf, per_apply hf, ← tsum_mul_left]; rfl
  simp only [Pi.zero_apply, zero_add]
  change ∫ x in B, _ = _
  simp_rw [h1]
  rw [← integral_tsum_of_summable_integral_norm]
  · have hint : IntegrableOn (fun x => ek k x * f x) (⋃ n : d → ℤ, S n) := by
      rw [iUnion_S]; exact (integrable_ek_mul hf k).integrableOn
    have hU := (hasSum_integral_iUnion measurableSet_S pairwise_disjoint_S hint).tsum_eq
    rw [iUnion_S, setIntegral_univ] at hU
    rw [← hU]
    refine tsum_congr fun n => ?_
    rw [← setIntegral_B_add n (fun y => ek k y * f y)]
    simp only [ek_add]
  · intro n
    have hc : Continuous fun x => ek k x * f (x + iv n) := (ek k).continuous.mul (tr f n).continuous
    exact (hc.continuousOn.integrableOn_compact (Kc (d := d)).isCompact).mono_set B_sub_Kc
  · refine (summable_setIntegral_norm hf).congr fun n => ?_
    simp only [norm_mul, norm_ek, one_mul]

/-- **Poisson summation on `ℤᵈ`.** -/
theorem poisson_torus (h_sum : Summable fun k : d → ℤ => ∫ x, ek k x * f x) :
    HasSum (fun k : d → ℤ => ∫ x, ek k x * f x) (∑' n : d → ℤ, f (iv n)) := by
  have hs : Summable (mFourierCoeff (perT hf)) := by
    have e : mFourierCoeff (perT hf) = fun k => ∫ x, ek k x * f x := funext (mFourierCoeff_perT hf)
    rw [e]; exact h_sum
  have := hasSum_mFourier_series_apply_of_summable hs (qt 0)
  have h0 : ∀ k : d → ℤ, mFourier k (qt (0 : d → ℝ)) = 1 := by
    intro k
    simp [mFourier, qt_apply]
  simp only [h0, smul_eq_mul, mul_one, mFourierCoeff_perT hf, perT_qt hf, per_apply hf, zero_add] at this
  exact this

end Periodise


/-! ## Part 2: the radially smoothed disc indicator -/

section Smooth

open HardyC1 Filter
open scoped EuclideanGeometry

/-- The Gaussian upper tail `G_δ(t) = ∫_{u ≥ t} φ_δ(u) du`. -/
def G (δ t : ℝ) : ℝ := ∫ u in Ici t, phi δ u

variable {δ : ℝ}

theorem G_nonneg (hδ : 0 < δ) (t : ℝ) : 0 ≤ G δ t :=
  setIntegral_nonneg measurableSet_Ici fun u _ => phi_nonneg hδ u

theorem G_le_one (hδ : 0 < δ) (t : ℝ) : G δ t ≤ 1 := by
  rw [← integral_phi hδ]
  exact setIntegral_le_integral (integrable_phi hδ) (Eventually.of_forall (phi_nonneg hδ))

theorem G_eq_indicator (t : ℝ) : G δ t = ∫ u, (Ici t).indicator (phi δ) u :=
  (integral_indicator measurableSet_Ici).symm

theorem continuous_G (hδ : 0 < δ) : Continuous (G δ) := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  have h := continuousAt_of_dominated (F := fun t u => (Ici t).indicator (phi δ) u) (x₀ := t₀)
    (bound := phi δ)
    (Eventually.of_forall fun t => ((integrable_phi hδ).indicator measurableSet_Ici).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun u _ => phi_nonneg hδ u) u)]
      exact Set.indicator_le_self' (fun u _ => phi_nonneg hδ u) u)
    (integrable_phi hδ)
    (by
      have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ ({t₀}ᶜ : Set ℝ) :=
        compl_mem_ae_iff.mpr (measure_singleton t₀)
      filter_upwards [hne] with u hu
      rcases lt_or_gt_of_ne (Ne.symm (hu : u ≠ t₀)) with h | h
      · refine (continuousAt_const (y := phi δ u)).congr ?_
        filter_upwards [eventually_lt_nhds h] with t ht
        simp [Set.indicator_of_mem (show u ∈ Ici t from le_of_lt ht)]
      · refine (continuousAt_const (y := (0:ℝ))).congr ?_
        filter_upwards [eventually_gt_nhds h] with t ht
        simp [Set.indicator_of_notMem (show u ∉ Ici t from not_le.mpr ht)])
  have e : G δ = fun t => ∫ u, (Ici t).indicator (phi δ) u := funext G_eq_indicator
  rw [e]; exact h

theorem continuous_phi (δ : ℝ) : Continuous (phi δ) := by
  unfold phi; fun_prop

/-- The fourth moment of `φ_δ`. -/
def M4 (δ : ℝ) : ℝ := ∫ u, phi δ u * u ^ 4

theorem integrable_phi_mul_pow4 (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Integrable fun u => phi δ u * u ^ 4 := by
  refine ((integrable_gauss_scaled hδ (c := 2) two_pos).const_mul (300 * δ⁻¹)).mono'
    ((continuous_phi δ).mul (continuous_pow 4)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have h1 := phi_poly_le hδ hδ1 u
  have h2 := phi_nonneg hδ u
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg h2 (sq_nonneg u), mul_nonneg h2 (pow_nonneg (sq_nonneg u) 2)]

theorem M4_nonneg (hδ : 0 < δ) : 0 ≤ M4 δ :=
  integral_nonneg fun u => mul_nonneg (phi_nonneg hδ u) (by positivity)

/-- Markov: `G_δ(t) ≤ M₄/t⁴` for `t > 0`. -/
theorem G_le_markov (hδ : 0 < δ) (hδ1 : δ ≤ 1) {t : ℝ} (ht : 0 < t) : G δ t ≤ M4 δ / t ^ 4 := by
  have hI := integrable_phi_mul_pow4 hδ hδ1
  have ht4 : 0 < t ^ 4 := by positivity
  calc G δ t ≤ ∫ u in Ici t, phi δ u * u ^ 4 / t ^ 4 := by
        refine setIntegral_mono_on (integrable_phi hδ).integrableOn (hI.div_const _).integrableOn
          measurableSet_Ici fun u hu => ?_
        have hu' : t ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ ht.le hu 4
        rw [le_div_iff₀ ht4]
        exact mul_le_mul_of_nonneg_left hu' (phi_nonneg hδ u)
    _ = (∫ u in Ici t, phi δ u * u ^ 4) / t ^ 4 := integral_div _ _
    _ ≤ M4 δ / t ^ 4 := by
        refine div_le_div_of_nonneg_right ?_ ht4.le
        exact setIntegral_le_integral hI (Eventually.of_forall fun u => mul_nonneg (phi_nonneg hδ u) (by positivity))

/-- The constant in the uniform tail bound. -/
def Atail (δ : ℝ) : ℝ := 16 * (1 + M4 δ)

theorem G_le_tail (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) : G δ t ≤ Atail δ / (1 + max t 0) ^ 4 := by
  have hM := M4_nonneg hδ
  rcases le_or_gt t 1 with h | h
  · have h0 : (1 + max t 0) ^ 4 ≤ 16 := by
      have : 1 + max t 0 ≤ 2 := by have := max_le h zero_le_one; linarith
      calc (1 + max t 0) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 := by norm_num
    rw [le_div_iff₀ (by positivity)]
    calc G δ t * (1 + max t 0) ^ 4 ≤ 1 * 16 :=
          mul_le_mul (G_le_one hδ t) h0 (by positivity) zero_le_one
      _ ≤ Atail δ := by unfold Atail; nlinarith
  · have hmax : max t 0 = t := max_eq_left (by linarith)
    rw [hmax]
    have ht : 0 < t := by linarith
    have h1 : (1 + t) ^ 4 ≤ 16 * t ^ 4 := by
      have : 1 + t ≤ 2 * t := by linarith
      calc (1 + t) ^ 4 ≤ (2 * t) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 * t ^ 4 := by ring
    calc G δ t ≤ M4 δ / t ^ 4 := G_le_markov hδ hδ1 ht
      _ = 16 * M4 δ / (16 * t ^ 4) := by field_simp
      _ ≤ Atail δ / (1 + t) ^ 4 := by
          apply div_le_div₀ (by unfold Atail; positivity) (by unfold Atail; linarith) (by positivity) h1

theorem summable_inv_one_add_abs_sq : Summable fun a : ℤ => 1 / (1 + |(a : ℝ)|) ^ 2 := by
  refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow one_lt_two) ?_
  filter_upwards [(Set.finite_singleton (0:ℤ)).compl_mem_cofinite] with a ha
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (ha : a ≠ 0)
  have hpos : 0 < |(a : ℝ)| := abs_pos.mpr ha'
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hpos.le, Real.rpow_two, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le (by linarith) 2)

/-- The lattice weight `∏ᵢ (1 + |nᵢ|)⁻²` on `ℤ²`. -/
def bw (n : Fin 2 → ℤ) : ℝ := 1 / (1 + |(n 0 : ℝ)|) ^ 2 * (1 / (1 + |(n 1 : ℝ)|) ^ 2)

theorem summable_bw : Summable bw := by
  have h := summable_inv_one_add_abs_sq.mul_of_nonneg summable_inv_one_add_abs_sq
    (fun a => by positivity) (fun a => by positivity)
  rw [← (finTwoArrowEquiv ℤ).symm.summable_iff]
  refine h.congr fun p => ?_
  simp [bw, finTwoArrowEquiv]

variable {R : ℝ}

/-- `W(x) = G_δ(‖x‖ - R)`, the radially smoothed disc indicator, on `ℝ²` read as `Fin 2 → ℝ`. -/
def Wr (δ R : ℝ) (x : Fin 2 → ℝ) : ℝ := G δ (‖(WithLp.toLp 2 x : ℝ²)‖ - R)

theorem continuous_toLp2 : Continuous fun x : Fin 2 → ℝ => (WithLp.toLp 2 x : ℝ²) :=
  PiLp.continuous_toLp 2 _

theorem continuous_Wr (hδ : 0 < δ) : Continuous (Wr δ R) :=
  (continuous_G hδ).comp (continuous_toLp2.norm.sub continuous_const)

/-- `W` as a continuous complex-valued function. -/
def Wc (hδ : 0 < δ) (R : ℝ) : C(Fin 2 → ℝ, ℂ) :=
  ⟨fun x => (Wr δ R x : ℂ), Complex.continuous_ofReal.comp (continuous_Wr hδ)⟩

theorem Wc_apply (hδ : 0 < δ) (x : Fin 2 → ℝ) : Wc hδ R x = (Wr δ R x : ℂ) := rfl

theorem abs_le_norm_toLp_iv (n : Fin 2 → ℤ) (i : Fin 2) :
    |(n i : ℝ)| ≤ ‖(WithLp.toLp 2 (iv n) : ℝ²)‖ := by
  have := PiLp.norm_apply_le (WithLp.toLp 2 (iv n) : ℝ²) i
  simpa [iv] using this

/-- The integer translates of `W` are locally uniformly summable (`poisson_torus`'s `hf`). -/
theorem hnorm_W (hδ : 0 < δ) (hδ1 : δ ≤ 1) (K : Compacts (Fin 2 → ℝ)) :
    Summable fun n : Fin 2 → ℤ => ‖(tr (Wc hδ R) n).restrict K‖ := by
  obtain ⟨ρ, hρ⟩ := K.isCompact.exists_bound_of_continuousOn continuous_toLp2.continuousOn
  set c := max ρ 0 + |R| with hc
  have hc0 : 0 ≤ c := by positivity
  have hA : 0 ≤ Atail δ := by unfold Atail; linarith [M4_nonneg hδ]
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_bw.mul_left (Atail δ * (1 + c) ^ 4))
  refine (ContinuousMap.norm_le _ (by unfold bw; positivity)).mpr fun ⟨x, hx⟩ => ?_
  simp only [ContinuousMap.restrict_apply, tr_apply, Wc_apply, Complex.norm_real, Real.norm_eq_abs, Wr]
  rw [abs_of_nonneg (G_nonneg hδ _)]
  refine (G_le_tail hδ hδ1 _).trans ?_
  set s := ‖(WithLp.toLp 2 (iv n) : ℝ²)‖ with hs
  set t := ‖(WithLp.toLp 2 (x + iv n) : ℝ²)‖ - R with ht
  have hx' : ‖(WithLp.toLp 2 x : ℝ²)‖ ≤ ρ := hρ x hx
  have hts : s - c ≤ t := by
    have e : (WithLp.toLp 2 (x + iv n) : ℝ²) = WithLp.toLp 2 x + WithLp.toLp 2 (iv n) := WithLp.toLp_add _ _ _
    have h3 : s - ‖(WithLp.toLp 2 x : ℝ²)‖ ≤ ‖(WithLp.toLp 2 (x + iv n) : ℝ²)‖ := by
      rw [e]
      have := norm_sub_le (WithLp.toLp 2 x + WithLp.toLp 2 (iv n) : ℝ²) (WithLp.toLp 2 x)
      simp only [add_sub_cancel_left] at this
      linarith
    have : -R ≥ -|R| := by linarith [le_abs_self R]
    have : ρ ≤ max ρ 0 := le_max_left _ _
    linarith
  have hs0 : 0 ≤ s := norm_nonneg _
  set M := max t 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMt : t ≤ M := le_max_left _ _
  have hE : (1 + s) / (1 + c) ≤ 1 + M := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hM0 hc0]
  have hEpos : 0 < (1 + s) / (1 + c) := by positivity
  have hab : (1 + |(n 0 : ℝ)|) ^ 2 * (1 + |(n 1 : ℝ)|) ^ 2 ≤ (1 + s) ^ 4 := by
    have h0 := abs_le_norm_toLp_iv n 0
    have h1 := abs_le_norm_toLp_iv n 1
    have : (1 + s) ^ 4 = (1 + s) ^ 2 * (1 + s) ^ 2 := by ring
    rw [this]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity)
  calc Atail δ / (1 + M) ^ 4 ≤ Atail δ / ((1 + s) / (1 + c)) ^ 4 :=
        div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ hEpos.le hE 4)
    _ = Atail δ * (1 + c) ^ 4 / (1 + s) ^ 4 := by
        rw [div_pow]; field_simp
    _ ≤ Atail δ * (1 + c) ^ 4 / ((1 + |(n 0 : ℝ)|) ^ 2 * (1 + |(n 1 : ℝ)|) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hab
    _ = Atail δ * (1 + c) ^ 4 * bw n := by
        unfold bw; field_simp

end Smooth

/-! ### The Fourier transform of `W` (C3's disc transform under the Gaussian average) -/

section FT

open HardyC1 HardyC3 Filter
open scoped EuclideanGeometry FourierTransform

variable {δ R : ℝ}

/-- An integer frequency as a vector of `ℝ²`. -/
def kv (k : Fin 2 → ℤ) : ℝ² := WithLp.toLp 2 (iv k)

theorem ek_ofLp (k : Fin 2 → ℤ) (y : ℝ²) : ek k (WithLp.ofLp y) = (𝐞 (-inner ℝ y (kv k)) : ℂ) := by
  simp only [ek, ContinuousMap.comp_apply, mFourier, ContinuousMap.coe_mk, qt_apply, fourier_coe_apply,
    Real.fourierChar_apply, Fin.prod_univ_two, ← Complex.exp_add]
  congr 1
  simp only [kv, iv, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Pi.neg_apply,
    WithLp.ofLp_toLp]
  push_cast
  ring

/-- The `(u, y)` integrand: `φ_δ(u) 1(‖y‖ ≤ R+u) e(-⟨y, k⟩)`. -/
def Fk (δ R : ℝ) (k : Fin 2 → ℤ) (u : ℝ) (y : ℝ²) : ℂ :=
  (phi δ u : ℂ) * (Metric.closedBall (0:ℝ²) (R + u)).indicator (fun y => (𝐞 (-inner ℝ y (kv k)) : ℂ)) y

theorem integral_Fk_u (hδ : 0 < δ) (k : Fin 2 → ℤ) (y : ℝ²) :
    ∫ u, Fk δ R k u y = (𝐞 (-inner ℝ y (kv k)) : ℂ) * (G δ (‖y‖ - R) : ℂ) := by
  rw [G_eq_indicator, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Fk]
  by_cases h : ‖y‖ - R ≤ u
  · have hy : y ∈ Metric.closedBall (0:ℝ²) (R + u) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    rw [indicator_of_mem hy, indicator_of_mem (show u ∈ Ici (‖y‖ - R) from h)]; ring
  · have hy : y ∉ Metric.closedBall (0:ℝ²) (R + u) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    rw [indicator_of_notMem hy, indicator_of_notMem (show u ∉ Ici (‖y‖ - R) from h)]; simp

/-- `Ŵ(k)` integrand in `u`: `(R+u)² I((R+u)‖k‖)` for `R + u > 0`, else `0`. -/
def hatW (R : ℝ) (k : Fin 2 → ℤ) (u : ℝ) : ℝ :=
  if 0 < R + u then (R + u) ^ 2 * I ((R + u) * ‖kv k‖) else 0

theorem integral_Fk_y (k : Fin 2 → ℤ) (u : ℝ) :
    ∫ y, Fk δ R k u y = ((phi δ u * hatW R k u : ℝ) : ℂ) := by
  simp only [Fk]
  rw [integral_const_mul, integral_indicator Metric.isClosed_closedBall.measurableSet, hatW]
  split_ifs with h
  · rw [disc_ft _ h]; push_cast; ring
  · have h0 : volume (Metric.closedBall (0:ℝ²) (R + u)) = 0 := by
      rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_of_nonpos (not_lt.mp h)]; simp
    rw [setIntegral_measure_zero _ h0]; simp

theorem integrable_phi_mul_sq (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Integrable fun u => phi δ u * u ^ 2 := by
  refine ((integrable_gauss_scaled hδ (c := 2) two_pos).const_mul (300 * δ⁻¹)).mono'
    ((continuous_phi δ).mul (continuous_pow 2)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have h1 := phi_poly_le hδ hδ1 u
  have h2 := phi_nonneg hδ u
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg h2 (sq_nonneg u), mul_nonneg h2 (pow_nonneg (sq_nonneg u) 2)]

/-- The set `{(u, y) : ‖y‖ ≤ R + u}`. -/
def SR (R : ℝ) : Set (ℝ × ℝ²) := {p | ‖p.2‖ ≤ R + p.1}

theorem measurableSet_SR (R : ℝ) : MeasurableSet (SR R) :=
  (isClosed_le continuous_snd.norm (continuous_const.add continuous_fst)).measurableSet

theorem continuous_e (k : Fin 2 → ℤ) : Continuous fun y : ℝ² => (𝐞 (-inner ℝ y (kv k)) : ℂ) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)

theorem uncurry_Fk (k : Fin 2 → ℤ) : Function.uncurry (Fk δ R k) =
    (SR R).indicator (fun p : ℝ × ℝ² => (phi δ p.1 : ℂ) * (𝐞 (-inner ℝ p.2 (kv k)) : ℂ)) := by
  funext ⟨u, y⟩
  simp only [Function.uncurry_apply_pair, Fk]
  by_cases h : ‖y‖ ≤ R + u
  · rw [indicator_of_mem (show y ∈ Metric.closedBall (0:ℝ²) (R + u) by simpa using h),
      indicator_of_mem (show ((u, y) : ℝ × ℝ²) ∈ SR R from h)]
  · rw [indicator_of_notMem (show y ∉ Metric.closedBall (0:ℝ²) (R + u) by simpa using h),
      indicator_of_notMem (show ((u, y) : ℝ × ℝ²) ∉ SR R from h)]; simp

theorem integral_norm_Fk (hδ : 0 < δ) (k : Fin 2 → ℤ) (u : ℝ) :
    ∫ y, ‖Fk δ R k u y‖ ≤ phi δ u * ((R + u) ^ 2 * Real.pi) := by
  have e : (fun y => ‖Fk δ R k u y‖) = (Metric.closedBall (0:ℝ²) (R + u)).indicator (fun _ => phi δ u) := by
    funext y
    simp only [Fk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg hδ u)]
    by_cases h : y ∈ Metric.closedBall (0:ℝ²) (R + u)
    · rw [indicator_of_mem h, indicator_of_mem h, Circle.norm_coe, mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero, mul_zero]
  rw [e, integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
    mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (phi_nonneg hδ u)
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_ofReal']
  refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
  rcases le_total (R + u) 0 with h | h
  · rw [max_eq_right h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · rw [max_eq_left h]

theorem integrable_Fk (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : Fin 2 → ℤ) :
    Integrable (Function.uncurry (Fk δ R k)) (volume.prod volume) := by
  have hcont : Continuous fun p : ℝ × ℝ² => (phi δ p.1 : ℂ) * (𝐞 (-inner ℝ p.2 (kv k)) : ℂ) :=
    (Complex.continuous_ofReal.comp ((continuous_phi δ).comp continuous_fst)).mul
      ((continuous_e k).comp continuous_snd)
  have hm : AEStronglyMeasurable (Function.uncurry (Fk δ R k)) (volume.prod volume) := by
    rw [uncurry_Fk]; exact hcont.aestronglyMeasurable.indicator (measurableSet_SR R)
  refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun u => ?_, ?_⟩
  · simp only [Function.uncurry_apply_pair]
    unfold Fk
    exact ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      ((continuous_e k).continuousOn.integrableOn_compact (isCompact_closedBall _ _))).const_mul _
  · have hb : Integrable fun u => Real.pi * (2 * R ^ 2 * phi δ u + 2 * (phi δ u * u ^ 2)) :=
      (((integrable_phi hδ).const_mul _).add ((integrable_phi_mul_sq hδ hδ1).const_mul 2)).const_mul _
    refine hb.mono' hm.norm.integral_prod_right' (Eventually.of_forall fun u => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    refine (integral_norm_Fk hδ k u).trans ?_
    have h2 := phi_nonneg hδ u
    nlinarith [mul_nonneg h2 (sq_nonneg (R - u)), Real.pi_pos]

/-- **The Fourier transform of `W`**: `∫ e(-k·x) W(x) dx = ∫ φ_δ(u) (R+u)² I((R+u)|k|) du` (`R+u > 0`). -/
theorem integral_ek_Wc (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : Fin 2 → ℤ) :
    ∫ x, ek k x * Wc hδ R x = ((∫ u, phi δ u * hatW R k u : ℝ) : ℂ) := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp']
  have h : ∀ y : ℝ², ek k ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm y) *
      Wc hδ R ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm y) = ∫ u, Fk δ R k u y := by
    intro y
    rw [integral_Fk_u hδ]
    have hy : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm y = WithLp.ofLp y := rfl
    rw [hy, ek_ofLp, Wc_apply, Wr, WithLp.toLp_ofLp]
  simp_rw [h]
  rw [← integral_integral_swap (integrable_Fk hδ hδ1 k)]
  simp_rw [integral_Fk_y]
  exact integral_complex_ofReal

end FT

/-! ### The lattice side and the assembled statement -/

section Assemble

open HardyC1 HardyC3 GaussCircleProblem Filter
open scoped EuclideanGeometry

variable {δ R : ℝ}

/-- `Fin 2 → ℤ ≃ ℤ × ℤ`. -/
abbrev e2 : (Fin 2 → ℤ) ≃ ℤ × ℤ := finTwoArrowEquiv ℤ

theorem vec_e2 (p : ℤ × ℤ) : (!₂[(p.1 : ℝ), (p.2 : ℝ)] : ℝ²) = WithLp.toLp 2 (iv (e2.symm p)) := by
  congr 1; funext i; fin_cases i <;> rfl

theorem norm_kv_e2 (k : ℤ × ℤ) : ‖kv (e2.symm k)‖ = lnorm k := by
  rw [kv, ← vec_e2, lnorm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, sq_abs]

/-- `Ŵ(k)` on `ℤ × ℤ`: `∫ φ_δ(u) (R+u)² I((R+u)‖k‖) du` over `R + u > 0`. -/
def What (δ R : ℝ) (k : ℤ × ℤ) : ℝ :=
  ∫ u, phi δ u * (if 0 < R + u then (R + u) ^ 2 * I ((R + u) * lnorm k) else 0)

theorem What_e2 (k : Fin 2 → ℤ) : What δ R (e2 k) = ∫ u, phi δ u * hatW R k u := by
  have := norm_kv_e2 (e2 k)
  rw [Equiv.symm_apply_apply] at this
  simp only [What, hatW, this]

/-- The finite set counted by FC's `N r`. -/
theorem finite_N_set (r : ℝ) :
    { p : ℤ × ℤ | !₂[(p.1:ℝ), (p.2:ℝ)] ∈ Metric.closedBall (0 : ℝ²) r }.Finite := by
  set K : ℤ := ⌈|r|⌉
  refine (Finset.finite_toSet ((Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K))).subset ?_
  rintro ⟨m, n⟩ h
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at h
  have hsq := HardyC1.norm_vec_sq m n
  have h2 : (m:ℝ)^2 + (n:ℝ)^2 ≤ r^2 := by
    rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hm : |(m:ℝ)| ≤ |r| := by apply sq_le_sq.mp; nlinarith [sq_nonneg (n:ℝ)]
  have hn : |(n:ℝ)| ≤ |r| := by apply sq_le_sq.mp; nlinarith [sq_nonneg (m:ℝ)]
  have hK : |r| ≤ (K:ℝ) := Int.le_ceil _
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  rw [abs_le] at hm hn
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have : (-(K:ℝ)) ≤ m := by linarith
    exact_mod_cast this
  · have : (m:ℝ) ≤ K := by linarith
    exact_mod_cast this
  · have : (-(K:ℝ)) ≤ n := by linarith
    exact_mod_cast this
  · have : (n:ℝ) ≤ K := by linarith
    exact_mod_cast this

/-- FC's count as a lattice sum. -/
theorem N_eq_tsum (r : ℝ) :
    (N r : ℝ) = ∑' p : ℤ × ℤ, if ‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ ≤ r then (1:ℝ) else 0 := by
  have hfin := finite_N_set r
  rw [N, Set.ncard_eq_toFinset_card _ hfin]
  rw [tsum_eq_sum (s := hfin.toFinset) (fun p hp => by
    rw [Set.Finite.mem_toFinset] at hp
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at hp
    simp [hp])]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [Set.Finite.mem_toFinset] at hp
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at hp
    simp [hp] : ∀ p ∈ hfin.toFinset, (if ‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ ≤ r then (1:ℝ) else 0) = 1)]
  simp

theorem summable_Wr (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Summable fun n : Fin 2 → ℤ => Wr δ R (iv n) := by
  refine Summable.of_nonneg_of_le (fun n => G_nonneg hδ _) (fun n => ?_) (hnorm_W (R := R) hδ hδ1 Kc)
  have h0 : (0 : Fin 2 → ℝ) ∈ ((Kc (d := Fin 2)) : Set (Fin 2 → ℝ)) := ⟨le_rfl, zero_le_one⟩
  have := ((tr (Wc hδ R) n).restrict _).norm_coe_le_norm
    (⟨0, h0⟩ : ((Kc (d := Fin 2)) : Set (Fin 2 → ℝ)))
  simp only [ContinuousMap.restrict_apply, tr_apply, zero_add, Wc_apply, Complex.norm_real,
    Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-- The left side: `∫ φ_δ(u) N(R+u) du = ∑ₙ W(n)`. -/
theorem integral_phi_N (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ u, phi δ u * (N (R + u) : ℝ) = ∑' n : Fin 2 → ℤ, Wr δ R (iv n) := by
  have hS : Summable fun p : ℤ × ℤ => G δ (‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ - R) := by
    rw [← e2.summable_iff]
    refine (summable_Wr (R := R) hδ hδ1).congr fun n => ?_
    simp only [Function.comp_apply, Wr]
    rw [vec_e2, Equiv.symm_apply_apply]
  have hpt : ∀ p : ℤ × ℤ, ∫ u, phi δ u * (if ‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ ≤ R + u then (1:ℝ) else 0)
      = G δ (‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ - R) := by
    intro p
    rw [G_eq_indicator]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    by_cases h : ‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ - R ≤ u
    · rw [if_pos (by linarith), indicator_of_mem (show u ∈ Ici _ from h), mul_one]
    · rw [if_neg (by linarith), indicator_of_notMem (show u ∉ Ici _ from h), mul_zero]
  have hint : ∀ p : ℤ × ℤ, Integrable fun u =>
      phi δ u * (if ‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ ≤ R + u then (1:ℝ) else 0) := by
    intro p
    refine (integrable_phi hδ).mono' ?_ (Eventually.of_forall fun u => ?_)
    · have : (fun u => phi δ u * (if ‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ ≤ R + u then (1:ℝ) else 0))
          = (Ici (‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ - R)).indicator (phi δ) := by
        funext u
        by_cases h : ‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ - R ≤ u
        · rw [if_pos (by linarith), indicator_of_mem (show u ∈ Ici _ from h), mul_one]
        · rw [if_neg (by linarith), indicator_of_notMem (show u ∉ Ici _ from h), mul_zero]
      rw [this]
      exact ((integrable_phi hδ).indicator measurableSet_Ici).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg hδ u) (by split_ifs <;> norm_num))]
      split_ifs <;> simp [phi_nonneg hδ u]
  calc ∫ u, phi δ u * (N (R + u) : ℝ)
      = ∫ u, ∑' p : ℤ × ℤ, phi δ u * (if ‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ ≤ R + u then (1:ℝ) else 0) := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [N_eq_tsum, tsum_mul_left]
    _ = ∑' p : ℤ × ℤ, G δ (‖(!₂[(p.1:ℝ), (p.2:ℝ)] : ℝ²)‖ - R) := by
        rw [← integral_tsum_of_summable_integral_norm hint]
        · exact tsum_congr hpt
        · refine hS.congr fun p => ?_
          rw [← hpt p]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg hδ u) (by split_ifs <;> norm_num))]
    _ = ∑' n : Fin 2 → ℤ, Wr δ R (iv n) := by
        rw [← e2.symm.tsum_eq]
        refine tsum_congr fun p => ?_
        rw [Wr, ← vec_e2]

/-- **Rung C2.** Poisson summation for the radially smoothed lattice count: if the transforms
`Ŵ(k) = ∫ φ_δ(u) (R+u)² I((R+u)‖k‖) du` are summable over `ℤ²` (rung C5 proves this), then
`∫ φ_δ(u) N(R+u) du = ∑_{k ∈ ℤ²} Ŵ(k)`. Here `N` is formal-conjectures' lattice count, `φ_δ` is C1's `phi`,
`I` is C3's disc transform. -/
theorem smoothed_poisson (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Summable (What δ R)) :
    ∫ u, phi δ u * (N (R + u) : ℝ) = ∑' k : ℤ × ℤ, What δ R k := by
  have hsum : Summable fun k : Fin 2 → ℤ => ∫ x, ek k x * Wc hδ R x := by
    have h' : Summable fun k : Fin 2 → ℤ => What δ R (e2 k) := e2.summable_iff.mpr h
    refine (Complex.ofRealCLM.summable h').congr fun k => ?_
    rw [integral_ek_Wc hδ hδ1, What_e2]; rfl
  have hP := poisson_torus (hnorm_W (R := R) hδ hδ1) hsum
  simp only [integral_ek_Wc hδ hδ1] at hP
  simp only [Wc_apply, ← What_e2] at hP
  have hP' := hP.tsum_eq
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum, Complex.ofReal_inj] at hP'
  rw [integral_phi_N hδ hδ1, ← hP', e2.tsum_eq (What δ R)]

end Assemble

end HardyC2

end
