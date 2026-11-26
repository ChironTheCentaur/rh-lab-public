/-
**Lattice points in ellipses** (idoneal full chain, session F8: part (B) of the class number lower bound).

* `tendsto_card_qf_le`: for a positive definite Q = ax² + bxy + cy² (a > 0, 4ac − b² > 0),
  #{v ∈ ℤ² : Q(v) ≤ X}/X → 2π/√(4ac − b²). This is Mathlib's `ZLattice.covolume.tendsto_card_le_div` on ℤ² ⊂ ℝ².
  * The volume of {Q ≤ 1}: complete the square, Q(x) = |Mx|² with det M = √(4ac − b²)/2, so {Q ≤ 1} is M⁻¹ of
    the unit disc, whose volume is π (`volume_sum_rpow_le`).
  * Frontier null by convexity; covolume of ℤ² is 1.
* `sqrt_qf_add_le`: √Q is subadditive (4Q(x)Q(y) − B(x,y)² = (4ac − b²)(x₀y₁ − x₁y₀)²).
* `tendsto_card_qf_shift`: the same limit for #{v : Q(v + r) ≤ X}, any fixed r ∈ ℝ². Squeeze between the counts
  for (√X ∓ √Q(r))².
-/
import Mathlib

open MeasureTheory Filter Topology Bornology

noncomputable section

namespace LeanClassics.IdonealEllipse

/-- Q(x) = a x₀² + b x₀ x₁ + c x₁² on ℝ². -/
def qf (a b c : ℝ) (x : Fin 2 → ℝ) : ℝ := a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2

/-- The completing-the-square matrix: Q(x) = |M x|². -/
def sqM (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt a, b / (2 * Real.sqrt a); 0, Real.sqrt ((4 * a * c - b ^ 2) / (4 * a))]

variable {a b c : ℝ}

theorem qf_eq (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) (x : Fin 2 → ℝ) :
    qf a b c x = (sqM a b c).mulVec x 0 ^ 2 + (sqM a b c).mulVec x 1 ^ 2 := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have h2 : Real.sqrt ((4 * a * c - b ^ 2) / (4 * a)) ^ 2 = (4 * a * c - b ^ 2) / (4 * a) :=
    Real.sq_sqrt (div_nonneg hD.le (by positivity))
  simp only [qf, sqM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp
  rw [mul_pow, h2]
  set t := Real.sqrt a with ht
  rw [← h1]
  field_simp
  ring

theorem det_sqM (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) :
    (sqM a b c).det = Real.sqrt (4 * a * c - b ^ 2) / 2 := by
  rw [sqM, Matrix.det_fin_two_of, mul_zero, sub_zero, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ 4 * a),
    Real.sqrt_mul' _ ha.le, show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  field_simp

theorem volume_disc : volume {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} = ENNReal.ofReal Real.pi := by
  have h := MeasureTheory.volume_sum_rpow_le (ι := Fin 2) (p := 2) one_le_two 1
  have hset : {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1}
      = {x : Fin 2 → ℝ | (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ 1} := by
    ext y
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Real.rpow_two, sq_abs]
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_one.symm
  rw [hset, h]
  have hg1 : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hg2 : Real.Gamma ((Fintype.card (Fin 2) : ℝ) / 2 + 1) = 1 := by
    simp [Fintype.card_fin]; norm_num [Real.Gamma_two]
  rw [hg1, hg2, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, div_one]
  congr 1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.sq_sqrt Real.pi_pos.le]

/-- The closed unit disc. -/
def disc : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 1}

theorem qf_le_one_eq_preimage (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) :
    {x | qf a b c x ≤ 1} = (Matrix.toLin' (sqM a b c)) ⁻¹' disc := by
  ext x
  simp only [disc, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply, qf_eq ha hD x]

theorem volume_qf_le_one (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) :
    volume {x | qf a b c x ≤ 1} = ENNReal.ofReal (2 * Real.pi / Real.sqrt (4 * a * c - b ^ 2)) := by
  have hsD : 0 < Real.sqrt (4 * a * c - b ^ 2) := Real.sqrt_pos.mpr hD
  have hdet : LinearMap.det (Matrix.toLin' (sqM a b c)) = Real.sqrt (4 * a * c - b ^ 2) / 2 := by
    rw [LinearMap.det_toLin', det_sqM ha hD]
  rw [qf_le_one_eq_preimage ha hD,
    MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [hdet]; positivity), hdet, disc, volume_disc,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_of_pos (by positivity)]
  field_simp

theorem convex_disc : Convex ℝ disc := by
  have h0 : ConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ => y 0 ^ 2) := by
    have := (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    simp only [Set.preimage_univ] at this
    exact this
  have h1 : ConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ => y 1 ^ 2) := by
    have := (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    simp only [Set.preimage_univ] at this
    exact this
  simpa [disc] using (h0.add h1).convex_le 1

theorem isBounded_disc : IsBounded disc := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun y hy => ?_
  simp only [disc, Set.mem_ofPred_eq] at hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- ℤ² inside ℝ². -/
abbrev L2 : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

instance : DiscreteTopology L2 := ZSpan.discreteTopology_pi_basisFun

theorem covolume_L2 : ZLattice.covolume L2 = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L2 volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin 2)) volume)]
  have h1 : Matrix.of ⇑(Pi.basisFun ℝ (Fin 2)) = 1 := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  simp [measureReal_def, h1]

theorem mem_L2 (x : Fin 2 → ℝ) : x ∈ L2 ↔ ∀ i, ∃ m : ℤ, (m : ℝ) = x i := by
  rw [(Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ x]
  simp [Pi.basisFun_repr, Set.mem_range]

/-- (x, y) ∈ ℤ² as a point of ℝ². -/
def toR2 (v : ℤ × ℤ) : Fin 2 → ℝ := ![(v.1 : ℝ), (v.2 : ℝ)]

theorem toR2_injective : Function.Injective toR2 := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [toR2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

theorem qf_toR2 (v : ℤ × ℤ) :
    qf a b c (toR2 v) = a * (v.1 : ℝ) ^ 2 + b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2 := by
  simp [qf, toR2]

theorem continuous_qf : Continuous (qf a b c) := by
  unfold qf; fun_prop

theorem isBounded_qf_le_one (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) : IsBounded {x | qf a b c x ≤ 1} := by
  have hdet : IsUnit (sqM a b c).det := by
    rw [det_sqM ha hD]; exact (div_pos (Real.sqrt_pos.mpr hD) two_pos).ne'.isUnit
  set T := LinearMap.toContinuousLinearMap (Matrix.toLin' (sqM a b c)⁻¹)
  refine (T.lipschitzWith.isBounded_image isBounded_disc).subset fun x hx => ?_
  rw [qf_le_one_eq_preimage ha hD] at hx
  refine ⟨Matrix.toLin' (sqM a b c) x, hx, ?_⟩
  simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem inter_L2_eq_image (X : ℝ) :
    ({x : Fin 2 → ℝ | qf a b c x ≤ X} ∩ (L2 : Set (Fin 2 → ℝ)))
      = toR2 '' {v : ℤ × ℤ | a * (v.1 : ℝ) ^ 2 + b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2 ≤ X} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_L2, Set.mem_image]
  constructor
  · rintro ⟨hq, hL⟩
    obtain ⟨m0, h0⟩ := hL 0
    obtain ⟨m1, h1⟩ := hL 1
    have hx : x = toR2 (m0, m1) := by
      ext i; fin_cases i <;> simp [toR2, h0, h1]
    exact ⟨(m0, m1), by rw [← qf_toR2, ← hx]; exact hq, hx.symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨by rw [qf_toR2]; exact hv, fun i => ?_⟩
    fin_cases i
    · exact ⟨v.1, by simp [toR2]⟩
    · exact ⟨v.2, by simp [toR2]⟩

/-- **The ellipse lattice-point count**: #{v ∈ ℤ² : Q(v) ≤ X}/X → 2π/√(4ac − b²) for a positive definite
Q = ax² + bxy + cy². -/
theorem tendsto_card_qf_le (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) :
    Tendsto (fun X : ℝ => (Nat.card {v : ℤ × ℤ |
        a * (v.1 : ℝ) ^ 2 + b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2 ≤ X} : ℝ) / X) atTop
      (𝓝 (2 * Real.pi / Real.sqrt (4 * a * c - b ^ 2))) := by
  have hset1 : {x : Fin 2 → ℝ | x ∈ (Set.univ : Set (Fin 2 → ℝ)) ∧ qf a b c x ≤ 1} = {x | qf a b c x ≤ 1} := by
    ext x; simp
  have H := ZLattice.covolume.tendsto_card_le_div L2 (X := Set.univ) (F := qf a b c)
    (fun _ _ _ _ => Set.mem_univ _)
    (fun x r _ => by simp only [qf, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]; ring)
    (by rw [Set.sep_univ]; exact isBounded_qf_le_one ha hD)
    (by rw [Set.sep_univ]; exact measurableSet_le continuous_qf.measurable measurable_const)
    (by
      rw [hset1, qf_le_one_eq_preimage ha hD]
      exact Convex.addHaar_frontier volume (convex_disc.linear_preimage _))
  have hlim : volume.real {x ∈ (Set.univ : Set (Fin 2 → ℝ)) | qf a b c x ≤ 1} / ZLattice.covolume L2
      = 2 * Real.pi / Real.sqrt (4 * a * c - b ^ 2) := by
    rw [Set.sep_univ, measureReal_def, volume_qf_le_one ha hD, covolume_L2, div_one,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hlim] at H
  refine H.congr fun X => ?_
  congr 2
  have himg := inter_L2_eq_image (a := a) (b := b) (c := c) X
  rw [Set.sep_univ]
  rw [himg, Nat.card_image_of_injective toR2_injective]

/-! ### B2: shifted counts -/

theorem qf_nonneg (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) (x : Fin 2 → ℝ) : 0 ≤ qf a b c x := by
  rw [qf_eq ha hD]; positivity

theorem qf_neg (x : Fin 2 → ℝ) : qf a b c (-x) = qf a b c x := by
  simp [qf]

/-- **√Q is subadditive** (Cauchy–Schwarz: 4Q(x)Q(y) − B(x,y)² = (4ac − b²)(x₀y₁ − x₁y₀)²). -/
theorem sqrt_qf_add_le (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) (x y : Fin 2 → ℝ) :
    Real.sqrt (qf a b c (x + y)) ≤ Real.sqrt (qf a b c x) + Real.sqrt (qf a b c y) := by
  have hx := qf_nonneg ha hD x
  have hy := qf_nonneg ha hD y
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have hx0 := Real.sqrt_nonneg (qf a b c x)
  have hy0 := Real.sqrt_nonneg (qf a b c y)
  set B := 2 * a * x 0 * y 0 + b * (x 0 * y 1 + x 1 * y 0) + 2 * c * x 1 * y 1 with hB
  have hadd : qf a b c (x + y) = qf a b c x + qf a b c y + B := by
    simp only [qf, Pi.add_apply, hB]; ring
  have hid : 4 * qf a b c x * qf a b c y - B ^ 2 = (4 * a * c - b ^ 2) * (x 0 * y 1 - x 1 * y 0) ^ 2 := by
    simp only [qf, hB]; ring
  have hT : (2 * Real.sqrt (qf a b c x) * Real.sqrt (qf a b c y)) ^ 2 = 4 * qf a b c x * qf a b c y := by
    rw [mul_pow, mul_pow, hsx, hsy]; ring
  have hCS : B ^ 2 ≤ (2 * Real.sqrt (qf a b c x) * Real.sqrt (qf a b c y)) ^ 2 := by
    rw [hT]; nlinarith [mul_nonneg hD.le (sq_nonneg (x 0 * y 1 - x 1 * y 0))]
  have h0 : 0 ≤ 2 * Real.sqrt (qf a b c x) * Real.sqrt (qf a b c y) := by positivity
  have hBle : B ≤ 2 * Real.sqrt (qf a b c x) * Real.sqrt (qf a b c y) := by nlinarith
  rw [Real.sqrt_le_left (by positivity), hadd]
  nlinarith

theorem isBounded_discR (Y : ℝ) : IsBounded {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ Y} := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := |Y| + 1)).subset fun y hy => ?_
  simp only [Set.mem_ofPred_eq] at hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hY := le_abs_self Y
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 0 - 1), sq_nonneg (y 0 + 1), sq_nonneg (y 1 - 1),
      sq_nonneg (y 1 + 1)]

theorem isBounded_qf_le (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) (Y : ℝ) : IsBounded {x | qf a b c x ≤ Y} := by
  have hdet : IsUnit (sqM a b c).det := by
    rw [det_sqM ha hD]; exact (div_pos (Real.sqrt_pos.mpr hD) two_pos).ne'.isUnit
  set T := LinearMap.toContinuousLinearMap (Matrix.toLin' (sqM a b c)⁻¹)
  refine (T.lipschitzWith.isBounded_image (isBounded_discR Y)).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq, qf_eq ha hD] at hx
  refine ⟨(sqM a b c).mulVec x, hx, ?_⟩
  simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem finite_qf_le (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) (Y : ℝ) :
    {v : ℤ × ℤ | qf a b c (toR2 v) ≤ Y}.Finite := by
  have hfin := ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin 2)) (isBounded_qf_le ha hD Y)
  rw [inter_L2_eq_image] at hfin
  have hset : {v : ℤ × ℤ | qf a b c (toR2 v) ≤ Y}
      = {v : ℤ × ℤ | a * (v.1 : ℝ) ^ 2 + b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2 ≤ Y} := by
    ext v; simp only [Set.mem_ofPred_eq, qf_toR2]
  rw [hset]
  exact hfin.of_finite_image toR2_injective.injOn

theorem tendsto_card_qf_toR2 (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) :
    Tendsto (fun Y : ℝ => (Nat.card {v : ℤ × ℤ | qf a b c (toR2 v) ≤ Y} : ℝ) / Y) atTop
      (𝓝 (2 * Real.pi / Real.sqrt (4 * a * c - b ^ 2))) := by
  simpa only [qf_toR2] using tendsto_card_qf_le ha hD

/-- (√X ± ρ)²/X → 1. -/
theorem tendsto_sq_add_div (ρ : ℝ) : Tendsto (fun X : ℝ => (Real.sqrt X + ρ) ^ 2 / X) atTop (𝓝 1) := by
  have h0 : Tendsto (fun X : ℝ => ρ / Real.sqrt X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h1 : Tendsto (fun X : ℝ => (1 + ρ / Real.sqrt X) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX.le
  rw [one_add_div hs.ne', div_pow, hsq]

theorem tendsto_sq_add_atTop (ρ : ℝ) : Tendsto (fun X : ℝ => (Real.sqrt X + ρ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ ρ Real.tendsto_sqrt_atTop)

/-- **B2: the shifted ellipse count.** For any fixed r ∈ ℝ², #{v ∈ ℤ² : Q(v + r) ≤ X}/X → 2π/√(4ac − b²). -/
theorem tendsto_card_qf_shift (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) (r : Fin 2 → ℝ) :
    Tendsto (fun X : ℝ => (Nat.card {v : ℤ × ℤ | qf a b c (toR2 v + r) ≤ X} : ℝ) / X) atTop
      (𝓝 (2 * Real.pi / Real.sqrt (4 * a * c - b ^ 2))) := by
  set A := 2 * Real.pi / Real.sqrt (4 * a * c - b ^ 2)
  set ρ := Real.sqrt (qf a b c r) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hN := tendsto_card_qf_toR2 ha hD
  set N : ℝ → ℝ := fun Y => (Nat.card {v : ℤ × ℤ | qf a b c (toR2 v) ≤ Y} : ℝ) with hNdef
  -- the two comparison functions
  have hlim : ∀ σ : ℝ, Tendsto (fun X : ℝ => N ((Real.sqrt X + σ) ^ 2) / X) atTop (𝓝 A) := by
    intro σ
    have h1 := (hN.comp (tendsto_sq_add_atTop σ)).mul (tendsto_sq_add_div σ)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [(tendsto_sq_add_atTop σ).eventually_gt_atTop 0, eventually_gt_atTop 0] with X hY hX
    simp only [Function.comp_apply, hNdef]
    have hσ : Real.sqrt X + σ ≠ 0 := fun h => by rw [h] at hY; simp at hY
    field_simp
  have hsub_up : ∀ X, {v : ℤ × ℤ | qf a b c (toR2 v + r) ≤ X}
      ⊆ {v : ℤ × ℤ | qf a b c (toR2 v) ≤ (Real.sqrt X + ρ) ^ 2} := by
    intro X v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    have h1 := sqrt_qf_add_le ha hD (toR2 v + r) (-r)
    rw [add_neg_cancel_right, qf_neg] at h1
    have h2 : Real.sqrt (qf a b c (toR2 v + r)) ≤ Real.sqrt X := Real.sqrt_le_sqrt hv
    rw [← Real.sqrt_le_left (by positivity)]
    linarith
  have hfinS : ∀ X, {v : ℤ × ℤ | qf a b c (toR2 v + r) ≤ X}.Finite := fun X =>
    (finite_qf_le ha hD _).subset (hsub_up X)
  have hup : ∀ᶠ X in atTop, (Nat.card {v : ℤ × ℤ | qf a b c (toR2 v + r) ≤ X} : ℝ) / X
      ≤ N ((Real.sqrt X + ρ) ^ 2) / X := by
    filter_upwards [eventually_gt_atTop 0] with X hX
    refine div_le_div_of_nonneg_right ?_ hX.le
    simp only [hNdef]
    exact_mod_cast Nat.card_mono (finite_qf_le ha hD _) (hsub_up X)
  have hlow : ∀ᶠ X in atTop, N ((Real.sqrt X + -ρ) ^ 2) / X
      ≤ (Nat.card {v : ℤ × ℤ | qf a b c (toR2 v + r) ≤ X} : ℝ) / X := by
    filter_upwards [eventually_gt_atTop (ρ ^ 2), eventually_gt_atTop 0] with X hXρ hX
    refine div_le_div_of_nonneg_right ?_ hX.le
    have hsX : ρ ≤ Real.sqrt X := by
      rw [show ρ = Real.sqrt (ρ ^ 2) from (Real.sqrt_sq hρ0).symm]
      exact Real.sqrt_le_sqrt hXρ.le
    have hsub : {v : ℤ × ℤ | qf a b c (toR2 v) ≤ (Real.sqrt X + -ρ) ^ 2}
        ⊆ {v : ℤ × ℤ | qf a b c (toR2 v + r) ≤ X} := by
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv ⊢
      have h1 := sqrt_qf_add_le ha hD (toR2 v) r
      rw [← hρ] at h1
      have h2 : Real.sqrt (qf a b c (toR2 v)) ≤ Real.sqrt X + -ρ := by
        rw [Real.sqrt_le_left (by linarith)]; exact hv
      have h3 : Real.sqrt (qf a b c (toR2 v + r)) ≤ Real.sqrt X := by linarith
      have h4 := (Real.sqrt_le_left (Real.sqrt_nonneg X)).mp h3
      rwa [Real.sq_sqrt hX.le] at h4
    simp only [hNdef]
    exact_mod_cast Nat.card_mono (hfinS X) hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-ρ)) (hlim ρ) hlow hup

end LeanClassics.IdonealEllipse
