/-
The de Bruijn–Newman set {t | every zero of H_t is real} is closed.

* `Φ_pos`: Φ(u) > 0 for u ≥ 0 (every term of the series is positive there), so
  `H_zero_pos`: H_t(0) > 0 and H_t is not identically zero, for every t.
* `tendstoLocallyUniformly_H`: H_s → H_t locally uniformly on ℂ as s → t (dominated convergence,
  dominated by `master_bound`).
* `isClosed_deBruijnNewmanSet`: Hurwitz's theorem (`Hurwitz.im_eq_zero_of_tendstoLocallyUniformly`,
  problems/hurwitz) along the filter 𝓝 t ⊓ 𝓟 deBruijnNewmanSet.
* `riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet`: Assembly.lean's Λ ≤ 0 ⇒ RH with
  the closedness hypothesis discharged; only the up-set hypothesis (Pólya) remains.
-/
import DeBruijnNewman.Heat
import DeBruijnNewman.Assembly
import Hurwitz

open Real Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DeBruijnNewman

/-! ### Positivity of Φ on `[0, ∞)` and `H_t(0) > 0` -/

lemma three_lt_Y (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 3 < Y n u := by
  unfold Y
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    nlinarith
  have h2 : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  have h3 : π ≤ π * ((n : ℝ) + 1) ^ 2 := le_mul_of_one_le_right pi_pos.le h1
  have h4 : π * ((n : ℝ) + 1) ^ 2 ≤ π * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u) :=
    le_mul_of_one_le_right (by positivity) h2
  linarith [pi_gt_three]

lemma phiTerm_pos (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < phiTerm n u := by
  rw [phiTerm_eq]
  have hY := three_lt_Y n hu
  have : 0 < 2 * Y n u ^ 2 - 3 * Y n u := by nlinarith
  positivity

/-- **Φ(u) > 0 for u ≥ 0.** -/
theorem Φ_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Φ u :=
  (summable_phiTerm u).tsum_pos (fun n => (phiTerm_pos n hu).le) 0 (phiTerm_pos 0 hu)

lemma integrable_exp_mul_Φ (t : ℝ) : Integrable (fun u : ℝ => Real.exp (t * u ^ 2) * Φ u) := by
  refine (integrable_gauss (480 * Real.exp ((t + 2) ^ 2 / 64 + 0 ^ 2 / 4))).mono'
    (show Continuous (fun u : ℝ => Real.exp (t * u ^ 2) * Φ u) by
      have := continuous_Φ; fun_prop).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have h := master_bound t 0 u
  rw [zero_mul, Real.exp_zero, mul_one] at h
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact h

/-- **H_t(0) > 0** (as a real number): `H t 0 = ∫_0^∞ e^{tu²} Φ(u) du`. -/
theorem H_zero_pos (t : ℝ) :
    H t 0 = ((∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) ∧
      0 < ∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u := by
  refine ⟨?_, ?_⟩
  · simp only [H, zero_mul, Complex.cos_zero, mul_one]
    exact integral_ofReal
  · rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ => Real.exp (t * u ^ 2) * Φ u) ∩
          Ioi 0 := fun u hu => ⟨(mul_pos (Real.exp_pos _) (Φ_pos (le_of_lt hu))).ne', hu⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (mul_pos (Real.exp_pos _) (Φ_pos (le_of_lt hu))).le
    · exact (integrable_exp_mul_Φ t).integrableOn

theorem H_zero_ne_zero (t : ℝ) : H t 0 ≠ 0 := by
  rw [(H_zero_pos t).1, ofReal_ne_zero]
  exact (H_zero_pos t).2.ne'

/-! ### Locally uniform continuity of `t ↦ H_t` -/

lemma abs_exp_sub_exp_le {s t T : ℝ} (hs : s ≤ T) (ht : t ≤ T) (u : ℝ) :
    |Real.exp (s * u ^ 2) - Real.exp (t * u ^ 2)| ≤ 2 * Real.exp (T * u ^ 2) := by
  have a : Real.exp (s * u ^ 2) ≤ Real.exp (T * u ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (sq_nonneg u))
  have b : Real.exp (t * u ^ 2) ≤ Real.exp (T * u ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (sq_nonneg u))
  rw [abs_le]
  constructor <;> nlinarith [Real.exp_pos (s * u ^ 2), Real.exp_pos (t * u ^ 2)]

/-- Domination of `|e^{su²} − e^{tu²}| |Φ(u)| e^{M|u|}` by a Gaussian, for `s, t ≤ T`. -/
lemma diff_bound {s t T : ℝ} (M : ℝ) (hs : s ≤ T) (ht : t ≤ T) (u : ℝ) :
    |Real.exp (s * u ^ 2) - Real.exp (t * u ^ 2)| * |Φ u| * Real.exp (M * |u|) ≤
      2 * (480 * Real.exp ((T + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2)) := by
  have h1 := abs_exp_sub_exp_le hs ht u
  have h2 := master_bound T M u
  calc |Real.exp (s * u ^ 2) - Real.exp (t * u ^ 2)| * |Φ u| * Real.exp (M * |u|)
      ≤ 2 * Real.exp (T * u ^ 2) * |Φ u| * Real.exp (M * |u|) := by gcongr
    _ = 2 * (Real.exp (T * u ^ 2) * Real.exp (M * |u|) * |Φ u|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)

lemma continuous_diff (s t M : ℝ) : Continuous fun u : ℝ =>
    |Real.exp (s * u ^ 2) - Real.exp (t * u ^ 2)| * |Φ u| * Real.exp (M * |u|) := by
  have := continuous_Φ; fun_prop

/-- `∫_0^∞ |e^{su²} − e^{tu²}| |Φ(u)| e^{M|u|} du → 0` as `s → t`. -/
lemma tendsto_integral_diff (t M : ℝ) :
    Tendsto (fun s => ∫ u in Ioi (0 : ℝ),
      |Real.exp (s * u ^ 2) - Real.exp (t * u ^ 2)| * |Φ u| * Real.exp (M * |u|)) (𝓝 t) (𝓝 0) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (l := 𝓝 t) (F := fun s u =>
      |Real.exp (s * u ^ 2) - Real.exp (t * u ^ 2)| * |Φ u| * Real.exp (M * |u|))
    (f := fun u => |Real.exp (t * u ^ 2) - Real.exp (t * u ^ 2)| * |Φ u| * Real.exp (M * |u|))
    (fun u => 2 * (480 * Real.exp ((t + 1 + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2)))
    (Eventually.of_forall fun s => (continuous_diff s t M).aestronglyMeasurable)
    (by
      filter_upwards [eventually_le_nhds (lt_add_one t)] with s hs
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact diff_bound M hs (by linarith) u)
    ((integrable_gauss _).const_mul 2).integrableOn
    (Eventually.of_forall fun u => by
      have : Continuous fun s : ℝ =>
          |Real.exp (s * u ^ 2) - Real.exp (t * u ^ 2)| * |Φ u| * Real.exp (M * |u|) := by
        fun_prop
      exact this.tendsto t)
  simpa using key

/-- `‖H_s(z) − H_t(z)‖ ≤ ∫_0^∞ |e^{su²} − e^{tu²}| |Φ(u)| e^{M|u|} du` for `|Im z| ≤ M`. -/
lemma norm_H_sub_le (s t M : ℝ) {z : ℂ} (hz : |z.im| ≤ M) :
    ‖H s z - H t z‖ ≤ ∫ u in Ioi (0 : ℝ),
      |Real.exp (s * u ^ 2) - Real.exp (t * u ^ 2)| * |Φ u| * Real.exp (M * |u|) := by
  unfold H
  rw [← integral_sub (integrable_H s z).integrableOn (integrable_H t z).integrableOn]
  refine norm_integral_le_of_norm_le
    (((integrable_gauss (480 * Real.exp ((max s t + 2) ^ 2 / 64 + M ^ 2 / 4))).const_mul 2).mono'
      (continuous_diff s t M).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)).integrableOn (Eventually.of_forall fun u => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact diff_bound M (le_max_left s t) (le_max_right s t) u
  · rw [← sub_mul, ← Complex.ofReal_sub, ← sub_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul]
    have hc := norm_cos_le (z * u)
    rw [abs_im_mul_ofReal] at hc
    have hc' : ‖Complex.cos (z * u)‖ ≤ Real.exp (M * |u|) :=
      hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (abs_nonneg u)))
    gcongr

/-- **H_s → H_t locally uniformly on ℂ as s → t.** -/
theorem tendstoLocallyUniformly_H (t : ℝ) :
    TendstoLocallyUniformly (fun s => H s) (H t) (𝓝 t) := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_integral_diff t (|x.im| + 1))).2 ε hε] with s hs y hy
  rw [dist_comm, dist_eq_norm]
  exact (norm_H_sub_le s t _ (im_le_of_mem_ball hy)).trans_lt hs

/-! ### Closedness -/

/-- **The de Bruijn–Newman set is closed.** -/
theorem isClosed_deBruijnNewmanSet : IsClosed deBruijnNewmanSet := by
  rw [isClosed_iff_frequently]
  intro t hfreq z hz
  have : (𝓝 t ⊓ 𝓟 deBruijnNewmanSet).NeBot := frequently_iff_neBot.mp hfreq
  have hconv : TendstoLocallyUniformly (fun s => H s) (H t) (𝓝 t ⊓ 𝓟 deBruijnNewmanSet) :=
    fun u hu x => by
      obtain ⟨v, hv, h⟩ := tendstoLocallyUniformly_H t u hu x
      exact ⟨v, hv, h.filter_mono inf_le_left⟩
  have hmem : deBruijnNewmanSet ∈ 𝓝 t ⊓ 𝓟 deBruijnNewmanSet :=
    mem_inf_of_right (mem_principal_self _)
  exact Hurwitz.im_eq_zero_of_tendstoLocallyUniformly
    (Eventually.of_forall fun s => differentiable_H s) hconv
    (Filter.mem_of_superset hmem fun s hs => hs) ⟨0, H_zero_ne_zero t⟩ hz

/-- If the de Bruijn–Newman set is nonempty and bounded below, its infimum belongs to it. -/
theorem csInf_mem_deBruijnNewmanSet (hne : deBruijnNewmanSet.Nonempty)
    (hbdd : BddBelow deBruijnNewmanSet) : sInf deBruijnNewmanSet ∈ deBruijnNewmanSet :=
  isClosed_deBruijnNewmanSet.csInf_mem hne hbdd

/-- **`Λ ≤ 0 ⇒ RH` given only that the set is an up-set** (Pólya); closedness is proved above. -/
theorem riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet
    (hup : ∀ s t : ℝ, s ∈ deBruijnNewmanSet → s ≤ t → t ∈ deBruijnNewmanSet)
    (hΛ : deBruijnNewmanConstant ≤ 0) : RiemannHypothesis :=
  riemannHypothesis_of_deBruijnNewmanConstant_le_zero hup isClosed_deBruijnNewmanSet hΛ

/-- **`RH ⇔ Λ ≤ 0` given only that the set is an up-set.** -/
theorem riemannHypothesis_iff_deBruijnNewmanConstant_le_zero_of_upSet
    (hup : ∀ s t : ℝ, s ∈ deBruijnNewmanSet → s ≤ t → t ∈ deBruijnNewmanSet) :
    RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 :=
  riemannHypothesis_iff_deBruijnNewmanConstant_le_zero hup isClosed_deBruijnNewmanSet

end DeBruijnNewman
