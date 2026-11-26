/-
**Heat-flow rung D2: zero motion** (simple complex zeros of `H_t` move along `C¹` curves with `w' = H''/H'`).

`H_t(z) = ∫_0^∞ e^{tu²}Φ(u)cos(zu) du` satisfies the backward heat equation `∂_t H_t = −∂_z² H_t`
(`DeBruijnNewman.hasDerivAt_H_time`). This file proves the complex analogue of Rodgers–Tao's real zero dynamics
(`RodgersTao.exists_zero_path`, RTDynamics.lean), which HB (arXiv:2610.12803, not refereed; main.tex:1206-1213) use for
the top zero of `H_t`, off the real axis:

* `contDiff_HC`: `(t, z) ↦ H_t(z)` is `C¹` on `ℝ × ℂ` (as a real map), with partials `∂_t = −H_t''`, `∂_z = H_t'`.
* `zero_velocity`: a differentiable path of zeros `w` through a simple zero has `w' = H_t''(w)/H_t'(w)`.
* `exists_zero_curve`: a simple zero `w₀` of `H_{t₀}` lies on a `C¹` curve `w` of simple zeros with
  `w'(t) = H_t''(w t)/H_t'(w t)` near `t₀`, and every zero of `H_t` near `(t₀, w₀)` is on it.
* `TopZeroKernel i` (named Prop, NOT proved) restates D1's `TopBranchKernel i` with the branches no longer assumed:
  at each row point `x` with `1/25 < M x ≤ q_i` it asks for finitely many SIMPLE zeros `w₀_j` of `H_x` at the top
  (`(Im w₀_j)² = M x`), that the top of `H_s` for `s` just right of `x` is attained arbitrarily close to them
  (compact attainment), and, at each `w₀_j`, HB's velocity law `Im(H''/H') = −1/h − 2S'` with the row bounds
  `S ≥ C_i`, `∂_pS ≤ G_i` on its zero family.
* `topBranchKernel_of_topZeroKernel`: `TopZeroKernel i → TopBranchKernel i`. The branches of D1 are now PROVED to
  be zero curves of `H_s` (implicit function theorem), right-differentiable with height velocity `Im(H''/H')`, and to
  dominate `M` just right of `x` (uniqueness part of the implicit function theorem + attainment).
* `deBruijnNewmanConstant_le_heatFlow_of_topZeros` (+ `_oai`, `_liu`).

What `TopZeroKernel` still packs (): top zeros simple (D5: Hermite splitting at a multiple contact),
compact attainment near the top, the velocity law `H''/H' = 2 ∑ 1/(w − w_k)` turned into `−1/h − 2S'` (Hadamard
product for `H_t`: D3), and `S ≥ C_i`, `∂_pS ≤ G_i` (HB's two-density bounds: D4).
NOT A RECORD and not unconditional (Platt–Trudgian 2021: `Λ ≤ 0.2`).
-/
import DbnConverse.HeatFlowDanskin
import DbnConverse.RTDynamics

open Real MeasureTheory Set Filter Topology DeBruijnNewman

noncomputable section

namespace DbnConverse.HeatFlow.ZeroMotion

open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow.Comparison
  DbnConverse.HeatFlow.Lambda DbnConverse.HeatFlow.Danskin

/-! ### `H_t(z)` as a `C¹` function of `(t, z) ∈ ℝ × ℂ` -/

/-- The integrand `e^{tu²}Φ(u)cos(zu)` at `p = (t, z)`. -/
def gC (p : ℝ × ℂ) (u : ℝ) : ℂ := wt p.1 u * Complex.cos (p.2 * u)

/-- Its `t`-derivative `u² e^{tu²}Φ(u)cos(zu)`. -/
def gCA (p : ℝ × ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ 2 * gC p u

/-- Its `z`-derivative `−u e^{tu²}Φ(u)sin(zu)`. -/
def gCB (p : ℝ × ℂ) (u : ℝ) : ℂ := wt p.1 u * (-Complex.sin (p.2 * u) * (u : ℂ) ^ 1)

/-- `H_t(z)` as a function of `p = (t, z)`. -/
def HC (p : ℝ × ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), gC p u

/-- `∂_t H_t(z)`. -/
def HCA (p : ℝ × ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), gCA p u

/-- `∂_z H_t(z)`. -/
def HCB (p : ℝ × ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), gCB p u

/-- `v ↦ (v.1 : ℂ)`. -/
def fstC : ℝ × ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ)

/-- `v ↦ v.2`. -/
def sndC : ℝ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ

/-- The candidate derivative of `HC` at `p`. -/
def LC (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℂ := HCA p • fstC + HCB p • sndC

lemma HC_eq (p : ℝ × ℂ) : HC p = H p.1 p.2 := rfl

lemma HCB_eq (p : ℝ × ℂ) : HCB p = deriv (H p.1) p.2 := (hasDerivAt_H p.1 p.2).deriv.symm

lemma HCA_eq (p : ℝ × ℂ) : HCA p = -deriv (deriv (H p.1)) p.2 := by
  rw [deriv_deriv_H, HCA, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  unfold gCA gC; ring

lemma norm_wt (s u : ℝ) : ‖wt s u‖ = Real.exp (s * u ^ 2) * |Φ u| := by
  unfold wt
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- One Gaussian majorant for `gC`, `gCA`, `gCB` while `t ≤ T` and `|Im z| ≤ K`. -/
def bndC (T K : ℝ) (u : ℝ) : ℝ := 480 * Real.exp (((T + 1) + 2) ^ 2 / 64 + K ^ 2 / 4) * Real.exp (-1 * u ^ 2)

lemma integrable_bndC (T K : ℝ) : Integrable (bndC T K) := integrable_gauss _

lemma bndC_nonneg (T K u : ℝ) : 0 ≤ bndC T K u := by unfold bndC; positivity

lemma coreC_le {T K : ℝ} {p : ℝ × ℂ} (hs : p.1 ≤ T) (hK : |p.2.im| ≤ K) (u : ℝ) :
    Real.exp (u ^ 2) * (Real.exp (p.1 * u ^ 2) * |Φ u|) * Real.exp (|p.2.im| * |u|) ≤ bndC T K u := by
  have hm := master_bound (T + 1) K u
  calc Real.exp (u ^ 2) * (Real.exp (p.1 * u ^ 2) * |Φ u|) * Real.exp (|p.2.im| * |u|)
      ≤ Real.exp (u ^ 2) * (Real.exp (T * u ^ 2) * |Φ u|) * Real.exp (K * |u|) := by
        gcongr
    _ = Real.exp ((T + 1) * u ^ 2) * Real.exp (K * |u|) * |Φ u| := by
        rw [show (T + 1) * u ^ 2 = u ^ 2 + T * u ^ 2 by ring, Real.exp_add]; ring
    _ ≤ bndC T K u := hm

lemma norm_cos_mul_le (z : ℂ) (u : ℝ) : ‖Complex.cos (z * u)‖ ≤ Real.exp (|z.im| * |u|) := by
  have := norm_cos_le (z * u); rwa [abs_im_mul_ofReal] at this

lemma norm_sin_mul_le (z : ℂ) (u : ℝ) : ‖Complex.sin (z * u)‖ ≤ Real.exp (|z.im| * |u|) := by
  have := norm_sin_le (z * u); rwa [abs_im_mul_ofReal] at this

lemma norm_gC_le {T K : ℝ} {p : ℝ × ℂ} (hs : p.1 ≤ T) (hK : |p.2.im| ≤ K) (u : ℝ) :
    ‖gC p u‖ ≤ bndC T K u := by
  refine le_trans ?_ (coreC_le hs hK u)
  unfold gC
  rw [norm_mul, norm_wt]
  have h1 := norm_cos_mul_le p.2 u
  have h2 : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (sq_nonneg u)
  have h3 : 0 ≤ Real.exp (p.1 * u ^ 2) * |Φ u| := by positivity
  calc Real.exp (p.1 * u ^ 2) * |Φ u| * ‖Complex.cos (p.2 * u)‖
      ≤ 1 * (Real.exp (p.1 * u ^ 2) * |Φ u|) * Real.exp (|p.2.im| * |u|) := by
        rw [one_mul]; gcongr
    _ ≤ _ := by gcongr

lemma norm_gCA_le {T K : ℝ} {p : ℝ × ℂ} (hs : p.1 ≤ T) (hK : |p.2.im| ≤ K) (u : ℝ) :
    ‖gCA p u‖ ≤ bndC T K u := by
  refine le_trans ?_ (coreC_le hs hK u)
  unfold gCA gC
  rw [norm_mul, norm_mul, norm_wt, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 := norm_cos_mul_le p.2 u
  have h2 := RodgersTao.sq_le_exp u
  have h3 : 0 ≤ Real.exp (p.1 * u ^ 2) * |Φ u| := by positivity
  calc u ^ 2 * (Real.exp (p.1 * u ^ 2) * |Φ u| * ‖Complex.cos (p.2 * u)‖)
      ≤ Real.exp (u ^ 2) * (Real.exp (p.1 * u ^ 2) * |Φ u| * Real.exp (|p.2.im| * |u|)) := by
        gcongr
    _ = _ := by ring

lemma norm_gCB_le {T K : ℝ} {p : ℝ × ℂ} (hs : p.1 ≤ T) (hK : |p.2.im| ≤ K) (u : ℝ) :
    ‖gCB p u‖ ≤ bndC T K u := by
  refine le_trans ?_ (coreC_le hs hK u)
  unfold gCB
  rw [norm_mul, norm_mul, norm_wt, norm_neg, pow_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_sin_mul_le p.2 u
  have h2 := RodgersTao.abs_le_exp u
  have h3 : 0 ≤ Real.exp (p.1 * u ^ 2) * |Φ u| := by positivity
  calc Real.exp (p.1 * u ^ 2) * |Φ u| * (‖Complex.sin (p.2 * u)‖ * |u|)
      ≤ Real.exp (p.1 * u ^ 2) * |Φ u| * (Real.exp (|p.2.im| * |u|) * Real.exp (u ^ 2)) := by
        gcongr
    _ = _ := by ring

lemma continuous_gC (u : ℝ) : Continuous fun p : ℝ × ℂ => gC p u := by
  unfold gC wt; fun_prop

lemma continuous_gCA (u : ℝ) : Continuous fun p : ℝ × ℂ => gCA p u := by
  unfold gCA gC wt; fun_prop

lemma continuous_gCB (u : ℝ) : Continuous fun p : ℝ × ℂ => gCB p u := by
  unfold gCB wt; fun_prop

lemma continuous_gC' (p : ℝ × ℂ) : Continuous (gC p) := by
  have := continuous_wt p.1; unfold gC; fun_prop

lemma continuous_gCA' (p : ℝ × ℂ) : Continuous (gCA p) := by
  have := continuous_wt p.1; unfold gCA gC; fun_prop

lemma continuous_gCB' (p : ℝ × ℂ) : Continuous (gCB p) := by
  have := continuous_wt p.1; unfold gCB; fun_prop

lemma integrable_gC (p : ℝ × ℂ) : Integrable (gC p) (volume.restrict (Ioi 0)) :=
  ((integrable_bndC p.1 |p.2.im|).mono' (continuous_gC' p).aestronglyMeasurable
    (ae_of_all _ fun u => norm_gC_le le_rfl le_rfl u)).restrict

lemma integrable_gCA (p : ℝ × ℂ) : Integrable (gCA p) (volume.restrict (Ioi 0)) :=
  ((integrable_bndC p.1 |p.2.im|).mono' (continuous_gCA' p).aestronglyMeasurable
    (ae_of_all _ fun u => norm_gCA_le le_rfl le_rfl u)).restrict

lemma integrable_gCB (p : ℝ × ℂ) : Integrable (gCB p) (volume.restrict (Ioi 0)) :=
  ((integrable_bndC p.1 |p.2.im|).mono' (continuous_gCB' p).aestronglyMeasurable
    (ae_of_all _ fun u => norm_gCB_le le_rfl le_rfl u)).restrict

lemma le_of_mem_ball {p₀ p : ℝ × ℂ} (hp : p ∈ Metric.ball p₀ 1) :
    p.1 ≤ p₀.1 + 1 ∧ |p.2.im| ≤ |p₀.2.im| + 1 := by
  rw [Metric.mem_ball, Prod.dist_eq] at hp
  have h1 := (le_max_left _ _).trans_lt hp
  have h2 := (le_max_right _ _).trans_lt hp
  rw [Real.dist_eq, abs_lt] at h1
  exact ⟨by linarith, im_le_of_mem_ball (by rwa [Metric.mem_ball])⟩

/-- The derivative of the integrand in `p = (t, z)`. -/
lemma hasFDerivAt_gC (u : ℝ) (p : ℝ × ℂ) :
    HasFDerivAt (fun q : ℝ × ℂ => gC q u) (gCA p u • fstC + gCB p u • sndC) p := by
  have h1 : HasDerivAt (fun s : ℝ => wt s u) ((u : ℂ) ^ 2 * wt p.1 u) p.1 := by
    have h : HasDerivAt (fun s : ℝ => Real.exp (s * u ^ 2) * Φ u) (u ^ 2 * (Real.exp (p.1 * u ^ 2) * Φ u)) p.1 := by
      have := ((hasDerivAt_id p.1).mul_const (u ^ 2)).exp.mul_const (Φ u)
      exact this.congr_deriv (by simp only [id_eq, one_mul]; ring)
    have := h.ofReal_comp
    unfold wt
    exact this.congr_deriv (by push_cast; ring)
  have h1' : HasFDerivAt (fun q : ℝ × ℂ => wt q.1 u) (((u : ℂ) ^ 2 * wt p.1 u) • fstC) p := by
    refine (h1.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_fderiv ?_
    ext v <;> simp [fstC]
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => q.2 * (u : ℂ)) ((u : ℂ) • sndC) p := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul_const (u : ℂ)
    convert this using 1
    ext v <;> simp [sndC, mul_comm]
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => Complex.cos (q.2 * u)) (-Complex.sin (p.2 * u) • (u : ℂ) • sndC) p := by
    have := (Complex.hasDerivAt_cos (p.2 * u)).comp_hasFDerivAt p h2
    exact this
  have h4 := h1'.mul h3
  unfold gC
  convert h4 using 1
  ext v <;> simp [gCA, gCB, gC, fstC, sndC] <;> ring

/-- **`H_t(z)` is differentiable in `(t, z)`**, with partials `∂_t = HCA`, `∂_z = HCB`. -/
theorem hasFDerivAt_HC (p : ℝ × ℂ) : HasFDerivAt HC (LC p) p := by
  set T := p.1 + 1
  set K := |p.2.im| + 1
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun q u => gC q u) (F' := fun q u => gCA q u • fstC + gCB q u • sndC)
    (bound := fun u => (‖fstC‖ + ‖sndC‖) * bndC T K u) (x₀ := p)
    (Metric.ball_mem_nhds p one_pos)
    (Eventually.of_forall fun q => (continuous_gC' q).aestronglyMeasurable)
    (integrable_gC p)
    (by
      have := continuous_gCA' p; have := continuous_gCB' p
      exact (by fun_prop : Continuous fun u => gCA p u • fstC + gCB p u • sndC).aestronglyMeasurable)
    (ae_of_all _ fun u q hq => by
      obtain ⟨hq1, hq2⟩ := le_of_mem_ball hq
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_smul_le (gCA q u) fstC) (norm_smul_le (gCB q u) sndC)).trans ?_
      have ha := norm_gCA_le hq1 hq2 u
      have hb := norm_gCB_le hq1 hq2 u
      have := norm_nonneg fstC; have := norm_nonneg sndC
      nlinarith [norm_nonneg (gCA q u), norm_nonneg (gCB q u)])
    ((integrable_bndC T K).const_mul _).restrict
    (ae_of_all _ fun u q _ => hasFDerivAt_gC u q)
  refine key.congr_fderiv ?_
  rw [integral_add, integral_smul_const, integral_smul_const]
  · rfl
  · exact (integrable_gCA p).smul_const _
  · exact (integrable_gCB p).smul_const _

lemma continuous_HCA : Continuous HCA := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine continuousAt_of_dominated (bound := bndC (p.1 + 1) (|p.2.im| + 1))
    (Eventually.of_forall fun q => (continuous_gCA' q).aestronglyMeasurable.restrict) ?_
    (integrable_bndC _ _).restrict (ae_of_all _ fun u => (continuous_gCA u).continuousAt)
  filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq
  obtain ⟨hq1, hq2⟩ := le_of_mem_ball hq
  exact ae_of_all _ fun u => norm_gCA_le hq1 hq2 u

lemma continuous_HCB : Continuous HCB := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine continuousAt_of_dominated (bound := bndC (p.1 + 1) (|p.2.im| + 1))
    (Eventually.of_forall fun q => (continuous_gCB' q).aestronglyMeasurable.restrict) ?_
    (integrable_bndC _ _).restrict (ae_of_all _ fun u => (continuous_gCB u).continuousAt)
  filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq
  obtain ⟨hq1, hq2⟩ := le_of_mem_ball hq
  exact ae_of_all _ fun u => norm_gCB_le hq1 hq2 u

/-- **`H_t(z)` is `C¹` in `(t, z) ∈ ℝ × ℂ`** (as a real map). -/
theorem contDiff_HC : ContDiff ℝ 1 HC := by
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨LC, (continuous_HCA.smul continuous_const).add (continuous_HCB.smul continuous_const), hasFDerivAt_HC⟩

lemma LC_apply (p : ℝ × ℂ) (v : ℝ × ℂ) : LC p v = HCA p * v.1 + HCB p * v.2 := by
  simp [LC, fstC, sndC]

/-! ### Zero dynamics -/

/-- **Velocity of a complex zero.** If `w` is differentiable at `t`, `H_s(w s) = 0` for all `s` near `t`, and the
zero `w t` of `H_t` is simple, then `w'(t) = H_t''(w t) / H_t'(w t)`. -/
theorem zero_velocity {w : ℝ → ℂ} {t : ℝ} {w' : ℂ} (hw : HasDerivAt w w' t)
    (hz : ∀ᶠ s in 𝓝 t, H s (w s) = 0) (hd : deriv (H t) (w t) ≠ 0) :
    w' = deriv (deriv (H t)) (w t) / deriv (H t) (w t) := by
  have hpath : HasDerivAt (fun s => (s, w s)) ((1 : ℝ), w') t := (hasDerivAt_id t).prodMk hw
  have hc := (hasFDerivAt_HC (t, w t)).comp_hasDerivAt t hpath
  have h0 : HasDerivAt (fun s => HC (s, w s)) 0 t := by
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hz] with s hs
    rw [HC_eq]; exact hs
  have hu := hc.unique h0
  rw [LC_apply, HCA_eq, HCB_eq] at hu
  simp only [Complex.ofReal_one, mul_one] at hu
  rw [eq_div_iff hd]
  linear_combination hu

/-- **A simple complex zero moves along a `C¹` curve of simple zeros.** If `w₀` is a zero of `H_{t₀}` with
`H_{t₀}'(w₀) ≠ 0`, there is `w : ℝ → ℂ`, `C¹` at `t₀`, with `w t₀ = w₀`, and for all `t` near `t₀`: `H_t(w t) = 0`,
`H_t'(w t) ≠ 0`, and `w'(t) = H_t''(w t)/H_t'(w t)`. Every zero of `H_t` near `(t₀, w₀)` is on the curve. -/
theorem exists_zero_curve {t₀ : ℝ} {w₀ : ℂ} (hz : H t₀ w₀ = 0) (hd : deriv (H t₀) w₀ ≠ 0) :
    ∃ w : ℝ → ℂ, w t₀ = w₀ ∧ ContDiffAt ℝ 1 w t₀ ∧
      (∀ᶠ t in 𝓝 t₀, H t (w t) = 0 ∧ deriv (H t) (w t) ≠ 0 ∧
        HasDerivAt w (deriv (deriv (H t)) (w t) / deriv (H t) (w t)) t) ∧
      (∀ᶠ p in 𝓝 (t₀, w₀), H p.1 p.2 = 0 ↔ w p.1 = p.2) := by
  have cdf : ContDiffAt ℝ 1 HC (t₀, w₀) := contDiff_HC.contDiffAt
  have hB : HCB (t₀, w₀) ≠ 0 := by rw [HCB_eq]; exact hd
  have if₂ : (fderiv ℝ HC (t₀, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
    refine ⟨(ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hB)).restrictScalars ℝ, ?_⟩
    rw [(hasFDerivAt_HC _).fderiv]
    ext v
    simp [LC_apply, mul_comm]
  have h0 : HC (t₀, w₀) = 0 := hz
  set w := cdf.implicitFunction one_ne_zero if₂
  have hw0 : w t₀ = w₀ := cdf.implicitFunction_apply_self one_ne_zero if₂
  have hwc : ContDiffAt ℝ 1 w t₀ := cdf.contDiffAt_implicitFunction one_ne_zero if₂
  have hev : ∀ᶠ t in 𝓝 t₀, H t (w t) = 0 := by
    have := cdf.eventually_apply_implicitFunction one_ne_zero if₂
    rw [h0] at this; exact this
  have hcont : ContinuousAt (fun t => HCB (t, w t)) t₀ :=
    continuous_HCB.continuousAt.comp (continuousAt_id.prodMk hwc.continuousAt)
  have hBev : ∀ᶠ t in 𝓝 t₀, HCB (t, w t) ≠ 0 :=
    hcont.eventually_ne (by simpa [hw0] using hB)
  have hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ w t :=
    (hwc.eventually (by simp)).mono fun t ht => ht.differentiableAt one_ne_zero
  refine ⟨w, hw0, hwc, ?_, ?_⟩
  · filter_upwards [hev.eventually_nhds, hBev, hdiff] with t hzt hBt hdt
    have hdt' : deriv (H t) (w t) ≠ 0 := by rw [HCB_eq] at hBt; exact hBt
    have hv := zero_velocity hdt.hasDerivAt hzt hdt'
    exact ⟨hzt.self_of_nhds, hdt', hv ▸ hdt.hasDerivAt⟩
  · have := cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂
    filter_upwards [this] with p hp
    rw [← hp, ← HC_eq, h0]

/-- The height `Im w` of a simple zero moves with velocity `Im(H''/H')`. -/
theorem exists_zero_curve_im {t₀ : ℝ} {w₀ : ℂ} (hz : H t₀ w₀ = 0) (hd : deriv (H t₀) w₀ ≠ 0) :
    ∃ w : ℝ → ℂ, w t₀ = w₀ ∧
      HasDerivAt (fun t => (w t).im) (deriv (deriv (H t₀)) w₀ / deriv (H t₀) w₀).im t₀ ∧
      (∀ᶠ t in 𝓝 t₀, H t (w t) = 0) ∧
      (∀ᶠ p in 𝓝 (t₀, w₀), H p.1 p.2 = 0 ↔ w p.1 = p.2) := by
  obtain ⟨w, hw0, -, hev, huniq⟩ := exists_zero_curve hz hd
  have hd0 := hev.self_of_nhds
  rw [hw0] at hd0
  refine ⟨w, hw0, ?_, hev.mono fun t ht => ht.1, huniq⟩
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hd0.2.2
  exact this

/-! ### D1's branch hypothesis from simple top zeros -/

/-- **`TopZeroKernel i`** (named Prop, NOT proved): at each row point `x` with `1/25 < M x ≤ q_i`, finitely many
simple zeros `w₀_j` of `H_x` carry the top (`Im w₀_j > 0`, `(Im w₀_j)² = M x`); for every `ε > 0` the top of `H_s`,
`s` just right of `x`, is attained by a zero within `ε` of one of them; and at each `w₀_j`, HB's velocity law
`Im(H_x''/H_x')(w₀_j) = −1/h − 2S'` holds for a zero family obeying the row bounds `S ≥ C_i`, `∂_pS ≤ G_i`. -/
def TopZeroKernel (i : ℕ) : Prop :=
  ∀ x ∈ Ico (tRow i) (tRow (i + 1)), 1 / 25 < topHeight x → topHeight x ≤ qRow i →
    ∃ (n : ℕ) (w₀ : Fin n → ℂ),
      (∀ j, H x (w₀ j) = 0) ∧ (∀ j, deriv (H x) (w₀ j) ≠ 0) ∧
      (∀ j, 0 < (w₀ j).im) ∧ (∀ j, (w₀ j).im ^ 2 = topHeight x) ∧
      (∀ ε > 0, ∀ᶠ s in 𝓝[>] x, ∃ z, H s z = 0 ∧ topHeight s ≤ z.im ^ 2 ∧ ∃ j, ‖z - w₀ j‖ < ε) ∧
      ∀ j, ∃ (ι : Type) (_ : DecidableEq ι) (c d v : ι → ℝ) (k₀ : ι),
        (∀ k, 0 ≤ c k) ∧ c k₀ = 1 ∧ d k₀ = 0 ∧ v k₀ = (w₀ j).im ∧
        (∀ k, 0 ≤ v k ∧ v k ≤ (w₀ j).im) ∧ (∀ k, k ≠ k₀ → (d k, v k) ≠ (0, (w₀ j).im)) ∧
        Summable (fun k => c k * pairKernel (w₀ j).im (d k) (v k)) ∧
        Summable (fun k => c k * pairKernel p (d k) (v k)) ∧
        Summable (fun k => c k * pairKernelDeriv p (d k) (v k)) ∧
        CRow i ≤ ∑' k, c k * pairKernel p (d k) (v k) ∧
        ∑' k, c k * pairKernelDeriv p (d k) (v k) ≤ GRow i ∧
        (deriv (deriv (H x)) (w₀ j) / deriv (H x) (w₀ j)).im = -1 / (w₀ j).im -
          2 * ∑' k, (if k = k₀ then 0 else c k * pairKernel (w₀ j).im (d k) (v k))

/-- **D2.** Simple top zeros (with attainment and HB's velocity law) give D1's branch hypothesis: the branches are
the implicit-function zero curves of `H_s` through the top zeros. -/
theorem topBranchKernel_of_topZeroKernel {i : ℕ} (hz : TopZeroKernel i) : TopBranchKernel i := by
  intro x hx hlo hhi
  obtain ⟨n, w₀, hzero, hsimp, hpos, hsq, hatt, hker⟩ := hz x hx hlo hhi
  have hcur := fun j => exists_zero_curve_im (hzero j) (hsimp j)
  choose w hw0 hder _ huniq using hcur
  -- one radius `r` inside every uniqueness neighbourhood
  have hball : ∀ j, ∀ᶠ r in 𝓝[>] (0 : ℝ), Metric.ball (x, w₀ j) r ⊆ {q | H q.1 q.2 = 0 ↔ w j q.1 = q.2} := by
    intro j
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.mp (huniq j)
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact (Metric.ball_subset_ball hr.2.le).trans hsub
  obtain ⟨r, hr, hrpos⟩ := ((Filter.eventually_all.mpr hball).and self_mem_nhdsWithin).exists
  refine ⟨n, w, fun j => (deriv (deriv (H x)) (w₀ j) / deriv (H x) (w₀ j)).im,
    fun j => by rw [hw0]; exact hpos j, fun j => by rw [hw0]; exact hsq j,
    fun j => (hder j).hasDerivWithinAt, ?_, fun j => ?_⟩
  · have hnear : ∀ᶠ s in 𝓝[>] x, dist s x < r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds x hrpos)
    filter_upwards [hatt r hrpos, hnear] with s ⟨z, hzs, htop, j, hzj⟩ hs
    refine ⟨j, ?_⟩
    have hmem : (s, z) ∈ Metric.ball (x, w₀ j) r := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm z]
      exact max_lt hs hzj
    have := (hr j hmem).mp hzs
    rw [this]; exact htop
  · obtain ⟨ι, hι, c, d, v, k₀, hc, hc₀, hd₀, hv₀, hv, hne, sKh, sKp, sdKp, hS, hdS, hvel⟩ := hker j
    rw [hw0]
    exact ⟨ι, hι, c, d, v, k₀, hc, hc₀, hd₀, hv₀, hv, hne, sKh, sKp, sdKp, hS, hdS, hvel⟩

/-- `TopHeightDynamics` from the 24 top-zero hypotheses. -/
theorem topHeightDynamics_of_topZeroKernel (hz : ∀ i < 24, TopZeroKernel i) : TopHeightDynamics :=
  topHeightDynamics_of_topBranchKernel fun i hi => topBranchKernel_of_topZeroKernel (hz i hi)

/-- **D2 bound.** For `1/2 ≤ b ≤ 7/8`, `ZetaZeroFreeRight b` and the 24 Props `TopZeroKernel i` give
`Λ ≤ 13963/100000`. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_topZeros {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : ZetaZeroFreeRight b) (hz : ∀ i < 24, TopZeroKernel i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_branches hb1 hb2 hb fun i hi => topBranchKernel_of_topZeroKernel (hz i hi)

/-- The `b = 7/8` instance (`OAIQuasiRH`). -/
theorem deBruijnNewmanConstant_le_heatFlow_of_topZeros_oai (hq : OAIQuasiRH) (hz : ∀ i < 24, TopZeroKernel i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_branches_oai hq fun i hi => topBranchKernel_of_topZeroKernel (hz i hi)

/-- The Liu instance (`LiuHalfPlane`; Liu arXiv:2610.12234, not yet refereed). -/
theorem deBruijnNewmanConstant_le_heatFlow_of_topZeros_liu (hq : LiuHalfPlane) (hz : ∀ i < 24, TopZeroKernel i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_branches_liu hq fun i hi => topBranchKernel_of_topZeroKernel (hz i hi)

end DbnConverse.HeatFlow.ZeroMotion
