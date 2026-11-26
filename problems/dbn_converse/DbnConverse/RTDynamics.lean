import DeBruijnNewman.Heat

/-!
# Rodgers–Tao, Theorem 3.1 (local part): simple zeros of `H_t` move by `ẋ = H_t''/H_t'`

B. Rodgers and T. Tao, "The de Bruijn–Newman constant is non-negative", Forum Math. Pi 8 (2020) e6
(arXiv:1801.05914), Theorem `dynam`, citing Csordas–Smith–Varga (1994) Lemmas 2.1 and 2.4.

On the real axis `H_t(x) = ∫_0^∞ e^{tu²}Φ(u)cos(xu) du` is a real `C¹` function of `(t, x)`
(`contDiff_Hr`). With the backward heat equation `∂_t H_t = −∂_x² H_t` (`hasDerivAt_H_time`) this
gives, for a simple real zero:

* any differentiable path of real zeros `ξ` moves with velocity `ξ'(t) = H_t''(ξ t)/H_t'(ξ t)`
  (`zero_velocity`);
* a simple real zero `x₀` of `H_{t₀}` lies on such a path, defined near `t₀` by the implicit function
  theorem, along which the zeros stay simple (`exists_zero_path`).

What Theorem `dynam` adds, and is NOT proved here: that for `Λ < t` every zero is real and simple
(Csordas–Smith–Varga), so the paths exist globally on `(Λ, 0]`, and that
`H_t''/H_t'(x_k) = 2 ∑'_{j ≠ k} 1/(x_k − x_j)` (Hadamard product of `H_t`). The finite analogue of
the second statement is `prod_root_deriv` (RTIdentities.lean).
-/

open Real MeasureTheory Set Filter Topology

namespace DbnConverse.RodgersTao

open DeBruijnNewman

/-- The real integrand `e^{tu²}Φ(u)cos(xu)` at `p = (t, x)`. -/
noncomputable def gI (p : ℝ × ℝ) (u : ℝ) : ℝ := Real.exp (p.1 * u ^ 2) * Φ u * Real.cos (p.2 * u)

/-- Its `t`-derivative `u² e^{tu²}Φ(u)cos(xu)`. -/
noncomputable def gA (p : ℝ × ℝ) (u : ℝ) : ℝ := u ^ 2 * gI p u

/-- Its `x`-derivative `−u e^{tu²}Φ(u)sin(xu)`. -/
noncomputable def gB (p : ℝ × ℝ) (u : ℝ) : ℝ := -(u * (Real.exp (p.1 * u ^ 2) * Φ u * Real.sin (p.2 * u)))

/-- `H_t(x)` on the real axis, as a real function of `p = (t, x)`. -/
noncomputable def Hr (p : ℝ × ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), gI p u

/-- `∂_t H_t(x)`. -/
noncomputable def HA (p : ℝ × ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), gA p u

/-- `∂_x H_t(x)`. -/
noncomputable def HB (p : ℝ × ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), gB p u

lemma continuous_gI (u : ℝ) : Continuous fun p : ℝ × ℝ => gI p u := by
  unfold gI; fun_prop

lemma continuous_gA (u : ℝ) : Continuous fun p : ℝ × ℝ => gA p u := by
  unfold gA gI; fun_prop

lemma continuous_gB (u : ℝ) : Continuous fun p : ℝ × ℝ => gB p u := by
  unfold gB; fun_prop

lemma continuous_gI' (p : ℝ × ℝ) : Continuous (gI p) := by
  have := continuous_Φ; unfold gI; fun_prop

lemma continuous_gA' (p : ℝ × ℝ) : Continuous (gA p) := by
  have := continuous_Φ; unfold gA gI; fun_prop

lemma continuous_gB' (p : ℝ × ℝ) : Continuous (gB p) := by
  have := continuous_Φ; unfold gB; fun_prop

/-- One Gaussian majorant for `gI`, `gA`, `gB` while `t ≤ T`. -/
noncomputable def bnd (T : ℝ) (u : ℝ) : ℝ :=
  480 * Real.exp (((T + 1) + 2) ^ 2 / 64 + 0 ^ 2 / 4) * Real.exp (-1 * u ^ 2)

lemma integrable_bnd (T : ℝ) : Integrable (bnd T) := integrable_gauss _

lemma core_le {T : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ T) (u : ℝ) :
    Real.exp (u ^ 2) * (Real.exp (p.1 * u ^ 2) * |Φ u|) ≤ bnd T u := by
  have hm := master_bound (T + 1) 0 u
  simp only [zero_mul, Real.exp_zero, mul_one] at hm
  calc Real.exp (u ^ 2) * (Real.exp (p.1 * u ^ 2) * |Φ u|)
      ≤ Real.exp (u ^ 2) * (Real.exp (T * u ^ 2) * |Φ u|) := by
        gcongr
    _ = Real.exp ((T + 1) * u ^ 2) * |Φ u| := by
        rw [show (T + 1) * u ^ 2 = u ^ 2 + T * u ^ 2 by ring, Real.exp_add]; ring
    _ ≤ bnd T u := by unfold bnd; simpa using hm

lemma sq_le_exp (u : ℝ) : u ^ 2 ≤ Real.exp (u ^ 2) := by
  have := Real.add_one_le_exp (u ^ 2); linarith

lemma abs_le_exp (u : ℝ) : |u| ≤ Real.exp (u ^ 2) := by
  have := Real.add_one_le_exp (u ^ 2)
  have : |u| ≤ u ^ 2 + 1 := by
    rcases le_or_gt |u| 1 with h | h
    · nlinarith [sq_nonneg u, abs_nonneg u]
    · nlinarith [sq_abs u, abs_nonneg u]
  linarith

lemma abs_gI_le {T : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ T) (u : ℝ) : |gI p u| ≤ bnd T u := by
  refine le_trans ?_ (core_le hp u)
  unfold gI
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.abs_cos_le_one (p.2 * u)
  have h2 : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (sq_nonneg u)
  have h3 : 0 ≤ Real.exp (p.1 * u ^ 2) * |Φ u| := by positivity
  nlinarith

lemma abs_gA_le {T : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ T) (u : ℝ) : |gA p u| ≤ bnd T u := by
  refine le_trans ?_ (core_le hp u)
  unfold gA gI
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg u)]
  have h1 := Real.abs_cos_le_one (p.2 * u)
  have h2 := sq_le_exp u
  have h3 : 0 ≤ Real.exp (p.1 * u ^ 2) * |Φ u| := by positivity
  calc u ^ 2 * (Real.exp (p.1 * u ^ 2) * |Φ u| * |Real.cos (p.2 * u)|)
      ≤ Real.exp (u ^ 2) * (Real.exp (p.1 * u ^ 2) * |Φ u| * 1) := by
        gcongr
    _ = _ := by ring

lemma abs_gB_le {T : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ T) (u : ℝ) : |gB p u| ≤ bnd T u := by
  refine le_trans ?_ (core_le hp u)
  unfold gB
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.abs_sin_le_one (p.2 * u)
  have h2 := abs_le_exp u
  have h3 : 0 ≤ Real.exp (p.1 * u ^ 2) * |Φ u| := by positivity
  calc |u| * (Real.exp (p.1 * u ^ 2) * |Φ u| * |Real.sin (p.2 * u)|)
      ≤ Real.exp (u ^ 2) * (Real.exp (p.1 * u ^ 2) * |Φ u| * 1) := by
        gcongr
    _ = _ := by ring

lemma integrable_gI (p : ℝ × ℝ) : Integrable (gI p) (volume.restrict (Ioi 0)) :=
  ((integrable_bnd p.1).mono' (continuous_gI' p).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_gI_le le_rfl u)).restrict

lemma integrable_gA (p : ℝ × ℝ) : Integrable (gA p) (volume.restrict (Ioi 0)) :=
  ((integrable_bnd p.1).mono' (continuous_gA' p).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_gA_le le_rfl u)).restrict

lemma integrable_gB (p : ℝ × ℝ) : Integrable (gB p) (volume.restrict (Ioi 0)) :=
  ((integrable_bnd p.1).mono' (continuous_gB' p).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_gB_le le_rfl u)).restrict

lemma fst_le_of_mem_ball {p₀ p : ℝ × ℝ} (hp : p ∈ Metric.ball p₀ 1) : p.1 ≤ p₀.1 + 1 := by
  rw [Metric.mem_ball, Prod.dist_eq] at hp
  have := (le_max_left _ _).trans_lt hp
  rw [Real.dist_eq, abs_lt] at this
  linarith

/-- The derivative of the integrand in `p`. -/
lemma hasFDerivAt_gI (u : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => gI q u)
      (gA p u • ContinuousLinearMap.fst ℝ ℝ ℝ + gB p u • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.exp (q.1 * u ^ 2))
      (Real.exp (p.1 * u ^ 2) • (u ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have := (hasFDerivAt_fst (p := p) (𝕜 := ℝ)).smul_const (u ^ 2)
    have h := (((hasFDerivAt_fst (p := p) (𝕜 := ℝ)).mul_const (u ^ 2))).exp
    convert h using 2
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => Real.cos (q.2 * u))
      (-Real.sin (p.2 * u) • (u • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h := (((hasFDerivAt_snd (p := p) (𝕜 := ℝ)).mul_const u)).cos
    convert h using 2
  have h3 := (h1.mul_const (Φ u)).mul h2
  unfold gI gA gB
  convert h3 using 1
  ext v <;> simp [gI] <;> ring

/-- `H_t(x)` is differentiable in `(t, x)` with partials `HA`, `HB`. -/
theorem hasFDerivAt_Hr (p : ℝ × ℝ) :
    HasFDerivAt Hr (HA p • ContinuousLinearMap.fst ℝ ℝ ℝ + HB p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun q u => gI q u)
    (F' := fun q u => gA q u • ContinuousLinearMap.fst ℝ ℝ ℝ + gB q u • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (bound := fun u => 2 * bnd (p.1 + 1) u) (x₀ := p)
    (Metric.ball_mem_nhds p one_pos)
    (Eventually.of_forall fun q => (continuous_gI' q).aestronglyMeasurable)
    (integrable_gI p)
    (by
      have := continuous_gA' p; have := continuous_gB' p
      exact (by fun_prop : Continuous fun u => gA p u • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gB p u • ContinuousLinearMap.snd ℝ ℝ ℝ).aestronglyMeasurable)
    (ae_of_all _ fun u q hq => by
      have hq1 := fst_le_of_mem_ball hq
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have ha := abs_gA_le hq1 u
      have hb := abs_gB_le hq1 u
      have hf := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
      have hs := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have := abs_nonneg (gA q u); have := abs_nonneg (gB q u)
      nlinarith [norm_nonneg (ContinuousLinearMap.fst ℝ ℝ ℝ),
        norm_nonneg (ContinuousLinearMap.snd ℝ ℝ ℝ)])
    ((integrable_bnd _).const_mul 2).restrict
    (ae_of_all _ fun u q _ => hasFDerivAt_gI u q)
  refine key.congr_fderiv ?_
  rw [integral_add, integral_smul_const, integral_smul_const]
  · rfl
  · exact (integrable_gA p).smul_const _
  · exact (integrable_gB p).smul_const _

lemma continuous_HA : Continuous HA := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine continuousAt_of_dominated (bound := bnd (p.1 + 1))
    (Eventually.of_forall fun q => (continuous_gA' q).aestronglyMeasurable.restrict) ?_
    (integrable_bnd _).restrict (ae_of_all _ fun u => (continuous_gA u).continuousAt)
  filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq
  exact ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_gA_le (fst_le_of_mem_ball hq) u

lemma continuous_HB : Continuous HB := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine continuousAt_of_dominated (bound := bnd (p.1 + 1))
    (Eventually.of_forall fun q => (continuous_gB' q).aestronglyMeasurable.restrict) ?_
    (integrable_bnd _).restrict (ae_of_all _ fun u => (continuous_gB u).continuousAt)
  filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq
  exact ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_gB_le (fst_le_of_mem_ball hq) u

/-- **`H_t(x)` is `C¹` in `(t, x) ∈ ℝ²`.** -/
theorem contDiff_Hr : ContDiff ℝ 1 Hr := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun p => HA p • ContinuousLinearMap.fst ℝ ℝ ℝ + HB p • ContinuousLinearMap.snd ℝ ℝ ℝ,
    ?_, hasFDerivAt_Hr⟩
  exact (continuous_HA.smul continuous_const).add (continuous_HB.smul continuous_const)

/-! ### The link with the complex `H_t` -/

lemma ofReal_wt_cos (t x u : ℝ) :
    wt t u * (Complex.cos ((x : ℂ) * u) * (u : ℂ) ^ 0) = ((gI (t, x) u : ℝ) : ℂ) := by
  unfold wt gI; push_cast; ring

/-- `H_t(x) = Hr (t, x)` for real `x`. -/
theorem H_ofReal (t x : ℝ) : H t x = Hr (t, x) := by
  rw [H_eq_family, Hr, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun u => ofReal_wt_cos t x u)

/-- `H_t'(x) = HB (t, x)` for real `x`. -/
theorem deriv_H_ofReal (t x : ℝ) : deriv (H t) x = HB (t, x) := by
  rw [(hasDerivAt_H t x).deriv, HB, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  unfold wt gB; push_cast; ring

/-- `−H_t''(x) = HA (t, x)` for real `x` (the heat equation `∂_t H_t = −∂_x² H_t`). -/
theorem deriv_deriv_H_ofReal (t x : ℝ) : -deriv (deriv (H t)) x = HA (t, x) := by
  rw [deriv_deriv_H, HA, ← integral_complex_ofReal, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  unfold wt gA gI; push_cast; ring

/-! ### Zero dynamics -/

/-- **Velocity of a zero.** If `ξ` is differentiable at `t`, `H_s(ξ s) = 0` for all `s` near `t`,
and the zero `ξ t` of `H_t` is simple, then `ξ'(t) = H_t''(ξ t) / H_t'(ξ t)`
(Csordas–Smith–Varga Lemma 2.4; Rodgers–Tao (3.1) before the Hadamard-product step). -/
theorem zero_velocity {ξ : ℝ → ℝ} {t ξ' : ℝ} (hξ : HasDerivAt ξ ξ' t)
    (hz : ∀ᶠ s in 𝓝 t, H s (ξ s) = 0) (hd : deriv (H t) (ξ t) ≠ 0) :
    (ξ' : ℂ) = deriv (deriv (H t)) (ξ t) / deriv (H t) (ξ t) := by
  have hpath : HasDerivAt (fun s => (s, ξ s)) ((1 : ℝ), ξ') t := (hasDerivAt_id t).prodMk hξ
  have hc := (hasFDerivAt_Hr (t, ξ t)).comp_hasDerivAt t hpath
  have h0 : HasDerivAt (fun s => Hr (s, ξ s)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hz] with s hs
    have := H_ofReal s (ξ s)
    rw [hs] at this
    exact_mod_cast this.symm
  have hu := hc.unique h0
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at hu
  rw [deriv_H_ofReal] at hd ⊢
  rw [← neg_neg (deriv (deriv (H t)) _), deriv_deriv_H_ofReal]
  have hB : HB (t, ξ t) ≠ 0 := by exact_mod_cast hd
  field_simp
  have : (ξ' : ℝ) * HB (t, ξ t) = -HA (t, ξ t) := by linarith
  exact_mod_cast this

/-- **A simple real zero moves along a `C¹` path of simple zeros.** If `x₀` is a real zero of
`H_{t₀}` with `H_{t₀}'(x₀) ≠ 0`, there is `ξ`, `C¹` at `t₀`, with `ξ t₀ = x₀`, and for all `t` near `t₀`:
`H_t(ξ t) = 0`, `H_t'(ξ t) ≠ 0`, and `ξ'(t) = H_t''(ξ t)/H_t'(ξ t)`. Every real zero of `H_t` near
`(t₀, x₀)` is on the path. -/
theorem exists_zero_path {t₀ x₀ : ℝ} (hz : H t₀ x₀ = 0) (hd : deriv (H t₀) x₀ ≠ 0) :
    ∃ ξ : ℝ → ℝ, ξ t₀ = x₀ ∧ ContDiffAt ℝ 1 ξ t₀ ∧
      (∀ᶠ t in 𝓝 t₀, H t (ξ t) = 0 ∧ deriv (H t) (ξ t) ≠ 0 ∧
        HasDerivAt ξ (deriv ξ t) t ∧
        ((deriv ξ t : ℝ) : ℂ) = deriv (deriv (H t)) (ξ t) / deriv (H t) (ξ t)) ∧
      (∀ᶠ p in 𝓝 (t₀, x₀), H p.1 p.2 = 0 ↔ ξ p.1 = p.2) := by
  have cdf : ContDiffAt ℝ 1 Hr (t₀, x₀) := contDiff_Hr.contDiffAt
  have hB : HB (t₀, x₀) ≠ 0 := by rw [deriv_H_ofReal] at hd; exact_mod_cast hd
  have hfd : fderiv ℝ Hr (t₀, x₀) =
      HA (t₀, x₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + HB (t₀, x₀) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (hasFDerivAt_Hr _).fderiv
  have if₂ : (fderiv ℝ Hr (t₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hB), ?_⟩
    ext
    simp [hfd]
  have h0 : Hr (t₀, x₀) = 0 := by
    have := H_ofReal t₀ x₀; rw [hz] at this; exact_mod_cast this.symm
  set ξ := cdf.implicitFunction one_ne_zero if₂
  have hξ0 : ξ t₀ = x₀ := cdf.implicitFunction_apply_self one_ne_zero if₂
  have hξc : ContDiffAt ℝ 1 ξ t₀ := cdf.contDiffAt_implicitFunction one_ne_zero if₂
  have hev : ∀ᶠ t in 𝓝 t₀, Hr (t, ξ t) = 0 := by
    have := cdf.eventually_apply_implicitFunction one_ne_zero if₂
    simpa [h0] using this
  have hevH : ∀ᶠ t in 𝓝 t₀, H t (ξ t) = 0 := hev.mono fun t ht => by
    rw [H_ofReal, ht]; simp
  have hcont : ContinuousAt (fun t => HB (t, ξ t)) t₀ :=
    continuous_HB.continuousAt.comp (continuousAt_id.prodMk hξc.continuousAt)
  have hBev : ∀ᶠ t in 𝓝 t₀, HB (t, ξ t) ≠ 0 :=
    hcont.eventually_ne (by simpa [hξ0] using hB)
  have hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ ξ t :=
    (hξc.eventually (by simp)).mono fun t ht => ht.differentiableAt one_ne_zero
  refine ⟨ξ, hξ0, hξc, ?_, ?_⟩
  · filter_upwards [hevH.eventually_nhds, hBev, hdiff] with t hzt hBt hdt
    have hdt' : deriv (H t) (ξ t) ≠ 0 := by rw [deriv_H_ofReal]; exact_mod_cast hBt
    exact ⟨hzt.self_of_nhds, hdt', hdt.hasDerivAt,
      zero_velocity hdt.hasDerivAt hzt hdt'⟩
  · have := cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂
    filter_upwards [this] with p hp
    rw [H_ofReal, h0] at *
    rw [← hp]
    constructor
    · intro h; exact_mod_cast h
    · intro h; rw [h]; simp

end DbnConverse.RodgersTao
