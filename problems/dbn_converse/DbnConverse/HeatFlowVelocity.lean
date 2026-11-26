/-
**Heat-flow rungs D3b and D3c: the velocity law of a simple zero of `H_t`.**

D3a (`HeatFlowHadamard.lean`) gives `H_t'/H_t(z) = P'(z) + ∑_k (1/(z − z_k) + 1/z_k)` over the zeros `z_k` of `H_t` with
multiplicity, `deg P ≤ 1`. This file turns that into HB's velocity law (arXiv:2610.12803, not refereed;
main.tex:1206-1225) and removes the velocity clause from D2's `TopZeroKernel`.

D3b (Hadamard at a simple zero):
* `deriv_H_zero`, `logDeriv_H_eq_tsum`: evenness gives `H_t'(0) = 0`, so `P' = 0` (evaluate at `z = 0`, where every
  term `1/(0 − z_k) + 1/z_k` vanishes) and `H_t'/H_t = ∑_k (1/(z − z_k) + 1/z_k)` off the zeros.
* `analyticOrderNatAt_eq_one`, `index_unique`: a simple zero carries exactly one index.
* `deriv2_div_deriv_H`: at a simple zero `w`,
  `H_t''(w)/H_t'(w) = 2 (1/w + ∑_{z_k ≠ w} (1/(w − z_k) + 1/z_k))`.
  Proof: `H = (z − w)·D` with `D = dslope H w`, so `H''(w) = 2D'(w)`, `H'(w) = D(w)`, and `D'/D = H'/H − 1/(z − w)`
  on a punctured disc; both sides are continuous at `w` (the right one by the M-test with `∑ ‖z_k‖⁻² < ∞`).

D3c (the two symmetries):
* `analyticOrderAt_conj`, `conjIdx`: `H_t(z̄) = conj H_t(z)`, so `z ↦ z̄` preserves multiplicities and lifts to a
  permutation of the zero index with `val (conjIdx k) = conj (val k)`.
* `im_deriv2_div_deriv_H`: if moreover `h = Im w > 0` and every zero has `|Im z_k| ≤ h`, then
  `Im(H''/H')(w) = −1/h − 2 S'`, with `S'` HB's kernel sum `∑ c_k K_h(d_k, v_k)` over the canonical family
  (`famC`, `famD`, `famV` on `Option (zero index)`: `none` is the own pair `w, w̄` with `c = 1, d = 0, v = h`; every
  other zero `z_k ∉ {w, w̄}` gets `c = 1/2, d = Re w − Re z_k, v = |Im z_k|`, so a conjugate pair sums to `K_h(d, v)`
  and a real zero to `K_h(d, 0)/2`). The compensators `Im(1/z_k)` cancel by reflection and are absolutely summable
  because `|Im z_k| ≤ h`; `w̄` contributes `−1/(2h)`.
* `TopZeroKernel' i` (named Prop, NOT proved): D2's `TopZeroKernel i` with the velocity clause and the zero family
  removed. What is left: simple top zeros, compact attainment, and the D4 row bounds `S ≥ C_i`, `∂_pS ≤ G_i` (with
  their summability) over THE canonical zero family of `H_x`, no longer an existential one.
* `topZeroKernel_of_topZeroKernel'`, `deBruijnNewmanConstant_le_heatFlow_of_rowBounds` (+ `_oai`, `_liu`).

NOT A RECORD and not unconditional (Platt–Trudgian 2021: `Λ ≤ 0.2`).
-/
import DbnConverse.HeatFlowHadamard

open Real Set Filter Topology DeBruijnNewman Complex.Hadamard

noncomputable section

namespace DbnConverse.HeatFlow.Velocity

open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow.Comparison
  DbnConverse.HeatFlow.Lambda DbnConverse.HeatFlow.Danskin DbnConverse.HeatFlow.ZeroMotion
  DbnConverse.HeatFlow.Hadamard

/-- The zeros of `H_t` with multiplicity (PNT+'s divisor index, all nonzero since `H_t(0) ≠ 0`). -/
abbrev ZIdx (t : ℝ) : Type := divisorZeroIndex₀ (H t) (Set.univ : Set ℂ)

/-- The zero carried by an index. -/
abbrev zv {t : ℝ} (k : ZIdx t) : ℂ := divisorZeroIndex₀_val k

/-- The genus-one summand `1/(z − a) + 1/a`. -/
def gterm (z a : ℂ) : ℂ := 1 / (z - a) + 1 / a

/-! ### D3b: `P' = 0` and the velocity at a simple zero -/

lemma H_zv (t : ℝ) (k : ZIdx t) : H t (zv k) = 0 := by
  by_contra h
  exact ne_val_of_ne_zero h k rfl

lemma zv_ne_zero {t : ℝ} (k : ZIdx t) : zv k ≠ 0 := divisorZeroIndex₀_val_ne_zero k

/-- Evenness: `H_t'(0) = 0`. -/
lemma deriv_H_zero (t : ℝ) : deriv (H t) 0 = 0 := by
  have h := deriv_comp_neg (f := H t) (x := 0)
  have he : (fun x => H t (-x)) = H t := funext fun x => H_neg t x
  rw [he, neg_zero] at h
  linear_combination h / 2

/-- **`P' = 0`.** Off the zeros, `H_t'/H_t(z) = ∑_k (1/(z − z_k) + 1/z_k)`. -/
theorem logDeriv_H_eq_tsum (t : ℝ) {z : ℂ} (hz : H t z ≠ 0) :
    deriv (H t) z / H t z = ∑' k : ZIdx t, gterm z (zv k) := by
  obtain ⟨P, hdeg, hP⟩ := logDeriv_H_eq t
  have hnat : P.derivative.natDegree = 0 := by
    have h1 : P.natDegree ≤ 1 := Polynomial.natDegree_le_of_degree_le hdeg
    have := Polynomial.natDegree_derivative_le P
    omega
  have hconst : ∀ y, P.derivative.eval y = P.derivative.eval 0 := by
    intro y
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnat]
    simp
  have h0 := hP 0 (H_zero_ne_zero t)
  have hterm : ∀ k : ZIdx t, (1 / (0 - zv k) + 1 / zv k) = 0 := by
    intro k; rw [zero_sub, one_div, one_div, inv_neg, neg_add_cancel]
  simp only [hterm, tsum_zero, add_zero, deriv_H_zero, zero_div] at h0
  rw [hP z hz, hconst z, ← h0, zero_add]
  rfl

/-- A simple zero has order one. -/
lemma analyticOrderNatAt_eq_one {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) :
    analyticOrderNatAt (H t) w = 1 := by
  have ha : AnalyticAt ℂ (H t) w := (differentiable_H t).analyticAt w
  have hD : Differentiable ℂ (dslope (H t) w) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr (differentiable_H t).differentiableOn)
  have h1 : analyticOrderAt (H t) w = (1 : ℕ) := by
    rw [ha.analyticOrderAt_eq_natCast]
    refine ⟨dslope (H t) w, hD.analyticAt w, by rw [dslope_same]; exact hd, Eventually.of_forall fun z => ?_⟩
    have := sub_smul_dslope (H t) w z
    rw [hz, sub_zero] at this
    rw [pow_one, this]
  simp [analyticOrderNatAt, h1]

lemma divisor_eq_one {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) :
    MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) w = 1 := by
  rw [divisor_univ_eq_analyticOrderNatAt_int (differentiable_H t), analyticOrderNatAt_eq_one hz hd]
  rfl

/-- At a point of divisor one, the zero index has exactly one element over it. -/
lemma index_unique_of_divisor {t : ℝ} {w : ℂ} (h1 : MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) w = 1)
    {p q : ZIdx t} (hp : zv p = w) (hq : zv q = w) : p = q := by
  obtain ⟨⟨z1, i1⟩, h1'⟩ := p
  obtain ⟨⟨z2, i2⟩, h2'⟩ := q
  simp only [zv, divisorZeroIndex₀_val] at hp hq
  subst hp hq
  have e : i1 = i2 := by
    have a := i1.2; have b := i2.2
    have hN : (MeromorphicOn.divisor (H t) Set.univ z2).toNat = 1 := by rw [h1]; rfl
    exact Fin.ext (by omega)
  subst e
  rfl

/-- The index over a point of divisor one. -/
def ownIdx {t : ℝ} {w : ℂ} (h1 : MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) w = 1) (hw : w ≠ 0) : ZIdx t :=
  ⟨⟨w, ⟨0, by rw [h1]; norm_num⟩⟩, hw⟩

lemma zv_ownIdx {t : ℝ} {w : ℂ} (h1 : MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) w = 1) (hw : w ≠ 0) :
    zv (ownIdx h1 hw) = w := rfl

lemma ne_zero_of_H_zero {t : ℝ} {w : ℂ} (hz : H t w = 0) : w ≠ 0 := by
  rintro rfl; exact H_zero_ne_zero t hz

/-- `1/(z − a) + 1/a = z/(a(z − a))`, so `‖·‖ = ‖z‖/(‖a‖‖z − a‖)`. -/
lemma norm_gterm {z a : ℂ} (ha : a ≠ 0) (hza : z - a ≠ 0) : ‖gterm z a‖ = ‖z‖ / (‖a‖ * ‖z - a‖) := by
  have : gterm z a = z / (a * (z - a)) := by unfold gterm; field_simp; ring
  rw [this, norm_div, norm_mul]

/-- **M-test bound.** If `‖z‖ ≤ R` and `r ≤ ‖z − a‖` (`r > 0`), then `‖gterm z a‖ ≤ R(R+r)/r · ‖a‖⁻²`. -/
lemma norm_gterm_le {z a : ℂ} {R r : ℝ} (ha : a ≠ 0) (hr : 0 < r) (hR : ‖z‖ ≤ R) (hza : r ≤ ‖z - a‖) :
    ‖gterm z a‖ ≤ R * (R + r) / r * ‖a‖⁻¹ ^ 2 := by
  have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hD : 0 < ‖z - a‖ := lt_of_lt_of_le hr hza
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hR0 : 0 ≤ R := hz0.trans hR
  -- `‖a‖ ≤ ‖z‖ + ‖z − a‖ ≤ R + ‖z − a‖ ≤ ((R + r)/r) ‖z − a‖`
  have htri : ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have := norm_sub_le z (z - a); simp only [sub_sub_cancel] at this; linarith
  have hkey : r * ‖a‖ ≤ (R + r) * ‖z - a‖ := by nlinarith
  rw [norm_gterm ha (norm_pos_iff.mp hD), div_le_iff₀ (by positivity)]
  have e : R * (R + r) / r * ‖a‖⁻¹ ^ 2 * (‖a‖ * ‖z - a‖) = R * ((R + r) * ‖z - a‖) / (r * ‖a‖) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  calc ‖z‖ * (r * ‖a‖) ≤ R * (r * ‖a‖) := by gcongr
    _ ≤ R * ((R + r) * ‖z - a‖) := by gcongr

/-- The punctured-disc data at a simple zero: a radius `ε` such that every other zero is at distance `≥ ε`. -/
lemma exists_isolating_radius {t : ℝ} {w : ℂ} (_hz : H t w = 0) (hd : deriv (H t) w ≠ 0) :
    ∃ ε > 0, ∀ y : ℂ, dist y w < ε → y ≠ w → H t y ≠ 0 := by
  have ha : AnalyticAt ℂ (H t) w := (differentiable_H t).analyticAt w
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso; apply hd
    have h' : H t =ᶠ[𝓝 w] fun _ => (0 : ℂ) := h
    have : deriv (H t) w = deriv (fun _ => (0 : ℂ)) w := h'.deriv_eq
    simpa using this
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    exact ⟨ε, hε, fun y hy hyw => hball hy hyw⟩

/-- The off-diagonal family `k ↦ [z_k ≠ w] gterm z z_k`. -/
def offTerm {t : ℝ} (w z : ℂ) (k : ZIdx t) : ℂ := if zv k = w then 0 else gterm z (zv k)

/-- Uniform summability of the off-diagonal family on a disc around a simple zero. -/
lemma offTerm_bound {t : ℝ} {w : ℂ} {ε : ℝ} (hε : 0 < ε) (hiso : ∀ y : ℂ, dist y w < ε → y ≠ w → H t y ≠ 0)
    (k : ZIdx t) {z : ℂ} (hzw : dist z w < ε / 2) :
    ‖offTerm (t := t) w z k‖ ≤ (‖w‖ + ε / 2) * ((‖w‖ + ε / 2) + ε / 2) / (ε / 2) * ‖zv k‖⁻¹ ^ 2 := by
  unfold offTerm
  split_ifs with hk
  · rw [norm_zero]; positivity
  · have hfar : ε ≤ dist (zv k) w := by
      by_contra hlt
      exact hiso (zv k) (lt_of_not_ge hlt) hk (H_zv t k)
    refine norm_gterm_le (zv_ne_zero k) (by linarith) ?_ ?_
    · have := norm_le_norm_add_norm_sub' z w
      rw [dist_eq_norm] at hzw
      linarith [norm_sub_rev z w]
    · rw [dist_eq_norm] at hfar hzw
      have := norm_sub_le_norm_sub_add_norm_sub (zv k) z w
      rw [norm_sub_rev (zv k) z] at this
      linarith

lemma summable_offTerm {t : ℝ} {w : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hiso : ∀ y : ℂ, dist y w < ε → y ≠ w → H t y ≠ 0) {z : ℂ} (hzw : dist z w < ε / 2) :
    Summable (offTerm (t := t) w z) :=
  Summable.of_norm_bounded ((summable_inv_sq_zeros t).mul_left _) fun k => offTerm_bound hε hiso k hzw

/-- **D3b. Velocity at a simple zero.** `H_t''(w)/H_t'(w) = 2 (1/w + ∑_{z_k ≠ w} (1/(w − z_k) + 1/z_k))`. -/
theorem deriv2_div_deriv_H {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) :
    deriv (deriv (H t)) w / deriv (H t) w = 2 * (1 / w + ∑' k : ZIdx t, offTerm w w k) := by
  have hw0 := ne_zero_of_H_zero hz
  have hdiv := divisor_eq_one hz hd
  set own := ownIdx hdiv hw0
  set D := dslope (H t) w with hDdef
  have hD : Differentiable ℂ D :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr (differentiable_H t).differentiableOn)
  have hHD : ∀ z, H t z = (z - w) * D z := by
    intro z
    have := sub_smul_dslope (H t) w z
    rw [hz, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hHfun : H t = fun z => (z - w) * D z := funext hHD
  have hD' : ∀ z, HasDerivAt (deriv D) (deriv (deriv D) z) z := fun z =>
    ((hD.analyticAt z).deriv).differentiableAt.hasDerivAt
  have hderH : ∀ z, deriv (H t) z = D z + (z - w) * deriv D z := by
    intro z
    have h1 : HasDerivAt (fun z => (z - w) * D z) (1 * D z + (z - w) * deriv D z) z :=
      ((hasDerivAt_id' z).sub_const w).mul (hD z).hasDerivAt
    rw [hHfun, h1.deriv]; ring
  have hderHfun : deriv (H t) = fun z => D z + (z - w) * deriv D z := funext hderH
  have hH1 : deriv (H t) w = D w := by rw [hderH]; ring
  have hH2 : deriv (deriv (H t)) w = 2 * deriv D w := by
    rw [hderHfun]
    have h2 : HasDerivAt (fun z => D z + (z - w) * deriv D z)
        (deriv D w + (1 * deriv D w + (w - w) * deriv (deriv D) w)) w :=
      (hD w).hasDerivAt.add (((hasDerivAt_id' w).sub_const w).mul (hD' w))
    rw [h2.deriv]; ring
  have hDw : D w ≠ 0 := by rw [← hH1]; exact hd
  rw [hH2, hH1, mul_div_assoc]
  congr 1
  -- `D'/D = G` on a punctured disc, both continuous at `w`
  obtain ⟨ε, hε, hiso⟩ := exists_isolating_radius hz hd
  set G : ℂ → ℂ := fun z => 1 / w + ∑' k : ZIdx t, offTerm w z k
  have hDne : ∀ z, dist z w < ε → D z ≠ 0 := by
    intro z hzw
    by_cases hzw' : z = w
    · rw [hzw']; exact hDw
    · intro h0; exact hiso z hzw hzw' (by rw [hHD z, h0, mul_zero])
  have heq : ∀ z, dist z w < ε / 2 → z ≠ w → deriv D z / D z = G z := by
    intro z hzw hne
    have hzw1 : dist z w < ε := by linarith
    have hHz : H t z ≠ 0 := hiso z hzw1 hne
    have hlog := logDeriv_H_eq_tsum t hHz
    have hsub : z - w ≠ 0 := sub_ne_zero.mpr hne
    have hDz := hDne z hzw1
    -- split the sum at the own index
    have hS := summable_offTerm hε hiso hzw
    have hsplit : (fun k : ZIdx t => gterm z (zv k)) =
        fun k => (if zv k = w then gterm z (zv k) else 0) + offTerm w z k := by
      funext k; unfold offTerm; split_ifs <;> simp
    have hfin : Summable (fun k : ZIdx t => if zv k = w then gterm z (zv k) else 0) := by
      apply summable_of_ne_finset_zero (s := {own})
      intro k hk
      rw [Finset.mem_singleton] at hk
      rw [if_neg]
      intro hkw; exact hk (index_unique_of_divisor hdiv hkw (zv_ownIdx hdiv hw0))
    have hown : ∑' k : ZIdx t, (if zv k = w then gterm z (zv k) else 0) = gterm z w := by
      rw [tsum_eq_single own]
      · rw [if_pos (zv_ownIdx hdiv hw0), zv_ownIdx hdiv hw0]
      · intro k hk
        rw [if_neg]
        intro hkw; exact hk (index_unique_of_divisor hdiv hkw (zv_ownIdx hdiv hw0))
    rw [hsplit, hfin.tsum_add hS, hown] at hlog
    rw [hderH z, hHD z] at hlog
    have : (D z + (z - w) * deriv D z) / ((z - w) * D z) = 1 / (z - w) + deriv D z / D z := by
      field_simp
    rw [this] at hlog
    unfold gterm at hlog
    show deriv D z / D z = 1 / w + ∑' k : ZIdx t, offTerm w z k
    linear_combination hlog
  have hcontG : ContinuousAt G w := by
    have hball : Metric.ball w (ε / 2) ∈ 𝓝 w := Metric.ball_mem_nhds w (by linarith)
    refine (continuousAt_const.add ?_)
    refine ContinuousOn.continuousAt ?_ hball
    refine continuousOn_tsum (fun k => ?_) ((summable_inv_sq_zeros t).mul_left _)
      (fun k z hzb => offTerm_bound hε hiso k hzb)
    unfold offTerm
    by_cases hk : zv k = w
    · simp only [hk, if_true]; exact continuousOn_const
    · simp only [hk, if_false]
      unfold gterm
      refine ContinuousOn.add (continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_) continuousOn_const
      intro z hzb hzk
      have hfar : ε ≤ dist (zv k) w := by
        by_contra hlt
        exact hiso (zv k) (lt_of_not_ge hlt) hk (H_zv t k)
      rw [sub_eq_zero] at hzk
      rw [Metric.mem_ball] at hzb
      rw [hzk] at hzb
      linarith
  have hcontF : ContinuousAt (fun z => deriv D z / D z) w :=
    ((hD' w).continuousAt).div (hD w).continuousAt hDw
  have hT1 : Tendsto (fun z => deriv D z / D z) (𝓝[≠] w) (𝓝 (G w)) := by
    refine (hcontG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have hb : ∀ᶠ z in 𝓝[≠] w, dist z w < ε / 2 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds w (by linarith))
    filter_upwards [hb, self_mem_nhdsWithin] with z hzb hzne
    exact (heq z hzb hzne).symm
  have hT2 : Tendsto (fun z => deriv D z / D z) (𝓝[≠] w) (𝓝 (deriv D w / D w)) :=
    hcontF.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hT2 hT1
  rw [this]

/-! ### D3c: conjugation acts on the zero index -/

lemma tendsto_conj (z₀ : ℂ) : Tendsto (starRingEnd ℂ) (𝓝 ((starRingEnd ℂ) z₀)) (𝓝 z₀) := by
  have := Complex.continuous_conj.tendsto ((starRingEnd ℂ) z₀)
  simpa using this

/-- `conj ∘ g ∘ conj` is analytic at `z̄₀` when `g` is analytic at `z₀`. -/
lemma analyticAt_conj_conj {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun z => (starRingEnd ℂ) (g ((starRingEnd ℂ) z))) ((starRingEnd ℂ) z₀) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  filter_upwards [(tendsto_conj z₀).eventually hg] with z hz
  have := hz.hasDerivAt.conj_conj
  simp only [Complex.conj_conj] at this
  exact this.differentiableAt

lemma order_conj_of_natCast {t : ℝ} {z₀ : ℂ} {n : ℕ} (h : analyticOrderAt (H t) z₀ = n) :
    analyticOrderAt (H t) ((starRingEnd ℂ) z₀) = n := by
  have ha : ∀ y, AnalyticAt ℂ (H t) y := fun y => (differentiable_H t).analyticAt y
  obtain ⟨g, hg, hg0, hev⟩ := (ha z₀).analyticOrderAt_eq_natCast.mp h
  rw [(ha _).analyticOrderAt_eq_natCast]
  refine ⟨fun z => (starRingEnd ℂ) (g ((starRingEnd ℂ) z)), analyticAt_conj_conj hg, ?_, ?_⟩
  · simpa using hg0
  · filter_upwards [(tendsto_conj z₀).eventually hev] with z hz
    have hc := H_conj t ((starRingEnd ℂ) z)
    rw [Complex.conj_conj] at hc
    rw [hc, hz, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]

lemma order_conj_of_top {t : ℝ} {z₀ : ℂ} (h : analyticOrderAt (H t) z₀ = ⊤) :
    analyticOrderAt (H t) ((starRingEnd ℂ) z₀) = ⊤ := by
  rw [analyticOrderAt_eq_top] at h ⊢
  filter_upwards [(tendsto_conj z₀).eventually h] with z hz
  have hc := H_conj t ((starRingEnd ℂ) z)
  rw [Complex.conj_conj] at hc
  rw [hc, hz, map_zero]

/-- **Reflection preserves multiplicity.** -/
lemma analyticOrderAt_conj (t : ℝ) (z₀ : ℂ) :
    analyticOrderAt (H t) ((starRingEnd ℂ) z₀) = analyticOrderAt (H t) z₀ := by
  by_cases h : analyticOrderAt (H t) z₀ = ⊤
  · rw [h]; exact order_conj_of_top h
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
    rw [← hn]; exact order_conj_of_natCast hn.symm

lemma divisor_conj (t : ℝ) (z : ℂ) :
    MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) ((starRingEnd ℂ) z) =
      MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) z := by
  rw [divisor_univ_eq_analyticOrderNatAt_int (differentiable_H t),
    divisor_univ_eq_analyticOrderNatAt_int (differentiable_H t)]
  simp only [analyticOrderNatAt, analyticOrderAt_conj]

/-- Complex conjugation as a permutation of `ℂ`. -/
def conjPerm : ℂ ≃ ℂ := Function.Involutive.toPerm (starRingEnd ℂ) Complex.conj_conj

/-- Conjugation lifted to the full divisor index. -/
def conjIdxAll (t : ℝ) : divisorZeroIndex (H t) (Set.univ : Set ℂ) ≃ divisorZeroIndex (H t) (Set.univ : Set ℂ) :=
  Equiv.sigmaCongr conjPerm fun z => finCongr (by
    show Int.toNat (MeromorphicOn.divisor (H t) Set.univ z) =
      Int.toNat (MeromorphicOn.divisor (H t) Set.univ ((starRingEnd ℂ) z))
    rw [divisor_conj])

/-- **Conjugation on the zero index**: a permutation with `val (conjIdx k) = conj (val k)`. -/
def conjIdx (t : ℝ) : ZIdx t ≃ ZIdx t :=
  (conjIdxAll t).subtypeEquiv fun p => by
    show p.1 ≠ 0 ↔ (starRingEnd ℂ) p.1 ≠ 0
    rw [ne_eq, ne_eq, map_eq_zero]

lemma zv_conjIdx (t : ℝ) (k : ZIdx t) : zv (conjIdx t k) = (starRingEnd ℂ) (zv k) := rfl

/-- Reindexing a sum by conjugation. -/
lemma tsum_conj (t : ℝ) (F : ℂ → ℝ) :
    ∑' k : ZIdx t, F ((starRingEnd ℂ) (zv k)) = ∑' k : ZIdx t, F (zv k) :=
  (conjIdx t).tsum_eq (fun k => F (zv k))

lemma summable_conj (t : ℝ) {F : ℂ → ℝ} (hF : Summable fun k : ZIdx t => F (zv k)) :
    Summable fun k : ZIdx t => F ((starRingEnd ℂ) (zv k)) :=
  (conjIdx t).summable_iff.mpr hF

/-! ### D3c: the canonical kernel family -/

/-- `z_k` is `w` or `w̄` (the own pair). -/
def OwnPair (w a : ℂ) : Prop := a = w ∨ a = (starRingEnd ℂ) w

open Classical in
/-- Weights: `1` for the own pair (`none`), `0` on its two zeros in the index, `1/2` for every other zero. -/
def famC {t : ℝ} (w : ℂ) : Option (ZIdx t) → ℝ
  | none => 1
  | some k => if OwnPair w (zv k) then 0 else 1 / 2

open Classical in
/-- Horizontal offsets `d = Re w − Re z_k` (`1` as a dummy on the own pair's indices, which have weight `0`). -/
def famD {t : ℝ} (w : ℂ) : Option (ZIdx t) → ℝ
  | none => 0
  | some k => if OwnPair w (zv k) then 1 else w.re - (zv k).re

/-- Heights `v = |Im z_k|`. -/
def famV {t : ℝ} (w : ℂ) : Option (ZIdx t) → ℝ
  | none => w.im
  | some k => |(zv k).im|

/-- `K_h(Re w − Re a, |Im a|) = −Im(1/(w − a) + 1/(w − ā))` (`h = Im w > 0`, `a ∉ {w, w̄}`). -/
lemma pairKernel_eq_im {w a : ℂ} (hh : 0 < w.im) (ha : ¬ OwnPair w a) :
    pairKernel w.im (w.re - a.re) |a.im| =
      -((1 / (w - a)).im + (1 / (w - (starRingEnd ℂ) a)).im) := by
  have hne1 : (w.re - a.re) ^ 2 + (w.im - |a.im|) ^ 2 ≠ 0 := by
    intro h0
    have h1 : w.re - a.re = 0 := by nlinarith [sq_nonneg (w.re - a.re), sq_nonneg (w.im - |a.im|)]
    have h2 : w.im - |a.im| = 0 := by nlinarith [sq_nonneg (w.re - a.re), sq_nonneg (w.im - |a.im|)]
    apply ha
    rcases abs_cases a.im with ⟨h3, _⟩ | ⟨h3, _⟩
    · left; exact Complex.ext (by linarith) (by linarith)
    · right; exact Complex.ext (by simp only [Complex.conj_re]; linarith) (by simp only [Complex.conj_im]; linarith)
  have hne2 : (w.re - a.re) ^ 2 + (w.im + |a.im|) ^ 2 ≠ 0 := by
    have : 0 < w.im + |a.im| := by positivity
    positivity
  have hk := neg_im_pair_logDeriv w.re w.im (w.re - a.re) |a.im| hne1 hne2
  have ew : (⟨w.re, w.im⟩ : ℂ) = w := Complex.eta w
  have e1 : (⟨w.re - (w.re - a.re), |a.im|⟩ : ℂ) = ⟨a.re, |a.im|⟩ := by congr 1; ring
  have e2 : (⟨w.re - (w.re - a.re), -|a.im|⟩ : ℂ) = ⟨a.re, -|a.im|⟩ := by congr 1; ring
  rw [ew, e1, e2] at hk
  rw [← hk]
  rcases abs_cases a.im with ⟨h3, _⟩ | ⟨h3, _⟩
  · have ea : (⟨a.re, |a.im|⟩ : ℂ) = a := by apply Complex.ext <;> simp [h3]
    have eb : (⟨a.re, -|a.im|⟩ : ℂ) = (starRingEnd ℂ) a := by apply Complex.ext <;> simp [h3]
    rw [ea, eb, Complex.add_im]
  · have ea : (⟨a.re, |a.im|⟩ : ℂ) = (starRingEnd ℂ) a := by apply Complex.ext <;> simp [h3]
    have eb : (⟨a.re, -|a.im|⟩ : ℂ) = a := by apply Complex.ext <;> simp [h3]
    rw [ea, eb, Complex.add_im]; ring

lemma ownPair_conj_iff (w a : ℂ) : OwnPair w ((starRingEnd ℂ) a) ↔ OwnPair w a := by
  unfold OwnPair
  constructor
  · rintro (h | h)
    · right; rw [← h, Complex.conj_conj]
    · left; exact (starRingEnd ℂ).injective h
  · rintro (h | h)
    · right; rw [h]
    · left; rw [h, Complex.conj_conj]

/-- `|Im(1/a)| ≤ h ‖a‖⁻²` when `|Im a| ≤ h`. -/
lemma abs_im_inv_le {a : ℂ} {h : ℝ} (ha : a ≠ 0) (hb : |a.im| ≤ h) : |(1 / a).im| ≤ h * ‖a‖⁻¹ ^ 2 := by
  have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [one_div, Complex.inv_im, Complex.normSq_eq_norm_sq, abs_div, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < ‖a‖ ^ 2), inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hb (by positivity)

open Classical in
/-- **D3c. HB's velocity law** at a simple zero `w`, `h = Im w > 0`, all zeros of height `≤ h`:
`Im(H''/H')(w) = −1/h − 2 S'` over the canonical family. -/
theorem im_deriv2_div_deriv_H {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im)
    (htop : ∀ k : ZIdx t, |(zv k).im| ≤ w.im) :
    Summable (fun k : Option (ZIdx t) => famC w k * pairKernel w.im (famD w k) (famV w k)) ∧
    (deriv (deriv (H t)) w / deriv (H t) w).im = -1 / w.im -
      2 * ∑' k : Option (ZIdx t),
        (if k = none then 0 else famC w k * pairKernel w.im (famD w k) (famV w k)) := by
  set h := w.im with hhdef
  have hw0 := ne_zero_of_H_zero hz
  have hdiv := divisor_eq_one hz hd
  set own := ownIdx hdiv hw0
  have hown : zv own = w := zv_ownIdx hdiv hw0
  have hwc : (starRingEnd ℂ) w ≠ w := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hdivc : MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) ((starRingEnd ℂ) w) = 1 := by
    rw [divisor_conj]; exact hdiv
  set ownc := conjIdx t own
  have hownc : zv ownc = (starRingEnd ℂ) w := by rw [zv_conjIdx, hown]
  obtain ⟨ε, hε, hiso⟩ := exists_isolating_radius hz hd
  have hSF := summable_offTerm (t := t) hε hiso (z := w) (by simp; linarith)
  -- compensators
  set Bf : ZIdx t → ℝ := fun k => (1 / zv k).im
  have hBf : Summable Bf :=
    Summable.of_norm_bounded ((summable_inv_sq_zeros t).mul_left h)
      fun k => by rw [Real.norm_eq_abs]; exact abs_im_inv_le (zv_ne_zero k) (htop k)
  have hBf0 : ∑' k, Bf k = 0 := by
    have e := tsum_conj t (fun a => (1 / a).im)
    have e2 : ∀ a : ℂ, (1 / (starRingEnd ℂ) a).im = -(1 / a).im := by
      intro a; rw [one_div, one_div, ← map_inv₀, Complex.conj_im]
    simp only [e2, tsum_neg] at e
    show ∑' k, (1 / zv k).im = 0
    linarith
  -- the pieces of `Im offTerm`
  set A : ZIdx t → ℝ := fun k => if zv k = w then 0 else (1 / (w - zv k)).im
  set B : ZIdx t → ℝ := fun k => if zv k = w then 0 else Bf k
  have hIm : ∀ k, (offTerm w w k).im = A k + B k := by
    intro k; simp only [offTerm, A, B, Bf, gterm]; split_ifs <;> simp
  have hsingle : ∀ (F : ZIdx t → ℝ) (a : ℂ) (j : ZIdx t), zv j = a →
      (MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) a = 1) →
      Summable (fun k => if zv k = a then F k else 0) ∧ ∑' k, (if zv k = a then F k else 0) = F j := by
    intro F a j hj ha
    have hz' : ∀ k, k ≠ j → (if zv k = a then F k else 0) = 0 := by
      intro k hk; rw [if_neg]; intro hka; exact hk (index_unique_of_divisor ha hka hj)
    refine ⟨summable_of_ne_finset_zero (s := {j}) fun k hk => hz' k (by simpa using hk), ?_⟩
    rw [tsum_eq_single j hz', if_pos hj]
  have hB : Summable B ∧ ∑' k, B k = -Bf own := by
    obtain ⟨s1, t1⟩ := hsingle Bf w own hown hdiv
    have e : B = fun k => Bf k - (if zv k = w then Bf k else 0) := by
      funext k; simp only [B]; split_ifs <;> ring
    rw [e]
    exact ⟨hBf.sub s1, by rw [hBf.tsum_sub s1, hBf0, t1]; ring⟩
  have hFim : Summable fun k => (offTerm (t := t) w w k).im := Complex.imCLM.summable hSF
  have hA : Summable A := by
    have e : A = fun k => (offTerm (t := t) w w k).im - B k := by funext k; rw [hIm]; ring
    rw [e]; exact hFim.sub hB.1
  -- split `A` at `w̄`
  set A' : ZIdx t → ℝ := fun k => if OwnPair w (zv k) then 0 else (1 / (w - zv k)).im
  have hAsplit : A = fun k => A' k + (if zv k = (starRingEnd ℂ) w then (1 / (w - zv k)).im else 0) := by
    funext k
    simp only [A, A', OwnPair]
    by_cases h1 : zv k = w
    · have h2 : ¬ (w = (starRingEnd ℂ) w) := fun e => hwc e.symm
      simp [h1, h2]
    · by_cases h2 : zv k = (starRingEnd ℂ) w
      · simp only [h2, if_true, or_true]
        rw [if_neg hwc]; ring
      · simp [h1, h2]
  obtain ⟨sC, tC⟩ := hsingle (fun k => (1 / (w - zv k)).im) _ ownc hownc hdivc
  have hA' : Summable A' := by
    have e : A' = fun k => A k - (if zv k = (starRingEnd ℂ) w then (1 / (w - zv k)).im else 0) := by
      rw [hAsplit]; funext k; ring
    rw [e]; exact hA.sub sC
  have hAsum : ∑' k, A k = ∑' k, A' k + (1 / (w - (starRingEnd ℂ) w)).im := by
    rw [hAsplit, hA'.tsum_add sC, tC, hownc]
  have hwbar : (1 / (w - (starRingEnd ℂ) w)).im = -1 / (2 * h) := by
    have e : w - (starRingEnd ℂ) w = ⟨0, 2 * h⟩ := by apply Complex.ext <;> simp [hhdef]; ring
    rw [e, Complex.div_im]
    simp only [Complex.normSq_mk, Complex.one_re, Complex.one_im]
    field_simp
    ring
  -- the kernel family on `ZIdx t`
  set KK : ZIdx t → ℝ := fun k => famC (t := t) w (some k) * pairKernel h (famD w (some k)) (famV w (some k))
  set A'c : ZIdx t → ℝ := fun k => if OwnPair w (zv k) then 0 else (1 / (w - (starRingEnd ℂ) (zv k))).im
  have hKK : KK = fun k => -(1 / 2) * (A' k + A'c k) := by
    funext k
    simp only [KK, famC, famD, famV, A', A'c]
    by_cases ho : OwnPair w (zv k)
    · simp [ho]
    · simp only [ho, if_false]
      rw [pairKernel_eq_im hh ho]; ring
  set FA : ℂ → ℝ := fun a => if OwnPair w a then 0 else (1 / (w - a)).im
  have hA'c : ∀ k, FA ((starRingEnd ℂ) (zv k)) = A'c k := by
    intro k; simp only [FA, A'c, ownPair_conj_iff]
  have sA'c : Summable A'c := (summable_conj t (F := FA) hA').congr hA'c
  have tA'c : ∑' k, A'c k = ∑' k, A' k := by
    rw [← tsum_conj t FA]; exact (tsum_congr hA'c).symm
  have sKK : Summable KK := by rw [hKK]; exact (hA'.add sA'c).mul_left _
  have tKK : ∑' k, KK k = -∑' k, A' k := by
    rw [hKK, tsum_mul_left, hA'.tsum_add sA'c, tA'c]; ring
  -- `Option` sums
  have hopt : ∀ F : Option (ZIdx t) → ℝ, F none = 0 → ∑' k, F k = ∑' k : ZIdx t, F (some k) := by
    intro F hF
    refine (Option.some_injective _).tsum_eq ?_ |>.symm
    intro k hk
    cases k with
    | none => exact absurd hF hk
    | some a => exact ⟨a, rfl⟩
  have hoptS : ∀ F : Option (ZIdx t) → ℝ, Summable (fun k : ZIdx t => F (some k)) → Summable F := by
    intro F hF
    have : Summable (fun k : Option (ZIdx t) => (Option.casesOn k 0 fun a => F (some a) : ℝ)) := by
      refine (Option.some_injective _).summable_iff ?_ |>.mp hF
      intro k hk; cases k with
      | none => rfl
      | some a => exact absurd ⟨a, rfl⟩ hk
    have e : F = fun k => (Option.casesOn k (F none) fun _ => 0 : ℝ) +
        (Option.casesOn k 0 fun a => F (some a) : ℝ) := by
      funext k; cases k <;> simp
    rw [e]
    refine Summable.add ?_ this
    exact summable_of_ne_finset_zero (s := {none}) fun k hk => by
      cases k with
      | none => simp at hk
      | some a => rfl
  refine ⟨hoptS _ sKK, ?_⟩
  rw [hopt _ (by simp)]
  simp only [reduceCtorEq, if_false]
  show _ = -1 / h - 2 * ∑' k, KK k
  rw [tKK, deriv2_div_deriv_H hz hd]
  have e1 : (2 * (1 / w + ∑' k, offTerm (t := t) w w k)).im = 2 * ((1 / w).im + ∑' k, (offTerm (t := t) w w k).im) := by
    rw [Complex.mul_im, Complex.add_im, Complex.im_tsum hSF, Complex.add_re]
    simp
  rw [e1]
  have e2 : ∑' k, (offTerm (t := t) w w k).im = ∑' k, A k + ∑' k, B k := by
    rw [← hA.tsum_add hB.1]; congr 1; funext k; exact hIm k
  rw [e2, hB.2, hAsum, hwbar]
  have e3 : Bf own = (1 / w).im := by simp only [Bf, hown]
  rw [e3]
  field_simp
  ring

/-! ### `TopZeroKernel` without the velocity clause -/

/-- The D4 row bounds over a weighted kernel family. -/
def RowBounds (i : ℕ) {ι : Type} (c d v : ι → ℝ) : Prop :=
  Summable (fun k => c k * pairKernel p (d k) (v k)) ∧
  Summable (fun k => c k * pairKernelDeriv p (d k) (v k)) ∧
  CRow i ≤ ∑' k, c k * pairKernel p (d k) (v k) ∧
  ∑' k, c k * pairKernelDeriv p (d k) (v k) ≤ GRow i

/-- **`TopZeroKernel' i`** (named Prop, NOT proved): at each row point `x` with `1/25 < M x ≤ q_i`, finitely many
simple top zeros `w₀_j` of `H_x` (`Im w₀_j > 0`, `(Im w₀_j)² = M x`), compact attainment of the top just right of `x`,
and the D4 row bounds `S ≥ C_i`, `∂_pS ≤ G_i` over THE canonical zero family of `H_x` at each `w₀_j`.
HB's velocity law is no longer assumed: `im_deriv2_div_deriv_H` proves it. -/
def TopZeroKernel' (i : ℕ) : Prop :=
  ∀ x ∈ Ico (tRow i) (tRow (i + 1)), 1 / 25 < topHeight x → topHeight x ≤ qRow i →
    ∃ (n : ℕ) (w₀ : Fin n → ℂ),
      (∀ j, H x (w₀ j) = 0) ∧ (∀ j, deriv (H x) (w₀ j) ≠ 0) ∧
      (∀ j, 0 < (w₀ j).im) ∧ (∀ j, (w₀ j).im ^ 2 = topHeight x) ∧
      (∀ ε > 0, ∀ᶠ s in 𝓝[>] x, ∃ z, H s z = 0 ∧ topHeight s ≤ z.im ^ 2 ∧ ∃ j, ‖z - w₀ j‖ < ε) ∧
      ∀ j, RowBounds i (famC (t := x) (w₀ j)) (famD (w₀ j)) (famV (w₀ j))

/-- Every zero of `H_x` lies below the top when `M x > 0`. -/
lemma im_sq_le_topHeight {x : ℝ} (hM : 0 < topHeight x) {z : ℂ} (hz : H x z = 0) : z.im ^ 2 ≤ topHeight x := by
  have hbdd : BddAbove (heights x) := by
    by_contra hb
    have : topHeight x = 0 := Real.sSup_of_not_bddAbove hb
    linarith
  exact le_csSup hbdd ⟨z, hz, rfl⟩

open Classical in
/-- **D3.** `TopZeroKernel' i → TopZeroKernel i`: the velocity clause is a theorem. -/
theorem topZeroKernel_of_topZeroKernel' {i : ℕ} (hk : TopZeroKernel' i) : TopZeroKernel i := by
  intro x hx hlo hhi
  obtain ⟨n, w₀, hzero, hsimp, hpos, hsq, hatt, hrow⟩ := hk x hx hlo hhi
  refine ⟨n, w₀, hzero, hsimp, hpos, hsq, hatt, fun j => ?_⟩
  have hM : 0 < topHeight x := by linarith
  have htop : ∀ k : ZIdx x, |(zv k).im| ≤ (w₀ j).im := by
    intro k
    have h1 := im_sq_le_topHeight hM (H_zv x k)
    rw [← hsq j] at h1
    have := sq_le_sq.mp h1
    rwa [abs_of_pos (hpos j)] at this
  obtain ⟨sKh, hvel⟩ := im_deriv2_div_deriv_H (hzero j) (hsimp j) (hpos j) htop
  obtain ⟨sKp, sdKp, hS, hdS⟩ := hrow j
  classical
  refine ⟨Option (ZIdx x), inferInstance, famC (w₀ j), famD (w₀ j), famV (w₀ j), none,
    fun k => ?_, rfl, rfl, rfl, fun k => ?_, fun k hk => ?_, sKh, sKp, sdKp, hS, hdS, ?_⟩
  · cases k with
    | none => simp [famC]
    | some a => simp only [famC]; split_ifs <;> norm_num
  · cases k with
    | none => exact ⟨(hpos j).le, le_rfl⟩
    | some a => exact ⟨abs_nonneg _, htop a⟩
  · cases k with
    | none => exact absurd rfl hk
    | some a =>
      simp only [famD, famV]
      intro heq
      have hd0 := congrArg Prod.fst heq
      have hv0 := congrArg Prod.snd heq
      simp only at hd0 hv0
      split_ifs at hd0 with ho
      · norm_num at hd0
      · apply ho
        rcases abs_cases (zv a).im with ⟨h3, _⟩ | ⟨h3, _⟩
        · left; exact Complex.ext (by linarith) (by linarith)
        · right
          exact Complex.ext (by simp only [Complex.conj_re]; linarith) (by simp only [Complex.conj_im]; linarith)
  · convert hvel using 3

/-- `TopHeightDynamics` from the 24 row-bound hypotheses. -/
theorem topHeightDynamics_of_topZeroKernel' (hk : ∀ i < 24, TopZeroKernel' i) : TopHeightDynamics :=
  topHeightDynamics_of_topZeroKernel fun i hi => topZeroKernel_of_topZeroKernel' (hk i hi)

/-- **D3 bound.** For `1/2 ≤ b ≤ 7/8`, `ZetaZeroFreeRight b` and the 24 Props `TopZeroKernel' i` give
`Λ ≤ 13963/100000`. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_rowBounds {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : ZetaZeroFreeRight b) (hk : ∀ i < 24, TopZeroKernel' i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_topZeros hb1 hb2 hb fun i hi => topZeroKernel_of_topZeroKernel' (hk i hi)

/-- The `b = 7/8` instance (`OAIQuasiRH`). -/
theorem deBruijnNewmanConstant_le_heatFlow_of_rowBounds_oai (hq : OAIQuasiRH) (hk : ∀ i < 24, TopZeroKernel' i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_topZeros_oai hq fun i hi => topZeroKernel_of_topZeroKernel' (hk i hi)

/-- The Liu instance (`LiuHalfPlane`; Liu arXiv:2610.12234, not yet refereed). -/
theorem deBruijnNewmanConstant_le_heatFlow_of_rowBounds_liu (hq : LiuHalfPlane) (hk : ∀ i < 24, TopZeroKernel' i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_topZeros_liu hq fun i hi => topZeroKernel_of_topZeroKernel' (hk i hi)

end DbnConverse.HeatFlow.Velocity
