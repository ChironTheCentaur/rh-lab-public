/-
**Heat-flow: dropping `TopHeightContinuous`.** Discharges the named Prop `HeatFlow.Lambda.TopHeightContinuous` of
R3b, not by proving it, but by showing the comparison never needed it.

R3a's comparison (`HeatFlowComparison.le_final`, via R1's `le_barrier`) asked for `f` continuous on `[0, t_24]`. The
barrier argument uses continuity twice: the set `{f ≤ Q_ε}` must be closed (only LOWER semicontinuity is used), and
at a point strictly below `Q_ε`, `f` must stay below just to the right (only "no upward jump to the right" is used,
which a non-increasing `f` has for free). So:

* `le_barrier_of_lsc`: `le_barrier` for `f` lower semicontinuous and non-increasing on `[t₀, t₁]`;
  `step_le_of_lsc`, `le_qRow_of_lsc`, `le_final_of_lsc`: R3a's chain under the same weakening.
* `lowerSemicontinuousOn_topHeight`: `M t = sup (Im w)²` over zeros of `H_t` is lower semicontinuous on `[0, ∞)`.
  Proof: a zero of `H_t` above height `y` persists to `H_s`, `s` near `t` (Hurwitz, `eventually_exists_zero`, with
  `H_s → H_t` locally uniformly, `tendstoLocallyUniformly_H`), and `M s` bounds its height (strip flow).
* `deBruijnNewmanConstant_le_heatFlow`: for `1/2 ≤ b ≤ 7/8`, `ZetaZeroFreeRight b` and `TopHeightDynamics` alone give
  `Λ ≤ 13963/100000`; `_oai`, `_liu` instances. `DeBruijnStripFlow` (proved, `HeatFlowStrip`) and monotonicity of
  `M` are used; `TopHeightContinuous` is not.

NOT A RECORD and not unconditional: `TopHeightDynamics` (HB's zero dynamics plus the `C_i`, `G_i` bounds, rungs
R4/R5) is still a named hypothesis. The method and the table are R. Hakimoglu-Brown's (arXiv:2610.12803, not
refereed); Platt–Trudgian (2021) published `Λ ≤ 0.2`.
-/
import DbnConverse.HeatFlowStrip

open Real Set Filter Topology DeBruijnNewman

noncomputable section

namespace DbnConverse.HeatFlow.Semicont

open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Comparison DbnConverse.HeatFlow.Lambda

/-! ### The comparison for lower semicontinuous non-increasing `f` -/

/-- **First-contact comparison, semicontinuous form.** As `le_barrier`, with "continuous on `[t₀, t₁]`" replaced
by "lower semicontinuous and non-increasing on `[t₀, t₁]`". -/
theorem le_barrier_of_lsc {f : ℝ → ℝ} {k t₀ t₁ q₀ : ℝ} (hk : 0 < k)
    (hf : LowerSemicontinuousOn f (Icc t₀ t₁)) (ha : AntitoneOn f (Icc t₀ t₁))
    (h₀ : f t₀ ≤ q₀)
    (hdini : ∀ x ∈ Ico t₀ t₁, barrier k t₀ q₀ x ≤ f x →
      ∀ r, -2 - k * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) :
    ∀ x ∈ Icc t₀ t₁, f x ≤ barrier k t₀ q₀ x := by
  set φ : ℝ → ℝ := fun t => Real.exp (-k * (t - t₀)) + (1 - Real.exp (-k * (t - t₀))) / k with hφ
  have hφd : ∀ t, HasDerivAt φ (1 - k * φ t) t := by
    intro t
    have h1 : HasDerivAt (fun t => -k * (t - t₀)) (-k) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-k)
    have := (h1.exp).add (((h1.exp).const_sub 1).div_const k)
    convert this using 1
    simp only [hφ]
    field_simp
    ring
  have hφpos : ∀ x, t₀ ≤ x → 0 < φ x := by
    intro x hx
    simp only [hφ]
    have e0 : 0 < Real.exp (-k * (x - t₀)) := Real.exp_pos _
    have e1 : Real.exp (-k * (x - t₀)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have : 0 ≤ (1 - Real.exp (-k * (x - t₀))) / k := div_nonneg (by linarith) hk.le
    linarith
  have hε : ∀ ε > 0, ∀ x ∈ Icc t₀ t₁, f x ≤ barrier k t₀ q₀ x + ε * φ x := by
    intro ε hε0
    set Bε : ℝ → ℝ := fun t => barrier k t₀ q₀ t + ε * φ t
    have hBd : ∀ t, HasDerivAt Bε (-2 - k * barrier k t₀ q₀ t + ε * (1 - k * φ t)) t := fun t =>
      (hasDerivAt_barrier hk.ne' t₀ q₀ t).add ((hφd t).const_mul ε)
    have hBc : Continuous Bε := continuous_iff_continuousAt.2 fun t => (hBd t).continuousAt
    -- `f − Bε` is lower semicontinuous on `[t₀, t₁]`, so `{f ≤ Bε} ∩ [t₀, t₁]` is closed
    have hlsc : LowerSemicontinuousOn (fun x => f x + -Bε x) (Icc t₀ t₁) :=
      hf.add (hBc.neg.continuousOn.lowerSemicontinuousOn)
    change Icc t₀ t₁ ⊆ {x | f x ≤ Bε x}
    have hs : IsClosed ({x | f x ≤ Bε x} ∩ Icc t₀ t₁) := by
      have e : {x | f x ≤ Bε x} ∩ Icc t₀ t₁ = Icc t₀ t₁ ∩ (fun x => f x + -Bε x) ⁻¹' Iic 0 := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
      obtain ⟨v, hv, hve⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hlsc 0
      rw [e, hve]
      exact isClosed_Icc.inter hv
    have ha' : f t₀ ≤ Bε t₀ := by
      have : Bε t₀ = q₀ + ε := by
        simp only [Bε, hφ, barrier_start, sub_self, mul_zero, Real.exp_zero]; ring
      rw [this]; linarith
    apply hs.Icc_subset_of_forall_exists_gt ha'
    rintro x ⟨hxB : f x ≤ Bε x, xab⟩ y hy
    rcases hxB.lt_or_eq with hxB | hxB
    · -- strictly below: `f` does not increase, `Bε` is continuous
      have h1 : ∀ᶠ z in 𝓝[>] x, f x < Bε z :=
        nhdsWithin_le_nhds (hBc.continuousAt.eventually (lt_mem_nhds hxB))
      have h2 : ∀ᶠ z in 𝓝[>] x, z ∈ Icc t₀ t₁ := Icc_mem_nhdsGT_of_mem xab
      have h3 : ∀ᶠ z in 𝓝[>] x, z ∈ Ioc x y := Ioc_mem_nhdsGT hy
      obtain ⟨z, hz1, hz2, hz3⟩ := (h1.and (h2.and h3)).exists
      refine ⟨z, ?_, hz3⟩
      show f z ≤ Bε z
      have : f z ≤ f x := ha (Ico_subset_Icc_self xab) hz2 hz3.1.le
      linarith
    · have hφx := hφpos x xab.1
      have habove : barrier k t₀ q₀ x ≤ f x := by
        rw [hxB]; simp only [Bε]; nlinarith
      have hlt : -2 - k * f x < -2 - k * barrier k t₀ q₀ x + ε * (1 - k * φ x) := by
        rw [hxB]; simp only [Bε]; nlinarith
      rcases exists_between hlt with ⟨r, hfr, hrB⟩
      have hf' := hdini x xab habove r hfr
      have HB : ∀ᶠ z in 𝓝[>] x, r < slope Bε x z :=
        (hasDerivWithinAt_iff_tendsto_slope' <| lt_irrefl x).1
          (hBd x).hasDerivWithinAt.Ioi_of_Ici (Ioi_mem_nhds hrB)
      obtain ⟨z, hfz, hzB, hz⟩ : ∃ z, slope f x z < r ∧ r < slope Bε x z ∧ z ∈ Ioc x y :=
        hf'.and_eventually (HB.and (Ioc_mem_nhdsGT hy)) |>.exists
      refine ⟨z, ?_, hz⟩
      have := (hfz.trans hzB).le
      rwa [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right (sub_pos.2 hz.1), hxB,
        sub_le_sub_iff_right] at this
  intro x hx
  have hφx := hφpos x hx.1
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have := hε (δ / (2 * φ x)) (by positivity) x hx
  have e : δ / (2 * φ x) * φ x = δ / 2 := by field_simp
  rw [e] at this
  linarith

/-- One row (`Comparison.step_le`) for `f` lower semicontinuous and non-increasing. -/
theorem step_le_of_lsc {f : ℝ → ℝ} {k t₀ d q₀ q₁ b : ℝ} (hk : 0 < k) (hd : 0 ≤ d)
    (hc : LowerSemicontinuousOn f (Icc t₀ (t₀ + d))) (ha : AntitoneOn f (Icc t₀ (t₀ + d)))
    (h₀ : f t₀ ≤ q₀) (hbq : b ≤ q₁)
    (hgate : 2 + k * q₀ ≤ Real.exp (k * d) * (2 + k * q₁))
    (hdini : ∀ x ∈ Ico t₀ (t₀ + d), b < f x → f x ≤ q₀ →
      ∀ r, -2 - k * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) :
    f (t₀ + d) ≤ q₁ := by
  by_cases hend' : f (t₀ + d) ≤ b
  · linarith
  have hend : b < f (t₀ + d) := not_le.mp hend'
  have hmem : t₀ + d ∈ Icc t₀ (t₀ + d) := ⟨by linarith, le_rfl⟩
  have hst : t₀ ∈ Icc t₀ (t₀ + d) := ⟨le_rfl, by linarith⟩
  have hb : ∀ x ∈ Icc t₀ (t₀ + d), b < f x := fun x hx => lt_of_lt_of_le hend (ha hx hmem hx.2)
  have hq : ∀ x ∈ Icc t₀ (t₀ + d), f x ≤ q₀ := fun x hx => le_trans (ha hst hx hx.1) h₀
  have hle := le_barrier_of_lsc hk hc ha h₀
    (fun x hx _ => hdini x hx (hb x (Ico_subset_Icc_self hx)) (hq x (Ico_subset_Icc_self hx))) (t₀ + d) hmem
  exact hle.trans ((barrier_le_iff_gate hk).2 hgate)

/-- The table chained (`Comparison.le_qRow`) for `f` lower semicontinuous and non-increasing. -/
theorem le_qRow_of_lsc {f : ℝ → ℝ} (hc : LowerSemicontinuousOn f (Icc 0 (tRow 24)))
    (ha : AntitoneOn f (Icc 0 (tRow 24))) (h0 : f 0 ≤ 9 / 16) (hdini : ∀ i < 24, RowDini f i) :
    ∀ i ≤ 24, f (tRow i) ≤ qRow i := by
  intro i
  induction i with
  | zero => intro _; rw [tRow_zero, qRow_zero]; exact h0
  | succ i ih =>
    intro hi
    have hi' : i < 24 := by omega
    have hsub : Icc (tRow i) (tRow i + dRow i) ⊆ Icc 0 (tRow 24) := by
      intro x hx
      refine ⟨(tRow_nonneg i).trans hx.1, hx.2.trans ?_⟩
      rw [← tRow_succ]; exact tRow_mono hi
    rw [tRow_succ]
    refine step_le_of_lsc (b := 1 / 25) (kRow_pos hi') (dRow_pos i).le (hc.mono hsub) (ha.mono hsub)
      (ih hi'.le) (qRow_ge hi) (gate_row hi') ?_
    intro x hx
    rw [← tRow_succ] at hx
    exact hdini i hi' x hx

/-- **R3a without continuity.** `f` lower semicontinuous and non-increasing on `[0, t_24]`, `f 0 ≤ 9/16` and the 24
row hypotheses give `f t_24 ≤ 1/25`. -/
theorem le_final_of_lsc {f : ℝ → ℝ} (hc : LowerSemicontinuousOn f (Icc 0 (tRow 24)))
    (ha : AntitoneOn f (Icc 0 (tRow 24))) (h0 : f 0 ≤ 9 / 16) (hdini : ∀ i < 24, RowDini f i) :
    f (tRow 24) ≤ 1 / 25 :=
  le_qRow_of_lsc hc ha h0 hdini 24 le_rfl

/-! ### `M` is lower semicontinuous -/

/-- **`topHeight` is lower semicontinuous on `[0, ∞)`**, given a bound `D` on the squared heights of the zeros of
`H_0` (de Bruijn's strip flow, `StripFlow.deBruijnStripFlow`, then bounds every `heights t`, `t ≥ 0`). A zero of
`H_t` above height `y` persists, by Hurwitz, to every `H_s` with `s` near `t`. -/
theorem lowerSemicontinuousOn_topHeight {D : ℝ} (hD : 0 ≤ D) (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) :
    LowerSemicontinuousOn topHeight (Ici 0) := by
  intro t ht y hy
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact Eventually.of_forall fun s => hy0.trans_le (topHeight_nonneg s)
  have hne : (heights t).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have : topHeight t = 0 := by simp [topHeight, hemp, Real.sSup_empty]
    linarith
  obtain ⟨_, ⟨w, hw, rfl⟩, hyw⟩ := exists_lt_of_lt_csSup hne hy
  have hU : IsOpen {z : ℂ | y < z.im ^ 2} :=
    isOpen_lt continuous_const (Complex.continuous_im.pow 2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w hyw
  haveI : (𝓝[Ici 0] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure ht)
  have hconv' : TendstoLocallyUniformly (fun s => H s) (H t) (𝓝[Ici 0] t) := fun u hu x => by
    obtain ⟨v, hv, h⟩ := tendstoLocallyUniformly_H t u hu x
    exact ⟨v, hv, h.filter_mono nhdsWithin_le_nhds⟩
  have hconv : TendstoLocallyUniformlyOn (fun s => H s) (H t) (𝓝[Ici 0] t) univ :=
    hconv'.tendstoLocallyUniformlyOn
  have hz := Hurwitz.eventually_exists_zero (l := 𝓝[Ici 0] t) isOpen_univ isPreconnected_univ
    (Eventually.of_forall fun s => (differentiable_H s).differentiableOn) hconv
    (fun h => H_zero_ne_zero t (h 0 (mem_univ 0))) (mem_univ w) hw hε
  filter_upwards [hz, self_mem_nhdsWithin] with s ⟨z, ⟨_, hzb⟩, hz0⟩ (hs : 0 ≤ s)
  exact (hball hzb : y < z.im ^ 2).trans_le
    (im_sq_le_topHeight StripFlow.deBruijnStripFlow hD h0 hs hz0)

/-! ### The conditional bound without `TopHeightContinuous` -/

/-- **R3b with `DeBruijnStripFlow` and `TopHeightContinuous` both gone.** For `1/2 ≤ b ≤ 7/8`,
`ZetaZeroFreeRight b` and the 24 row hypotheses `TopHeightDynamics` give `Λ ≤ 13963/100000`. -/
theorem deBruijnNewmanConstant_le_heatFlow {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : ZetaZeroFreeRight b) (hdyn : TopHeightDynamics) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := by
  have hflow := StripFlow.deBruijnStripFlow
  have hD : 0 ≤ (2 * b - 1) ^ 2 := sq_nonneg _
  have h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ (2 * b - 1) ^ 2 := fun _ h => H_zero_im_sq_le_of_zeroFreeRight hb h
  have hM0 : topHeight 0 ≤ 9 / 16 := by
    refine Real.sSup_le (fun y ⟨w, hw, hy⟩ => ?_) (by norm_num)
    rw [hy]
    refine (h0 w hw).trans ?_
    nlinarith
  have hanti : AntitoneOn topHeight (Icc 0 (tRow 24)) :=
    (antitoneOn_topHeight hflow hD h0).mono Icc_subset_Ici_self
  have hlsc : LowerSemicontinuousOn topHeight (Icc 0 (tRow 24)) :=
    (lowerSemicontinuousOn_topHeight hD h0).mono Icc_subset_Ici_self
  have hfin := le_final_of_lsc hlsc hanti hM0 hdyn
  refine (le_add_topHeight hflow hD h0 (tRow_nonneg 24)).trans ?_
  rw [EReal.coe_le_coe_iff, ← tRow_24_add]
  linarith

/-- The `b = 7/8` instance (openai/math's quasi-RH, `OAIQuasiRH`). -/
theorem deBruijnNewmanConstant_le_heatFlow_oai (hq : OAIQuasiRH) (hdyn : TopHeightDynamics) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow (by norm_num) le_rfl (zetaZeroFreeRight_of_oai hq) hdyn

/-- The Liu instance (`LiuHalfPlane`, `b = bLiu`; Liu arXiv:2610.12234, not yet refereed). -/
theorem deBruijnNewmanConstant_le_heatFlow_liu (hq : LiuHalfPlane) (hdyn : TopHeightDynamics) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow (by unfold bLiu; norm_num) (by unfold bLiu; norm_num)
    (zetaZeroFreeRight_of_liu hq) hdyn

end DbnConverse.HeatFlow.Semicont
