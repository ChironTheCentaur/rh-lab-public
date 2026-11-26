/-
**Heat-flow rung R3b: from the comparison to Λ** (a conditional theorem, a REDUCTION; not a record).

The method is R. Hakimoglu-Brown's, arXiv:2610.12803 (not refereed), building on Polymath15 (Res. Math. Sci. 6
(2019)); the 24-row table is theirs (R2, `HeatFlowCertificate`), chained in `HeatFlowComparison` (R3a). Here:

* `DeBruijnStripFlow` (named Prop, NOT proved): de Bruijn (1950, Thm 13) at a general time `t₀ ≥ 0`: if every zero
  of `H_{t₀}` has `(Im w)² ≤ D`, every zero of `H_t`, `t ≥ t₀`, has `(Im w)² ≤ max (D − 2(t − t₀)) 0`. Our
  `StripBound.mem_deBruijnNewmanSet_of_strip` proves only the endpoint at `t₀ = 0`.
* `topHeight t = sSup {(Im w)² | H_t w = 0}` (`M` in HB; `0` if there is no zero). From `DeBruijnStripFlow` and a
  zero-free half-plane: `topHeight` is bounded (`bddAbove_heights`), non-increasing on `[0, ∞)`
  (`antitoneOn_topHeight`), `topHeight 0 ≤ (2b − 1)²`, and `Λ ≤ t + topHeight t / 2` (`le_add_topHeight`).
* `TopHeightContinuous`, `TopHeightDynamics` (named Props, NOT proved): `topHeight` is continuous on `[0, t_24]`, and
  satisfies the 24 row hypotheses `RowDini` of R3a (HB's `q' ≤ −2 − k_i q`, main.tex:1231; rungs R4/R5).
* `deBruijnNewmanConstant_le_heatFlow`: for `1/2 ≤ b ≤ 7/8`, `ZetaZeroFreeRight b` and the three Props give
  `Λ ≤ 13963/100000`; instances from `OAIQuasiRH` (b = 7/8) and `LiuHalfPlane` (b = bLiu).

NOT A RECORD and not an unconditional bound: Platt–Trudgian (2021) published `Λ ≤ 0.2`; HB print `0.13963` under
the same analytic inputs these Props name. What is machine-checked here is that the table and the barrier argument
reach `13963/100000` from those inputs.
-/
import DbnConverse.StripBound
import DbnConverse.HeatFlowComparison

open Complex Filter Topology Set DeBruijnNewman

noncomputable section

namespace DbnConverse.HeatFlow.Lambda

open DbnConverse DbnConverse.HeatFlow.Comparison

/-! ### Named hypotheses -/

/-- **De Bruijn's strip theorem at a general time** (de Bruijn 1950, Thm 13; Polymath15 Lemma 2.4 form): if every
zero of `H_{t₀}` (`t₀ ≥ 0`) has `(Im w)² ≤ D`, then for `t ≥ t₀` every zero of `H_t` has
`(Im w)² ≤ max (D − 2(t − t₀)) 0`. NOT proved here (R3 open item; the `t₀ = 0` endpoint is
`mem_deBruijnNewmanSet_of_strip`). -/
def DeBruijnStripFlow : Prop :=
  ∀ t₀ D : ℝ, 0 ≤ t₀ → 0 ≤ D → (∀ w, H t₀ w = 0 → w.im ^ 2 ≤ D) →
    ∀ t, t₀ ≤ t → ∀ w, H t w = 0 → w.im ^ 2 ≤ max (D - 2 * (t - t₀)) 0

/-- The squared heights of the zeros of `H_t`. -/
def heights (t : ℝ) : Set ℝ := {y | ∃ w, H t w = 0 ∧ y = w.im ^ 2}

/-- HB's `M(t)`: the largest squared height of a zero of `H_t` (`0` when `H_t` has no zero, by `Real.sSup_empty`). -/
def topHeight (t : ℝ) : ℝ := sSup (heights t)

/-- (H1) for `topHeight`: continuity on `[0, t_24]` (HB main.tex:644-662 use it implicitly). NOT proved here. -/
def TopHeightContinuous : Prop := ContinuousOn topHeight (Icc 0 (tRow 24))

/-- (H2) for `topHeight`: the 24 row hypotheses of R3a, i.e. `D⁺M ≤ −2 − k_i M` on row `i` wherever
`1/25 < M ≤ q_i` (HB main.tex:1231 via `collective_step` and `sq_velocity_le`, with the zero ODE, Hermite splitting
at a multiple contact, compact attainment (R4) and the bounds `S ≥ C_i`, `∂_pS ≤ G_i` (R5)). NOT proved here. -/
def TopHeightDynamics : Prop := ∀ i < 24, RowDini topHeight i

/-! ### What the strip flow gives -/

lemma topHeight_nonneg (t : ℝ) : 0 ≤ topHeight t :=
  Real.sSup_nonneg fun y ⟨w, _, hy⟩ => by rw [hy]; exact sq_nonneg _

lemma bddAbove_heights {D t : ℝ} (hflow : DeBruijnStripFlow) (hD : 0 ≤ D)
    (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) (ht : 0 ≤ t) : BddAbove (heights t) := by
  refine ⟨D, fun y ⟨w, hw, hy⟩ => ?_⟩
  rw [hy]
  refine (hflow 0 D le_rfl hD h0 t ht w hw).trans (max_le ?_ hD)
  linarith

lemma im_sq_le_topHeight {D t : ℝ} (hflow : DeBruijnStripFlow) (hD : 0 ≤ D)
    (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) (ht : 0 ≤ t) {w : ℂ} (hw : H t w = 0) :
    w.im ^ 2 ≤ topHeight t :=
  le_csSup (bddAbove_heights hflow hD h0 ht) ⟨w, hw, rfl⟩

lemma topHeight_le {D t : ℝ} (hflow : DeBruijnStripFlow) (hD : 0 ≤ D)
    (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) (ht : 0 ≤ t) {s : ℝ} (hts : t ≤ s) :
    topHeight s ≤ topHeight t := by
  refine Real.sSup_le (fun y ⟨w, hw, hy⟩ => ?_) (topHeight_nonneg t)
  rw [hy]
  refine (hflow t (topHeight t) ht (topHeight_nonneg t)
    (fun v hv => im_sq_le_topHeight hflow hD h0 ht hv) s hts w hw).trans (max_le ?_ (topHeight_nonneg t))
  linarith

/-- (H4): `topHeight` is non-increasing on `[0, ∞)`. -/
lemma antitoneOn_topHeight {D : ℝ} (hflow : DeBruijnStripFlow) (hD : 0 ≤ D)
    (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : AntitoneOn topHeight (Ici 0) :=
  fun _ ha _ _ hab => topHeight_le hflow hD h0 ha hab

/-- `Λ ≤ t + topHeight t / 2` for `t ≥ 0`. -/
theorem le_add_topHeight {D t : ℝ} (hflow : DeBruijnStripFlow) (hD : 0 ≤ D)
    (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) (ht : 0 ≤ t) :
    deBruijnNewmanConstant ≤ ((t + topHeight t / 2 : ℝ) : EReal) := by
  refine sInf_le ⟨t + topHeight t / 2, ?_, rfl⟩
  intro w hw
  have h := hflow t (topHeight t) ht (topHeight_nonneg t)
    (fun v hv => im_sq_le_topHeight hflow hD h0 ht hv) _ (by linarith [topHeight_nonneg t]) w hw
  have e : topHeight t - 2 * (t + topHeight t / 2 - t) = 0 := by ring
  rw [e, max_self] at h
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm h (sq_nonneg _))

/-! ### The conditional bound -/

/-- **R3b.** If `ζ` has no zero with `Re s > b`, `1/2 ≤ b ≤ 7/8`, then de Bruijn's strip flow, continuity of `M`
and the 24 row hypotheses give `Λ ≤ 13963/100000` (HB's printed bound, main.tex:1255). -/
theorem deBruijnNewmanConstant_le_heatFlow {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : ZetaZeroFreeRight b) (hflow : DeBruijnStripFlow) (hcont : TopHeightContinuous)
    (hdyn : TopHeightDynamics) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := by
  have hD : 0 ≤ (2 * b - 1) ^ 2 := sq_nonneg _
  have h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ (2 * b - 1) ^ 2 := fun _ h => H_zero_im_sq_le_of_zeroFreeRight hb h
  have hM0 : topHeight 0 ≤ 9 / 16 := by
    refine Real.sSup_le (fun y ⟨w, hw, hy⟩ => ?_) (by norm_num)
    rw [hy]
    refine (h0 w hw).trans ?_
    nlinarith
  have hanti : AntitoneOn topHeight (Icc 0 (tRow 24)) :=
    (antitoneOn_topHeight hflow hD h0).mono Icc_subset_Ici_self
  have hfin := le_final hcont hanti hM0 hdyn
  refine (le_add_topHeight hflow hD h0 (tRow_nonneg 24)).trans ?_
  rw [EReal.coe_le_coe_iff, ← tRow_24_add]
  linarith

/-- The `b = 7/8` instance (openai/math's quasi-RH, `OAIQuasiRH`). -/
theorem deBruijnNewmanConstant_le_heatFlow_oai (hq : OAIQuasiRH) (hflow : DeBruijnStripFlow)
    (hcont : TopHeightContinuous) (hdyn : TopHeightDynamics) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow (by norm_num) le_rfl (zetaZeroFreeRight_of_oai hq) hflow hcont hdyn

/-- The Liu instance (`LiuHalfPlane`, `b = bLiu`; Liu arXiv:2610.12234, not yet refereed). -/
theorem deBruijnNewmanConstant_le_heatFlow_liu (hq : LiuHalfPlane) (hflow : DeBruijnStripFlow)
    (hcont : TopHeightContinuous) (hdyn : TopHeightDynamics) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow (by unfold bLiu; norm_num) (by unfold bLiu; norm_num)
    (zetaZeroFreeRight_of_liu hq) hflow hcont hdyn

end DbnConverse.HeatFlow.Lambda
