/-
**Heat-flow rung D1: the Danskin step** (from per-zero velocity bounds to the row hypotheses `RowDini topHeight i`).

`TopHeightDynamics` (R3b) asks, on each row `i` of HB's table, for `D⁺M ≤ −2 − k_i M` where `M` is the largest squared
height of a zero of `H_t`. HB (arXiv:2610.12803, not refereed; main.tex:1206-1231) get it from the top zero's velocity
`h' = −1/h − 2S'` and the collective kernel bound `S' ≥ h k_i/4`. This file machine-checks the glue between that and
`RowDini`:

* `frequently_slope_lt_of_branches` (abstract Danskin step): if, just to the right of `x`, `f` is dominated by one of
  finitely many right-differentiable branches `q_j` with `q_j x ≤ f x` and `q_j'(x) ≤ L`, then the lower right Dini
  derivative of `f` at `x` is at most `L` (in the slope form `RowDini` uses).
* `TopBranchKernel i` (named Prop, NOT proved): at every `x` on row `i` with `1/25 < M x ≤ q_i`, the top of the zero
  set of `H_s` is carried, for `s` just right of `x`, by finitely many branches `w_j(s)` with `(Im w_j x)² = M x`,
  right-differentiable heights `h_j` with `h_j' = −1/h_j − 2S'_j`, where `S'_j` is the punctured kernel sum over a
  family of zeros (conjugate pairs weight 1, real zeros 1/2) obeying HB's row bounds `S ≥ C_i`, `∂_pS ≤ G_i`.
* `rowDini_of_topBranchKernel`: `TopBranchKernel i → RowDini topHeight i`, via R1's `collective_step` (with the row's
  kernel-polynomial certificate from R2) and `sq_velocity_le`, then the Danskin step.
* `deBruijnNewmanConstant_le_heatFlow_of_branches` (+ `_oai`, `_liu`): `ZetaZeroFreeRight b` and the 24 Props
  `TopBranchKernel i` give `Λ ≤ 13963/100000`.

What `TopBranchKernel` still packs (): branch existence and domination near the top (compact
attainment, simple-zero implicit function theorem, Hermite splitting at a multiple contact: D2/D5); the velocity law
`h' = −1/h − 2S'` (Hadamard product for `H_t`: D3); and `S ≥ C_i`, `∂_pS ≤ G_i` (HB's two-density bounds: D4).
NOT A RECORD and not unconditional (Platt–Trudgian 2021: `Λ ≤ 0.2`).
-/
import DbnConverse.HeatFlowSemicont

open Real Set Filter Topology DeBruijnNewman

noncomputable section

namespace DbnConverse.HeatFlow.Danskin

open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow.Comparison
  DbnConverse.HeatFlow.Lambda

/-! ### The abstract Danskin step -/

/-- **Danskin step.** Finitely many branches `q j`, right-differentiable at `x` with `q j' x ≤ L` and `q j x ≤ f x`,
one of which dominates `f` at every `s` just right of `x`: then for every `r > L`, `slope f x z < r` for `z`
arbitrarily close to the right of `x` (indeed for all such `z`). -/
theorem frequently_slope_lt_of_branches {ι : Type*} [Finite ι] {f : ℝ → ℝ} {x L : ℝ}
    (q : ι → ℝ → ℝ) (d : ι → ℝ) (hq : ∀ j, HasDerivWithinAt (q j) (d j) (Ioi x) x)
    (hqx : ∀ j, q j x ≤ f x) (hd : ∀ j, d j ≤ L)
    (hdom : ∀ᶠ s in 𝓝[>] x, ∃ j, f s ≤ q j s) :
    ∀ r, L < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r := by
  intro r hr
  have hj : ∀ j, ∀ᶠ z in 𝓝[>] x, slope (q j) x z < r := fun j =>
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 (hq j) (Iio_mem_nhds ((hd j).trans_lt hr))
  have hall : ∀ᶠ z in 𝓝[>] x, ∀ j, slope (q j) x z < r := eventually_all.2 hj
  refine Eventually.frequently ?_
  filter_upwards [hall, hdom, self_mem_nhdsWithin] with z hz ⟨j, hfj⟩ (hxz : x < z)
  have hpos : 0 < z - x := sub_pos.2 hxz
  have h1 := hz j
  rw [slope_def_field, div_lt_iff₀ hpos] at h1 ⊢
  linarith [hqx j]

/-! ### The row data as functions of the row index -/

/-- Row weights `λ_i` of HB's table (`HeatFlowCertificate`); `0` beyond row 23. -/
def lamRow : ℕ → ℝ
  | 0 => lam0
  | 1 => lam1
  | 2 => lam2
  | 3 => lam3
  | 4 => lam4
  | 5 => lam5
  | 6 => lam6
  | 7 => lam7
  | 8 => lam8
  | 9 => lam9
  | 10 => lam10
  | 11 => lam11
  | 12 => lam12
  | 13 => lam13
  | 14 => lam14
  | 15 => lam15
  | 16 => lam16
  | 17 => lam17
  | 18 => lam18
  | 19 => lam19
  | 20 => lam20
  | 21 => lam21
  | 22 => lam22
  | 23 => lam23
  | _ => 0

/-- Row weights `μ_i`; `0` beyond row 23. -/
def muRow : ℕ → ℝ
  | 0 => mu0
  | 1 => mu1
  | 2 => mu2
  | 3 => mu3
  | 4 => mu4
  | 5 => mu5
  | 6 => mu6
  | 7 => mu7
  | 8 => mu8
  | 9 => mu9
  | 10 => mu10
  | 11 => mu11
  | 12 => mu12
  | 13 => mu13
  | 14 => mu14
  | 15 => mu15
  | 16 => mu16
  | 17 => mu17
  | 18 => mu18
  | 19 => mu19
  | 20 => mu20
  | 21 => mu21
  | 22 => mu22
  | 23 => mu23
  | _ => 0

/-- Row lower bounds `C_i` for `S = Σ c K_p` (eq. new-k); `0` beyond row 23. -/
def CRow : ℕ → ℝ
  | 0 => C0
  | 1 => C1
  | 2 => C2
  | 3 => C3
  | 4 => C4
  | 5 => C5
  | 6 => C6
  | 7 => C7
  | 8 => C8
  | 9 => C9
  | 10 => C10
  | 11 => C11
  | 12 => C12
  | 13 => C13
  | 14 => C14
  | 15 => C15
  | 16 => C16
  | 17 => C17
  | 18 => C18
  | 19 => C19
  | 20 => C20
  | 21 => C21
  | 22 => C22
  | 23 => C23
  | _ => 0

/-- Row upper bounds `G_i` for `∂_pS`; `0` beyond row 23. -/
def GRow : ℕ → ℝ
  | 0 => G0
  | 1 => G1
  | 2 => G2
  | 3 => G3
  | 4 => G4
  | 5 => G5
  | 6 => G6
  | 7 => G7
  | 8 => G8
  | 9 => G9
  | 10 => G10
  | 11 => G11
  | 12 => G12
  | 13 => G13
  | 14 => G14
  | 15 => G15
  | 16 => G16
  | 17 => G17
  | 18 => G18
  | 19 => G19
  | 20 => G20
  | 21 => G21
  | 22 => G22
  | 23 => G23
  | _ => 0

/-- `k_i = stepRate p q_i λ_i μ_i C_i G_i` for the 24 rows. -/
lemma kRow_eq {i : ℕ} (hi : i < 24) :
    kRow i = stepRate p (qRow i) (lamRow i) (muRow i) (CRow i) (GRow i) := by
  interval_cases i <;> rfl

/-- The 24 kernel-polynomial certificates of `HeatFlowCertificate`, indexed. -/
lemma kernelPoly_row {i : ℕ} (hi : i < 24) :
    ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ qRow i → 0 ≤ kernelPoly (p ^ 2) (qRow i) (lamRow i) (muRow i) D r := by
  interval_cases i
  · exact kernelPoly_nonneg_0
  · exact kernelPoly_nonneg_1
  · exact kernelPoly_nonneg_2
  · exact kernelPoly_nonneg_3
  · exact kernelPoly_nonneg_4
  · exact kernelPoly_nonneg_5
  · exact kernelPoly_nonneg_6
  · exact kernelPoly_nonneg_7
  · exact kernelPoly_nonneg_8
  · exact kernelPoly_nonneg_9
  · exact kernelPoly_nonneg_10
  · exact kernelPoly_nonneg_11
  · exact kernelPoly_nonneg_12
  · exact kernelPoly_nonneg_13
  · exact kernelPoly_nonneg_14
  · exact kernelPoly_nonneg_15
  · exact kernelPoly_nonneg_16
  · exact kernelPoly_nonneg_17
  · exact kernelPoly_nonneg_18
  · exact kernelPoly_nonneg_19
  · exact kernelPoly_nonneg_20
  · exact kernelPoly_nonneg_21
  · exact kernelPoly_nonneg_22
  · exact kernelPoly_nonneg_23

lemma lamRow_nonneg {i : ℕ} (hi : i < 24) : 0 ≤ lamRow i := by
  interval_cases i <;> simp only [lamRow] <;> norm_num [lam0, lam1, lam2, lam3, lam4, lam5, lam6, lam7, lam8, lam9, lam10, lam11, lam12, lam13, lam14, lam15, lam16, lam17, lam18, lam19, lam20, lam21, lam22, lam23]

lemma muRow_nonneg {i : ℕ} (hi : i < 24) : 0 ≤ muRow i := by
  interval_cases i <;> simp only [muRow] <;> norm_num [mu0, mu1, mu2, mu3, mu4, mu5, mu6, mu7, mu8, mu9, mu10, mu11, mu12, mu13, mu14, mu15, mu16, mu17, mu18, mu19, mu20, mu21, mu22, mu23]

lemma qRow_lt_p_sq {i : ℕ} (hi : i < 24) : qRow i < p ^ 2 := by
  interval_cases i <;> simp only [qRow] <;> norm_num [p, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23]

/-! ### Branch hypothesis and the row Dini bound -/

/-- **Named hypothesis (NOT proved): the top of the zero set on row `i` moves by HB's law.** At every `x` on row `i`
with `1/25 < M x ≤ q_i` there are finitely many branches `w j : ℝ → ℂ` (the zeros of `H_x` at the top height, followed
to the right) such that

* `h_j = Im w_j` has `h_j x > 0`, `h_j x ² = M x`, and right derivative `h'_j = −1/h_j x − 2S'_j` at `x`;
* `S'_j = Σ_{k ≠ k₀} c_k K_{h_j}(d_k, v_k)` over a family of zeros of `H_x` described relative to `w_j x` (weight `c`,
  horizontal offset `d`, height `v`, own pair `k₀` at `(0, h_j)`), with `S = Σ c K_p ≥ C_i` and `∂_pS ≤ G_i`
  (HB's row bounds, `p = 61/20`), all sums summable;
* just right of `x`, `M s ≤ max_j (Im w_j s)²`.

This is HB main.tex:1206-1231 at the level of individual zeros; `rowDini_of_topBranchKernel` derives `RowDini`. -/
def TopBranchKernel (i : ℕ) : Prop :=
  ∀ x ∈ Ico (tRow i) (tRow (i + 1)), 1 / 25 < topHeight x → topHeight x ≤ qRow i →
    ∃ (n : ℕ) (w : Fin n → ℝ → ℂ) (h' : Fin n → ℝ),
      (∀ j, 0 < (w j x).im) ∧ (∀ j, (w j x).im ^ 2 = topHeight x) ∧
      (∀ j, HasDerivWithinAt (fun s => (w j s).im) (h' j) (Ioi x) x) ∧
      (∀ᶠ s in 𝓝[>] x, ∃ j, topHeight s ≤ (w j s).im ^ 2) ∧
      ∀ j, ∃ (ι : Type) (_ : DecidableEq ι) (c d v : ι → ℝ) (k₀ : ι),
        (∀ k, 0 ≤ c k) ∧ c k₀ = 1 ∧ d k₀ = 0 ∧ v k₀ = (w j x).im ∧
        (∀ k, 0 ≤ v k ∧ v k ≤ (w j x).im) ∧ (∀ k, k ≠ k₀ → (d k, v k) ≠ (0, (w j x).im)) ∧
        Summable (fun k => c k * pairKernel (w j x).im (d k) (v k)) ∧
        Summable (fun k => c k * pairKernel p (d k) (v k)) ∧
        Summable (fun k => c k * pairKernelDeriv p (d k) (v k)) ∧
        CRow i ≤ ∑' k, c k * pairKernel p (d k) (v k) ∧
        ∑' k, c k * pairKernelDeriv p (d k) (v k) ≤ GRow i ∧
        h' j = -1 / (w j x).im -
          2 * ∑' k, (if k = k₀ then 0 else c k * pairKernel (w j x).im (d k) (v k))

/-- **D1.** HB's per-zero law on row `i` gives the row hypothesis `RowDini topHeight i`. -/
theorem rowDini_of_topBranchKernel {i : ℕ} (hi : i < 24) (hb : TopBranchKernel i) :
    RowDini topHeight i := by
  intro x hx hlo hhi
  obtain ⟨n, w, h', hpos, hsq, hder, hdom, hker⟩ := hb x hx hlo hhi
  refine frequently_slope_lt_of_branches (fun j s => (w j s).im ^ 2)
    (fun j => 2 * (w j x).im * h' j) (fun j => ?_) (fun j => (hsq j).le) (fun j => ?_) hdom
  · have := (hder j).pow 2
    convert this using 1
    push_cast; ring
  · obtain ⟨ι, _, c, d, v, k₀, hc, hc₀, hd₀, hv₀, hv, hne, sKh, sKp, sdKp, hS, hdS, hvel⟩ := hker j
    have hstep := collective_step c d v k₀ (by unfold p; norm_num) (qRow_lt_p_sq hi) (lamRow_nonneg hi)
      (muRow_nonneg hi) (kernelPoly_row hi) (hpos j) ((hsq j).le.trans hhi) hc hc₀ hd₀ hv₀ hv hne sKh sKp sdKp hS hdS
    rw [← kRow_eq hi] at hstep
    have := sq_velocity_le (hpos j) hvel hstep
    rw [hsq j] at this
    exact this

/-- `TopHeightDynamics` from the 24 branch hypotheses. -/
theorem topHeightDynamics_of_topBranchKernel (hb : ∀ i < 24, TopBranchKernel i) : TopHeightDynamics :=
  fun i hi => rowDini_of_topBranchKernel hi (hb i hi)

/-! ### The conditional bound -/

/-- **D1 bound.** For `1/2 ≤ b ≤ 7/8`, `ZetaZeroFreeRight b` and HB's per-zero law on the 24 rows
(`TopBranchKernel`) give `Λ ≤ 13963/100000`. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_branches {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : ZetaZeroFreeRight b) (hbr : ∀ i < 24, TopBranchKernel i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Semicont.deBruijnNewmanConstant_le_heatFlow hb1 hb2 hb (topHeightDynamics_of_topBranchKernel hbr)

/-- The `b = 7/8` instance (`OAIQuasiRH`). -/
theorem deBruijnNewmanConstant_le_heatFlow_of_branches_oai (hq : OAIQuasiRH) (hbr : ∀ i < 24, TopBranchKernel i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Semicont.deBruijnNewmanConstant_le_heatFlow_oai hq (topHeightDynamics_of_topBranchKernel hbr)

/-- The Liu instance (`LiuHalfPlane`; Liu arXiv:2610.12234, not yet refereed). -/
theorem deBruijnNewmanConstant_le_heatFlow_of_branches_liu (hq : LiuHalfPlane)
    (hbr : ∀ i < 24, TopBranchKernel i) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Semicont.deBruijnNewmanConstant_le_heatFlow_liu hq (topHeightDynamics_of_topBranchKernel hbr)

end DbnConverse.HeatFlow.Danskin
