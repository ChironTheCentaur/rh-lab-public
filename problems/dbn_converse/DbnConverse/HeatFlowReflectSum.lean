import DbnConverse.HeatFlowReflect
import DbnConverse.HeatFlowTailIntegral

/-
**Heat-flow rung D4c-4d-2: `s_A`, `γ'`, `γ''` and the reflected sum `R = γ P_N(s_A)` at a point.**

HB arXiv:2610.12803 (not refereed), main.tex sha256 143b57ba, main.tex:223 and 1125-1144.

* `hasDerivAt_α₁_im`, `hasDerivAt_β_im`, `Mt_ne_zero_im`, `hasDerivAt_vOf`, `im_wOf_ne`, `im_vOf_ne`;
* `sA`, `deriv_sA`: `s_A' = (i/2)(1 + (t/2)α'(v))`, `s_A'' = −(t/8)α''(v)` for `Re z ≠ 0`;
* `bγ`, `hasDerivAt_gam`, `deriv2_gam`: `γ' = bγ`, `b = (i/2)(β(v) + β(w))` (HB's `γ'/γ`), and
  `γ'' = (−(β'(v) − β'(w))/4 + b²)γ`;
* `pf`, `PN_eq_LSeries`, `abscissa_pf_lt`: `P_N` as a finite L-series;
* `reflect_bounds`: for `R = g·P_N(s)`, `|R| ≤ G₀A₀`, `|R'| ≤ G₁A₀ + G₀c₁A₁`,
  `|R''| ≤ G₂A₀ + 2G₁c₁A₁ + G₀(c₂A₂ + κA₁)`, `A_j = Σ_{n≤N} h_n (log n)^j n^{-σ}`, `σ ≤ Re s(z₀)`.

No `sorry`. HB bounds the same quantities through `λ_n = γ'/γ − s_A' log n` and `|λ_n| ≤ L + 2`; here the
product rule is used instead, with `G_j`, `c_j`, `κ` as inputs. The numeric values (`|γ| ≤ e^{10⁻⁸y}Q^{−y/2}`,
`Re s_A`, the sum `A_j` against `ρ_j`) are D4c-5.
-/

open Complex Set ComplexConjugate Filter Topology LSeries

noncomputable section

namespace DbnConverse.HeatFlow.Normalizer

lemma hasDerivAt_α₁_im {s : ℂ} (h : s.im ≠ 0) : HasDerivAt α₁ (α₂ s) s := by
  have h0 := ne_zero_of_im h
  have h1 := sub_one_ne_zero_of_im h
  have d1 := (hasDerivAt_const s (-1 : ℂ)).div (((hasDerivAt_id' s).pow 2).const_mul (2 : ℂ))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 h0))
  have d2 := (hasDerivAt_const s (1 : ℂ)).div (((hasDerivAt_id' s).sub_const (1 : ℂ)).pow 2) (pow_ne_zero 2 h1)
  have d3 := (hasDerivAt_const s (1 : ℂ)).div ((hasDerivAt_id' s).const_mul (2 : ℂ))
    (mul_ne_zero two_ne_zero h0)
  have := (d1.sub d2).add d3
  refine this.congr_deriv ?_
  unfold α₂
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma hasDerivAt_β_im (t : ℝ) {s : ℂ} (h : s.im ≠ 0) : HasDerivAt (β t) (β₁ t s) s := by
  have a := hasDerivAt_α_im h
  have b := hasDerivAt_α₁_im h
  exact (a.add ((a.const_mul ((t : ℂ) / 2)).mul b)).congr_deriv (by simp only [β₁]; ring)

lemma Mt_ne_zero_im (t : ℝ) {s : ℂ} (h : s.im ≠ 0) : Mt t s ≠ 0 := by
  have h0 := ne_zero_of_im h
  have h1 := sub_one_ne_zero_of_im h
  have hc : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold Mt M0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 h1) (by norm_num)) hc)
    (exp_ne_zero _)) (exp_ne_zero _)

lemma hasDerivAt_vOf (z : ℂ) : HasDerivAt vOf (I / 2) z := by
  have := (hasDerivAt_wOf z).const_sub (1 : ℂ)
  unfold vOf; convert this using 1; ring

lemma im_wOf_ne {z : ℂ} (hx : z.re ≠ 0) : (wOf z).im ≠ 0 := by
  rw [im_wOf]; exact div_ne_zero (neg_ne_zero.mpr hx) two_ne_zero

lemma im_vOf_ne {z : ℂ} (hx : z.re ≠ 0) : (vOf z).im ≠ 0 := by
  rw [im_vOf]; exact div_ne_zero hx two_ne_zero

lemma re_ne_eventually {z : ℂ} (hx : z.re ≠ 0) : ∀ᶠ y in 𝓝 z, y.re ≠ 0 :=
  continuous_re.continuousAt.eventually_ne hx

/-- `s_A = v + (t/2) α(v)` (HB main.tex:223). -/
def sA (t : ℝ) (z : ℂ) : ℂ := vOf z + t / 2 * α (vOf z)

/-- `s_A' = (i/2)(1 + (t/2) α'(v))` and `s_A'' = −(t/8) α''(v)` for `Re z ≠ 0`. -/
lemma deriv_sA (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) :
    deriv (sA t) z = I / 2 * (1 + t / 2 * α₁ (vOf z)) ∧
    deriv (deriv (sA t)) z = -(t / 8) * α₂ (vOf z) := by
  have d1 : ∀ y : ℂ, y.re ≠ 0 → HasDerivAt (sA t) (I / 2 * (1 + t / 2 * α₁ (vOf y))) y := by
    intro y hy
    have h' : HasDerivAt (fun y => vOf y + t / 2 * α (vOf y)) (I / 2 + t / 2 * (α₁ (vOf y) * (I / 2))) y :=
      (hasDerivAt_vOf y).add (((hasDerivAt_α_im (im_vOf_ne hy)).comp y (hasDerivAt_vOf y)).const_mul
        ((t : ℂ) / 2))
    exact h'.congr_deriv (by ring)
  refine ⟨(d1 z hx).deriv, ?_⟩
  have e : deriv (sA t) =ᶠ[𝓝 z] fun y => I / 2 * (1 + t / 2 * α₁ (vOf y)) := by
    filter_upwards [re_ne_eventually hx] with y hy; exact (d1 y hy).deriv
  rw [e.deriv_eq]
  have : HasDerivAt (fun y => I / 2 * (1 + t / 2 * α₁ (vOf y)))
      (I / 2 * (t / 2 * (α₂ (vOf z) * (I / 2)))) z :=
    ((((hasDerivAt_α₁_im (im_vOf_ne hx)).comp z (hasDerivAt_vOf z)).const_mul ((t : ℂ) / 2)).const_add
      1).const_mul (I / 2)
  rw [this.deriv]
  have hI : I ^ 2 = -1 := I_sq
  linear_combination ((t : ℂ) * α₂ (vOf z) / 8) * hI

/-- `γ'/γ = (i/2)(β(v) + β(w))` (HB main.tex:1140). -/
def bγ (t : ℝ) (z : ℂ) : ℂ := I / 2 * (β t (vOf z) + β t (wOf z))

lemma hasDerivAt_gam (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) : HasDerivAt (gam t) (bγ t z * gam t z) z := by
  have hv := (hasDerivAt_Mt_im t (im_vOf_ne hx)).comp z (hasDerivAt_vOf z)
  have hw := (hasDerivAt_Mt_im t (im_wOf_ne hx)).comp z (hasDerivAt_wOf z)
  have hw0 := Mt_ne_zero_im t (im_wOf_ne hx)
  have := hv.div hw hw0
  refine this.congr_deriv ?_
  simp only [Function.comp_apply, bγ, gam]
  field_simp
  ring

/-- `γ'' = (b' + b²) γ` with `b = γ'/γ`, `b' = −(β'(v) − β'(w))/4`. -/
lemma deriv2_gam (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) :
    deriv (gam t) z = bγ t z * gam t z ∧
    deriv (deriv (gam t)) z = (-(β₁ t (vOf z) - β₁ t (wOf z)) / 4 + bγ t z ^ 2) * gam t z := by
  refine ⟨(hasDerivAt_gam t hx).deriv, ?_⟩
  have e : deriv (gam t) =ᶠ[𝓝 z] fun y => bγ t y * gam t y := by
    filter_upwards [re_ne_eventually hx] with y hy; exact (hasDerivAt_gam t hy).deriv
  rw [e.deriv_eq]
  have db : HasDerivAt (bγ t) (I / 2 * (β₁ t (vOf z) * (I / 2) + β₁ t (wOf z) * (-I / 2))) z :=
    ((((hasDerivAt_β_im t (im_vOf_ne hx)).comp z (hasDerivAt_vOf z)).add
      ((hasDerivAt_β_im t (im_wOf_ne hx)).comp z (hasDerivAt_wOf z))).const_mul (I / 2))
  have h3 : deriv (fun y => bγ t y * gam t y) z = _ := (db.mul (hasDerivAt_gam t hx)).deriv
  rw [h3]
  have hI : I ^ 2 = -1 := I_sq
  linear_combination (gam t z * (β₁ t (vOf z) - β₁ t (wOf z)) / 4) * hI

end DbnConverse.HeatFlow.Normalizer

namespace DbnConverse.HeatFlow.Perturb

open DbnConverse.HeatFlow.TwoDensity

/-- Coefficients of `P_N(s,t)`: `h_n` for `1 ≤ n ≤ N`, else `0`. -/
def pf (t : ℝ) (N : ℕ) (n : ℕ) : ℂ := if n ≤ N then (hw t n : ℂ) else 0

lemma pf_support (t : ℝ) (N : ℕ) (s : ℂ) : ∀ n ∉ Finset.range (N + 1), term (pf t N) s n = 0 := by
  intro n hn
  have : ¬ n ≤ N := by simp at hn; omega
  simp [term, pf, this]

/-- `P_N(s,t) = L(pf, s)` for every `s` (a finite sum). -/
lemma PN_eq_LSeries (t : ℝ) (N : ℕ) (s : ℂ) : PN t N s = LSeries (pf t N) s := by
  rw [LSeries, tsum_eq_sum (pf_support t N s)]
  calc PN t N s = ∑ n ∈ Finset.Icc 1 N, term (pf t N) s n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have h0 : n ≠ 0 := by simp at hn; omega
        have hN : n ≤ N := by simp at hn; omega
        simp [term_of_ne_zero h0, pf, hN]
    _ = ∑ n ∈ Finset.range (N + 1), term (pf t N) s n := by
        refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
        · simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
        · have : n = 0 := by simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'; omega
          subst this; simp

lemma abscissa_pf_lt (t : ℝ) (N : ℕ) (σ : ℝ) : abscissaOfAbsConv (pf t N) < σ := by
  have : abscissaOfAbsConv (pf t N) ≤ ((σ - 1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y _ =>
      summable_of_ne_finset_zero (pf_support t N y)
  exact this.trans_lt (by exact_mod_cast (by linarith : σ - 1 < σ))

/-- **The reflected sum `R = g · P_N(s)` at a point** (HB main.tex:1125-1144, with `g = γ`, `s = s_A`):
with `A_j = Σ h_n (log n)^j n^{-σ}` over `n ≤ N`, `σ ≤ Re s(z₀)`, `|g^{(j)}| ≤ G_j`, `|s'| ≤ c₁`, `|s'|² ≤ c₂`,
`|s''| ≤ κ`: `|R| ≤ G₀A₀`, `|R'| ≤ G₁A₀ + G₀c₁A₁`, `|R''| ≤ G₂A₀ + 2G₁c₁A₁ + G₀(c₂A₂ + κA₁)`. -/
theorem reflect_bounds {t : ℝ} {N : ℕ} {g s : ℂ → ℂ} {z₀ : ℂ} {σ c1 c2 κ G0 G1 G2 : ℝ}
    (hg : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g z) (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z)
    (hσ : σ ≤ (s z₀).re) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2)
    (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ)
    (hG0 : ‖g z₀‖ ≤ G0) (hG1 : ‖deriv g z₀‖ ≤ G1) (hG2 : ‖deriv (deriv g) z₀‖ ≤ G2) :
    let A0 := ∑' n, ‖term (pf t N) σ n‖
    let A1 := ∑' n, ‖term (logMul (pf t N)) σ n‖
    let A2 := ∑' n, ‖term (logMul (logMul (pf t N))) σ n‖
    ‖g z₀ * PN t N (s z₀)‖ ≤ G0 * A0 ∧
    ‖deriv (fun z => g z * PN t N (s z)) z₀‖ ≤ G1 * A0 + G0 * (c1 * A1) ∧
    ‖deriv (deriv fun z => g z * PN t N (s z)) z₀‖ ≤
      G2 * A0 + 2 * (G1 * (c1 * A1)) + G0 * (c2 * A2 + κ * A1) := by
  intro A0 A1 A2
  have hP : (fun z => PN t N (s z)) = fun z => LSeries (pf t N) (s z) := by
    funext z; exact PN_eq_LSeries t N (s z)
  obtain ⟨b0, b1, b2⟩ := dirichlet_comp_bounds (c := pf t N) hs (abscissa_pf_lt t N σ) hσ hs1 hs1sq hs2
  have hPd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun z => LSeries (pf t N) (s z)) z := by
    filter_upwards [hs.eventually_nhds] with z hz
    have hz' := hz.self_of_nhds
    exact (LSeries_hasDerivAt (abscissa_pf_lt t N ((s z).re - 1) |>.trans
      (by exact_mod_cast (by linarith : (s z).re - 1 < (s z).re)))).differentiableAt.comp z hz'
  obtain ⟨m1, m2⟩ := deriv2_mul hg hPd
  have e0 : PN t N (s z₀) = LSeries (pf t N) (s z₀) := PN_eq_LSeries t N _
  have hA0 : 0 ≤ A0 := tsum_nonneg fun _ => norm_nonneg _
  have hA1 : 0 ≤ A1 := tsum_nonneg fun _ => norm_nonneg _
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans hs1
  have hG0' : 0 ≤ G0 := (norm_nonneg _).trans hG0
  have hG1' : 0 ≤ G1 := (norm_nonneg _).trans hG1
  have hPfun : (fun z => g z * PN t N (s z)) = fun z => g z * LSeries (pf t N) (s z) := by
    funext z; rw [PN_eq_LSeries]
  rw [hPfun, e0]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]; exact mul_le_mul hG0 b0 (norm_nonneg _) hG0'
  · rw [m1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hG1 b0 (norm_nonneg _) hG1') (mul_le_mul hG0 b1 (norm_nonneg _) hG0')
  · rw [m2]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl le_rfl)) le_rfl)
      |>.trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have t1 := mul_le_mul hG2 b0 (norm_nonneg _) ((norm_nonneg _).trans hG2)
    have t2 := mul_le_mul hG1 b1 (norm_nonneg _) hG1'
    have t3 := mul_le_mul hG0 b2 (norm_nonneg _) hG0'
    nlinarith [t1, t2, t3]

end DbnConverse.HeatFlow.Perturb
