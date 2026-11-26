/-
**Heat-flow rung D4c-5b: the per-point numbers of HB's Prop. two-density for `x ≥ X`.**

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed). D4c-5a (`twoDensity_point`) proved HB's Prop. two-density at
`z₀ = x + ip` from stated scalar inputs. This file proves every normalizer-side input for `x ≥ X` and
`0 ≤ t⁻ ≤ t ≤ t⁺ ≤ 1/5`, leaving only the row scalars (`δ_j`, the reflected sums, `Z`, `ψ`, `ψ₂`) and
`ApproxDisk`:

* `alpha_bounds`, `beta_bounds`: on `|Im s| = x/2`, `|Re s| ≤ 3`, `x ≥ 4π`: `|α| ≤ aU x`, `|α'| ≤ a1U x`,
  `|α''| ≤ a2U x`, `Re α ≥ L/2 − 3/x` (any real part: `Re Log` is `log |·|`), and the same for `β`, `β'`.
  This replaces HB's `|α − L/2 − iπ/4| ≤ 8/(x−20)` (main.tex:323) by a cruder bound that suffices.
* `point_bounds`, `gam_bounds`: at `z` with `x = Re z ≥ 4π`, `1 < Im z ≤ 5`: `−Im B'/B ≥ L/4 − (t/4)aU a1U`,
  `|(B'/B)'| ≤ b1U/4`, `|s_B'|, |s_A'| ≤ (1 + (t/2)a1U)/2`, `|s_B''|, |s_A''| ≤ (t/8)a2U`,
  `Re s_B ≥ (1+y)/2 + tL/4`, `Re s_A ≥ σA`, and `|γ| ≤ G0 = e^{−m y}`, `|γ'| ≤ bU G0`,
  `|γ''| ≤ (b1U/2 + bU²) G0` with `m = L/2 − 3/x − (t/2)aU a1U` (HB's `|γ| ≤ e^{10⁻⁸y} Q^{−y/2}`, main.tex:325).
* Numerics at HB's `X = 6·10¹⁰ + 83952 − 1/2` (main.tex:157): `L/4 ≥ 5.5716` (`Lq_X`, by `e < 2.7182818286`,
  a 6-term exp series and `π < 3.141593`; HB: main.tex:1496-1500), `N(t,x) ≥ 69098` (`Nz_ge`), the small terms
  (`small_X`), and HB's heat gain for `n ≤ N`.
* `twoDensity_X`: HB's (new-C)/(new-G) for `x ≥ X` with `A = 5.5716 − 10⁻⁶`, `c₁ = 1/2 + 10⁻¹⁰`,
  `c₂ = 1/4 + 10⁻¹⁰`, `κ = 2·10⁻¹⁰`, `u = σ_p + 5.57t⁻`, `u₈ = σ_p + 2.78t⁻`, `N₁ = 65536`, from `ApproxDisk X`,
  `psiS u ≤ 1` and the budget inequalities (D4c-5c discharges those per row).

No hypotheses beyond the stated ones; `ApproxDisk` is D4c-5a's named Prop.
-/
import DbnConverse.HeatFlowAssembly

open Complex Set

noncomputable section

namespace DbnConverse.HeatFlow.PointBounds

open DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.Perturb
  DbnConverse.HeatFlow.TwoDensity DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow.LogDeriv

/-! ### Bounds for `α`, `α'`, `α''`, `β`, `β'` on `|Im s| = x/2` -/

/-- `L = log(x/(4π))`. -/
def Lq (x : ℝ) : ℝ := Real.log (x / (4 * Real.pi))
/-- Upper bound for `|α|`. -/
def aU (x : ℝ) : ℝ := 3 / x + (Real.log ((x / 2 + 3) / (2 * Real.pi)) + Real.pi) / 2
/-- Upper bound for `|α'|`. -/
def a1U (x : ℝ) : ℝ := 1 / x + 6 / x ^ 2
/-- Upper bound for `|α''|`. -/
def a2U (x : ℝ) : ℝ := 24 / x ^ 3 + 2 / x ^ 2
/-- Upper bound for `|β|`. -/
def bU (t x : ℝ) : ℝ := aU x + t / 2 * (aU x * a1U x)
/-- Upper bound for `|β'|`. -/
def b1U (t x : ℝ) : ℝ := a1U x + t / 2 * (a1U x ^ 2 + aU x * a2U x)

lemma norm_two_pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by positivity)]

lemma norm_t2 {t : ℝ} (ht : 0 ≤ t) : ‖(t : ℂ) / 2‖ = t / 2 := by
  rw [norm_div, norm_real, Real.norm_of_nonneg ht, Complex.norm_two]

lemma re_t2_mul (t : ℝ) (a : ℂ) : ((t : ℂ) / 2 * a).re = t / 2 * a.re := by
  rw [show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]

/-- `Re α(s) ≥ ½ log(|s|/2π) − 3/(2R)` when `|s|, |s − 1| ≥ R > 0`, for ANY real part. -/
lemma re_α_ge_gen {s : ℂ} {R : ℝ} (hR : 0 < R) (hs : R ≤ ‖s‖) (hs1 : R ≤ ‖s - 1‖) :
    Real.log (‖s‖ / (2 * Real.pi)) / 2 - 3 / (2 * R) ≤ (α s).re := by
  have p0 : 0 < ‖s‖ := hR.trans_le hs
  have p1 : 0 < ‖s - 1‖ := hR.trans_le hs1
  have b1 : ‖1 / (2 * s)‖ ≤ 1 / (2 * R) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two]; gcongr
  have b2 : ‖1 / (s - 1)‖ ≤ 1 / R := by rw [norm_div, norm_one]; gcongr
  have a1 := (abs_le.mp (abs_re_le_norm (1 / (2 * s)))).1
  have a2 := (abs_le.mp (abs_re_le_norm (1 / (s - 1)))).1
  have a3 : (1 / 2 * log (s / (2 * Real.pi))).re = Real.log (‖s‖ / (2 * Real.pi)) / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, log_re, norm_div, norm_two_pi]
    ring
  have e : 3 / (2 * R) = 1 / (2 * R) + 1 / R := by field_simp; ring
  unfold α
  simp only [add_re]
  linarith

lemma geom {s : ℂ} {x : ℝ} (him : |s.im| = x / 2) : x / 2 ≤ ‖s‖ ∧ x / 2 ≤ ‖s - 1‖ := by
  constructor
  · rw [← him]; exact abs_im_le_norm s
  · have := abs_im_le_norm (s - 1)
    rw [sub_im, one_im, sub_zero] at this
    linarith

lemma norm_le_geom {s : ℂ} {x : ℝ} (him : |s.im| = x / 2) (hre : |s.re| ≤ 3) : ‖s‖ ≤ x / 2 + 3 := by
  have := norm_le_abs_re_add_abs_im s
  linarith

/-- **`α` on `|Im s| = x/2`, `|Re s| ≤ 3`, `x ≥ 4π`.** -/
theorem alpha_bounds {s : ℂ} {x : ℝ} (hx : 4 * Real.pi ≤ x) (him : |s.im| = x / 2) (hre : |s.re| ≤ 3) :
    ‖α s‖ ≤ aU x ∧ ‖α₁ s‖ ≤ a1U x ∧ ‖α₂ s‖ ≤ a2U x ∧ Lq x / 2 - 3 / x ≤ (α s).re := by
  have hpi := Real.pi_pos
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hR : 0 < x / 2 := by positivity
  obtain ⟨g1, g2⟩ := geom him
  have hu := norm_le_geom him hre
  have hL0 : x / (4 * Real.pi) ≤ ‖s‖ / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right g1 hpi.le]
  have h1 : 1 ≤ x / (4 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hlog_lo : Lq x ≤ Real.log (‖s‖ / (2 * Real.pi)) := Real.log_le_log (by linarith) hL0
  have hlog_hi : Real.log (‖s‖ / (2 * Real.pi)) ≤ Real.log ((x / 2 + 3) / (2 * Real.pi)) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right hu (by positivity))
  have hLq0 : 0 ≤ Lq x := Real.log_nonneg h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := norm_α_le hR g1 g2
    rw [abs_of_nonneg (by linarith)] at this
    have e : 1 / (2 * (x / 2)) + 1 / (x / 2) = 3 / x := by field_simp; ring
    unfold aU
    linarith
  · have := norm_α₁_le hR g1 g2
    have e : 1 / (2 * (x / 2)) + 3 / (2 * (x / 2) ^ 2) = a1U x := by unfold a1U; field_simp; ring
    linarith
  · have := norm_α₂_le hR g1 g2
    have e : 3 / (x / 2) ^ 3 + 1 / (2 * (x / 2) ^ 2) = a2U x := by unfold a2U; field_simp; ring
    linarith
  · have := re_α_ge_gen hR g1 g2
    have e : 3 / (2 * (x / 2)) = 3 / x := by field_simp
    linarith

/-- **`β`, `β'` on the same region** (`t ≥ 0`). -/
theorem beta_bounds {t : ℝ} (ht : 0 ≤ t) {s : ℂ} {x : ℝ} (hx : 4 * Real.pi ≤ x) (him : |s.im| = x / 2)
    (hre : |s.re| ≤ 3) :
    ‖β t s‖ ≤ bU t x ∧ ‖β₁ t s‖ ≤ b1U t x ∧ Lq x / 2 - 3 / x - t / 2 * (aU x * a1U x) ≤ (β t s).re := by
  obtain ⟨h0, h1, h2, h3⟩ := alpha_bounds hx him hre
  have n0 := norm_nonneg (α s)
  have n1 := norm_nonneg (α₁ s)
  have n2 := norm_nonneg (α₂ s)
  have ht2 : 0 ≤ t / 2 := by positivity
  have hp : ‖α s * α₁ s‖ ≤ aU x * a1U x := by
    rw [norm_mul]; exact mul_le_mul h0 h1 n1 (n0.trans h0)
  have hq : ‖α₁ s ^ 2 + α s * α₂ s‖ ≤ a1U x ^ 2 + aU x * a2U x := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_pow]; exact pow_le_pow_left₀ n1 h1 2
    · rw [norm_mul]; exact mul_le_mul h0 h2 n2 (n0.trans h0)
  have eβ : β t s = α s + (t : ℂ) / 2 * (α s * α₁ s) := by unfold β; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [eβ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_t2 ht]
    unfold bU
    gcongr
  · unfold β₁ b1U
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_t2 ht]
    gcongr
  · rw [eβ, add_re, re_t2_mul]
    have := (abs_le.mp (abs_re_le_norm (α s * α₁ s))).1
    nlinarith [mul_le_mul_of_nonneg_left (hp.trans' (le_refl _)) ht2]

/-! ### The point `z = x + iy` -/

lemma re_vOf (z : ℂ) : (vOf z).re = (1 - z.im) / 2 := by
  rw [vOf, sub_re, one_re, re_wOf]; ring

lemma w_geom {z : ℂ} (hx : 0 ≤ z.re) (hy0 : -1 ≤ z.im) (hy5 : z.im ≤ 5) :
    |(wOf z).im| = z.re / 2 ∧ |(wOf z).re| ≤ 3 := by
  rw [im_wOf, re_wOf]
  refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rw [abs_of_nonpos (by linarith)]; ring

lemma v_geom {z : ℂ} (hx : 0 ≤ z.re) (hy0 : -1 ≤ z.im) (hy5 : z.im ≤ 5) :
    |(vOf z).im| = z.re / 2 ∧ |(vOf z).re| ≤ 3 := by
  rw [im_vOf, re_vOf]
  refine ⟨abs_of_nonneg (by linarith), abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma seg_geom {z : ℂ} (hx : 0 ≤ z.re) (_hy0 : 0 ≤ z.im) (hy5 : z.im ≤ 5) {τ : ℝ} (hτ : τ ∈ Icc 0 z.im) :
    |(wOf z - z.im + τ).im| = z.re / 2 ∧ |(wOf z - z.im + τ).re| ≤ 3 := by
  simp only [add_im, sub_im, ofReal_im, add_re, sub_re, ofReal_re, im_wOf, re_wOf]
  refine ⟨?_, abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  rw [sub_zero, add_zero, abs_of_nonpos (by linarith)]; ring

/-- **Normalizer and argument bounds at `z`** (`x = Re z ≥ 4π`, `1 < Im z ≤ 5`, `t ≥ 0`). -/
theorem point_bounds {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hx : 4 * Real.pi ≤ z.re) (hy : 1 < z.im)
    (hy5 : z.im ≤ 5) :
    Lq z.re / 4 - t / 4 * (aU z.re * a1U z.re) ≤ -(logDeriv (Bt t) z).im ∧
    ‖deriv (logDeriv (Bt t)) z‖ ≤ b1U t z.re / 4 ∧
    ‖deriv (sB t) z‖ ≤ (1 + t / 2 * a1U z.re) / 2 ∧
    ‖deriv (deriv (sB t)) z‖ ≤ t / 8 * a2U z.re ∧
    ‖deriv (sA t) z‖ ≤ (1 + t / 2 * a1U z.re) / 2 ∧
    ‖deriv (deriv (sA t)) z‖ ≤ t / 8 * a2U z.re ∧
    (1 + z.im) / 2 + t * Lq z.re / 4 ≤ (sB t z).re ∧
    (1 - z.im) / 2 + t / 2 * (Lq z.re / 2 - 3 / z.re) ≤ (sA t z).re := by
  have hpi := Real.pi_pos
  have hx0 : 0 < z.re := lt_of_lt_of_le (by positivity) hx
  obtain ⟨wi, wr⟩ := w_geom hx0.le (by linarith) hy5
  obtain ⟨vi, vr⟩ := v_geom hx0.le (by linarith) hy5
  obtain ⟨wa, wa1, wa2, -⟩ := alpha_bounds hx wi wr
  obtain ⟨-, wb1, -⟩ := beta_bounds ht hx wi wr
  obtain ⟨-, va1, va2, vre⟩ := alpha_bounds hx vi vr
  obtain ⟨n1, n2, n3, n4⟩ := normalizer_bounds ht hy
  have hαw := re_α_wOf_ge hy hx0
  have ht2 : 0 ≤ t / 2 := by positivity
  have ha1 := norm_nonneg (α₁ (wOf z))
  have ha0 := norm_nonneg (α (wOf z))
  obtain ⟨d1, d2⟩ := deriv_sA t hx0.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ‖α (wOf z)‖ * ‖α₁ (wOf z)‖ ≤ aU z.re * a1U z.re := mul_le_mul wa wa1 ha1 (ha0.trans wa)
    unfold Lq
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ t / 4)]
  · rw [n2]; gcongr
  · refine n3.trans ?_; gcongr
  · rw [n4]; gcongr
  · rw [d1, norm_mul, show ‖I / 2‖ = 1 / 2 by rw [norm_div, norm_I, Complex.norm_two]]
    have : ‖1 + (t : ℂ) / 2 * α₁ (vOf z)‖ ≤ 1 + t / 2 * a1U z.re := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_t2 ht]; gcongr
    linarith
  · rw [d2, norm_mul, norm_neg, show ‖(t : ℂ) / 8‖ = t / 8 by
      rw [norm_div, norm_real, Real.norm_of_nonneg ht]; norm_num]
    gcongr
  · unfold sB
    rw [add_re, re_t2_mul, re_wOf]
    unfold Lq at *
    nlinarith [mul_le_mul_of_nonneg_left hαw ht2]
  · unfold sA
    rw [add_re, re_t2_mul, re_vOf]
    nlinarith [mul_le_mul_of_nonneg_left vre ht2]

/-- The rate `m` of `|γ| ≤ e^{−my}`. -/
def mγ (t x : ℝ) : ℝ := Lq x / 2 - 3 / x - t / 2 * (aU x * a1U x)
/-- `G₀ = e^{−m y}`. -/
def G0 (t x y : ℝ) : ℝ := Real.exp (-(mγ t x * y))

/-- **`|γ|`, `|γ'|`, `|γ''|` at `z`** (`x = Re z ≥ 4π`, `0 ≤ Im z ≤ 5`, `t ≥ 0`). -/
theorem gam_bounds {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hx : 4 * Real.pi ≤ z.re) (hy : 0 ≤ z.im) (hy5 : z.im ≤ 5) :
    ‖gam t z‖ ≤ G0 t z.re z.im ∧ ‖deriv (gam t) z‖ ≤ bU t z.re * G0 t z.re z.im ∧
    ‖deriv (deriv (gam t)) z‖ ≤ (b1U t z.re / 2 + bU t z.re ^ 2) * G0 t z.re z.im := by
  have hpi := Real.pi_pos
  have hx0 : 0 < z.re := lt_of_lt_of_le (by positivity) hx
  have g0 : ‖gam t z‖ ≤ G0 t z.re z.im :=
    norm_gam_le t hx0.ne' hy fun τ hτ => by
      obtain ⟨si, sr⟩ := seg_geom hx0.le hy hy5 hτ
      exact (beta_bounds ht hx si sr).2.2
  obtain ⟨wi, wr⟩ := w_geom hx0.le (by linarith) hy5
  obtain ⟨vi, vr⟩ := v_geom hx0.le (by linarith) hy5
  obtain ⟨bw, b1w, -⟩ := beta_bounds ht hx wi wr
  obtain ⟨bv, b1v, -⟩ := beta_bounds ht hx vi vr
  have hb : ‖bγ t z‖ ≤ bU t z.re := by
    unfold bγ
    rw [norm_mul, show ‖I / 2‖ = 1 / 2 by rw [norm_div, norm_I, Complex.norm_two]]
    have := norm_add_le (β t (vOf z)) (β t (wOf z))
    linarith
  obtain ⟨d1, d2⟩ := deriv2_gam t hx0.ne'
  have nG := norm_nonneg (gam t z)
  refine ⟨g0, ?_, ?_⟩
  · rw [d1, norm_mul]; exact mul_le_mul hb g0 nG ((norm_nonneg _).trans hb)
  · rw [d2, norm_mul]
    have hc : ‖-(β₁ t (vOf z) - β₁ t (wOf z)) / 4 + bγ t z ^ 2‖ ≤ b1U t z.re / 2 + bU t z.re ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
        have := norm_sub_le (β₁ t (vOf z)) (β₁ t (wOf z))
        linarith
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    exact mul_le_mul hc g0 nG ((norm_nonneg _).trans hc)

/-! ### Numerics at HB's `X` -/

/-- HB's `X = 6·10¹⁰ + 83952 − 1/2` (main.tex:157). -/
def X : ℝ := 6 * 10 ^ 10 + 83952 - 1 / 2

lemma X_pos : 0 < X := by norm_num [X]

/-- `e^{0.2864} ≤ 1.33163` (6-term series + remainder). -/
lemma exp_frac_le : Real.exp (2864 / 10000) ≤ 1.33163 := by
  have h := Real.exp_bound (x := 2864 / 10000) (by norm_num [abs_of_pos]) (n := 6) (by norm_num)
  have h2 := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h2
  linarith

/-- **HB's floor `L/4 > 5.5716`** at `X` (main.tex:1496-1500). -/
lemma Lq_X : 4 * 5.5716 ≤ Lq X := by
  have hpi := Real.pi_pos
  have hpi6 := Real.pi_lt_d6
  unfold Lq
  rw [Real.le_log_iff_exp_le (by unfold X; positivity)]
  have e : Real.exp (4 * 5.5716) = Real.exp 1 ^ 22 * Real.exp (2864 / 10000) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  have h1 : Real.exp 1 ^ 22 ≤ 2.7182818286 ^ 22 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 22
  have h2 : 2.7182818286 ^ 22 * 1.33163 ≤ X / (4 * 3.141593) := by norm_num [X]
  have h3 : X / (4 * 3.141593) ≤ X / (4 * Real.pi) :=
    div_le_div_of_nonneg_left X_pos.le (by positivity) (by linarith)
  calc Real.exp 1 ^ 22 * Real.exp (2864 / 10000) ≤ 2.7182818286 ^ 22 * 1.33163 :=
        mul_le_mul h1 exp_frac_le (Real.exp_pos _).le (by positivity)
    _ ≤ _ := h2.trans h3

lemma Lq_mono {x : ℝ} (hx : X ≤ x) : Lq X ≤ Lq x := by
  unfold Lq
  exact Real.log_le_log (by have := X_pos; positivity) (div_le_div_of_nonneg_right hx (by positivity))

lemma Q_ge {x : ℝ} (hx : X ≤ x) : 69098 ^ 2 ≤ x / (4 * Real.pi) := by
  have hpi := Real.pi_pos
  have hpi6 := Real.pi_lt_d6
  calc (69098 : ℝ) ^ 2 ≤ X / (4 * 3.141593) := by norm_num [X]
    _ ≤ X / (4 * Real.pi) := div_le_div_of_nonneg_left X_pos.le (by positivity) (by linarith)
    _ ≤ x / (4 * Real.pi) := div_le_div_of_nonneg_right hx (by positivity)

/-- **HB's `N ≥ N_* = 69098`** for `x ≥ X` (main.tex:1496-1500). -/
lemma Nz_ge {t x : ℝ} (ht : 0 ≤ t) (hx : X ≤ x) : 69098 ≤ Nz t x := by
  unfold Nz
  apply Nat.le_floor
  push_cast
  apply Real.le_sqrt_of_sq_le
  have := Q_ge hx
  linarith [show 0 ≤ t / 16 by positivity]

lemma fourpi_le_X : 4 * Real.pi ≤ X := by
  have := Real.pi_lt_d6; norm_num [X]; linarith

lemma log_X_le : Real.log X ≤ 26 := by
  rw [Real.log_le_iff_le_exp X_pos]
  have h : (2.7182818283 : ℝ) ^ 26 ≤ Real.exp 1 ^ 26 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 26
  have e : Real.exp 1 ^ 26 = Real.exp 26 := by rw [← Real.exp_nat_mul]; norm_num
  calc X ≤ (2.7182818283 : ℝ) ^ 26 := by norm_num [X]
    _ ≤ Real.exp 1 ^ 26 := h
    _ = Real.exp 26 := e

/-- `aU x ≤ 16 + x/(2X)` for `x ≥ X` (concavity of `log`). -/
lemma aU_le {x : ℝ} (hx : X ≤ x) : aU x ≤ 16 + x / (2 * X) := by
  have hX := X_pos
  have hx0 : 0 < x := hX.trans_le hx
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_gt_three
  have hpi6 := Real.pi_lt_d6
  have hXbig : (100 : ℝ) ≤ X := by norm_num [X]
  have l1 : Real.log ((x / 2 + 3) / (2 * Real.pi)) ≤ Real.log x := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have l2 : Real.log x - Real.log X ≤ x / X - 1 := by
    rw [← Real.log_div hx0.ne' hX.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have l3 : 3 / x ≤ 1 := by rw [div_le_one hx0]; linarith
  have e : x / (2 * X) = (x / X) / 2 := by ring
  unfold aU
  have := log_X_le
  linarith

lemma X_ge : (6 * 10 ^ 10 : ℝ) ≤ X := by norm_num [X]

lemma aU_nonneg {x : ℝ} (hx : X ≤ x) : 0 ≤ aU x := by
  have hX := X_pos
  have hx0 : 0 < x := hX.trans_le hx
  have hXbig : (100 : ℝ) ≤ X := by norm_num [X]
  have hpi := Real.pi_pos
  have hpi6 := Real.pi_lt_d6
  have : 0 ≤ Real.log ((x / 2 + 3) / (2 * Real.pi)) := by
    apply Real.log_nonneg; rw [le_div_iff₀ (by positivity)]; nlinarith
  unfold aU; positivity

/-- **The small terms at `x ≥ X`.** -/
lemma small_X {x : ℝ} (hx : X ≤ x) :
    a1U x ≤ 1 / 10 ^ 10 ∧ a2U x ≤ 1 / 10 ^ 21 ∧ aU x * a1U x ≤ 1 / 10 ^ 9 ∧ aU x * a2U x ≤ 1 / 10 ^ 19 := by
  have hX := X_pos
  have hX6 := X_ge
  have hx0 : 0 < x := hX.trans_le hx
  have hx6 : (6 * 10 ^ 10 : ℝ) ≤ x := hX6.trans hx
  have k1 : 6 / x ^ 2 ≤ 1 / x := by
    rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith
  have k2 : 24 / x ^ 3 ≤ 1 / x ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg x]
  have h1 : a1U x ≤ 2 / x := by
    have e : 2 / x = 1 / x + 1 / x := by ring
    unfold a1U; linarith
  have h2 : a2U x ≤ 3 / x ^ 2 := by
    have e : 3 / x ^ 2 = 1 / x ^ 2 + 2 / x ^ 2 := by ring
    unfold a2U; linarith
  have i1 : 2 / x ≤ 2 / X := by gcongr
  have i2 : 3 / x ^ 2 ≤ 3 / X ^ 2 := by gcongr
  have ha := aU_le hx
  have ha0 := aU_nonneg hx
  have n1 : 0 ≤ a1U x := by unfold a1U; positivity
  have n2 : 0 ≤ a2U x := by unfold a2U; positivity
  have p1 : aU x * a1U x ≤ 33 / X :=
    calc aU x * a1U x ≤ (16 + x / (2 * X)) * (2 / x) := mul_le_mul ha h1 n1 (by positivity)
      _ = 32 / x + 1 / X := by field_simp; ring
      _ ≤ 32 / X + 1 / X := by gcongr
      _ = 33 / X := by ring
  have p2 : aU x * a2U x ≤ 50 / X ^ 2 :=
    calc aU x * a2U x ≤ (16 + x / (2 * X)) * (3 / x ^ 2) := mul_le_mul ha h2 n2 (by positivity)
      _ = 48 / x ^ 2 + 3 / (2 * X * x) := by field_simp; ring
      _ ≤ 48 / X ^ 2 + 3 / (2 * X * X) := by gcongr
      _ = 49.5 / X ^ 2 := by field_simp; ring
      _ ≤ 50 / X ^ 2 := by gcongr; norm_num
  have q1 : 2 / X ≤ 1 / 10 ^ 10 := by rw [div_le_div_iff₀ hX (by norm_num)]; linarith
  have q2 : 3 / X ^ 2 ≤ 1 / 10 ^ 21 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have q3 : 33 / X ≤ 1 / 10 ^ 9 := by rw [div_le_div_iff₀ hX (by norm_num)]; linarith
  have q4 : 50 / X ^ 2 ≤ 1 / 10 ^ 19 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  exact ⟨h1.trans (i1.trans q1), h2.trans (i2.trans q2), p1.trans q3, p2.trans q4⟩

/-- HB's heat gain (main.tex:1112-1116): `log n ≤ L/2 + 1/(80Q)` for `1 ≤ n ≤ N(t,x)`, `0 ≤ t ≤ 1/5`. -/
lemma log_le_of_le_Nz {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ Nz t x) : Real.log n ≤ Lq x / 2 + 1 / 10 ^ 9 := by
  have hpi := Real.pi_pos
  have hQ := Q_ge hx
  set Q := x / (4 * Real.pi) with hQdef
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs : (n : ℝ) ≤ Real.sqrt (Q + t / 16) := by
    have : (n : ℝ) ≤ (Nz t x : ℝ) := by exact_mod_cast hn
    refine this.trans ?_
    unfold Nz
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have l1 : Real.log n ≤ Real.log (Real.sqrt (Q + t / 16)) := Real.log_le_log hn0 hs
  rw [Real.log_sqrt (by positivity)] at l1
  have l2 : Real.log (Q + t / 16) - Real.log Q ≤ (Q + t / 16) / Q - 1 := by
    rw [← Real.log_div (by positivity) hQ0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have l3 : (Q + t / 16) / Q - 1 = t / 16 / Q := by field_simp; ring
  have l4 : t / 16 / Q ≤ 2 / 10 ^ 9 := by
    rw [div_le_iff₀ hQ0]; nlinarith
  have : Lq x = Real.log Q := rfl
  linarith

/-! ### HB's Prop. two-density for `x ≥ X` -/

/-- `σ_p = (1+p)/2 = 81/40`. -/
lemma sigma_p : (1 + p) / 2 = 81 / 40 := by norm_num [p]

/-- HB's `u = σ_p + 5.57t⁻`, `u₈ = σ_p + 2.78t⁻`. -/
def uR (tm : ℝ) : ℝ := 81 / 40 + 5.57 * tm
/-- `u₈`. -/
def u8R (tm : ℝ) : ℝ := 81 / 40 + 2.78 * tm
/-- The reflected-sum exponent `σ_A = (1−p)/2 + (t/2)(L/2 − 3/x) ≤ Re s_A`. -/
def σA (t x : ℝ) : ℝ := (1 - p) / 2 + t / 2 * (Lq x / 2 - 3 / x)
/-- `G₁`, `G₂` (bounds for `|γ'|`, `|γ''|`). -/
def G1 (t x : ℝ) : ℝ := bU t x * G0 t x p
/-- `G₂`. -/
def G2 (t x : ℝ) : ℝ := (b1U t x / 2 + bU t x ^ 2) * G0 t x p

/-- HB's `c₁ = 1/2 + 10⁻¹⁰`. -/
def c1 : ℝ := 1 / 2 + 1 / 10 ^ 10
/-- HB's `c₂ = 1/4 + 10⁻¹⁰`. -/
def c2 : ℝ := 1 / 4 + 1 / 10 ^ 10
/-- `|s''| ≤ 10⁻²⁰`. -/
def κs : ℝ := 1 / 10 ^ 20

/-- **HB's Prop. two-density at `x ≥ X`** (main.tex:1065-1185), every normalizer-side number discharged.
For `0 ≤ t⁻ ≤ t ≤ t⁺ ≤ 1/5`, `x ≥ X`, `ApproxDisk X`, `psiS u ≤ 1` and the budget inequalities
(`e₀ ≥ δ₀ + G₀A₀ + 10⁻⁶`, ..., `ε_j` as in HB (new-errors) with `Z = Zs u`, `ψ = psiS u`, `ψ₂ = psi2S u`):
`S(x,p,t) ≥ 5.5716 − 10⁻⁶ − c₁ψ − ε₁/(1−ε₀)` and `∂_pS(x,p,t) ≤ c₂ψ₂ + ε₂/(1−ε₀) + (ε₁/(1−ε₀))² + 2·10⁻¹⁰`. -/
theorem twoDensity_X {tm tp t x : ℝ} (htm : 0 ≤ tm) (htmt : tm ≤ t) (htp : t ≤ tp) (htp5 : tp ≤ 1 / 5)
    (hx : X ≤ x) (happ : ApproxDisk X) {e0 e1 e2 ε0 ε1 ε2 : ℝ} (hψ : psiS (uR tm) ≤ 1)
    (he0 : Dj tp (uR tm) (u8R tm) 65536 0 + G0 t x p * Aj t (Nz t x) (σA t x) 0 + 1 / 10 ^ 6 ≤ e0)
    (he1 : c1 * Dj tp (uR tm) (u8R tm) 65536 1 +
      (G1 t x * Aj t (Nz t x) (σA t x) 0 + G0 t x p * (c1 * Aj t (Nz t x) (σA t x) 1)) + 4 / 10 ^ 5 ≤ e1)
    (he2 : c2 * Dj tp (uR tm) (u8R tm) 65536 2 + κs * Dj tp (uR tm) (u8R tm) 65536 1 +
      (G2 t x * Aj t (Nz t x) (σA t x) 0 + 2 * (G1 t x * (c1 * Aj t (Nz t x) (σA t x) 1)) +
        G0 t x p * (c2 * Aj t (Nz t x) (σA t x) 2 + κs * Aj t (Nz t x) (σA t x) 1)) + 16 / 10 ^ 4 ≤ e2)
    (hε0 : Zs (uR tm) * e0 ≤ ε0) (hε0' : ε0 < 1)
    (hε1 : Zs (uR tm) * (e1 + c1 * psiS (uR tm) * e0) ≤ ε1)
    (hε2 : Zs (uR tm) * (e2 + 2 * (c1 * psiS (uR tm)) * e1 +
      (κs * psiS (uR tm) + c2 * (psi2S (uR tm) + psiS (uR tm) ^ 2)) * e0) ≤ ε2) :
    5.5716 - 1 / 10 ^ 6 - c1 * psiS (uR tm) - ε1 / (1 - ε0) ≤ -(L t ⟨x, p⟩).im ∧
    -(deriv (L t) ⟨x, p⟩).re ≤
      c2 * psi2S (uR tm) + ε2 / (1 - ε0) + (ε1 / (1 - ε0)) ^ 2 + 2 / 10 ^ 10 := by
  have ht : 0 ≤ t := htm.trans htmt
  have ht5 : t ≤ 1 / 5 := htp.trans htp5
  have hX := X_pos
  have hx4 : 4 * Real.pi ≤ x := fourpi_le_X.trans hx
  have hL : 4 * 5.5716 ≤ Lq x := (Lq_X).trans (Lq_mono hx)
  obtain ⟨s1, s2, s3, s4⟩ := small_X hx
  have ha0 := aU_nonneg hx
  have n1 : 0 ≤ a1U x := by have := X_pos; unfold a1U; have : 0 < x := this.trans_le hx; positivity
  have n2 : 0 ≤ a2U x := by have := X_pos; unfold a2U; have : 0 < x := this.trans_le hx; positivity
  have hp1 : 1 < p := by norm_num [p]
  have hp5 : p ≤ 5 := by norm_num [p]
  have hp0 : 0 ≤ p := by norm_num [p]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := point_bounds ht (z := ⟨x, p⟩) hx4 hp1 hp5
  obtain ⟨g0, g1, g2⟩ := gam_bounds ht (z := ⟨x, p⟩) hx4 hp0 hp5
  dsimp only at b1 b2 b3 b4 b5 b6 b7 b8 g0 g1 g2
  obtain ⟨hc, hb⟩ := centre_ok (x := x) (by linarith [Real.pi_gt_three])
  obtain ⟨hE0, hEb⟩ := approxDisk_at happ ⟨ht, ht5⟩ hx
  have ht2 : t / 2 ≤ 1 / 10 := by linarith
  have ta1 : t / 2 * a1U x ≤ 1 / 10 * (1 / 10 ^ 10) := mul_le_mul ht2 s1 n1 (by norm_num)
  -- derivative constants
  have hsd : (1 + t / 2 * a1U x) / 2 ≤ c1 := by unfold c1; norm_num at ta1 ⊢; linarith
  have hsq : ((1 + t / 2 * a1U x) / 2) ^ 2 ≤ c2 := by
    have h0 : 0 ≤ (1 + t / 2 * a1U x) / 2 := by positivity
    have h1 : (1 + t / 2 * a1U x) / 2 ≤ 1 / 2 + 1 / 10 ^ 11 := by norm_num at ta1 ⊢; linarith
    refine (pow_le_pow_left₀ h0 h1 2).trans ?_
    unfold c2; norm_num
  have hs2 : t / 8 * a2U x ≤ κs := by
    have := mul_le_mul (show t / 8 ≤ 1 / 40 by linarith) s2 n2 (by norm_num)
    unfold κs; norm_num at this ⊢; linarith
  -- the normalizer floor
  have hA : 5.5716 - 1 / 10 ^ 6 ≤ -(logDeriv (Bt t) ⟨x, p⟩).im := by
    refine le_trans ?_ b1
    have := mul_le_mul (show t / 4 ≤ 1 / 20 by linarith) s3 (mul_nonneg ha0 n1) (by norm_num)
    norm_num at this
    linarith
  have hκ : ‖deriv (logDeriv (Bt t)) ⟨x, p⟩‖ + ‖deriv (deriv (sB t)) ⟨x, p⟩‖ * psiS (uR tm) ≤ 2 / 10 ^ 10 := by
    have hb1 : b1U t x / 4 ≤ 1 / 10 ^ 10 := by
      have q0 : a1U x ^ 2 ≤ (1 / 10 ^ 10) ^ 2 := pow_le_pow_left₀ n1 s1 2
      have q1 : a1U x ^ 2 + aU x * a2U x ≤ 2 / 10 ^ 19 := by norm_num at q0 s4 ⊢; linarith
      have q2 := mul_le_mul ht2 q1 (by positivity) (by norm_num)
      unfold b1U; norm_num at q2 s1 ⊢; linarith
    have hψ0 : 0 ≤ psiS (uR tm) := tsum_nonneg fun _ => norm_nonneg _
    have : ‖deriv (deriv (sB t)) (⟨x, p⟩ : ℂ)‖ * psiS (uR tm) ≤ κs * 1 :=
      mul_le_mul (b4.trans hs2) hψ hψ0 (by unfold κs; norm_num)
    unfold κs at this
    norm_num at this
    linarith
  -- arguments
  have hsBre : 81 / 40 + t * Lq x / 4 ≤ (sB t ⟨x, p⟩).re := by rw [← sigma_p]; exact b7
  have htL : t * (4 * 5.5716) ≤ t * Lq x := mul_le_mul_of_nonneg_left hL ht
  have hu : uR tm ≤ (sB t ⟨x, p⟩).re := by unfold uR; linarith
  have hu8 : u8R tm ≤ (sB t ⟨x, p⟩).re := by unfold u8R; linarith
  have hN : (65536 : ℕ) ≤ Nz t x := le_trans (by norm_num) (Nz_ge ht hx)
  have hgain : ∀ n : ℕ, 65536 < n → n ≤ Nz t x → t * Real.log n / 4 ≤ (sB t ⟨x, p⟩).re - u8R tm := by
    intro n hn1 hn2
    have h := log_le_of_le_Nz ht ht5 hx (by omega) hn2
    have h2 := mul_le_mul_of_nonneg_left h ht
    have e : t * (Lq x / 2 + 1 / 10 ^ 9) = t * Lq x / 2 + t / 10 ^ 9 := by ring
    rw [e] at h2
    unfold u8R
    linarith
  exact twoDensity_point (N := Nz t x) (N1 := 65536) (tp := tp) ht hc hb
    (κ := 2 / 10 ^ 10) (A := 5.5716 - 1 / 10 ^ 6) (σA := σA t x) (G0 := G0 t x p) (G1 := G1 t x)
    (G2 := G2 t x) (c1 := c1) (c2 := c2) (κs := κs) (cA1 := c1) (cA2 := c2) (κA := κs)
    hE0 hEb htp hu hu8 (by unfold u8R; norm_num; linarith) (by unfold uR; norm_num; linarith) hN hgain
    (b3.trans hsd) ((pow_le_pow_left₀ (norm_nonneg _) b3 2).trans hsq) (b4.trans hs2)
    b8 (b5.trans hsd) ((pow_le_pow_left₀ (norm_nonneg _) b5 2).trans hsq)
    (b6.trans hs2) g0 g1 g2 hA hκ he0 he1 he2 hε0 hε0' hε1 hε2

end DbnConverse.HeatFlow.PointBounds
