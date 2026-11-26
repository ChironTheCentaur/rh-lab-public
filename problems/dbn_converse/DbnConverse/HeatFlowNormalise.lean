import DbnConverse.HeatFlowSummand

/-!
# Heat-flow rung D4d-6a: `NormaliseR` proved

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed; main.tex sha256 143b57ba…), proof of Lemma approx,
main.tex:468-503 ("Normalize (R) by `B_t`"). D4d-3 (`HeatFlowApprox.lean`) carried it as the named statement
`Approx.NormaliseR`:
for `0 ≤ t ≤ 1/5`, `x ≥ 6·10¹⁰`, `3 ≤ y ≤ 6`, `T' = x/2 + πt/8`, `s₊ = (1+y)/2 + ix/2`,
`e^{tπ²/64}|M₀(iT')| ≤ 2 Q^{−(1+y)/4} e^{−tL²/16} |M_t(s₊)|`. This file proves it with no hypotheses
(`normaliseR`), on HB's full range `3 ≤ y ≤ 6`.

How. With the branch `GM` of `log M₀` (D4d-5b, `M₀ = (√(2π)/16) e^{GM}`, `GM' = α` off the real axis) the claim is
an inequality between real parts of exponents, and it has a full `log 2 ≈ 0.693` of room:
* `Δ = s₊ − iT' = σ₊ − iπt/8`, `‖Δ‖ ≤ 4`. Along the segment `iT' + τΔ`, `τ ∈ [0,1]`, the imaginary part stays
  `≥ x/2`, so `‖α'‖ ≤ 1/x + 6/x²` and `‖GM(s₊) − GM(iT') − Δα(iT')‖ ≤ ‖Δ‖²(1/x + 6/x²)` (`GM_taylor`, two mean-value
  steps; HB use second-order Taylor, which is not needed at this slack).
* `Re(Δ α(iT')) = σ₊ Re α(iT') + (πt/8) Im α(iT')` with `Re α ≥ L/2 − 3/x` whenever `Im s ≥ x/2`
  (`re_α_ge_of_im`) and `|Im α| ≤ 8/5` (`abs_im_α_le`).
* `Re(tα(s₊)²/4) = t((Re α)² − (Im α)²)/4 ≥ tL²/16 − 3tL/(4x) − 16t/25`.
HB cancel the three `tπ²` terms exactly (using `arg(iT') = π/2`) and get an exponent error below `10⁻⁶`; here the
`Im α` terms are bounded crudely, and the total loss is at most `πt/5 + 16t/25 + tπ²/64 + 3t/4 + 50/x < 0.44 < log 2`
(the `3t/4` from `L/x ≤ 1`).

Consequences: `approxDisk_of_props''''` and `deBruijnNewmanConstant_le_heatFlow_of_approxProps''''` drop
`NormaliseR` (four named statements remain: `RSFormula`, `RSResidues`, `AriasRS`, `RemainderFromArias`).
-/

open Complex Set
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Normalise

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.PointBounds
  DbnConverse.HeatFlow.Summand DbnConverse.HeatFlow

/-! ### `α` above the line `Im s = x/2` -/

lemma norms_of_im {s : ℂ} {x : ℝ} (him : x / 2 ≤ s.im) : x / 2 ≤ ‖s‖ ∧ x / 2 ≤ ‖s - 1‖ := by
  constructor
  · exact him.trans ((le_abs_self _).trans (abs_im_le_norm s))
  · have := abs_im_le_norm (s - 1)
    rw [sub_im, one_im, sub_zero] at this
    exact him.trans ((le_abs_self _).trans this)

/-- `Re α(s) ≥ L/2 − 3/x` whenever `Im s ≥ x/2`, any real part. -/
lemma re_α_ge_of_im {s : ℂ} {x : ℝ} (hx : 4 * π ≤ x) (him : x / 2 ≤ s.im) :
    Lq x / 2 - 3 / x ≤ (α s).re := by
  have hpi := Real.pi_pos
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hR : (0 : ℝ) < x / 2 := by positivity
  obtain ⟨g1, g2⟩ := norms_of_im him
  have h := re_α_ge_gen hR g1 g2
  have hL : Lq x ≤ Real.log (‖s‖ / (2 * π)) := by
    unfold Lq
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right g1 hpi.le]
  have e : 3 / (2 * (x / 2)) = 3 / x := by field_simp
  linarith

/-- `‖α'(s)‖ ≤ 1/x + 6/x²` whenever `Im s ≥ x/2`. -/
lemma norm_α₁_of_im {s : ℂ} {x : ℝ} (hx : 0 < x) (him : x / 2 ≤ s.im) : ‖α₁ s‖ ≤ 1 / x + 6 / x ^ 2 := by
  have hR : (0 : ℝ) < x / 2 := by positivity
  obtain ⟨g1, g2⟩ := norms_of_im him
  have := norm_α₁_le hR g1 g2
  have e : 1 / (2 * (x / 2)) + 3 / (2 * (x / 2) ^ 2) = 1 / x + 6 / x ^ 2 := by field_simp; ring
  linarith

/-- First-order Taylor of `GM` along a segment staying above `Im s = x/2`:
`‖GM(s₀ + Δ) − GM(s₀) − Δα(s₀)‖ ≤ ‖Δ‖²(1/x + 6/x²)`. -/
lemma GM_taylor {s0 Δ : ℂ} {x : ℝ} (hx : 0 < x) (him : ∀ τ ∈ Icc (0 : ℝ) 1, x / 2 ≤ (s0 + τ * Δ).im) :
    ‖GM (s0 + Δ) - GM s0 - Δ * α s0‖ ≤ ‖Δ‖ ^ 2 * (1 / x + 6 / x ^ 2) := by
  set C := 1 / x + 6 / x ^ 2 with hC
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, (s0 + τ * Δ).im ≠ 0 := fun τ hτ => by
    have := him τ hτ; intro h; rw [h] at this; linarith
  have hp : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => s0 + (τ : ℂ) * Δ) Δ τ := by
    intro τ
    have := (((hasDerivAt_id (τ : ℂ)).mul_const Δ).const_add s0).comp_ofReal
    simpa using this
  have lip : ∀ τ ∈ Icc (0 : ℝ) 1, ‖α (s0 + τ * Δ) - α s0‖ ≤ ‖Δ‖ * C * τ := by
    intro τ hτ
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun τ : ℝ => α (s0 + τ * Δ))
      (f' := fun τ => α₁ (s0 + τ * Δ) * Δ) (C := ‖Δ‖ * C)
      (fun y hy => by
        have := HasDerivAt.comp (h₂ := α) y (hasDerivAt_α_im (hne y hy)) (hp y)
        exact this.hasDerivWithinAt)
      (fun y hy => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_α₁_of_im hx (him y (Ico_subset_Icc_self hy))) (norm_nonneg _))
      τ hτ
    simpa using this
  have hdl : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => (τ : ℂ) * (Δ * α s0)) (Δ * α s0) τ := by
    intro τ
    have := ((hasDerivAt_id (τ : ℂ)).mul_const (Δ * α s0)).comp_ofReal
    simpa using this
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun τ : ℝ => GM (s0 + τ * Δ) - τ * (Δ * α s0))
    (f' := fun τ => (α (s0 + τ * Δ) - α s0) * Δ) (C := ‖Δ‖ * C * ‖Δ‖)
    (fun y hy => by
      have h1 := ((hasDerivAt_GM (hne y hy)).comp y (hp y)).sub (hdl y)
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      ring)
    (fun y hy => by
      rw [norm_mul]
      have h1 := lip y (Ico_subset_Icc_self hy)
      have hC0 : 0 ≤ ‖Δ‖ * C := by rw [hC]; positivity
      have h2 : ‖Δ‖ * C * y ≤ ‖Δ‖ * C := by
        have := hy.2.le
        nlinarith
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _))
    1 (by simp)
  have e : GM (s0 + Δ) - GM s0 - Δ * α s0 =
      (fun τ : ℝ => GM (s0 + τ * Δ) - τ * (Δ * α s0)) 1 - (fun τ : ℝ => GM (s0 + τ * Δ) - τ * (Δ * α s0)) 0 := by
    simp; ring
  rw [e]
  calc _ ≤ ‖Δ‖ * C * ‖Δ‖ * (1 - 0) := this
    _ = ‖Δ‖ ^ 2 * C := by ring

/-! ### Norms of `M₀` and `M_t` through `GM` -/

lemma norm_M0_eq {s : ℂ} (h : s.im ≠ 0) : ‖M0 s‖ = Real.sqrt (2 * π) / 16 * Real.exp (GM s).re := by
  rw [M0_eq_exp_GM h, norm_mul, Complex.norm_exp, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  norm_num

lemma norm_Mt_eq (t : ℝ) {s : ℂ} (h : s.im ≠ 0) :
    ‖Mt t s‖ = Real.sqrt (2 * π) / 16 * Real.exp (GM s).re *
      Real.exp (t * ((α s).re ^ 2 - (α s).im ^ 2) / 4) := by
  unfold Mt
  rw [norm_mul, norm_M0_eq h, Complex.norm_exp]
  congr 2
  simp [sq, Complex.mul_re]

/-! ### `NormaliseR` -/

lemma one_le_Lq {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : 1 ≤ Lq x := by
  unfold Lq
  have hpi := Real.pi_lt_d2
  have he := Real.exp_one_lt_d9
  rw [← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos 1)
  rw [le_div_iff₀ (by positivity)]
  have h1 : Real.exp 1 * (4 * π) < 3 * (4 * 3.15) := by
    have := Real.pi_pos; have := Real.exp_pos 1; nlinarith
  linarith

lemma sq_sub_ge {t : ℝ} (ht : 0 ≤ t) (L x : ℝ) :
    t * (L ^ 2 / 4) - t * 3 * (L / x) ≤ t * (L / 2 - 3 / x) ^ 2 := by
  have h : (L / 2 - 3 / x) ^ 2 = L ^ 2 / 4 - 3 * (L / x) + (3 / x) ^ 2 := by ring
  rw [h]
  have := mul_nonneg ht (sq_nonneg (3 / x))
  nlinarith

/-- The real inequality behind `normaliseR`: all the loss fits in `log 2`. -/
lemma key_ineq {t x σ L a b c d G0 P : ℝ} (ht0 : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x)
    (hσ0 : 0 ≤ σ) (hσ7 : σ ≤ 7 / 2) (hL1 : 1 ≤ L) (hLx : L / x ≤ 1) (ha : L / 2 - 3 / x ≤ a)
    (hb : |b| ≤ 8 / 5) (hc : L / 2 - 3 / x ≤ c) (hd : |d| ≤ 8 / 5) (hΨre : -(32 / x) ≤ P) :
    t * π ^ 2 / 64 + G0 ≤ Real.log 2 + (-(σ * L / 2) + -(t * L ^ 2 / 16) +
      (G0 + P + (σ * a + π * t / 8 * b)) + t * (c ^ 2 - d ^ 2) / 4) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have h3x : 3 / x ≤ 1 / 10 ^ 10 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have k1 : σ * (L / 2 - 3 / x) ≤ σ * a := mul_le_mul_of_nonneg_left ha hσ0
  have k2 : -(π * t / 8 * (8 / 5)) ≤ π * t / 8 * b := by
    have := (abs_le.mp hb).1
    have hpt : 0 ≤ π * t / 8 := by positivity
    nlinarith
  have hm0 : 0 ≤ L / 2 - 3 / x := by linarith
  have k3 : t * (L / 2 - 3 / x) ^ 2 ≤ t * c ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hc 2) ht0
  have k4 : t * d ^ 2 ≤ t * (64 / 25) := by
    have := abs_le.mp hd
    have h2 : d ^ 2 ≤ (8 / 5) ^ 2 := sq_le_sq' this.1 this.2
    exact mul_le_mul_of_nonneg_left (by norm_num at h2 ⊢; linarith) ht0
  have k5 : t * (L ^ 2 / 4) - t * 3 * (L / x) ≤ t * (L / 2 - 3 / x) ^ 2 := sq_sub_ge ht0 L x
  have k6 : t * 3 * (L / x) ≤ t * 3 := by
    have := mul_le_mul_of_nonneg_left hLx (by positivity : (0 : ℝ) ≤ t * 3); linarith
  have k7 : σ * (3 / x) ≤ 7 / 2 * (1 / 10 ^ 10) := by
    have : 0 ≤ 3 / x := by positivity
    exact mul_le_mul hσ7 h3x this (by norm_num)
  have k8 : 32 / x ≤ 1 / 10 ^ 9 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have hlog2 := Real.log_two_gt_d9
  have hpt2 : t * π ^ 2 ≤ 1 / 5 * 10 := by
    have h1 : π ^ 2 ≤ 10 := by nlinarith
    calc t * π ^ 2 ≤ 1 / 5 * π ^ 2 := by gcongr
      _ ≤ 1 / 5 * 10 := by gcongr
  have hpt3 : π * t ≤ 3.15 * (1 / 5) := by
    calc π * t ≤ 3.15 * t := by gcongr
      _ ≤ 3.15 * (1 / 5) := by gcongr
  linarith


/-- **HB (R) normalised by `B_t`** (main.tex:468-503), no hypotheses. -/
theorem normaliseR : NormaliseR := by
  intro t ht x hx y hy
  obtain ⟨ht0, ht5⟩ := ht
  obtain ⟨hy3, hy6⟩ := hy
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h4pi : 4 * π ≤ x := by nlinarith
  -- the two points and the step
  set σ : ℝ := (1 + y) / 2 with hσ
  set T' : ℝ := Tp t x with hT'
  set s0 : ℂ := (T' : ℂ) * I with hs0
  set Δ : ℂ := (σ : ℂ) - ((π * t / 8 : ℝ) : ℂ) * I with hΔ
  have hsp : ((σ : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) * I = s0 + Δ := by
    apply Complex.ext <;> simp [hs0, hΔ, hT', Tp]
  have hs0im : s0.im = T' := by simp [hs0]
  have hspim : (s0 + Δ).im = x / 2 := by rw [← hsp]; simp
  have hT'x : x / 2 ≤ T' := by simp only [hT', Tp]; nlinarith
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x / 2 ≤ (s0 + τ * Δ).im := by
    intro τ hτ
    simp only [hs0, hΔ, hT', Tp, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_im, sub_re, mul_re]
    nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) (mul_nonneg hpi0.le ht0)]
  have hne0 : s0.im ≠ 0 := by rw [hs0im]; linarith
  have hne1 : (s0 + Δ).im ≠ 0 := by rw [hspim]; linarith
  -- ‖Δ‖ ≤ 4
  have hΔn : ‖Δ‖ ≤ 4 := by
    have := norm_le_abs_re_add_abs_im Δ
    have hre : Δ.re = σ := by simp [hΔ]
    have him : Δ.im = -(π * t / 8) := by simp [hΔ]
    rw [hre, him, abs_neg, abs_of_nonneg (by rw [hσ]; linarith), abs_of_nonneg (by positivity)] at this
    nlinarith
  -- Taylor
  have hTay := GM_taylor hx0 hseg
  set Ψ := GM (s0 + Δ) - GM s0 - Δ * α s0 with hΨ
  have hC : 1 / x + 6 / x ^ 2 ≤ 2 / x := by
    rw [div_add_div _ _ (ne_of_gt hx0) (by positivity), div_le_div_iff₀ (by positivity) hx0]
    nlinarith
  have hΨre : -(32 / x) ≤ Ψ.re := by
    have h1 := neg_abs_le Ψ.re
    have h2 := abs_re_le_norm Ψ
    have h3 : ‖Δ‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg Δ]
    have h4 : ‖Δ‖ ^ 2 * (1 / x + 6 / x ^ 2) ≤ 16 * (2 / x) :=
      mul_le_mul h3 hC (by positivity) (by norm_num)
    have e : (16 : ℝ) * (2 / x) = 32 / x := by ring
    linarith
  have hG : (GM (s0 + Δ)).re = (GM s0).re + Ψ.re + (σ * (α s0).re + π * t / 8 * (α s0).im) := by
    have : GM (s0 + Δ) = GM s0 + Ψ + Δ * α s0 := by rw [hΨ]; ring
    rw [this]
    simp [hΔ, Complex.mul_re]
  -- α bounds
  set L := Lq x with hL
  have ha := re_α_ge_of_im h4pi (s := s0) (by rw [hs0im]; exact hT'x)
  have hb := abs_im_α_le (s := s0) (x := 2 * T') (by linarith) (by rw [hs0im]; ring)
  have hc := re_α_ge_of_im h4pi (s := s0 + Δ) (by rw [hspim])
  have hd := abs_im_α_le (s := s0 + Δ) hx hspim
  have hL1 := one_le_Lq hx
  have hL2 := Lq_sq_le hx
  have hLx : L / x ≤ 1 := by
    rw [div_le_one hx0]; nlinarith
  have h3x : 3 / x ≤ 1 / 10 ^ 10 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have hσ7 : σ ≤ 7 / 2 := by rw [hσ]; linarith
  have key : t * π ^ 2 / 64 + (GM s0).re ≤
      Real.log 2 + (L * (-((1 + y) / 4)) + -(t * L ^ 2 / 16) + (GM (s0 + Δ)).re +
        t * ((α (s0 + Δ)).re ^ 2 - (α (s0 + Δ)).im ^ 2) / 4) := by
    rw [hG]
    have e1 : L * (-((1 + y) / 4)) = -(σ * L / 2) := by rw [hσ]; ring
    rw [e1]
    exact key_ineq ht0 ht5 hx hσ0 hσ7 hL1 hLx ha hb hc hd hΨre
  -- assemble
  have hk : 0 < Real.sqrt (2 * π) / 16 := by positivity
  have hQ : (x / (4 * π)) ^ (-((1 + y) / 4)) = Real.exp (L * (-((1 + y) / 4))) := by
    rw [Real.rpow_def_of_pos (by positivity), hL, Lq]
  have hM0 : ‖M0 (T' * I)‖ = Real.sqrt (2 * π) / 16 * Real.exp (GM s0).re := norm_M0_eq hne0
  have hMt : ‖Mt t (((1 + y) / 2 : ℝ) + (x / 2 : ℝ) * I)‖ =
      Real.sqrt (2 * π) / 16 * Real.exp (GM (s0 + Δ)).re * Real.exp (t * ((α (s0 + Δ)).re ^ 2 - (α (s0 + Δ)).im ^ 2) / 4) := by
    rw [hsp]; exact norm_Mt_eq t hne1
  rw [hM0, hMt, hQ]
  calc Real.exp (t * π ^ 2 / 64) * (Real.sqrt (2 * π) / 16 * Real.exp (GM s0).re)
      = Real.sqrt (2 * π) / 16 * Real.exp (t * π ^ 2 / 64 + (GM s0).re) := by rw [Real.exp_add]; ring
    _ ≤ Real.sqrt (2 * π) / 16 * Real.exp (Real.log 2 + (L * (-((1 + y) / 4)) + -(t * L ^ 2 / 16) +
          (GM (s0 + Δ)).re + t * ((α (s0 + Δ)).re ^ 2 - (α (s0 + Δ)).im ^ 2) / 4)) := by gcongr
    _ = _ := by
      rw [Real.exp_add, Real.exp_log two_pos, Real.exp_add, Real.exp_add, Real.exp_add]
      ring

/-! ### Consequences -/

/-- **`ApproxDisk X`** from the four remaining named statements. -/
theorem approxDisk_of_props'''' (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS)
    (hRA : RemainderFromArias) : Assembly.ApproxDisk X :=
  Summand.approxDisk_of_props''' hRS hRes hAr hRA normaliseR

/-- D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` replaced by the four remaining named statements. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_approxProps'''' {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma X)
    (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Summand.deBruijnNewmanConstant_le_heatFlow_of_approxProps''' hb1 hb2 hb hhead hRS hRes hAr hRA normaliseR hs hk

end DbnConverse.HeatFlow.Normalise
