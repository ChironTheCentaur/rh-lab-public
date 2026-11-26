import Mathlib

/-
**Heat-flow rung D4c-1: the closing steps of HB's Prop. two-density, in the abstract.**

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed), Prop. two-density (main.tex:1065-1185) bounds
`S = −Im(H_t'/H_t)(x+ip)` from below and `∂_pS = −Re(H_t'/H_t)'(x+ip)` from above by writing
`H_t = B_t F`, `F = ζ(s_B)(1 + ε)` near `z₀ = x + ip`. This file proves the steps of that proof that do not depend
on what `B_t`, `s_B`, `ε` are (main.tex:1153-1185), for any holomorphic `B, s, ε` and any `g` (HB: `g = ζ`):

* `neg_im_ge`, `neg_re_le`: the pointwise algebra giving HB's `C*` and `G*` shapes;
* `logDeriv_decomp`: `H'/H = B'/B + s'(g'/g)(s) + ε'/(1+ε)` and
  `(H'/H)' = (B'/B)' + s''(g'/g)(s) + s'²(g'/g)'(s) + ε''/(1+ε) − (ε'/(1+ε))²` at `z₀`;
* `twoDensity_core`: the two combined: HB's (new-C), (new-G) from pointwise bounds on `B'/B`, `s'`, `s''`,
  `g'/g`, `(g'/g)'` and `ε, ε', ε''` at `z₀`;
* `leibniz_bounds`: HB's `ε₀, ε₁, ε₂` from bounds on `T⁽ʲ⁾` and `ι⁽ʲ⁾` for `ε = Tι` (main.tex:1153-1160).

Nothing here is specific to `H_t`; D4c-2..5 supply the inputs: Euler-product bounds for
`ζ'/ζ`, `1/ζ`, the normalizer bounds, the `T` bounds, and the 24-row scalar table. No hypotheses, no `sorry`.
-/

open Complex Filter Topology

noncomputable section

namespace DbnConverse.HeatFlow.TwoDensity

/-! ### Pointwise algebra (main.tex:1162-1185, last step) -/

lemma norm_one_add_ge {e : ℂ} {ε : ℝ} (he : ‖e‖ ≤ ε) : 1 - ε ≤ ‖1 + e‖ := by
  have := norm_sub_norm_le (1 : ℂ) (-e)
  simp only [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

lemma norm_div_one_add_le {e0 e1 : ℂ} {ε0 ε1 : ℝ} (he0 : ‖e0‖ ≤ ε0) (hε0 : ε0 < 1) (he1 : ‖e1‖ ≤ ε1) :
    ‖e1 / (1 + e0)‖ ≤ ε1 / (1 - ε0) := by
  have h1 := norm_one_add_ge he0
  have hpos : 0 < 1 - ε0 := by linarith
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans he1) he1 hpos h1

/-- **The `C*` step.** If `L = a + s₁ r + e₁/(1+e₀)` with `−Im a ≥ A`, `‖s₁‖ ≤ c₁`, `‖r‖ ≤ ψ`, `‖e₀‖ ≤ ε₀ < 1`,
`‖e₁‖ ≤ ε₁`, then `−Im L ≥ A − c₁ψ − ε₁/(1−ε₀)`. -/
theorem neg_im_ge {a s1 r e0 e1 : ℂ} {A c1 ψ ε0 ε1 : ℝ} (ha : A ≤ -a.im) (hs1 : ‖s1‖ ≤ c1) (hr : ‖r‖ ≤ ψ)
    (he0 : ‖e0‖ ≤ ε0) (hε0 : ε0 < 1) (he1 : ‖e1‖ ≤ ε1) :
    A - c1 * ψ - ε1 / (1 - ε0) ≤ -(a + s1 * r + e1 / (1 + e0)).im := by
  have h1 : ‖s1 * r‖ ≤ c1 * ψ := by
    rw [norm_mul]
    exact mul_le_mul hs1 hr (norm_nonneg _) ((norm_nonneg _).trans hs1)
  have h2 := norm_div_one_add_le he0 hε0 he1
  have i1 := (abs_le.mp (abs_im_le_norm (s1 * r))).2
  have i2 := (abs_le.mp (abs_im_le_norm (e1 / (1 + e0)))).2
  simp only [add_im]
  linarith

/-- **The `G*` step.** If `L' = a' + s₂ r + s₁² r' + e₂/(1+e₀) − (e₁/(1+e₀))²` with `‖a'‖ + ‖s₂‖ψ ≤ κ`,
`‖s₁‖² ≤ c₂`, `‖r‖ ≤ ψ`, `‖r'‖ ≤ ψ₂`, `‖eⱼ‖ ≤ εⱼ`, `ε₀ < 1`, then
`−Re L' ≤ c₂ψ₂ + ε₂/(1−ε₀) + (ε₁/(1−ε₀))² + κ`. -/
theorem neg_re_le {a' s1 s2 r r' e0 e1 e2 : ℂ} {c2 ψ ψ2 ε0 ε1 ε2 κ : ℝ} (hκ : ‖a'‖ + ‖s2‖ * ψ ≤ κ)
    (hs1 : ‖s1‖ ^ 2 ≤ c2) (hr : ‖r‖ ≤ ψ) (hr' : ‖r'‖ ≤ ψ2) (he0 : ‖e0‖ ≤ ε0) (hε0 : ε0 < 1)
    (he1 : ‖e1‖ ≤ ε1) (he2 : ‖e2‖ ≤ ε2) :
    -(a' + s2 * r + s1 ^ 2 * r' + e2 / (1 + e0) - (e1 / (1 + e0)) ^ 2).re
      ≤ c2 * ψ2 + ε2 / (1 - ε0) + (ε1 / (1 - ε0)) ^ 2 + κ := by
  have h0 : ‖s2 * r‖ ≤ ‖s2‖ * ψ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have h1 : ‖s1 ^ 2 * r'‖ ≤ c2 * ψ2 := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul hs1 hr' (norm_nonneg _) ((sq_nonneg _).trans hs1)
  have h2 := norm_div_one_add_le he0 hε0 he2
  have h3 : ‖(e1 / (1 + e0)) ^ 2‖ ≤ (ε1 / (1 - ε0)) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_div_one_add_le he0 hε0 he1) 2
  have i0 := (abs_le.mp (abs_re_le_norm a')).1
  have i1 := (abs_le.mp (abs_re_le_norm (s2 * r))).1
  have i2 := (abs_le.mp (abs_re_le_norm (s1 ^ 2 * r'))).1
  have i3 := (abs_le.mp (abs_re_le_norm (e2 / (1 + e0)))).1
  have i4 := (abs_le.mp (abs_re_le_norm ((e1 / (1 + e0)) ^ 2))).2
  simp only [sub_re, add_re]
  linarith

/-! ### Log-derivative of `B · (g ∘ s) · (1 + ε)` -/

lemma analyticAt_of_eventually {f : ℂ → ℂ} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) :
    AnalyticAt ℂ f z := by
  obtain ⟨t, ht, hto, hzt⟩ := eventually_nhds_iff.mp h
  exact DifferentiableOn.analyticAt (fun w hw => (ht w hw).differentiableWithinAt) (hto.mem_nhds hzt)

/-- Pointwise identity for the log-derivative of `B · (g ∘ s) · (1 + ε)` at a point where all three factors are
nonzero and differentiable. -/
lemma logDeriv_prod3 {B s g ε : ℂ → ℂ} {z : ℂ} (hB : DifferentiableAt ℂ B z) (hs : DifferentiableAt ℂ s z)
    (hg : DifferentiableAt ℂ g (s z)) (hε : DifferentiableAt ℂ ε z) (hB0 : B z ≠ 0) (hg0 : g (s z) ≠ 0)
    (hε0 : 1 + ε z ≠ 0) :
    logDeriv (fun w => B w * g (s w) * (1 + ε w)) z
      = logDeriv B z + deriv s z * logDeriv g (s z) + deriv ε z / (1 + ε z) := by
  have hgs : DifferentiableAt ℂ (fun w => g (s w)) z := hg.comp z hs
  have h1 : DifferentiableAt ℂ (fun w => 1 + ε w) z := (differentiableAt_const _).add hε
  show logDeriv ((fun w => B w * g (s w)) * (fun w => 1 + ε w)) z = _
  rw [logDeriv_mul (f := fun w => B w * g (s w)) (g := fun w => 1 + ε w) z (mul_ne_zero hB0 hg0) hε0
    (hB.mul hgs) h1]
  rw [show (fun w => B w * g (s w)) = B * (fun w => g (s w)) from rfl,
    logDeriv_mul (f := B) (g := fun w => g (s w)) z hB0 hg0 hB hgs]
  have e1 : logDeriv (fun w => g (s w)) z = logDeriv g (s z) * deriv s z := logDeriv_comp hg hs
  have e2 : logDeriv (fun w => 1 + ε w) z = deriv ε z / (1 + ε z) := by
    rw [logDeriv_apply, deriv_const_add]
  rw [e1, e2]
  ring

/-- **Decomposition of `H'/H` and `(H'/H)'`** (HB main.tex:1162-1171, with `H_t = B_t F`, `F = ζ(s_B)(1+ε)`).
Near `z₀`, `H = B · (g ∘ s) · (1 + ε)` with `B, s, ε` holomorphic near `z₀`, `g` holomorphic near `s z₀`, and
the three factors nonzero at `z₀`. Then at `z₀`
`H'/H = B'/B + s'·(g'/g)(s) + ε'/(1+ε)` and
`(H'/H)' = (B'/B)' + s''·(g'/g)(s) + s'²·(g'/g)'(s) + ε''/(1+ε) − (ε'/(1+ε))²`. -/
theorem logDeriv_decomp {H B s g ε : ℂ → ℂ} {z₀ : ℂ}
    (hH : ∀ᶠ z in 𝓝 z₀, H z = B z * g (s z) * (1 + ε z))
    (hB : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ B z) (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z)
    (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) (hε : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ ε z)
    (hB0 : B z₀ ≠ 0) (hg0 : g (s z₀) ≠ 0) (hε0 : 1 + ε z₀ ≠ 0) :
    logDeriv H z₀ = logDeriv B z₀ + deriv s z₀ * logDeriv g (s z₀) + deriv ε z₀ / (1 + ε z₀) ∧
    deriv (logDeriv H) z₀ = deriv (logDeriv B) z₀ + deriv (deriv s) z₀ * logDeriv g (s z₀)
      + deriv s z₀ ^ 2 * deriv (logDeriv g) (s z₀)
      + deriv (deriv ε) z₀ / (1 + ε z₀) - (deriv ε z₀ / (1 + ε z₀)) ^ 2 := by
  have aB := analyticAt_of_eventually hB
  have as := analyticAt_of_eventually hs
  have ag := analyticAt_of_eventually hg
  have aε := analyticAt_of_eventually hε
  -- `g` is differentiable near `s z` for `z` near `z₀`
  have hgs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g (s z) := as.continuousAt.eventually hg
  have hgs0 : ∀ᶠ z in 𝓝 z₀, g (s z) ≠ 0 :=
    (ag.continuousAt.comp as.continuousAt).eventually_ne hg0
  have hB0' : ∀ᶠ z in 𝓝 z₀, B z ≠ 0 := aB.continuousAt.eventually_ne hB0
  have hε0' : ∀ᶠ z in 𝓝 z₀, 1 + ε z ≠ 0 :=
    (continuousAt_const.add aε.continuousAt).eventually_ne hε0
  -- the identity holds near `z₀`
  have hR : logDeriv H =ᶠ[𝓝 z₀]
      fun z => logDeriv B z + deriv s z * logDeriv g (s z) + deriv ε z / (1 + ε z) := by
    filter_upwards [hH.eventually_nhds, hB, hs, hgs, hε, hB0', hgs0, hε0'] with z hHz hBz hsz hgz hεz h1 h2 h3
    have e : logDeriv H z = logDeriv (fun w => B w * g (s w) * (1 + ε w)) z := by
      rw [logDeriv_apply, logDeriv_apply, Filter.EventuallyEq.deriv_eq hHz, hHz.self_of_nhds]
    rw [e, logDeriv_prod3 hBz hsz hgz hεz h1 h2 h3]
  refine ⟨hR.self_of_nhds, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq hR]
  -- derivatives of the three pieces
  have dB : DifferentiableAt ℂ (logDeriv B) z₀ := by
    have : logDeriv B = fun z => deriv B z / B z := by ext z; exact logDeriv_apply B z
    rw [this]
    exact (aB.deriv.differentiableAt).div aB.differentiableAt hB0
  have dlg : DifferentiableAt ℂ (logDeriv g) (s z₀) := by
    have : logDeriv g = fun z => deriv g z / g z := by ext z; exact logDeriv_apply g z
    rw [this]
    exact (ag.deriv.differentiableAt).div ag.differentiableAt hg0
  have ds' : DifferentiableAt ℂ (deriv s) z₀ := as.deriv.differentiableAt
  have dε' : DifferentiableAt ℂ (deriv ε) z₀ := aε.deriv.differentiableAt
  have h2 : HasDerivAt (fun z => deriv s z * logDeriv g (s z))
      (deriv (deriv s) z₀ * logDeriv g (s z₀) + deriv s z₀ * (deriv (logDeriv g) (s z₀) * deriv s z₀)) z₀ :=
    ds'.hasDerivAt.mul (dlg.hasDerivAt.comp z₀ as.differentiableAt.hasDerivAt)
  have h3 : HasDerivAt (fun z => deriv ε z / (1 + ε z))
      ((deriv (deriv ε) z₀ * (1 + ε z₀) - deriv ε z₀ * deriv ε z₀) / (1 + ε z₀) ^ 2) z₀ := by
    have hd : HasDerivAt (fun z => 1 + ε z) (deriv ε z₀) z₀ := aε.differentiableAt.hasDerivAt.const_add 1
    exact dε'.hasDerivAt.div hd hε0
  have h1 := dB.hasDerivAt
  have hall : HasDerivAt (fun z => logDeriv B z + deriv s z * logDeriv g (s z) + deriv ε z / (1 + ε z)) _ z₀ :=
    (h1.add h2).add h3
  rw [hall.deriv]
  field_simp
  ring

/-- **D4c-1 core.** `H = B · (g ∘ s) · (1 + ε)` near `z₀` (all holomorphic, `B z₀ ≠ 0`, `g (s z₀) ≠ 0`), with HB's
pointwise inputs at `z₀`: `−Im B'/B ≥ A`, `‖s'‖ ≤ c₁`, `‖s'‖² ≤ c₂`, `‖(g'/g)(s)‖ ≤ ψ`, `‖(g'/g)'(s)‖ ≤ ψ₂`,
`‖ε⁽ʲ⁾‖ ≤ εⱼ` with `ε₀ < 1`, and `‖(B'/B)'‖ + ‖s''‖ψ ≤ κ`. Then (HB (new-C), (new-G), main.tex:1069-1075)
`−Im H'/H ≥ A − c₁ψ − ε₁/(1−ε₀)` and `−Re (H'/H)' ≤ c₂ψ₂ + ε₂/(1−ε₀) + (ε₁/(1−ε₀))² + κ`. -/
theorem twoDensity_core {H B s g ε : ℂ → ℂ} {z₀ : ℂ}
    (hH : ∀ᶠ z in 𝓝 z₀, H z = B z * g (s z) * (1 + ε z))
    (hB : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ B z) (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z)
    (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) (hε : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ ε z)
    (hB0 : B z₀ ≠ 0) (hg0 : g (s z₀) ≠ 0) {A c1 c2 ψ ψ2 ε0 ε1 ε2 κ : ℝ}
    (hA : A ≤ -(logDeriv B z₀).im) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2)
    (hr : ‖logDeriv g (s z₀)‖ ≤ ψ) (hr' : ‖deriv (logDeriv g) (s z₀)‖ ≤ ψ2)
    (he0 : ‖ε z₀‖ ≤ ε0) (hε0 : ε0 < 1) (he1 : ‖deriv ε z₀‖ ≤ ε1) (he2 : ‖deriv (deriv ε) z₀‖ ≤ ε2)
    (hκ : ‖deriv (logDeriv B) z₀‖ + ‖deriv (deriv s) z₀‖ * ψ ≤ κ) :
    A - c1 * ψ - ε1 / (1 - ε0) ≤ -(logDeriv H z₀).im ∧
    -(deriv (logDeriv H) z₀).re ≤ c2 * ψ2 + ε2 / (1 - ε0) + (ε1 / (1 - ε0)) ^ 2 + κ := by
  have hne : 1 + ε z₀ ≠ 0 := by
    intro h
    have := norm_one_add_ge he0
    rw [h, norm_zero] at this
    linarith
  obtain ⟨e1, e2⟩ := logDeriv_decomp hH hB hs hg hε hB0 hg0 hne
  refine ⟨?_, ?_⟩
  · rw [e1]; exact neg_im_ge hA hs1 hr he0 hε0 he1
  · rw [e2]; exact neg_re_le hκ hs1sq hr hr' he0 hε0 he1 he2

/-! ### Leibniz step (main.tex:1153-1160): `ε = T · ι` -/

/-- Pointwise Leibniz bounds for `ε = T ι`, `ε' = T'ι + Tι'`, `ε'' = T''ι + 2T'ι' + Tι''`, with `‖T⁽ʲ⁾‖ ≤ eⱼ`,
`‖ι‖ ≤ Z`, `‖ι'‖ ≤ Z k₁`, `‖ι''‖ ≤ Z k₂`: HB's `ε₀ = Ze₀`, `ε₁ = Z(e₁ + k₁e₀)`, `ε₂ = Z(e₂ + 2k₁e₁ + k₂e₀)`
(with `k₁ = c₁ψ`, `k₂ = c₂(ψ₂ + ψ²)` + the `s''` allowance). -/
theorem leibniz_bounds {T0 T1 T2 i0 i1 i2 : ℂ} {e0 e1 e2 Z k1 k2 : ℝ} (hT0 : ‖T0‖ ≤ e0) (hT1 : ‖T1‖ ≤ e1)
    (hT2 : ‖T2‖ ≤ e2) (hi0 : ‖i0‖ ≤ Z) (hi1 : ‖i1‖ ≤ Z * k1) (hi2 : ‖i2‖ ≤ Z * k2) :
    ‖T0 * i0‖ ≤ Z * e0 ∧ ‖T1 * i0 + T0 * i1‖ ≤ Z * (e1 + k1 * e0) ∧
    ‖T2 * i0 + 2 * (T1 * i1) + T0 * i2‖ ≤ Z * (e2 + 2 * k1 * e1 + k2 * e0) := by
  have n0 := norm_nonneg T0; have n1 := norm_nonneg T1; have n2 := norm_nonneg T2
  have m0 := norm_nonneg i0; have m1 := norm_nonneg i1; have m2 := norm_nonneg i2
  have a0 : ‖T0 * i0‖ ≤ Z * e0 := by
    rw [norm_mul, mul_comm Z]; exact mul_le_mul hT0 hi0 m0 (n0.trans hT0)
  have a1 : ‖T1 * i0‖ ≤ Z * e1 := by
    rw [norm_mul, mul_comm Z]; exact mul_le_mul hT1 hi0 m0 (n1.trans hT1)
  have a2 : ‖T0 * i1‖ ≤ Z * k1 * e0 := by
    rw [norm_mul, mul_comm (Z * k1)]; exact mul_le_mul hT0 hi1 m1 (n0.trans hT0)
  have a3 : ‖T2 * i0‖ ≤ Z * e2 := by
    rw [norm_mul, mul_comm Z]; exact mul_le_mul hT2 hi0 m0 (n2.trans hT2)
  have a4 : ‖2 * (T1 * i1)‖ ≤ 2 * (Z * k1 * e1) := by
    rw [norm_mul, norm_mul, Complex.norm_two, mul_comm (Z * k1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hT1 hi1 m1 (n1.trans hT1)) (by norm_num)
  have a5 : ‖T0 * i2‖ ≤ Z * k2 * e0 := by
    rw [norm_mul, mul_comm (Z * k2)]; exact mul_le_mul hT0 hi2 m2 (n0.trans hT0)
  refine ⟨a0, ?_, ?_⟩
  · calc ‖T1 * i0 + T0 * i1‖ ≤ ‖T1 * i0‖ + ‖T0 * i1‖ := norm_add_le _ _
      _ ≤ Z * e1 + Z * k1 * e0 := add_le_add a1 a2
      _ = Z * (e1 + k1 * e0) := by ring
  · calc ‖T2 * i0 + 2 * (T1 * i1) + T0 * i2‖ ≤ ‖T2 * i0‖ + ‖2 * (T1 * i1)‖ + ‖T0 * i2‖ := norm_add₃_le
      _ ≤ Z * e2 + 2 * (Z * k1 * e1) + Z * k2 * e0 := add_le_add (add_le_add a3 a4) a5
      _ = Z * (e2 + 2 * k1 * e1 + k2 * e0) := by ring

end DbnConverse.HeatFlow.TwoDensity
