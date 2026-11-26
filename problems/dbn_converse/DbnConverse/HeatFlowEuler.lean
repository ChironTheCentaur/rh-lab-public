/-
**Heat-flow rung D4c-2: Euler-product bounds and the division by `ζ(s_B)` in HB's Prop. two-density.**

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed), Prop. two-density (main.tex:1065-1185), "Division by zeta"
(main.tex:1147-1160): with `ρ = ζ'/ζ`, `ι = 1/ζ(s_B)` and `ε = T ι`, the Euler product gives `|ρ(s_B)| ≤ ψ`,
`|ρ'(s_B)| ≤ ψ₂`, `|ι| ≤ Z` (`Z = ζ(u)`, `ψ = −ζ'/ζ(u)`, `ψ₂ = (ζ'/ζ)'(u)`, `Re s_B ≥ u`), and Leibniz's rule
gives HB's `ε₀, ε₁, ε₂`. This file proves those steps:

* `Zs`, `psiS`, `psi2S`: HB's `Z`, `ψ`, `ψ₂` as the real series `∑ n^{-σ}`, `∑ Λ(n) n^{-σ}`,
  `∑ Λ(n) log n · n^{-σ}` (each written as `∑ ‖term f σ n‖`), and `tsum_norm_term_anti` (antitone in `σ`);
* `norm_inv_zeta_le`, `norm_logDeriv_zeta_le`, `norm_deriv_logDeriv_zeta_le`: `‖1/ζ(s)‖ ≤ Z(σ)`,
  `‖ζ'/ζ(s)‖ ≤ ψ(σ)`, `‖(ζ'/ζ)'(s)‖ ≤ ψ₂(σ)` for `1 < σ ≤ Re s` (Möbius and von Mangoldt series; Mathlib);
* `iota_derivs`, `iota_bounds`: `ι'` and `ι''` for `ι = 1/(g ∘ s)` and their norm bounds;
* `deriv2_mul`, `eps_bounds`: `ε = T ι` and HB's `ε₀ = Ze₀`, `ε₁ = Z(e₁ + c₁ψe₀)`,
  `ε₂ = Z(e₂ + 2c₁ψe₁ + (κψ + c₂(ψ₂+ψ²))e₀)` (HB's `κψ` is the `10⁻²⁰ψ` term from `s_B''`).

No hypotheses, no `sorry`. Still to come (HYPOTHESES.md): D4c-3 normalizer, D4c-4 the `T` bounds, D4c-5 assembly.
-/
import DbnConverse.HeatFlowTwoDensity

open Complex Filter Topology ArithmeticFunction LSeries
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace DbnConverse.HeatFlow.TwoDensity

/-! ### Euler-product (Dirichlet-series) bounds at real `σ ≤ Re s` -/

/-- `‖L f s‖ ≤ ∑ ‖term f σ n‖` for real `σ ≤ Re s` where `f` is absolutely summable at `σ`. -/
lemma norm_LSeries_le_of_le {f : ℕ → ℂ} {s : ℂ} {σ : ℝ} (hσ : σ ≤ s.re) (hf : LSeriesSummable f σ) :
    ‖LSeries f s‖ ≤ ∑' n, ‖term f σ n‖ := by
  have hn : Summable fun n => ‖term f σ n‖ := summable_norm_iff.mpr hf
  have hle : ∀ n, ‖term f s n‖ ≤ ‖term f σ n‖ := fun n =>
    norm_term_le_of_re_le_re f (by simpa using hσ) n
  have hs : Summable fun n => ‖term f s n‖ := hn.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖LSeries f s‖ = ‖∑' n, term f s n‖ := rfl
    _ ≤ ∑' n, ‖term f s n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, ‖term f σ n‖ := hs.tsum_le_tsum hle hn

/-- HB's `Z = ζ(u)` as a real series: `∑ n^{-σ}` (n ≥ 1). -/
def Zs (σ : ℝ) : ℝ := ∑' n, ‖term (1 : ℕ → ℂ) σ n‖

/-- HB's `ψ = −ζ'/ζ(u) = ∑ Λ(n) n^{-σ}`. -/
def psiS (σ : ℝ) : ℝ := ∑' n, ‖term (fun n => (Λ n : ℂ)) σ n‖

/-- HB's `ψ₂ = (ζ'/ζ)'(u) = ∑ Λ(n) log n · n^{-σ}`. -/
def psi2S (σ : ℝ) : ℝ := ∑' n, ‖term (logMul fun n => (Λ n : ℂ)) σ n‖

lemma abscissa_vonMangoldt_le : abscissaOfAbsConv (fun n => (Λ n : ℂ)) ≤ 1 :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_vonMangoldt (by simpa using hy)

/-- `‖1/ζ(s)‖ ≤ Z(σ)` for `1 < σ ≤ Re s` (Möbius series). -/
theorem norm_inv_zeta_le {s : ℂ} {σ : ℝ} (h1 : 1 < σ) (hσ : σ ≤ s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ Zs σ := by
  have hs : 1 < s.re := h1.trans_le hσ
  have e : (riemannZeta s)⁻¹ = LSeries (fun n => (μ n : ℂ)) s := by
    have := LSeries_one_mul_Lseries_moebius hs
    rw [LSeries_one_eq_riemannZeta hs] at this
    exact (eq_inv_of_mul_eq_one_right this).symm
  have hμ : LSeriesSummable (fun n => (μ n : ℂ)) σ := LSeriesSummable_moebius_iff.mpr (by simpa using h1)
  have h1s : LSeriesSummable (1 : ℕ → ℂ) σ := LSeriesSummable_one_iff.mpr (by simpa using h1)
  rw [e]
  refine (norm_LSeries_le_of_le hσ hμ).trans ?_
  refine (summable_norm_iff.mpr hμ).tsum_le_tsum (fun n => ?_) (summable_norm_iff.mpr h1s)
  rw [norm_term_eq, norm_term_eq]
  split_ifs
  · exact le_rfl
  · gcongr
    simp only [Pi.one_apply, norm_one]
    exact_mod_cast abs_moebius_le_one

/-- `‖ζ'/ζ(s)‖ ≤ ψ(σ)` for `1 < σ ≤ Re s`. -/
theorem norm_logDeriv_zeta_le {s : ℂ} {σ : ℝ} (h1 : 1 < σ) (hσ : σ ≤ s.re) :
    ‖logDeriv riemannZeta s‖ ≤ psiS σ := by
  have hs : 1 < s.re := h1.trans_le hσ
  have e : logDeriv riemannZeta s = -LSeries (fun n => (Λ n : ℂ)) s := by
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply]; ring
  rw [e, norm_neg]
  exact norm_LSeries_le_of_le hσ (LSeriesSummable_vonMangoldt (by simpa using h1))

/-- `ζ'/ζ = −L Λ` on `Re s > 1`. -/
lemma logDeriv_zeta_eventually {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta =ᶠ[𝓝 s] fun w => -LSeries (fun n => (Λ n : ℂ)) w := by
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw, logDeriv_apply]; ring

/-- `‖(ζ'/ζ)'(s)‖ ≤ ψ₂(σ)` for `1 < σ ≤ Re s`. -/
theorem norm_deriv_logDeriv_zeta_le {s : ℂ} {σ : ℝ} (h1 : 1 < σ) (hσ : σ ≤ s.re) :
    ‖deriv (logDeriv riemannZeta) s‖ ≤ psi2S σ := by
  have hs : 1 < s.re := h1.trans_le hσ
  have hab : abscissaOfAbsConv (fun n => (Λ n : ℂ)) < s.re :=
    abscissa_vonMangoldt_le.trans_lt (by exact_mod_cast hs)
  have hab' : abscissaOfAbsConv (fun n => (Λ n : ℂ)) < (σ : ℂ).re :=
    abscissa_vonMangoldt_le.trans_lt (by simp only [ofReal_re]; exact_mod_cast h1)
  have hd : HasDerivAt (fun w => -LSeries (fun n => (Λ n : ℂ)) w)
      (-(-LSeries (logMul fun n => (Λ n : ℂ)) s)) s := (LSeries_hasDerivAt hab).neg
  rw [(logDeriv_zeta_eventually hs).deriv_eq, hd.deriv, neg_neg]
  exact norm_LSeries_le_of_le hσ (LSeriesSummable_logMul_of_lt_re hab')

/-- `Z`, `ψ`, `ψ₂` are antitone in `σ > 1` (each term is). -/
theorem tsum_norm_term_anti {f : ℕ → ℂ} {σ σ' : ℝ} (hσ : σ ≤ σ') (hf : LSeriesSummable f σ) :
    ∑' n, ‖term f σ' n‖ ≤ ∑' n, ‖term f σ n‖ := by
  have hn : Summable fun n => ‖term f σ n‖ := summable_norm_iff.mpr hf
  have hle : ∀ n, ‖term f σ' n‖ ≤ ‖term f σ n‖ := fun n => norm_term_le_of_re_le_re f (by simpa using hσ) n
  exact (hn.of_nonneg_of_le (fun _ => norm_nonneg _) hle).tsum_le_tsum hle hn

/-! ### `ι = 1/(g ∘ s)` and `ε = T ι`: derivative identities (main.tex:1147-1160) -/

lemma deriv_inv_comp {s g : ℂ → ℂ} {z : ℂ} (hs : DifferentiableAt ℂ s z) (hg : DifferentiableAt ℂ g (s z))
    (hg0 : g (s z) ≠ 0) :
    deriv (fun w => (g (s w))⁻¹) z = -(deriv s z * logDeriv g (s z)) * (g (s z))⁻¹ := by
  have h : HasDerivAt (fun w => (g (s w))⁻¹) (-(deriv g (s z) * deriv s z) / (g (s z)) ^ 2) z :=
    (hg.hasDerivAt.comp z hs.hasDerivAt).inv hg0
  rw [h.deriv, logDeriv_apply]
  field_simp

/-- **`ι = 1/(g ∘ s)`**: `ι' = −s'ρ(s)ι` and `ι'' = (−(s''ρ(s) + s'²ρ'(s)) + (s'ρ(s))²) ι` at `z₀`,
`ρ = g'/g`. -/
theorem iota_derivs {s g : ℂ → ℂ} {z₀ : ℂ} (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z)
    (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) (hg0 : g (s z₀) ≠ 0) :
    deriv (fun w => (g (s w))⁻¹) z₀ = -(deriv s z₀ * logDeriv g (s z₀)) * (g (s z₀))⁻¹ ∧
    deriv (deriv fun w => (g (s w))⁻¹) z₀ =
      (-(deriv (deriv s) z₀ * logDeriv g (s z₀) + deriv s z₀ ^ 2 * deriv (logDeriv g) (s z₀))
        + (deriv s z₀ * logDeriv g (s z₀)) ^ 2) * (g (s z₀))⁻¹ := by
  have as := analyticAt_of_eventually hs
  have ag := analyticAt_of_eventually hg
  have hgs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g (s z) := as.continuousAt.eventually hg
  have hgs0 : ∀ᶠ z in 𝓝 z₀, g (s z) ≠ 0 := (ag.continuousAt.comp as.continuousAt).eventually_ne hg0
  have hR : (deriv fun w => (g (s w))⁻¹) =ᶠ[𝓝 z₀]
      fun z => -(deriv s z * logDeriv g (s z)) * (g (s z))⁻¹ := by
    filter_upwards [hs, hgs, hgs0] with z h1 h2 h3
    exact deriv_inv_comp h1 h2 h3
  refine ⟨hR.self_of_nhds, ?_⟩
  rw [hR.deriv_eq]
  have dlg : DifferentiableAt ℂ (logDeriv g) (s z₀) := by
    have : logDeriv g = fun z => deriv g z / g z := by ext z; exact logDeriv_apply g z
    rw [this]
    exact (ag.deriv.differentiableAt).div ag.differentiableAt hg0
  have h1 : HasDerivAt (fun z => deriv s z * logDeriv g (s z))
      (deriv (deriv s) z₀ * logDeriv g (s z₀) + deriv s z₀ * (deriv (logDeriv g) (s z₀) * deriv s z₀)) z₀ :=
    as.deriv.differentiableAt.hasDerivAt.mul (dlg.hasDerivAt.comp z₀ as.differentiableAt.hasDerivAt)
  have h2 : HasDerivAt (fun z => (g (s z))⁻¹)
      (-(deriv s z₀ * logDeriv g (s z₀)) * (g (s z₀))⁻¹) z₀ := by
    have h : HasDerivAt (fun w => (g (s w))⁻¹) (-(deriv g (s z₀) * deriv s z₀) / (g (s z₀)) ^ 2) z₀ :=
      (ag.differentiableAt.hasDerivAt.comp z₀ as.differentiableAt.hasDerivAt).inv hg0
    convert h using 1
    rw [logDeriv_apply]
    field_simp
  have hall : HasDerivAt (fun z => -(deriv s z * logDeriv g (s z)) * (g (s z))⁻¹) _ z₀ := h1.neg.mul h2
  rw [hall.deriv]
  simp only [Pi.neg_apply]
  ring

/-- Second derivative of a product at a point where both factors are holomorphic nearby. -/
theorem deriv2_mul {f h : ℂ → ℂ} {z₀ : ℂ} (hf : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f z)
    (hh : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ h z) :
    deriv (fun z => f z * h z) z₀ = deriv f z₀ * h z₀ + f z₀ * deriv h z₀ ∧
    deriv (deriv fun z => f z * h z) z₀ =
      deriv (deriv f) z₀ * h z₀ + 2 * (deriv f z₀ * deriv h z₀) + f z₀ * deriv (deriv h) z₀ := by
  have af := analyticAt_of_eventually hf
  have ah := analyticAt_of_eventually hh
  have hR : (deriv fun z => f z * h z) =ᶠ[𝓝 z₀] fun z => deriv f z * h z + f z * deriv h z := by
    filter_upwards [hf, hh] with z h1 h2
    exact deriv_mul h1 h2
  refine ⟨hR.self_of_nhds, ?_⟩
  rw [hR.deriv_eq]
  have d1 := af.deriv.differentiableAt.hasDerivAt
  have d2 := ah.deriv.differentiableAt.hasDerivAt
  have hall : HasDerivAt (fun z => deriv f z * h z + f z * deriv h z) _ z₀ :=
    (d1.mul ah.differentiableAt.hasDerivAt).add (af.differentiableAt.hasDerivAt.mul d2)
  rw [hall.deriv]
  ring

/-- Norm bounds for `ι = 1/(g ∘ s)`: from `‖ι‖ ≤ Z`, `‖s'‖ ≤ c₁`, `‖s'‖² ≤ c₂`, `‖s''‖ ≤ κ`, `‖ρ(s)‖ ≤ ψ`,
`‖ρ'(s)‖ ≤ ψ₂`: `‖ι'‖ ≤ Z(c₁ψ)` and `‖ι''‖ ≤ Z(κψ + c₂(ψ₂ + ψ²))` (HB main.tex:1150-1152). -/
theorem iota_bounds {s1 s2 r r' i0 : ℂ} {Z c1 c2 κ ψ ψ2 : ℝ} (hi0 : ‖i0‖ ≤ Z) (hs1 : ‖s1‖ ≤ c1)
    (hs1sq : ‖s1‖ ^ 2 ≤ c2) (hs2 : ‖s2‖ ≤ κ) (hr : ‖r‖ ≤ ψ) (hr' : ‖r'‖ ≤ ψ2) :
    ‖-(s1 * r) * i0‖ ≤ Z * (c1 * ψ) ∧
    ‖(-(s2 * r + s1 ^ 2 * r') + (s1 * r) ^ 2) * i0‖ ≤ Z * (κ * ψ + c2 * (ψ2 + ψ ^ 2)) := by
  have nZ : 0 ≤ Z := (norm_nonneg _).trans hi0
  have nψ : 0 ≤ ψ := (norm_nonneg _).trans hr
  have nc1 : 0 ≤ c1 := (norm_nonneg _).trans hs1
  have a1 : ‖s1 * r‖ ≤ c1 * ψ := by
    rw [norm_mul]; exact mul_le_mul hs1 hr (norm_nonneg _) nc1
  have a2 : ‖s2 * r‖ ≤ κ * ψ := by
    rw [norm_mul]; exact mul_le_mul hs2 hr (norm_nonneg _) ((norm_nonneg _).trans hs2)
  have a3 : ‖s1 ^ 2 * r'‖ ≤ c2 * ψ2 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul hs1sq hr' (norm_nonneg _) ((sq_nonneg _).trans hs1sq)
  have a4 : ‖(s1 * r) ^ 2‖ ≤ c2 * ψ ^ 2 := by
    rw [norm_pow, norm_mul, mul_pow]
    exact mul_le_mul hs1sq (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) ((sq_nonneg _).trans hs1sq)
  constructor
  · rw [norm_mul, norm_neg, mul_comm Z]
    exact mul_le_mul a1 hi0 (norm_nonneg _) (by positivity)
  · rw [norm_mul, mul_comm Z]
    refine mul_le_mul ?_ hi0 (norm_nonneg _) (by
      have := (norm_nonneg _).trans a3; have := (norm_nonneg _).trans a4
      have := (norm_nonneg _).trans a2; nlinarith)
    calc ‖-(s2 * r + s1 ^ 2 * r') + (s1 * r) ^ 2‖ ≤ ‖s2 * r + s1 ^ 2 * r'‖ + ‖(s1 * r) ^ 2‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_neg]
      _ ≤ ‖s2 * r‖ + ‖s1 ^ 2 * r'‖ + ‖(s1 * r) ^ 2‖ := by gcongr; exact norm_add_le _ _
      _ ≤ κ * ψ + c2 * ψ2 + c2 * ψ ^ 2 := by gcongr
      _ = κ * ψ + c2 * (ψ2 + ψ ^ 2) := by ring

/-- **D4c-2 Leibniz step, assembled** (HB main.tex:1147-1160). With `ε = T · (1/(g ∘ s))` near `z₀`,
`‖T⁽ʲ⁾(z₀)‖ ≤ eⱼ`, `‖1/g(s z₀)‖ ≤ Z`, `‖s'‖ ≤ c₁`, `‖s'‖² ≤ c₂`, `‖s''‖ ≤ κ`, `‖(g'/g)(s z₀)‖ ≤ ψ`,
`‖(g'/g)'(s z₀)‖ ≤ ψ₂`: HB's `ε₀ = Ze₀`, `ε₁ = Z(e₁ + c₁ψe₀)`, `ε₂ = Z(e₂ + 2c₁ψe₁ + (κψ + c₂(ψ₂+ψ²))e₀)`
bound `ε, ε', ε''` at `z₀`. -/
theorem eps_bounds {T s g : ℂ → ℂ} {z₀ : ℂ} (hT : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ T z)
    (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w)
    (hg0 : g (s z₀) ≠ 0) {e0 e1 e2 Z c1 c2 κ ψ ψ2 : ℝ} (hT0 : ‖T z₀‖ ≤ e0) (hT1 : ‖deriv T z₀‖ ≤ e1)
    (hT2 : ‖deriv (deriv T) z₀‖ ≤ e2) (hi0 : ‖(g (s z₀))⁻¹‖ ≤ Z) (hs1 : ‖deriv s z₀‖ ≤ c1)
    (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2) (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) (hr : ‖logDeriv g (s z₀)‖ ≤ ψ)
    (hr' : ‖deriv (logDeriv g) (s z₀)‖ ≤ ψ2) :
    ‖T z₀ * (g (s z₀))⁻¹‖ ≤ Z * e0 ∧
    ‖deriv (fun z => T z * (g (s z))⁻¹) z₀‖ ≤ Z * (e1 + c1 * ψ * e0) ∧
    ‖deriv (deriv fun z => T z * (g (s z))⁻¹) z₀‖ ≤
      Z * (e2 + 2 * (c1 * ψ) * e1 + (κ * ψ + c2 * (ψ2 + ψ ^ 2)) * e0) := by
  have as := analyticAt_of_eventually hs
  have ag := analyticAt_of_eventually hg
  have hgs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g (s z) := as.continuousAt.eventually hg
  have hgs0 : ∀ᶠ z in 𝓝 z₀, g (s z) ≠ 0 := (ag.continuousAt.comp as.continuousAt).eventually_ne hg0
  have hι : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun w => (g (s w))⁻¹) z := by
    filter_upwards [hs, hgs, hgs0] with z h1 h2 h3
    exact (h2.comp z h1).inv h3
  obtain ⟨d1, d2⟩ := deriv2_mul hT hι
  obtain ⟨i1, i2⟩ := iota_derivs hs hg hg0
  obtain ⟨b1, b2⟩ := iota_bounds hi0 hs1 hs1sq hs2 hr hr'
  rw [← i1] at b1
  rw [← i2] at b2
  obtain ⟨l0, l1, l2⟩ := leibniz_bounds hT0 hT1 hT2 hi0 b1 b2
  refine ⟨l0, ?_, ?_⟩
  · rw [d1]; simpa [mul_assoc] using l1
  · rw [d2]; simpa [mul_assoc] using l2

end DbnConverse.HeatFlow.TwoDensity
