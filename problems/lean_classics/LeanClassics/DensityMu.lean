import LeanClassics.DensityHyp
import LeanClassics.Convexity

/-!
# Zero density from a sup bound on the critical line

`Nsigma_isBigO_of_mu`: if `0 ≤ μ ≤ 1/2` and `ζ(1/2 + it) ≪_ε |t|^{μ+ε}` for every `ε > 0`, then for
every `σ` and every `ε > 0`, `N(σ; 0, T) = O(T^{2(1−σ)+2μ+ε})` as `T → ∞` (`Density.Nsigma`).

`Nsigma_isBigO_convexity`: Lindelöf's convexity bound `ζ(1/2 + it) ≪ |t|^{1/4} log |t|`
(`Lindelof.riemannZeta_half_convexity_bound`) gives `μ = 1/4` unconditionally, so
`N(σ; 0, T) = O(T^{5/2−2σ+ε})`. The exponent is below `1` exactly for `σ > 3/4`.

`μ = 0` is `DensityHyp.densityHypothesis_of_lindelof` again. The proof is the same as there
(Ingham 1940; Titchmarsh §9.19, mollified form), with the left line of the L² three-lines lemma now
carrying `|(s − 1)ζ(s)| ≤ K(|t| + 3)^{1+μ+ε/16}`:
* `zeta_bound_of_mu`: Lindelöf's convexity theorem between `Re s = 1/2` (exponent `μ + δ`) and
  `Re s = 1` (exponent `0`) gives `|ζ(σ + it)| ≪ |t|^{μ+ε}` uniformly on `1/2 ≤ σ ≤ 1`.
* `norm_Z1_line_of_mu`: the bound for `(s − 1)ζ(s)` on a vertical line, all `t`.
* `fN_window_le_mu`: `∫ |f_N|² ≤ C T^{2(1−σ)+2μ+ε}` over the window, for `σ' ∈ [σ − ε/8, 11]`.
* `Nsigma_dyadic_le_mu`: `N(σ; T, 2T) ≤ C T^{2(1−σ)+2μ+ε}`.

This is a formalization of known mathematics: it is weaker than Ingham's `3(1−σ)/(2−σ)` (which uses
the fourth moment) and than the `2(1+2μ)(1−σ)` form of the same μ-theorem.
-/

open Complex Real Set Filter Asymptotics MeasureTheory
open Zeta23

noncomputable section

namespace LeanClassics.DensityMu

open LeanClassics.Density LeanClassics.DensityHyp LeanClassics.Convexity

/-- **A sup bound `|ζ(1/2 + it)| ≪_ε |t|^{μ+ε}` holds uniformly on `1/2 ≤ σ ≤ 1`.** -/
theorem zeta_bound_of_mu {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ (μ + ε) := by
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have := min_le_right ε 1; linarith
  have hδε : 2 * δ ≤ ε := by
    have := min_le_left ε 1; linarith
  obtain ⟨C₁, hC₁⟩ := hMu δ hδ0
  obtain ⟨K₁, hK₁, hF₁⟩ := F_line_of_zeta (σ' := 1 / 2) (a' := μ + δ) (by norm_num) (by norm_num)
    (by linarith) (fun t ht => by simpa using hC₁ t ht)
  obtain ⟨K₂, -, hF₂⟩ := Lindelof.F_line_bounds
  obtain ⟨C, hC⟩ := convexity_of_F_lines (σ₁ := 1 / 2) (σ₂ := 1) (a₁ := μ + δ) (a₂ := 0)
    (by norm_num) (by norm_num) le_rfl (by linarith) (by linarith) le_rfl zero_le_one hK₁
    (fun t => by simpa using hF₁ t) (fun t => by simpa using (hF₂ t).1) hδ0
  have hC0 : 0 ≤ C := by
    have h := hC 1 (by norm_num) le_rfl 3 (by norm_num)
    have h3 : 0 < |(3 : ℝ)| ^ (μ + δ + (0 - (μ + δ)) * (1 - 1 / 2) / (1 - 1 / 2) + δ) := by
      positivity
    by_contra hc
    have : C * |(3 : ℝ)| ^ (μ + δ + (0 - (μ + δ)) * (1 - 1 / 2) / (1 - 1 / 2) + δ) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hc) h3
    linarith [norm_nonneg (riemannZeta ((1 : ℝ) + (3 : ℝ) * I))]
  refine ⟨C, fun σ hσ1 hσ2 t ht => (hC σ hσ1 hσ2 t ht).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have hw0 : 0 ≤ (σ - 1 / 2) / (1 - 1 / 2) := div_nonneg (by linarith) (by norm_num)
  have e : μ + δ + (0 - (μ + δ)) * (σ - 1 / 2) / (1 - 1 / 2) + δ =
      μ + 2 * δ - (μ + δ) * ((σ - 1 / 2) / (1 - 1 / 2)) := by ring
  rw [e]
  have : 0 ≤ (μ + δ) * ((σ - 1 / 2) / (1 - 1 / 2)) := mul_nonneg (by linarith) hw0
  linarith

/-- **`|(s − 1)ζ(s)| ≤ K(|t| + 3)^{1+e}` on `Re s = σ₁`** from `|ζ(σ₁ + it)| ≤ C|t|^e`, `|t| ≥ 3`. -/
lemma norm_Z1_line_of_bound {σ₁ e C : ℝ} (h1 : 1 / 2 ≤ σ₁) (h2 : σ₁ ≤ 1) (he : 0 ≤ e)
    (hC : ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (σ₁ + t * I)‖ ≤ C * |t| ^ e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ K * (|u| + 3) ^ (1 + e) := by
  have hcont : Continuous fun u : ℝ => riemannZeta₁ ((σ₁ : ℂ) + u * I) :=
    differentiable_riemannZeta₁.continuous.comp (by fun_prop)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max K₀ 0 + max C 0, by positivity, fun u => ?_⟩
  have hge1 : (1 : ℝ) ≤ (|u| + 3) ^ (1 + e) :=
    Real.one_le_rpow (by linarith [abs_nonneg u]) (by linarith)
  have hpos : 0 ≤ (|u| + 3) ^ (1 + e) := by positivity
  rcases le_or_gt |u| 3 with hu | hu
  · have hb := hK₀ u (abs_le.mp hu)
    calc ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ max K₀ 0 := hb.trans (le_max_left _ _)
      _ ≤ max K₀ 0 * (|u| + 3) ^ (1 + e) := le_mul_of_one_le_right (le_max_right _ _) hge1
      _ ≤ _ := by nlinarith [le_max_right C 0]
  · have hne : (σ₁ : ℂ) + u * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; rw [this] at hu; simp at hu; linarith
    rw [show riemannZeta₁ ((σ₁ : ℂ) + u * I) = Lindelof.F ((σ₁ : ℂ) + u * I) from rfl,
      Lindelof.F_eq hne, norm_mul]
    have hz := hC u hu.le
    have hs1 : ‖(σ₁ : ℂ) + u * I - 1‖ ≤ |u| + 3 := by
      calc ‖(σ₁ : ℂ) + u * I - 1‖ = ‖((σ₁ - 1 : ℝ) : ℂ) + u * I‖ := by congr 1; push_cast; ring
        _ ≤ ‖((σ₁ - 1 : ℝ) : ℂ)‖ + ‖(u : ℂ) * I‖ := norm_add_le _ _
        _ = |σ₁ - 1| + |u| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |u| + 3 := by
            have : |σ₁ - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have hz' : ‖riemannZeta ((σ₁ : ℂ) + u * I)‖ ≤ max C 0 * (|u| + 3) ^ e := by
      refine hz.trans ?_
      have : |u| ^ e ≤ (|u| + 3) ^ e :=
        Real.rpow_le_rpow (abs_nonneg u) (by linarith) he
      calc C * |u| ^ e ≤ max C 0 * |u| ^ e := by gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (|u| + 3) ^ e := by gcongr
    have hsplit : (|u| + 3) ^ (1 + e) = (|u| + 3) * (|u| + 3) ^ e := by
      rw [Real.rpow_add (by linarith [abs_nonneg u]), Real.rpow_one]
    calc ‖(σ₁ : ℂ) + u * I - 1‖ * ‖riemannZeta ((σ₁ : ℂ) + u * I)‖
        ≤ (|u| + 3) * (max C 0 * (|u| + 3) ^ e) := mul_le_mul hs1 hz' (norm_nonneg _) (by positivity)
      _ = max C 0 * (|u| + 3) ^ (1 + e) := by rw [hsplit]; ring
      _ ≤ _ := by nlinarith [le_max_right K₀ 0]

/-- **The μ-bound on `Re s = σ₁ ∈ [1/2, 1]`: `|(s − 1)ζ(s)| ≤ K(|t| + 3)^{1+μ+η}`.** -/
lemma norm_Z1_line_of_mu {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    {σ₁ : ℝ} (h1 : 1 / 2 ≤ σ₁) (h2 : σ₁ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ u : ℝ, ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ K * (|u| + 3) ^ (1 + (μ + η)) := by
  obtain ⟨C, hC⟩ := zeta_bound_of_mu hμ0 hμ1 hMu hη
  exact norm_Z1_line_of_bound h1 h2 (by linarith) (fun t ht => hC σ₁ h1 h2 t ht)

/-- **Under `ζ(1/2 + it) ≪ |t|^{μ+ε}`, the mollified mean square is `O(T^{2(1−σ)+2μ+ε})` on
`[σ − ε/8, 11]`.** -/
theorem fN_window_le_mu {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {σ : ℝ} (hσ : 1 / 2 + ε / 4 ≤ σ) (hσ1 : σ ≤ 1) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₁ ≤ T → ∀ σ' ∈ Icc (σ - 2 * (ε / 16)) 11,
      ∫ u in (T - 7)..(2 * T + 7), ‖fN ⌈T⌉₊ ((σ' : ℂ) + u * I)‖ ^ 2 ≤
        C * T ^ (2 * (1 - σ) + 2 * μ + ε) := by
  set η := μ + ε / 16 with hηdef
  set σ₁ := 1 / 2 + ε / 16 with hσ₁def
  set A := 4 + 240 / ε with hAdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have h240 : 240 ≤ 240 / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hA : 244 ≤ A := by rw [hAdef]; linarith
  obtain ⟨K, hK, hZ⟩ := norm_Z1_line_of_mu hμ0 hμ1 hMu (σ₁ := σ₁) (by rw [hσ₁def]; linarith)
    (by rw [hσ₁def]; linarith) (η := ε / 16) (by positivity)
  obtain ⟨Cm, hCm, hM⟩ := integral_norm_sq_moll_le (σ := σ₁) (by rw [hσ₁def]; linarith)
  set C₁ := 2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8) * 3 ^ (2 + 2 * η) *
    (2 * Cm + 104) + 4 * Real.exp 2 * Real.exp (1 / 2) * 9 with hC₁def
  set C₂ := 72 * Real.exp (2 * A ^ 2) * Real.exp (1 / 2) with hC₂def
  have hC₁ : 0 < C₁ := by rw [hC₁def]; positivity
  have hC₂ : 0 < C₂ := by rw [hC₂def]; positivity
  refine ⟨4 * Real.exp 2 * (C₁ + C₂), 2 * A + 2, by positivity, fun T hT σ' hσ' => ?_⟩
  have hT14 : 14 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set N := ⌈T⌉₊
  obtain ⟨B, hB⟩ := norm_Fw_strip_le N (T₀ := 3 * T / 2) (W := T) (A := A) (by linarith)
    (by linarith) (by linarith)
  have hB' : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ A → ‖Fw N (3 * T / 2) T z‖ ≤ B :=
    fun z h1 h2 => hB z (by rw [hσ₁def] at h1; linarith) h2
  have hlu : σ₁ < A := by rw [hσ₁def]; linarith
  have hab : T - 7 ≤ 2 * T + 7 := by linarith
  have hσ'l : σ₁ ≤ σ' := by have := hσ'.1; rw [hσ₁def]; linarith
  have hσ'u : σ' ≤ A := by have := hσ'.2; linarith
  have hZ' : ∀ u : ℝ, ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ K * (|u| + 3) ^ (1 + η) := by
    intro u; rw [hηdef]; exact hZ u
  have hthree := integral_sq_le_interp (differentiable_Fw N (3 * T / 2) T) hlu hB' hab
    (J₁ := C₁ * T ^ (3 + 2 * η)) (J₂ := C₂ * T ^ (9 - 2 * A)) (by positivity) (by positivity)
    (fun τ => J1_le hK hη.le hCm (by rw [hσ₁def]; linarith) (by rw [hσ₁def]; linarith) hZ' hM
      hT14 τ)
    (fun τ => J2_le (by linarith) hT14 hT τ) hσ'l hσ'u
  set lam := (σ' - σ₁) / (A - σ₁) with hlamdef
  have hD : 0 < A - σ₁ := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hD.le
  have hlam1 : lam ≤ 1 := by rw [hlamdef, div_le_one hD]; linarith
  -- convert to `f_N`
  have hint : ∫ u in (T - 7)..(2 * T + 7), ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      4 * Real.exp 2 / T ^ 2 *
        ∫ u in (T - 7)..(2 * T + 7), ‖Fw N (3 * T / 2) T ((σ' : ℂ) + u * I)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ?_ ?_ fun u hu => norm_fN_sq_le_Fw hT14 hu.1 hu.2
    · exact (continuousOn_fN_line N σ' (by linarith : (0 : ℝ) < T - 7)).intervalIntegrable_of_Icc hab
    · exact ((((differentiable_Fw N _ _).continuous.comp (by fun_prop)).norm.pow 2).const_mul
        _).intervalIntegrable _ _
  -- interpolate the constants and the powers
  set a := 3 + 2 * η with hadef
  set b := 9 - 2 * A with hbdef
  have hJ : (C₁ * T ^ a) ^ (1 - lam) * (C₂ * T ^ b) ^ lam ≤
      (C₁ + C₂) * T ^ (a * (1 - lam) + b * lam) := by
    rw [Real.mul_rpow hC₁.le (by positivity), Real.mul_rpow hC₂.le (by positivity),
      ← Real.rpow_mul hTpos.le, ← Real.rpow_mul hTpos.le]
    have hc : C₁ ^ (1 - lam) * C₂ ^ lam ≤ C₁ + C₂ := by
      calc C₁ ^ (1 - lam) * C₂ ^ lam ≤ (C₁ + C₂) ^ (1 - lam) * (C₁ + C₂) ^ lam := by
            apply mul_le_mul
            · exact Real.rpow_le_rpow hC₁.le (by linarith) (by linarith)
            · exact Real.rpow_le_rpow hC₂.le (by linarith) hlam0
            · positivity
            · positivity
        _ = C₁ + C₂ := by
            rw [← Real.rpow_add (by positivity)]; simp
    calc C₁ ^ (1 - lam) * T ^ (a * (1 - lam)) * (C₂ ^ lam * T ^ (b * lam)) =
          (C₁ ^ (1 - lam) * C₂ ^ lam) * (T ^ (a * (1 - lam)) * T ^ (b * lam)) := by ring
      _ ≤ (C₁ + C₂) * (T ^ (a * (1 - lam)) * T ^ (b * lam)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hTpos]
  -- exponent bookkeeping: `a(1 − λ) + bλ − 2 = 1 + 2η − 2(σ' − σ₁) − λ(2σ₁ − 6 + 2η)`
  have hlamD : lam * (A - σ₁) = σ' - σ₁ := div_mul_cancel₀ _ hD.ne'
  have hDε : 240 ≤ (A - σ₁) * ε := by
    have : 240 / ε ≤ A - σ₁ := by rw [hAdef, hσ₁def]; linarith
    rwa [div_le_iff₀ hε] at this
  have hlamle : lam ≤ 11 * ε / 240 := by
    rw [hlamdef, div_le_iff₀ hD]
    have := hσ'.2
    nlinarith
  have hkey : a * (1 - lam) + b * lam - 2 =
      1 + 2 * η - 2 * (σ' - σ₁) + lam * (6 - 2 * σ₁ - 2 * η) := by
    rw [hadef, hbdef]
    linear_combination (-2 : ℝ) * hlamD
  have hcoef : lam * (6 - 2 * σ₁ - 2 * η) ≤ 6 * (11 * ε / 240) := by
    have h6 : 6 - 2 * σ₁ - 2 * η ≤ 6 := by rw [hσ₁def, hηdef]; linarith
    have h6' : 0 ≤ 6 - 2 * σ₁ - 2 * η := by rw [hσ₁def, hηdef]; linarith
    calc lam * (6 - 2 * σ₁ - 2 * η) ≤ lam * 6 := mul_le_mul_of_nonneg_left h6 hlam0
      _ ≤ (11 * ε / 240) * 6 := by linarith
      _ = 6 * (11 * ε / 240) := by ring
  have hexp : a * (1 - lam) + b * lam - 2 ≤ 2 * (1 - σ) + 2 * μ + ε := by
    rw [hkey]
    linarith [hσ₁def, hηdef, hσ'.1, hcoef]
  -- assemble
  have hT2 : T ^ (a * (1 - lam) + b * lam) / T ^ 2 =
      T ^ (a * (1 - lam) + b * lam - 2) := by
    rw [Real.rpow_sub hTpos, Real.rpow_two]
  have hmono : T ^ (a * (1 - lam) + b * lam - 2) ≤ T ^ (2 * (1 - σ) + 2 * μ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hT1 hexp
  calc ∫ u in (T - 7)..(2 * T + 7), ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2
      ≤ 4 * Real.exp 2 / T ^ 2 *
        ∫ u in (T - 7)..(2 * T + 7), ‖Fw N (3 * T / 2) T ((σ' : ℂ) + u * I)‖ ^ 2 := hint
    _ ≤ 4 * Real.exp 2 / T ^ 2 * ((C₁ + C₂) * T ^ (a * (1 - lam) + b * lam)) := by
        gcongr; exact hthree.trans hJ
    _ = 4 * Real.exp 2 * (C₁ + C₂) * (T ^ (a * (1 - lam) + b * lam) / T ^ 2) := by ring
    _ = 4 * Real.exp 2 * (C₁ + C₂) * T ^ (a * (1 - lam) + b * lam - 2) := by rw [hT2]
    _ ≤ 4 * Real.exp 2 * (C₁ + C₂) * T ^ (2 * (1 - σ) + 2 * μ + ε) := by gcongr

/-- **Under `ζ(1/2 + it) ≪ |t|^{μ+ε}`, `N(σ; T, 2T) = O(T^{2(1−σ)+2μ+ε})` for
`1/2 + ε/4 ≤ σ ≤ 1`.** -/
theorem Nsigma_dyadic_le_mu {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {σ : ℝ} (hσ : 1 / 2 + ε / 4 ≤ σ) (hσ1 : σ ≤ 1) :
    ∃ C T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      (Nsigma σ T (2 * T) : ℝ) ≤ C * T ^ (2 * (1 - σ) + 2 * μ + ε) := by
  obtain ⟨C, T₁, hC, h⟩ := fN_window_le_mu hμ0 hμ1 hMu hε hε1 hσ hσ1
  set κ := ε / 16 with hκdef
  have hκ : 0 < κ := by positivity
  have hκ' : κ ≤ 1 / 4 := by rw [hκdef]; linarith
  refine ⟨3 / κ ^ 2 * (C + 1), max T₁ 20, le_trans (by norm_num) (le_max_right _ _),
    fun T hT => ?_⟩
  have hT20 : 20 ≤ T := le_trans (le_max_right _ _) hT
  have hT₁ : T₁ ≤ T := le_trans (le_max_left _ _) hT
  set N := ⌈T⌉₊
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  set e := 2 * (1 - σ) + 2 * μ + ε
  have hw := Nsigma_window_le hN2 (κ := κ) (σ := σ) (T := T) (Λ := C * T ^ e) hκ hκ'
    (by linarith) hσ1 hT20 (fun σ' hσ' => h T hT₁ σ' hσ')
  have hsmall : (T + 1) * (2 * (2 * (N : ℝ) ^ ((3 : ℝ) - 5)) ^ 2) ≤ 1 := by
    set y : ℝ := (N : ℝ)
    have hy : 20 ≤ y := by linarith
    rw [show (3 : ℝ) - 5 = -2 by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]
    rw [show (T + 1) * (2 * (2 * (y ^ 2)⁻¹) ^ 2) = 8 * (T + 1) / y ^ 4 by field_simp; ring]
    rw [div_le_one (by positivity)]
    have h1 : 8 * (T + 1) ≤ 9 * y := by linarith
    have h3 : (9 : ℝ) ≤ y ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hy 3
      norm_num at this; linarith
    have h2 : 9 * y ≤ y ^ 4 := by
      rw [show y ^ 4 = y * y ^ 3 by ring]; nlinarith
    linarith
  have hTe : 1 ≤ T ^ e := Real.one_le_rpow (by linarith) (by simp only [e]; linarith)
  have hNs : 0 ≤ (Nsigma σ T (2 * T) : ℝ) := Nat.cast_nonneg _
  have key : κ ^ 2 / 3 * (Nsigma σ T (2 * T) : ℝ) ≤ (C + 1) * T ^ e := by
    have : κ / 6 * (2 * κ) = κ ^ 2 / 3 := by ring
    rw [this] at hw
    have e2 : (C + 1) * T ^ e = C * T ^ e + T ^ e := by ring
    have h3 := add_le_add (le_refl (C * T ^ e)) hsmall
    have h4 : C * T ^ e + 1 ≤ (C + 1) * T ^ e := by rw [e2]; linarith
    exact (hw.trans h3).trans h4
  calc (Nsigma σ T (2 * T) : ℝ) = 3 / κ ^ 2 * (κ ^ 2 / 3 * (Nsigma σ T (2 * T) : ℝ)) := by
        field_simp
    _ ≤ 3 / κ ^ 2 * ((C + 1) * T ^ e) := by gcongr
    _ = 3 / κ ^ 2 * (C + 1) * T ^ e := by ring

/-- **Zero density from a sup bound**: if `0 ≤ μ ≤ 1/2` and `ζ(1/2 + it) ≪_ε |t|^{μ+ε}` for every
`ε > 0`, then `N(σ; 0, T) = O(T^{2(1−σ)+2μ+ε})` for every `σ` and every `ε > 0`. -/
theorem Nsigma_isBigO_of_mu {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ) + 2 * μ + ε) := by
  rcases le_or_gt 1 σ with hσ1 | hσ1
  · have : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) = fun _ => 0 := by
      funext T; rw [Nsigma_eq_zero_of_one_le hσ1]; simp
    rw [this]
    exact isBigO_zero _ _
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₀1 : ε₀ ≤ 1 := min_le_right _ _
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  refine IsBigO.trans ?_
    (rpow_isBigO_rpow (by linarith : 2 * (1 - σ) + 2 * μ + ε₀ ≤ 2 * (1 - σ) + 2 * μ + ε))
  rcases le_or_gt σ (1 / 2 + ε₀ / 4) with hsmall | hbig
  · have h1 : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => (Ncount 0 T : ℝ) :=
      isBigO_of_le _ fun T => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nsigma_le_Ncount σ 0 T
    refine (h1.trans (ncount_isBigO_rpow_aux (ε := ε₀ / 2) (by positivity))).trans ?_
    exact rpow_isBigO_rpow (by linarith)
  · obtain ⟨C, T₁, hT₁, h⟩ := Nsigma_dyadic_le_mu hμ0 hμ1 hMu hε₀ hε₀1 hbig.le hσ1.le
    have he : 0 < 2 * (1 - σ) + 2 * μ + ε₀ := by linarith
    obtain ⟨M, D, hM, hD, hb⟩ := Nsigma_le_of_dyadic he hT₁ h
    refine Asymptotics.IsBigO.of_bound (M + D) ?_
    filter_upwards [eventually_ge_atTop T₁] with T hT
    have hT1 : 1 ≤ T := le_trans hT₁ hT
    have hTe : 1 ≤ T ^ (2 * (1 - σ) + 2 * μ + ε₀) := Real.one_le_rpow hT1 he.le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have := hb T hT
    nlinarith

/-- Lindelöf's convexity bound in the form of the μ-hypothesis with `μ = 1/4`. -/
lemma half_convexity_mu (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / 4 + ε) := by
  obtain ⟨C, hC⟩ := Lindelof.riemannZeta_half_convexity_bound
  refine ⟨max C 0 / ε, fun t ht => ?_⟩
  have ht0 : 0 < |t| := by linarith
  have hlog : Real.log |t| ≤ |t| ^ ε / ε := Real.log_le_rpow_div ht0.le hε
  have hlog0 : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
  have hq : 0 ≤ |t| ^ (1 / 4 : ℝ) := by positivity
  calc ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / 4 : ℝ) * Real.log |t| := hC t ht
    _ ≤ max C 0 * |t| ^ (1 / 4 : ℝ) * Real.log |t| := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * |t| ^ (1 / 4 : ℝ) * (|t| ^ ε / ε) := by
        gcongr
    _ = max C 0 / ε * (|t| ^ (1 / 4 : ℝ) * |t| ^ ε) := by ring
    _ = max C 0 / ε * |t| ^ (1 / 4 + ε) := by rw [← Real.rpow_add ht0]

/-- **Unconditional zero density from convexity**: `N(σ; 0, T) = O(T^{5/2−2σ+ε})` for every `σ` and
every `ε > 0`. Below `T^1` exactly when `σ > 3/4`. -/
theorem Nsigma_isBigO_convexity (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (5 / 2 - 2 * σ + ε) := by
  have h := Nsigma_isBigO_of_mu (μ := 1 / 4) (by norm_num) (by norm_num) half_convexity_mu σ hε
  have e : 2 * (1 - σ) + 2 * (1 / 4 : ℝ) + ε = 5 / 2 - 2 * σ + ε := by ring
  rwa [e] at h

end LeanClassics.DensityMu
