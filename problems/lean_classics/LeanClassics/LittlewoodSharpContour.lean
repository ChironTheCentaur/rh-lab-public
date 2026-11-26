/-
# Littlewood's sharp constants on the 1-line, part 1: the smoothed Perron error near `Re = 1/2`

`perron_error`: under RH, for a bump `ν` as in `LittlewoodOne`, `a ≥ 1` and `1/2 < σ₀ ≤ 3/4` with
`a(1 − σ₀) > 1`, uniformly for `1 ≤ u ≤ 2` and `t ≥ T`,
`‖F(u + it) − ∑_{n < ⌈2X⌉} Λ(n) n^{−u−it} S(n/X)‖ ≤ K (log t)^{−(a(1−σ₀) − 1)}`,
with `F = −ζ'/ζ`, `X = (log t)^a` and `S = Smooth1 ν (1/2)`. So the error tends to `0`, where
`LittlewoodOne.logDeriv_le_sum` only bounds it by a constant.

Proof. `LittlewoodOne`'s contour argument (`perron_F`, `half_shift`), with the left line moved from
`Re(s + w) = 3/4` to `Re(s + w) = σ₀`: there `‖ζ'/ζ‖ ≤ C log τ` (`RHLogUniform` with `ε = 2σ₀ − 1`)
and `X^{σ₀ − u} ≤ (log t)^{−a(1−σ₀)}`; `‖F(u + it)‖ ≤ K log t` from `LittlewoodOne.logDeriv_le_sum`
and Mertens. The sections `g_left'`, `g_horiz'`, `contour_bound'` are `LittlewoodOne`'s `g_left`,
`g_horiz`, `contour_bound_explicit` with `3/4` replaced by `σ₀`.
-/
import LeanClassics.LittlewoodOne

open Complex Real Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.LittlewoodSharp

open LittlewoodOne

local notation "𝓜" => mellin

/-! ### 1. The contour with the left line at `Re(s + w) = σ₀` -/

/-- On the left line `Re(s + w) = σ₀`, `Im w ≥ −t/2`. -/
lemma g_left' {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hσ₀' : σ₀ ≤ 3 / 4) {ν : ℝ → ℝ} {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹)
    {C_L T_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ τ : ℝ, T_L ≤ τ →
      ‖deriv riemannZeta ((σ₀ : ℂ) + τ * I) / riemannZeta ((σ₀ : ℂ) + τ * I)‖ ≤
        C_L * Real.log τ)
    {u t X Q : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (ht1 : 1 ≤ t) (htL : T_L ≤ t / 2) (hX : 1 ≤ X)
    (hQ : ‖F (u + t * I)‖ ≤ Q) {v : ℝ} (hv : -(t / 2) ≤ v) :
    ‖g ν (u + t * I) X ((σ₀ - u : ℝ) + v * I)‖ ≤
      128 * C₁ * X ^ (σ₀ - 1 : ℝ) * (C_L * Real.log t + Q + 2 * C_L) *
        (1 + |v|) ^ (-(3 / 2) : ℝ) := by
  set w : ℂ := ((σ₀ - u : ℝ) : ℂ) + v * I with hw
  have hwre : w.re = σ₀ - u := by simp [hw]
  have hwim : w.im = v := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwre; simp at hwre; linarith
  have hb := g_norm (s := u + t * I) hC₁ (by linarith : (0 : ℝ) < X) hw0 (by rw [hwre]; linarith)
    (by rw [hwre]; linarith)
  have hsw : (u : ℂ) + t * I + w = (σ₀ : ℂ) + ((t + v : ℝ) : ℂ) * I := by
    rw [hw]; push_cast; ring
  have hF : ‖F ((u : ℂ) + t * I + w)‖ ≤ C_L * Real.log (t + v) := by
    rw [hsw, F, norm_neg]; exact hL _ (by linarith)
  have hlog := log_add_le ht1 (by linarith : 0 < t + v)
  have hn := inv_norm_sq_le (w := w) (r := 1 / 4) (by norm_num) (by norm_num)
    (by rw [hwre, abs_of_neg (by linarith)]; linarith)
  rw [hwim] at hn
  have hXw : X ^ w.re ≤ X ^ (σ₀ - 1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by rw [hwre]; linarith)
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
  set p : ℝ := 1 + |v| with hp
  have hp1 : 1 ≤ p := by linarith [abs_nonneg v]
  have hp0 : 0 < p := by linarith
  have e1 : p ^ (1 / 2 : ℝ) * p ^ (-2 : ℝ) = p ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hp0]; norm_num
  have e2 : p ^ (-2 : ℝ) ≤ p ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hA : ‖F ((u : ℂ) + t * I + w)‖ + ‖F (u + t * I)‖ ≤
      (C_L * Real.log t + Q) + 2 * C_L * p ^ (1 / 2 : ℝ) := by nlinarith
  have hXp : 0 ≤ X ^ (σ₀ - 1 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ‖g ν (u + t * I) X w‖
      ≤ (‖F ((u : ℂ) + t * I + w)‖ + ‖F (u + t * I)‖) * (2 * C₁ * (‖w‖ ^ 2)⁻¹) * X ^ w.re := hb
    _ ≤ ((C_L * Real.log t + Q) + 2 * C_L * p ^ (1 / 2 : ℝ)) *
          (2 * C₁ * (4 / (1 / 4) ^ 2 * p ^ (-2 : ℝ))) * X ^ (σ₀ - 1 : ℝ) := by
        gcongr
    _ = 128 * C₁ * X ^ (σ₀ - 1 : ℝ) * ((C_L * Real.log t + Q) * p ^ (-2 : ℝ) +
          2 * C_L * (p ^ (1 / 2 : ℝ) * p ^ (-2 : ℝ))) := by ring
    _ ≤ 128 * C₁ * X ^ (σ₀ - 1 : ℝ) * ((C_L * Real.log t + Q) * p ^ (-(3 / 2) : ℝ) +
          2 * C_L * p ^ (-(3 / 2) : ℝ)) := by
        rw [e1]; gcongr
    _ = _ := by ring


/-- On a horizontal segment `Im w = y`, `σ₀ − Re s ≤ Re w ≤ 3/2`. -/
lemma g_horiz' {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hσ₀' : σ₀ ≤ 3 / 4) {ν : ℝ → ℝ} {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹)
    {C_S T_S : ℝ}
    (hS : ∀ σ τ : ℝ, σ₀ ≤ σ → T_S ≤ τ →
      ‖deriv riemannZeta (σ + τ * I) / riemannZeta (σ + τ * I)‖ ≤ C_S * Real.log τ ^ 9)
    {u t X Q : ℝ} (hu2 : u ≤ 2) (hX : 1 ≤ X) (hQ : ‖F (u + t * I)‖ ≤ Q)
    {x y : ℝ} (hx1 : σ₀ - u ≤ x) (hx2 : x ≤ 3 / 2) (hy : y ≠ 0) (hty : T_S ≤ t + y) :
    ‖g ν (u + t * I) X (x + y * I)‖ ≤
      (C_S * Real.log (t + y) ^ 9 + Q) * (2 * C₁ * (y ^ 2)⁻¹) * X ^ (3 / 2 : ℝ) := by
  set w : ℂ := (x : ℂ) + y * I with hw
  have hwre : w.re = x := by simp [hw]
  have hwim : w.im = y := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim; exact hy hwim.symm
  have hb := g_norm (s := u + t * I) hC₁ (by linarith : (0 : ℝ) < X) hw0 (by rw [hwre]; linarith)
    (by rw [hwre]; linarith)
  have hsw : (u : ℂ) + t * I + w = ((u + x : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I := by
    rw [hw]; push_cast; ring
  have hF : ‖F ((u : ℂ) + t * I + w)‖ ≤ C_S * Real.log (t + y) ^ 9 := by
    rw [hsw, F, norm_neg]; exact hS _ _ (by linarith) hty
  have hn : (‖w‖ ^ 2)⁻¹ ≤ (y ^ 2)⁻¹ := by
    have h1 : |y| ≤ ‖w‖ := by rw [← hwim]; exact Complex.abs_im_le_norm w
    have h2 : 0 < y ^ 2 := by positivity
    rw [← sq_abs y]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg y) h1 2)
  have hXw : X ^ w.re ≤ X ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by rw [hwre]; linarith)
  have hA : ‖F ((u : ℂ) + t * I + w)‖ + ‖F (u + t * I)‖ ≤ C_S * Real.log (t + y) ^ 9 + Q :=
    add_le_add hF hQ
  calc ‖g ν (u + t * I) X w‖
      ≤ (‖F ((u : ℂ) + t * I + w)‖ + ‖F (u + t * I)‖) * (2 * C₁ * (‖w‖ ^ 2)⁻¹) * X ^ w.re := hb
    _ ≤ _ := by
        refine mul_le_mul (mul_le_mul hA (mul_le_mul_of_nonneg_left hn (by positivity))
          (by positivity) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hA)) hXw
          (Real.rpow_nonneg (by linarith) _) ?_
        exact mul_nonneg ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hA) (by positivity)

/-- The contour estimate with explicit constants. -/
lemma contour_bound' {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hσ₀' : σ₀ ≤ 3 / 4) (hRH : RiemannHypothesis)
    {ν : ℝ → ℝ} (hν : Continuous ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹)
    {M : ℝ} (hM : ∀ z : ℂ, 2 ≤ z.re → ‖deriv riemannZeta z / riemannZeta z‖ ≤ M)
    {C_L T_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ τ : ℝ, T_L ≤ τ →
      ‖deriv riemannZeta ((σ₀ : ℂ) + τ * I) / riemannZeta ((σ₀ : ℂ) + τ * I)‖ ≤
        C_L * Real.log τ)
    {C_S T_S : ℝ} (hCS0 : 0 ≤ C_S) (hTS1 : 1 ≤ T_S)
    (hS : ∀ σ τ : ℝ, σ₀ ≤ σ → T_S ≤ τ →
      ‖deriv riemannZeta (σ + τ * I) / riemannZeta (σ + τ * I)‖ ≤ C_S * Real.log τ ^ 9)
    {u t X Q : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (ht2 : 2 ≤ t) (htL : T_L ≤ t / 2)
    (htS : T_S ≤ t / 2) (hX : 1 ≤ X) (hQ : ‖F (u + t * I)‖ ≤ Q) :
    ‖∫ v : ℝ, g ν (u + t * I) X ((3 / 2 : ℝ) + v * I)‖ ≤
      8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) * (1 + t / 2) ^ (-(1 / 2) : ℝ) *
          (∫ v : ℝ, (1 + |v|) ^ (-(3 / 2) : ℝ)) +
        128 * C₁ * X ^ (σ₀ - 1 : ℝ) * (C_L * Real.log t + Q + 2 * C_L) *
          (∫ v : ℝ, (1 + |v|) ^ (-(3 / 2) : ℝ)) +
        3 * ((C_S * Real.log (t / 2) ^ 9 + Q) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
          X ^ (3 / 2 : ℝ)) := by
  set s : ℂ := u + t * I with hs
  set a : ℝ := σ₀ - u with ha
  set b : ℝ := 3 / 2 with hb
  set T₁ : ℝ := t / 2 with hT₁
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  have hsre : s.re = u := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hsV : s ∈ V := ⟨by rw [hsre]; linarith, fun h => by
    have := congrArg Complex.im h; rw [hsim] at this; simp at this; linarith⟩
  have hdiff : ∀ z : ℂ, s + z ∈ V → DifferentiableAt ℂ (g ν s X) z :=
    fun z hz => g_differentiableAt hRH hν suppν hsV hX0 hz
  have hVof : ∀ z : ℂ, 1 / 2 < (s + z).re → 0 < (s + z).im → s + z ∈ V := by
    intro z h1 h2
    exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
  have hVre : ∀ z : ℂ, 1 / 2 < (s + z).re → (s + z).re ≠ 1 → s + z ∈ V := by
    intro z h1 h2
    exact ⟨h1, fun h => h2 (by rw [h]; simp)⟩
  set I32 : ℝ := ∫ v : ℝ, (1 + |v|) ^ (-(3 / 2) : ℝ) with hI32
  have hint32 := integrable_pow_neg (r := 3 / 2) (by norm_num)
  have hint2 := integrable_pow_neg (r := 2) (by norm_num)
  -- the right line
  set fR : ℝ → ℂ := fun v => g ν s X ((b : ℂ) + v * I) with hfR
  have hfRc : Continuous fR := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hz : s + ((b : ℂ) + v * I) ∈ V := hVre _ (by simp [hsre, hb]; linarith)
      (by simp [hsre, hb]; linarith)
    exact ContinuousAt.comp (g := g ν s X) (f := fun v : ℝ => (b : ℂ) + (v : ℂ) * I)
      (hdiff _ hz).continuousAt (by fun_prop)
  have hRb : ∀ v : ℝ, ‖fR v‖ ≤ 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-2 : ℝ) :=
    fun v => g_right hC₁0 hC₁ hM (by rw [hsre]; exact hu1) hX hQ v
  have hfRi : MeasureTheory.Integrable fR := by
    refine (hint2.const_mul (8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ))).mono'
      hfRc.aestronglyMeasurable (MeasureTheory.ae_of_all _ fun v => ?_)
    exact hRb v
  -- the left line
  set fL : ℝ → ℂ := fun v => g ν s X ((a : ℂ) + v * I) with hfL
  set KL : ℝ := 128 * C₁ * X ^ (σ₀ - 1 : ℝ) * (C_L * Real.log t + Q + 2 * C_L) with hKL
  have hLb : ∀ v : ℝ, -T₁ ≤ v → ‖fL v‖ ≤ KL * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
    fun v hv => g_left' hσ₀ hσ₀' hC₁0 hC₁ hCL hL hu1 hu2 (by linarith) htL hX hQ hv
  have hfLc : ContinuousOn fL (Ioi (-T₁)) := by
    intro v hv
    have hv' : -T₁ < v := hv
    have hz : s + ((a : ℂ) + v * I) ∈ V := hVof _ (by simp [hsre, ha]; linarith)
      (by simp [hsim]; linarith)
    exact (ContinuousAt.comp (g := g ν s X) (f := fun v : ℝ => (a : ℂ) + (v : ℂ) * I)
      (hdiff _ hz).continuousAt (by fun_prop)).continuousWithinAt
  have hfLi : MeasureTheory.IntegrableOn fL (Ioi (-T₁)) := by
    refine (hint32.const_mul KL).integrableOn.mono' (hfLc.aestronglyMeasurable measurableSet_Ioi)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (MeasureTheory.ae_of_all _ fun v hv => hLb v (le_of_lt hv)))
  -- Cauchy on the half-strip
  have hshift := half_shift (f := g ν s X) (a := a) (b := b) (y₀ := -T₁) (by
      simp [ha, hb]; linarith)
    (fun z h1 h2 h3 => hdiff z (hVof z (by simp [hsre]; linarith [show a = σ₀ - u from rfl])
      (by simp [hsim]; linarith)))
    hfLi hfRi.integrableOn (by
      -- the top edge tends to 0
      set K : ℝ := (2 * 9 ^ 9 * C_S + Q) * (2 * C₁) * X ^ (3 / 2 : ℝ) * (b - a) with hK
      have hba : 0 < b - a := by simp [ha, hb]; linarith
      have hev : ∀ᶠ T : ℝ in atTop, ‖HIntegral (g ν s X) a b T‖ ≤ K * T⁻¹ := by
        filter_upwards [eventually_ge_atTop (max t 1)] with T hT
        have hTt : t ≤ T := le_trans (le_max_left _ _) hT
        have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
        have hT0 : 0 < T := by linarith
        have hXp : 0 ≤ X ^ (3 / 2 : ℝ) := Real.rpow_nonneg hX0.le _
        have hpt : ∀ x ∈ Set.uIoc a b, ‖g ν s X (x + T * I)‖ ≤
            (2 * 9 ^ 9 * C_S + Q) * (2 * C₁) * X ^ (3 / 2 : ℝ) * T⁻¹ := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hx
          have hgh := g_horiz' hσ₀ hσ₀' hC₁0 hC₁ hS hu2 hX hQ (x := x) (y := T)
            (by linarith [hx.1]) (hx.2.trans_eq hb) (by linarith) (by linarith)
          have hlog : Real.log (t + T) ^ 9 ≤ 9 ^ 9 * (2 * T) :=
            (log_pow_nine_le (by linarith)).trans (by nlinarith)
          refine hgh.trans ?_
          have h1 : C_S * Real.log (t + T) ^ 9 + Q ≤ (2 * 9 ^ 9 * C_S + Q) * T := by
            nlinarith [mul_le_mul_of_nonneg_left hlog hCS0]
          calc (C_S * Real.log (t + T) ^ 9 + Q) * (2 * C₁ * (T ^ 2)⁻¹) * X ^ (3 / 2 : ℝ)
              ≤ ((2 * 9 ^ 9 * C_S + Q) * T) * (2 * C₁ * (T ^ 2)⁻¹) * X ^ (3 / 2 : ℝ) := by
                gcongr
            _ = (2 * 9 ^ 9 * C_S + Q) * (2 * C₁) * X ^ (3 / 2 : ℝ) * T⁻¹ := by
                field_simp
        unfold HIntegral
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans (le_of_eq ?_)
        rw [abs_of_pos hba, hK]
        ring
      exact squeeze_zero_norm' hev (by simpa using tendsto_inv_atTop_zero.const_mul K))
  -- split the right line
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := -T₁) hfRi.integrableOn
    hfRi.integrableOn
  have heq : ∫ v : ℝ, fR v = (∫ v in Iic (-T₁), fR v) + (∫ v in Ioi (-T₁), fL v) +
      I * HIntegral (g ν s X) a b (-T₁) := by
    rw [← hsplit]
    have : (∫ v in Ioi (-T₁), fR v) = (∫ v in Ioi (-T₁), fL v) +
        I * HIntegral (g ν s X) a b (-T₁) := by
      rw [← hshift]; simp [hfR, hfL]
    rw [this]; ring
  -- the three bounds
  have hT1pos : 0 < 1 + T₁ := by linarith
  have hb1 : ‖∫ v in Iic (-T₁), fR v‖ ≤
      8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) * (1 + T₁) ^ (-(1 / 2) : ℝ) * I32 := by
    set K : ℝ := 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) * (1 + T₁) ^ (-(1 / 2) : ℝ) with hK
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
    have hK0 : 0 ≤ K := by positivity
    have hpt : ∀ v ∈ Iic (-T₁), ‖fR v‖ ≤ K * (1 + |v|) ^ (-(3 / 2) : ℝ) := by
      intro v hv
      have hv' : T₁ ≤ |v| := by rw [abs_of_neg (by simp at hv; linarith)]; simp at hv; linarith
      have hp0 : 0 < 1 + |v| := by positivity
      have e : (1 + |v|) ^ (-2 : ℝ) = (1 + |v|) ^ (-(1 / 2) : ℝ) * (1 + |v|) ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_add hp0]; norm_num
      have hle : (1 + |v|) ^ (-(1 / 2) : ℝ) ≤ (1 + T₁) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hT1pos (by linarith) (by norm_num)
      refine (hRb v).trans ?_
      rw [e, hK]
      have : 0 ≤ (1 + |v|) ^ (-(3 / 2) : ℝ) := by positivity
      have h8 : 0 ≤ 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) := by positivity
      calc 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) *
            ((1 + |v|) ^ (-(1 / 2) : ℝ) * (1 + |v|) ^ (-(3 / 2) : ℝ))
          ≤ 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) *
            ((1 + T₁) ^ (-(1 / 2) : ℝ) * (1 + |v|) ^ (-(3 / 2) : ℝ)) := by gcongr
        _ = _ := by ring
    calc ‖∫ v in Iic (-T₁), fR v‖ ≤ ∫ v in Iic (-T₁), K * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
          MeasureTheory.norm_integral_le_of_norm_le (hint32.const_mul K).integrableOn
            ((MeasureTheory.ae_restrict_iff' measurableSet_Iic).mpr
              (MeasureTheory.ae_of_all _ hpt))
      _ ≤ ∫ v : ℝ, K * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
          MeasureTheory.setIntegral_le_integral (hint32.const_mul K)
            (MeasureTheory.ae_of_all _ fun v => by positivity)
      _ = K * I32 := by rw [hI32, MeasureTheory.integral_const_mul]
  have hb2 : ‖∫ v in Ioi (-T₁), fL v‖ ≤ KL * I32 := by
    have hKL0 : 0 ≤ KL := by
      have : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      positivity
    calc ‖∫ v in Ioi (-T₁), fL v‖ ≤ ∫ v in Ioi (-T₁), KL * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
          MeasureTheory.norm_integral_le_of_norm_le (hint32.const_mul KL).integrableOn
            ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
              (MeasureTheory.ae_of_all _ fun v hv => hLb v (le_of_lt hv)))
      _ ≤ ∫ v : ℝ, KL * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
          MeasureTheory.setIntegral_le_integral (hint32.const_mul KL)
            (MeasureTheory.ae_of_all _ fun v => by positivity)
      _ = KL * I32 := by rw [hI32, MeasureTheory.integral_const_mul]
  have hb3 : ‖I * HIntegral (g ν s X) a b (-T₁)‖ ≤
      3 * ((C_S * Real.log (t / 2) ^ 9 + Q) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
          X ^ (3 / 2 : ℝ)) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hpt : ∀ x ∈ Set.uIoc a b, ‖g ν s X (x + (-T₁ : ℝ) * I)‖ ≤
        (C_S * Real.log (t / 2) ^ 9 + Q) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) * X ^ (3 / 2 : ℝ) := by
      intro x hx
      rw [Set.uIoc_of_le (by simp [ha, hb]; linarith)] at hx
      have := g_horiz' hσ₀ hσ₀' hC₁0 hC₁ hS hu2 hX hQ (x := x) (y := -T₁) (by linarith [hx.1])
        (hx.2.trans_eq hb) (by linarith) (by linarith)
      rwa [show t + -T₁ = t / 2 by rw [hT₁]; ring] at this
    unfold HIntegral
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [abs_of_pos (by simp [ha, hb]; linarith), mul_comm]
    have h0 : 0 ≤ (C_S * Real.log (t / 2) ^ 9 + Q) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
        X ^ (3 / 2 : ℝ) := by
      have := (norm_nonneg _).trans (hpt b (by
        rw [Set.uIoc_of_le (by simp [ha, hb]; linarith)]; exact ⟨by simp [ha, hb]; linarith, le_rfl⟩))
      exact this
    exact mul_le_mul_of_nonneg_right (show b - a ≤ 3 by rw [hb, ha]; linarith) h0
  rw [heq]
  calc ‖(∫ v in Iic (-T₁), fR v) + (∫ v in Ioi (-T₁), fL v) + I * HIntegral (g ν s X) a b (-T₁)‖
      ≤ ‖∫ v in Iic (-T₁), fR v‖ + ‖∫ v in Ioi (-T₁), fL v‖ +
          ‖I * HIntegral (g ν s X) a b (-T₁)‖ := norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add hb1 hb2) hb3
/-! ### 2. Bounds for `ζ'/ζ` at `σ₀` -/

/-- Under RH, `|ζ'/ζ(σ₀ + iτ)| ≤ C log τ` for `τ ≥ T`, `1/2 < σ₀ ≤ 1`. -/
lemma logDeriv_bound_left' (hRH : RiemannHypothesis) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
    (hσ₀1 : σ₀ ≤ 1) : ∃ C T : ℝ, 0 ≤ C ∧ 3 ≤ T ∧ ∀ τ : ℝ,
    T ≤ τ → ‖deriv riemannZeta ((σ₀ : ℂ) + τ * I) / riemannZeta ((σ₀ : ℂ) + τ * I)‖ ≤
      C * Real.log τ := by
  obtain ⟨C, T, h⟩ := RHLogUniform.logDeriv_bound_uniform hRH (σ₀ := σ₀) hσ₀
    (ε := 2 * σ₀ - 1) (by linarith)
  refine ⟨max C 0, max T 3, le_max_right _ _, le_max_right _ _, fun τ hτ => ?_⟩
  have hτT : T ≤ τ := le_trans (le_max_left _ _) hτ
  have hτ3 : 3 ≤ τ := le_trans (le_max_right _ _) hτ
  have hl : 0 ≤ Real.log τ := Real.log_nonneg (by linarith)
  have := h σ₀ le_rfl hσ₀1 τ hτT
  rw [show (2 - 2 * σ₀ + (2 * σ₀ - 1)) = 1 by ring, Real.rpow_one] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)

/-- Under RH, `|ζ'/ζ(σ + iτ)| ≤ C log⁹ τ` for `σ ≥ σ₀ > 1/2`, `τ ≥ T`. -/
lemma logDeriv_bound_strip' (hRH : RiemannHypothesis) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C T : ℝ, 0 ≤ C ∧ 3 ≤ T ∧ ∀ σ τ : ℝ,
    σ₀ ≤ σ → T ≤ τ → ‖deriv riemannZeta (σ + τ * I) / riemannZeta (σ + τ * I)‖ ≤
      C * Real.log τ ^ 9 := by
  obtain ⟨C, T, h⟩ := RHLogUniform.logDeriv_bound_uniform hRH (σ₀ := σ₀) hσ₀
    (ε := 1 / 2) (by norm_num)
  obtain ⟨A, hA, C', hC', h'⟩ := LogDerivZetaBndUnif
  refine ⟨max (max C 0) C', max T 4, le_trans (le_max_right _ _) (le_max_left _ _),
    by linarith [le_max_right T 4], fun σ τ hσ hτ => ?_⟩
  have hτT : T ≤ τ := le_trans (le_max_left _ _) hτ
  have hτ4 : 4 ≤ τ := le_trans (le_max_right _ _) hτ
  have hl1 : 1 ≤ Real.log τ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hl0 : 0 ≤ Real.log τ := by linarith
  rcases le_total σ 1 with hσ1 | hσ1
  · have := h σ hσ hσ1 τ hτT
    refine this.trans ?_
    have hp : Real.log τ ^ (2 - 2 * σ + 1 / 2) ≤ Real.log τ ^ 9 := by
      calc Real.log τ ^ (2 - 2 * σ + 1 / 2) ≤ Real.log τ ^ (9 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
        _ = Real.log τ ^ 9 := by norm_cast
    have hp0 : 0 ≤ Real.log τ ^ (2 - 2 * σ + 1 / 2) := Real.rpow_nonneg hl0 _
    calc C * Real.log τ ^ (2 - 2 * σ + 1 / 2) ≤ max C 0 * Real.log τ ^ (2 - 2 * σ + 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
      _ ≤ max (max C 0) C' * Real.log τ ^ 9 :=
          mul_le_mul (le_max_left _ _) hp hp0 (le_trans (le_max_right _ _) (le_max_left _ _))
  · have habs : |τ| = τ := abs_of_pos (by linarith)
    have hmem : σ ∈ Ici (1 - A / Real.log |τ| ^ 9) := by
      rw [habs]
      have : 0 ≤ A / Real.log τ ^ 9 := div_nonneg hA.1.le (by positivity)
      simp only [mem_Ici]; linarith
    have := h' σ τ (by rw [habs]; linarith) hmem
    rw [habs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Under RH, `‖F(u + it)‖ ≤ K log t` for `1 ≤ u ≤ 2`, `t ≥ T` (from
`LittlewoodOne.logDeriv_le_sum` and Mertens; much weaker than what that gives). -/
lemma F_bound (hRH : RiemannHypothesis) : ∃ K T : ℝ, 0 ≤ K ∧ 8 ≤ T ∧ ∀ u t : ℝ,
    1 ≤ u → u ≤ 2 → T ≤ t → ‖F (u + t * I)‖ ≤ K * Real.log t := by
  obtain ⟨E, T, hE, hT8, h⟩ := logDeriv_le_sum hRH
  refine ⟨E + Real.log 3 + Real.log 4 + 4 + 40, max T (Real.exp 1), by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith, le_trans hT8 (le_max_left _ _), fun u t hu1 hu2 ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have hte : Real.exp 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) hte
  have hL1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr hte
  have hb := h u t hu1 hu2 htT
  set B : ℕ := ⌈2 * Real.log t ^ (40 : ℝ)⌉₊ with hB
  have hB1 : 1 ≤ B := by
    rw [hB, Nat.one_le_ceil_iff]; positivity
  have hmert := Zeta23.Cheb.mertensFirst (x := (B : ℝ)) (by exact_mod_cast hB1)
  rw [Nat.floor_natCast] at hmert
  have hsum : ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-u) ≤
      ∑ n ∈ Finset.Ioc 0 B, Λ n / n := by
    have e : ∀ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-u) ≤ Λ n / n := by
      intro n _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (n : ℝ) ^ (-u) ≤ (n : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      rw [Real.rpow_neg_one] at this
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left this ArithmeticFunction.vonMangoldt_nonneg
    refine (Finset.sum_le_sum e).trans ?_
    calc ∑ n ∈ Finset.range B, Λ n / (n : ℝ) ≤ ∑ n ∈ Finset.Icc 0 B, Λ n / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => by simp at hn ⊢; omega)
            (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      _ = ∑ n ∈ Finset.Ioc 0 B, Λ n / (n : ℝ) := by
          rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]; simp
  have hlogB := log_card_le hL1
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 : ∑ n ∈ Finset.Ioc 0 B, Λ n / n ≤ Real.log B + Real.log 4 + 4 := by
    have := (abs_le.mp hmert).2; linarith
  have hLL : Real.log (Real.log t) ≤ Real.log t := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log t by linarith); linarith
  have hF : ‖F (u + t * I)‖ = ‖deriv riemannZeta (u + t * I) / riemannZeta (u + t * I)‖ := by
    rw [F, norm_neg]
  rw [hF]
  calc ‖deriv riemannZeta (u + t * I) / riemannZeta (u + t * I)‖
      ≤ E + ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-u) := hb
    _ ≤ E + (Real.log 3 + 40 * Real.log (Real.log t) + Real.log 4 + 4) := by linarith
    _ ≤ (E + Real.log 3 + Real.log 4 + 4 + 40) * Real.log t := by nlinarith

/-! ### 3. The error terms -/

/-- `L^x L^y = L^{x+y}` for `L > 0`, as a rewriting helper. -/
lemma rpow_mul_rpow {L : ℝ} (hL : 0 < L) (x y : ℝ) : L ^ x * L ^ y = L ^ (x + y) :=
  (Real.rpow_add hL x y).symm

/-- The bookkeeping: with `L = log t ≥ 1`, `X = L^a`, `κ = a(1 − σ₀) − 1 > 0` and
`L^{10 + 2a + κ} ≤ t^{1/2}/2`, the three error terms of `contour_bound'` are `O(L^{−κ})`. -/
lemma error_terms_le' {C₁ M C_L C_S K_Q I32 L t a σ₀ : ℝ} (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M)
    (hCL : 0 ≤ C_L) (hCS : 0 ≤ C_S) (hKQ : 0 ≤ K_Q) (hI : 0 ≤ I32) (hL1 : 1 ≤ L) (ht2 : 2 ≤ t)
    (hLt : L = Real.log t) (ha : 0 ≤ a) (hκ : 0 < a * (1 - σ₀) - 1)
    (hP : L ^ (10 + 2 * a + (a * (1 - σ₀) - 1)) ≤ 1 / 2 * t ^ (1 / 2 : ℝ)) :
    8 * C₁ * (M + K_Q * L) * (L ^ a) ^ (3 / 2 : ℝ) * (1 + t / 2) ^ (-(1 / 2) : ℝ) * I32 +
        128 * C₁ * (L ^ a) ^ (σ₀ - 1 : ℝ) * (C_L * Real.log t + K_Q * L + 2 * C_L) * I32 +
        3 * ((C_S * Real.log (t / 2) ^ 9 + K_Q * L) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
          (L ^ a) ^ (3 / 2 : ℝ)) ≤
      (8 * C₁ * (M + K_Q) * I32 + 128 * C₁ * (3 * C_L + K_Q) * I32 + 24 * C₁ * (C_S + K_Q)) *
        L ^ (-(a * (1 - σ₀) - 1)) := by
  set κ : ℝ := a * (1 - σ₀) - 1 with hκdef
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by linarith
  rw [← hLt]
  have e1 : (L ^ a) ^ (3 / 2 : ℝ) = L ^ (3 / 2 * a) := by
    rw [← Real.rpow_mul hL0.le]; ring_nf
  have e2 : (L ^ a) ^ (σ₀ - 1 : ℝ) = L ^ (-1 - κ) := by
    rw [← Real.rpow_mul hL0.le]; congr 1; rw [hκdef]; ring
  rw [e1, e2]
  have hE0 : 0 < L ^ (-κ) := Real.rpow_pos_of_pos hL0 _
  have hκE : L ^ κ * L ^ (-κ) = 1 := by
    rw [rpow_mul_rpow hL0, add_neg_cancel, Real.rpow_zero]
  have hL9 : L ^ 9 = L ^ (9 : ℝ) := by norm_cast
  have hLog2 : Real.log (t / 2) ^ 9 ≤ L ^ (9 : ℝ) := by
    rw [← hL9, hLt]
    have h1 : 0 ≤ Real.log (t / 2) := Real.log_nonneg (by linarith)
    exact pow_le_pow_left₀ h1 (Real.log_le_log (by linarith) (by linarith)) 9
  have hroot : 1 / 2 * t ^ (1 / 2 : ℝ) ≤ (1 + t / 2) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have : 1 / 2 * t ^ (1 / 2 : ℝ) = (t / 4) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow ht0.le (by norm_num), h4]; ring
    rw [this]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hpos : 0 < (1 + t / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hneg : (1 + t / 2) ^ (-(1 / 2) : ℝ) = ((1 + t / 2) ^ (1 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg (by linarith) _
  have mono : ∀ x y : ℝ, x ≤ y → L ^ x ≤ L ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hL1 h
  -- term 1: (M + K_Q L) L^{3a/2} ≤ (M + K_Q) L^{1 + 3a/2} ≤ (M + K_Q) L^{−κ} (1 + t/2)^{1/2}
  have hT1 : (M + K_Q * L) * L ^ (3 / 2 * a) * (1 + t / 2) ^ (-(1 / 2) : ℝ) ≤
      (M + K_Q) * L ^ (-κ) := by
    rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have hA : M + K_Q * L ≤ (M + K_Q) * L := by nlinarith
    have hB : L * L ^ (3 / 2 * a) * L ^ κ ≤ (1 + t / 2) ^ (1 / 2 : ℝ) := by
      have : L * L ^ (3 / 2 * a) * L ^ κ = L ^ (1 + 3 / 2 * a + κ) := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
      rw [this]
      exact (mono _ _ (by linarith)).trans (hP.trans hroot)
    have hC : (M + K_Q) * L * L ^ (3 / 2 * a) ≤
        (M + K_Q) * L ^ (-κ) * (1 + t / 2) ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hB (show 0 ≤ (M + K_Q) * L ^ (-κ) by positivity)
      calc (M + K_Q) * L * L ^ (3 / 2 * a) =
            (M + K_Q) * (L * L ^ (3 / 2 * a)) * (L ^ κ * L ^ (-κ)) := by rw [hκE]; ring
        _ = (M + K_Q) * L ^ (-κ) * (L * L ^ (3 / 2 * a) * L ^ κ) := by ring
        _ ≤ _ := this
    calc (M + K_Q * L) * L ^ (3 / 2 * a) ≤ (M + K_Q) * L * L ^ (3 / 2 * a) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ _ := hC
  -- term 2: L^{−1−κ} (C_L L + K_Q L + 2 C_L) ≤ (3 C_L + K_Q) L^{−κ}
  have hT2 : L ^ (-1 - κ) * (C_L * L + K_Q * L + 2 * C_L) ≤ (3 * C_L + K_Q) * L ^ (-κ) := by
    have e : L ^ (-1 - κ) * L = L ^ (-κ) := by
      rw [show -1 - κ = -κ - 1 by ring, Real.rpow_sub_one hL0.ne']
      field_simp
    have hA : C_L * L + K_Q * L + 2 * C_L ≤ (3 * C_L + K_Q) * L := by nlinarith
    calc L ^ (-1 - κ) * (C_L * L + K_Q * L + 2 * C_L) ≤ L ^ (-1 - κ) * ((3 * C_L + K_Q) * L) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = (3 * C_L + K_Q) * (L ^ (-1 - κ) * L) := by ring
      _ = _ := by rw [e]
  -- term 3
  have hT3 : (C_S * Real.log (t / 2) ^ 9 + K_Q * L) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
      L ^ (3 / 2 * a) ≤ 8 * C₁ * (C_S + K_Q) * L ^ (-κ) := by
    have hsq : ((-(t / 2)) ^ 2)⁻¹ = 4 / t ^ 2 := by field_simp; ring
    rw [hsq]
    have hL9' : L ≤ L ^ (9 : ℝ) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (9 : ℝ) := mono _ _ (by norm_num)
    have h1 : C_S * Real.log (t / 2) ^ 9 + K_Q * L ≤ (C_S + K_Q) * L ^ (9 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hLog2 hCS, mul_le_mul_of_nonneg_left hL9' hKQ]
    have ht12 : t ^ (1 / 2 : ℝ) ≤ t ^ 2 := by
      calc t ^ (1 / 2 : ℝ) ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by norm_num)
        _ = t ^ 2 := by norm_cast
    have hB : L ^ (9 : ℝ) * L ^ (3 / 2 * a) * L ^ κ ≤ t ^ 2 := by
      have : L ^ (9 : ℝ) * L ^ (3 / 2 * a) * L ^ κ = L ^ (9 + 3 / 2 * a + κ) := by
        rw [rpow_mul_rpow hL0, rpow_mul_rpow hL0]
      rw [this]
      have := (mono _ _ (show 9 + 3 / 2 * a + κ ≤ 10 + 2 * a + κ by linarith)).trans hP
      nlinarith [Real.rpow_nonneg ht0.le (1 / 2 : ℝ)]
    have hB' : L ^ (9 : ℝ) * L ^ (3 / 2 * a) ≤ L ^ (-κ) * t ^ 2 := by
      calc L ^ (9 : ℝ) * L ^ (3 / 2 * a) = L ^ (9 : ℝ) * L ^ (3 / 2 * a) * (L ^ κ * L ^ (-κ)) := by
            rw [hκE, mul_one]
        _ = L ^ (-κ) * (L ^ (9 : ℝ) * L ^ (3 / 2 * a) * L ^ κ) := by ring
        _ ≤ L ^ (-κ) * t ^ 2 := mul_le_mul_of_nonneg_left hB hE0.le
    have ht2' : 0 < t ^ 2 := by positivity
    calc (C_S * Real.log (t / 2) ^ 9 + K_Q * L) * (2 * C₁ * (4 / t ^ 2)) * L ^ (3 / 2 * a)
        ≤ ((C_S + K_Q) * L ^ (9 : ℝ)) * (2 * C₁ * (4 / t ^ 2)) * L ^ (3 / 2 * a) := by gcongr
      _ = 8 * C₁ * (C_S + K_Q) * (L ^ (9 : ℝ) * L ^ (3 / 2 * a)) / t ^ 2 := by ring
      _ ≤ 8 * C₁ * (C_S + K_Q) * (L ^ (-κ) * t ^ 2) / t ^ 2 := by gcongr
      _ = _ := by field_simp
  have hT1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT1
    (show 0 ≤ 8 * C₁ by positivity)) hI
  have hT2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2
    (show 0 ≤ 128 * C₁ by positivity)) hI
  calc _ = 8 * C₁ * ((M + K_Q * L) * L ^ (3 / 2 * a) * (1 + t / 2) ^ (-(1 / 2) : ℝ)) * I32 +
          128 * C₁ * (L ^ (-1 - κ) * (C_L * L + K_Q * L + 2 * C_L)) * I32 +
        3 * ((C_S * Real.log (t / 2) ^ 9 + K_Q * L) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
          L ^ (3 / 2 * a)) := by ring
    _ ≤ 8 * C₁ * ((M + K_Q) * L ^ (-κ)) * I32 + 128 * C₁ * ((3 * C_L + K_Q) * L ^ (-κ)) * I32 +
        3 * (8 * C₁ * (C_S + K_Q) * L ^ (-κ)) := by gcongr
    _ = _ := by ring

/-! ### 4. The Perron error -/

/-- **Under RH**, the smoothed Perron sum approximates `F = −ζ'/ζ` on `1 ≤ Re s ≤ 2` with an
error `O((log t)^{−(a(1−σ₀) − 1)})`, `X = (log t)^a`. -/
theorem perron_error (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {a σ₀ : ℝ} (ha : 1 ≤ a) (hσ₀ : 1 / 2 < σ₀)
    (hσ₀' : σ₀ ≤ 3 / 4) (hκ : 1 < a * (1 - σ₀)) :
    ∃ K T : ℝ, 0 ≤ K ∧ 8 ≤ T ∧ ∀ u t : ℝ, 1 ≤ u → u ≤ 2 → T ≤ t →
      ‖F (u + t * I) - ∑ n ∈ Finset.range ⌈2 * Real.log t ^ a⌉₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-((u : ℂ) + t * I)) *
            (Smooth1 ν (1 / 2) (n / Real.log t ^ a) : ℂ)‖ ≤
        K * Real.log t ^ (-(a * (1 - σ₀) - 1)) := by
  obtain ⟨C₀, C₁, -, hC₁0, hMel⟩ := nu_mellin_bounds diffν suppν
  have hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹ :=
    fun z h1 h2 hz => (hMel z h1 h2).2 hz
  obtain ⟨M, hM0, hM⟩ := logDeriv_bound_two
  obtain ⟨C_L, T_L, hCL, hTL, hL⟩ := logDeriv_bound_left' hRH hσ₀ (by linarith)
  obtain ⟨C_S, T_S, hCS, hTS, hS⟩ := logDeriv_bound_strip' hRH hσ₀
  obtain ⟨K_Q, T_Q, hKQ, hTQ, hQb⟩ := F_bound hRH
  set I32 : ℝ := ∫ v : ℝ, (1 + |v|) ^ (-(3 / 2) : ℝ) with hI32
  have hI0 : 0 ≤ I32 := MeasureTheory.integral_nonneg fun v => by positivity
  set κ : ℝ := a * (1 - σ₀) - 1 with hκdef
  have hκ0 : 0 < κ := by rw [hκdef]; linarith
  have hlo := (isLittleO_log_rpow_rpow_atTop (10 + 2 * a + κ) (by norm_num : (0 : ℝ) < 1 / 2)).def
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hlo
  set E₀ : ℝ := 8 * C₁ * (M + K_Q) * I32 + 128 * C₁ * (3 * C_L + K_Q) * I32 +
    24 * C₁ * (C_S + K_Q) with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  refine ⟨E₀ / (2 * π), max (max 8 T₀) (max (2 * max T_L T_S) T_Q), by positivity,
    le_trans (le_max_left _ _) (le_max_left _ _), fun u t hu1 hu2 ht => ?_⟩
  have ht8 : 8 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htT₀ : T₀ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htLS : 2 * max T_L T_S ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htQ : T_Q ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have htL : T_L ≤ t / 2 := by linarith [le_max_left T_L T_S]
  have htS : T_S ≤ t / 2 := by linarith [le_max_right T_L T_S]
  have ht0 : 0 < t := by linarith
  set Lg : ℝ := Real.log t with hLt
  have hL2 : 2 ≤ Lg := by
    rw [hLt, Real.le_log_iff_exp_le ht0]
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hL1 : 1 ≤ Lg := by linarith
  set X : ℝ := Lg ^ a with hX
  have hX2 : 2 ≤ X := by
    calc (2 : ℝ) ≤ Lg := hL2
      _ = Lg ^ (1 : ℝ) := (Real.rpow_one Lg).symm
      _ ≤ Lg ^ a := Real.rpow_le_rpow_of_exponent_le hL1 ha
  have hX1 : 1 ≤ X := by linarith
  have hP : Lg ^ (10 + 2 * a + κ) ≤ 1 / 2 * t ^ (1 / 2 : ℝ) := by
    have := hT₀ t htT₀
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_nonneg (Real.rpow_nonneg ht0.le _)] at this
  set s : ℂ := u + t * I with hs
  have hsre : s.re = u := by simp [hs]
  have hQ : ‖F s‖ ≤ K_Q * Lg := hQb u t hu1 hu2 htQ
  have hcont := contour_bound' hσ₀ hσ₀' hRH diffν.continuous suppν hC₁0 hC₁ hM hCL hL hCS
    (by linarith) hS hu1 hu2 (by linarith) htL htS hX1 hQ
  have hnum := error_terms_le' hC₁0 hM0 hCL hCS hKQ hI0 hL1 (by linarith) hLt (by linarith) hκ0 hP
  have hper := perron_F diffν νpos suppν mass_one (s := s) (by rw [hsre]; exact hu1) hX2
  have hint : ‖1 / (2 * (π : ℂ)) * ∫ v : ℝ, g ν s X ((3 / 2 : ℝ) + v * I)‖ ≤
      E₀ / (2 * π) * Lg ^ (-κ) := by
    rw [norm_mul, show ‖1 / (2 * (π : ℂ))‖ = 1 / (2 * π) by
      rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos], div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hcont.trans hnum) (by positivity)
  rw [← norm_neg, neg_sub, hper]
  exact hint

end LeanClassics.LittlewoodSharp
