import LeanClassics.PiLiIngham

/-!
# Explicit `δ`-dependence of the kernel `K_δ`

`‖K̂_δ(γ)‖ |γ| ≤ C/δ` with `C` independent of `δ ∈ (0, 1]` (`norm_Khat_mul_le`), hence
`B_δ = Σ m |K̂|/|1/2 + iγ| ≤ (C/δ) Z₂` (`Bδ_le`) and `∫ |f_RL,δ| ≤ 32 C_d L₁ (e^{1/2} + C/δ)` (`integral_norm_fRL_le`).
Rung 2 only needed these for fixed `δ`; Littlewood's rate takes `δ = 1/(2T)`, so the bounds must be polynomial in
`1/δ`.
-/

open MeasureTheory Complex Set Filter

noncomputable section

namespace LeanClassics.PiLiKernel

open LeanClassics.PiLiTest LeanClassics.PiLiEF LeanClassics.PiLiIngham
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "sT" => Real.smoothTransition
local notation "𝒵" => zetaZeroConfig.carrier

variable {δ : ℝ}

/-- `K′(x) = δ⁻² sT″(x/δ) e^{x/2} + δ⁻¹ sT′(x/δ) e^{x/2}/2`. -/
def K' (δ x : ℝ) : ℝ :=
  δ⁻¹ * (deriv (deriv sT) (x / δ) / δ) * Real.exp (x / 2) + δ⁻¹ * deriv sT (x / δ) * (Real.exp (x / 2) / 2)

lemma hasDerivAt_K (hδ : δ ≠ 0) (x : ℝ) : HasDerivAt (K δ) (K' δ x) x := by
  have h1 := hasDerivAt_s1_comp (v := 0) hδ x
  simp only [sub_zero] at h1
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (x / 2)) (Real.exp (x / 2) / 2) x := by
    have := ((hasDerivAt_id x).div_const 2).exp
    simp only [id] at this
    convert this using 1; ring
  have := (h1.const_mul δ⁻¹).mul h2
  refine this.congr_deriv ?_
  simp only [K']

lemma deriv_KC (hδ : δ ≠ 0) (x : ℝ) : deriv (KC δ) x = (K' δ x : ℂ) :=
  (hasDerivAt_K hδ x).ofReal_comp.deriv

lemma abs_K'_le {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (x : ℝ) :
    |K' δ x| ≤ (Icc 0 δ).indicator (fun _ => 2 * Real.exp (1 / 2) * c / δ ^ 2) x := by
  by_cases hx : x ∈ Icc 0 δ
  · rw [indicator_of_mem hx]
    have he : Real.exp (x / 2) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by linarith [hx.2])
    have hep := Real.exp_pos (x / 2)
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0).1
    have h1 := (hc (x / δ)).1
    have h2 := (hc (x / δ)).2
    have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
    unfold K'
    have ha : |δ⁻¹ * (deriv (deriv sT) (x / δ) / δ) * Real.exp (x / 2)| ≤ Real.exp (1 / 2) * c / δ ^ 2 := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hδi, abs_of_pos hδ, abs_of_pos hep]
      calc δ⁻¹ * (|deriv (deriv sT) (x / δ)| / δ) * Real.exp (x / 2) ≤ δ⁻¹ * (c / δ) * Real.exp (1 / 2) := by
            gcongr
        _ = Real.exp (1 / 2) * c / δ ^ 2 := by field_simp
    have hb : |δ⁻¹ * deriv sT (x / δ) * (Real.exp (x / 2) / 2)| ≤ Real.exp (1 / 2) * c / δ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hδi, abs_of_pos (by positivity : 0 < Real.exp (x / 2) / 2)]
      calc δ⁻¹ * |deriv sT (x / δ)| * (Real.exp (x / 2) / 2) ≤ δ⁻¹ * c * Real.exp (1 / 2) := by
            gcongr; linarith
        _ = Real.exp (1 / 2) * c * δ / δ ^ 2 := by field_simp
        _ ≤ Real.exp (1 / 2) * c / δ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hδ1 (by positivity : 0 ≤ Real.exp (1 / 2) * c)
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add ha hb
      _ = _ := by ring
  · rw [indicator_of_notMem hx]
    have h1 := s1_comp_eq_zero (v := 0) hδ (u := x) (by simpa using hx)
    have h2 := s2_comp_eq_zero (v := 0) hδ (u := x) (by simpa using hx)
    simp only [sub_zero] at h1 h2
    simp [K', h1, h2]

lemma integral_norm_deriv_KC_le {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ x, ‖deriv (KC δ) x‖ ≤ 2 * Real.exp (1 / 2) * c / δ := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0).1
  have hint : Integrable ((Icc 0 δ).indicator (fun _ : ℝ => 2 * Real.exp (1 / 2) * c / δ ^ 2)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  calc ∫ x, ‖deriv (KC δ) x‖ ≤ ∫ x, (Icc 0 δ).indicator (fun _ => 2 * Real.exp (1 / 2) * c / δ ^ 2) x := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint
          (Eventually.of_forall fun x => ?_)
        show ‖deriv (KC δ) x‖ ≤ _
        rw [deriv_KC hδ.ne', Complex.norm_real, Real.norm_eq_abs]
        exact abs_K'_le hc hδ hδ1 x
    _ = 2 * Real.exp (1 / 2) * c / δ := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hδ.le,
          smul_eq_mul]
        simp only [sub_zero]
        field_simp

/-- **`‖K̂_δ(γ)‖ |γ| ≤ C/δ`**, `C` independent of `δ ∈ (0, 1]`. -/
theorem norm_Khat_mul_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ γ : ℝ,
    ‖Khat δ γ‖ * |γ| ≤ C / δ := by
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  refine ⟨2 * Real.exp (1 / 2) * c, by positivity, fun δ hδ hδ1 γ => ?_⟩
  have h := Zeta23.Taper.norm_paperFT_mul_le (contDiff_KC (δ := δ).of_le (by norm_num))
    (K_support hδ hδ1) (γ : ℂ)
  simp only [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs] at h
  rw [Khat]
  exact h.trans (integral_norm_deriv_KC_le hc hδ hδ1)

lemma norm_Khat_le_div {C : ℝ} (hC : 0 ≤ C) (hK : ∀ γ : ℝ, ‖Khat δ γ‖ * |γ| ≤ C / δ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (γ : ℝ) :
    ‖Khat δ γ‖ ≤ 2 * (Real.exp (1 / 2) + C / δ) / (1 + |γ|) := by
  have h1 := norm_Khat_le hδ hδ1 γ
  have h2 := hK γ
  have hn := norm_nonneg (Khat δ γ)
  have hCδ : 0 ≤ C / δ := by positivity
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt |γ| 1 with hg | hg
  · nlinarith [abs_nonneg γ]
  · nlinarith [abs_nonneg γ]

/-- **`B_δ ≤ (C/δ) Z₂`.** -/
theorem Bδ_le {C : ℝ} (hK : ∀ γ : ℝ, ‖Khat δ γ‖ * |γ| ≤ C / δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Bδ δ ≤ C / δ * Z₂ := by
  rw [Bδ, Z₂, ← tsum_mul_left]
  refine (summable_norm_zterm hδ hδ1).tsum_le_tsum (fun ρ => ?_) (summable_m_div_sq.mul_left _)
  set γ := (ρ : ℂ).im
  have hγ0 : γ ≠ 0 := LeanClassics.VonKoch.im_ne_zero ρ
  have hγa : 0 < |γ| := abs_pos.mpr hγ0
  have hm : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
  have hz : ‖zterm δ 0 γ‖ ≤ C / δ / γ ^ 2 := by
    rw [zterm, norm_div, norm_mul, norm_cexp_I_mul_mul, one_mul]
    have hd := abs_le_norm_half_add γ
    calc ‖Khat δ γ‖ / ‖(1 / 2 : ℂ) + I * γ‖ ≤ ‖Khat δ γ‖ / |γ| :=
          div_le_div_of_nonneg_left (norm_nonneg _) hγa hd
      _ = ‖Khat δ γ‖ * |γ| / γ ^ 2 := by rw [← sq_abs γ]; field_simp
      _ ≤ C / δ / γ ^ 2 := by gcongr; exact hK γ
  calc (zeroMult (ρ : ℂ) : ℝ) * ‖zterm δ 0 γ‖ ≤ (zeroMult (ρ : ℂ) : ℝ) * (C / δ / γ ^ 2) :=
        mul_le_mul_of_nonneg_left hz hm
    _ = C / δ * ((zeroMult (ρ : ℂ) : ℝ) / γ ^ 2) := by ring

/-- **`∫ |f_RL,δ| ≤ 32 C_d L₁ (e^{1/2} + C/δ)`.** -/
theorem integral_norm_fRL_le {C Cd : ℝ} (hC : 0 ≤ C) (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|))
    (hK : ∀ γ : ℝ, ‖Khat δ γ‖ * |γ| ≤ C / δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ r, ‖fRL δ r‖ ≤ 32 * Cd * L₁ * (Real.exp (1 / 2) + C / δ) := by
  set A := Real.exp (1 / 2) + C / δ
  have hA : 0 ≤ A := by positivity
  have hb : ∀ r : ℝ, ‖fRL δ r‖ ≤ 8 * Cd * A * L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by
    intro r
    have h1 := norm_Khat_le_div hC hK hδ hδ1 r
    have h2 := hG r
    have h3 := one_add_abs_le_norm r
    have hw := log_div_le r
    have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
    have hr1 : 0 < 1 + |r| := by positivity
    have hsq : 1 + r ^ 2 ≤ (1 + |r|) ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
    rw [fRL, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Khat δ r‖ * |EF.gammaBracket r| / ‖(1 / 2 : ℂ) + I * r‖
        ≤ (2 * A / (1 + |r|)) * (Cd * Real.log (2 + |r|)) / ((1 + |r|) / 4) := by
          gcongr
      _ = 8 * Cd * A * (Real.log (2 + |r|) / (1 + |r|) ^ 2) := by field_simp; ring
      _ ≤ 8 * Cd * A * (Real.log (2 + |r|) / (1 + r ^ 2)) := by
          gcongr
      _ ≤ 8 * Cd * A * (L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = _ := by ring
  calc ∫ r, ‖fRL δ r‖ ≤ ∫ r, 8 * Cd * A * L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) :=
        integral_mono ((integrable_fRL hCd hG hδ hδ1).norm)
          ((LeanClassics.Cramer.integrable_rpow_abs one_pos).const_mul _) hb
    _ = 32 * Cd * L₁ * A := by
        rw [integral_const_mul, LeanClassics.Cramer.integral_rpow_abs one_pos]; ring

end LeanClassics.PiLiKernel
