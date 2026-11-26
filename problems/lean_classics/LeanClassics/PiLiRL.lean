import LeanClassics.PiLiKernel
import LeanClassics.DigammaLip

/-!
# A quantitative Riemann–Lebesgue bound for the Γ-term

Rung 2 bounded the Γ-term `paperFT f_RL,δ (v)` by the (non-quantitative) Riemann–Lebesgue lemma, for each fixed
`δ`. Here: if `g` is `L`-Lipschitz and vanishes outside `[−A, A]`, then `‖∫ g(r) e^{ivr} dr‖ ≤ L (A + 1) π/v` for
`v ≥ π` (`norm_integral_mul_cexp_le`; shift `r ↦ r + π/v`), and for `g = f_RL,δ · tri_T` (`T ≥ 1`, `δ ≤ 1`)
the Lipschitz constant is `e^{1/2}(8 C_d log(2 + T) + 20)` (`lipschitz_g`), with `G` Lipschitz by
`DigammaLip.abs_gammaBracket_sub_le`.
-/

open MeasureTheory Complex Set Filter
open scoped Real

noncomputable section

namespace LeanClassics.PiLiRL

open LeanClassics.PiLiTest LeanClassics.PiLiEF LeanClassics.PiLiFejer
open Zeta23

/-- **Quantitative Riemann–Lebesgue.** -/
theorem norm_integral_mul_cexp_le {g : ℝ → ℂ} {L A v : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hg : ∀ r r', ‖g r - g r'‖ ≤ L * |r - r'|) (hsupp : ∀ r, A < |r| → g r = 0) (hv : π ≤ v) :
    ‖∫ r, g r * cexp (I * v * r)‖ ≤ L * (A + 1) * π / v := by
  have hv0 : 0 < v := lt_of_lt_of_le Real.pi_pos hv
  set h := π / v with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by rw [hh, div_le_one hv0]; exact hv
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun r => Metric.continuousAt_iff.mpr fun ε hε => ?_
    refine ⟨ε / (L + 1), by positivity, fun {r'} hr' => ?_⟩
    rw [dist_eq_norm] at hr' ⊢
    calc ‖g r' - g r‖ ≤ L * |r' - r| := hg r' r
      _ ≤ L * (ε / (L + 1)) := by gcongr; rw [← Real.norm_eq_abs]; exact hr'.le
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hcs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -A) (b := A)) fun r hr => hsupp r ?_
    simp only [mem_Icc, not_and_or, not_le] at hr
    rcases hr with hr | hr
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hr
  have hint : ∀ c : ℝ, Integrable fun r => g (r + c) * cexp (I * v * r) := fun c =>
    ((hcont.comp (continuous_id.add continuous_const)).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((hcs.comp_homeomorph (Homeomorph.addRight c)).mul_right)
  set J := ∫ r, g r * cexp (I * v * r)
  have hshift : J = -∫ r, g (r + h) * cexp (I * v * r) := by
    have e1 := integral_add_right_eq_self (μ := volume) (fun r => g r * cexp (I * v * r)) h
    rw [show J = ∫ r, g r * cexp (I * v * r) from rfl, ← e1, ← integral_neg]
    congr 1; ext r
    have : cexp (I * v * ((r + h : ℝ) : ℂ)) = -cexp (I * v * r) := by
      rw [show I * (v : ℂ) * ((r + h : ℝ) : ℂ) = I * v * r + π * I by
        have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
        rw [hh]; push_cast; field_simp, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    simp only [this]; ring
  have h2J : 2 * J = ∫ r, (g r - g (r + h)) * cexp (I * v * r) := by
    have hi0 := hint 0
    simp only [add_zero] at hi0
    rw [show (fun r => (g r - g (r + h)) * cexp (I * v * r)) =
      fun r => g r * cexp (I * v * r) - g (r + h) * cexp (I * v * r) by ext r; ring,
      integral_sub hi0 (hint h)]
    linear_combination hshift
  have hb : ∀ r, ‖(g r - g (r + h)) * cexp (I * v * r)‖ ≤
      (Icc (-A - 1) A).indicator (fun _ => L * h) r := by
    intro r
    rw [norm_mul, show I * (v : ℂ) * r = ((v * r : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    by_cases hr : r ∈ Icc (-A - 1) A
    · rw [indicator_of_mem hr]
      refine (hg r (r + h)).trans (le_of_eq ?_)
      rw [show r - (r + h) = -h by ring, abs_neg, abs_of_pos hh0]
    · rw [indicator_of_notMem hr]
      simp only [mem_Icc, not_and_or, not_le] at hr
      have h1 : g r = 0 := by
        refine hsupp r ?_
        rcases hr with hr | hr
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hr
      have h2 : g (r + h) = 0 := by
        refine hsupp _ ?_
        rcases hr with hr | hr
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [h1, h2]
  have hI : ‖2 * J‖ ≤ L * h * (2 * A + 1) := by
    rw [h2J]
    refine (norm_integral_le_of_norm_le ((integrableOn_const (by simp)).integrable_indicator
      measurableSet_Icc) (Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp] at hI
  have : L * h * (2 * A + 1) ≤ 2 * (L * (A + 1) * π / v) := by
    rw [hh]
    have : L * (π / v) * (2 * A + 1) = L * (2 * A + 1) * π / v := by ring
    rw [this]
    have : L * (2 * A + 1) * π / v ≤ L * (2 * A + 2) * π / v := by gcongr; linarith
    have : 2 * (L * (A + 1) * π / v) = L * (2 * A + 2) * π / v := by ring
    linarith
  linarith

/-! ### Lipschitz bounds for `f_RL,δ · tri_T` -/

lemma abs_tri_sub_le {T : ℝ} (hT : 0 < T) (r r' : ℝ) : |tri T r - tri T r'| ≤ |r - r'| / T := by
  unfold tri
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  rw [show 1 - |r| / T - (1 - |r'| / T) = (|r'| - |r|) / T by ring, abs_div, abs_of_pos hT]
  refine div_le_div_of_nonneg_right ?_ hT.le
  rw [abs_sub_comm r r']
  exact abs_abs_sub_abs_le_abs_sub r' r

lemma norm_Khat_sub_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r r' : ℝ) :
    ‖Khat δ r - Khat δ r'‖ ≤ Real.exp (1 / 2) * |r - r'| := by
  have hi : ∀ s : ℝ, Integrable fun x : ℝ => KC δ x * cexp (I * (s : ℂ) * x) := fun s =>
    integrable_mul_cexp contDiff_KC.continuous
      (Zeta23.hasCompactSupport_of_support_subset_abs (K_support hδ hδ1)) _
  rw [Khat, Khat, paperFT_def, paperFT_def, ← integral_sub (hi r) (hi r')]
  have hb : ∀ x : ℝ, ‖KC δ x * cexp (I * (r : ℂ) * x) - KC δ x * cexp (I * (r' : ℂ) * x)‖ ≤
      K δ x * |r - r'| := by
    intro x
    by_cases hx : x ∈ Icc 0 δ
    · rw [← mul_sub, norm_mul]
      simp only [KC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K_nonneg hδ x)]
      refine mul_le_mul_of_nonneg_left ?_ (K_nonneg hδ x)
      rw [show cexp (I * (r : ℂ) * x) - cexp (I * (r' : ℂ) * x) =
        cexp (I * (r' : ℂ) * x) * (cexp (I * (((r - r') * x : ℝ) : ℂ)) - 1) by
          rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf, norm_mul,
        show I * (r' : ℂ) * x = ((r' * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show I * (((r - r') * x : ℝ) : ℂ) = I * (((r - r') * x : ℝ) : ℂ) from rfl]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
      calc |r - r'| * x ≤ |r - r'| * 1 := by gcongr; linarith [hx.2]
        _ = |r - r'| := mul_one _
    · simp [KC, K_eq_zero hδ hx]
  refine (norm_integral_le_of_norm_le ((integrable_K hδ hδ1).mul_const _)
    (Eventually.of_forall hb)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (integral_K_le hδ hδ1) (abs_nonneg _)

lemma norm_u_le (r : ℝ) : ‖((1 / 2 : ℂ) + I * r)⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  have := half_le_norm_half_add r
  rw [inv_le_comm₀ (norm_half_add_pos r) two_pos]; linarith

lemma norm_u_sub_le (r r' : ℝ) :
    ‖((1 / 2 : ℂ) + I * r)⁻¹ - ((1 / 2 : ℂ) + I * r')⁻¹‖ ≤ 4 * |r - r'| := by
  rw [inv_sub_inv (half_add_ne_zero r) (half_add_ne_zero r'), norm_div, norm_mul,
    show (1 / 2 : ℂ) + I * r' - ((1 / 2 : ℂ) + I * r) = I * (((r' - r) : ℝ) : ℂ) by push_cast; ring,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have h1 := half_le_norm_half_add r
  have h2 := half_le_norm_half_add r'
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (r - r'), mul_le_mul h1 h2 (by norm_num) (by linarith)]

/-- `g = f_RL,δ · tri_T`. -/
def g (δ T r : ℝ) : ℂ := fRL δ r * (tri T r : ℂ)

lemma g_eq_zero {δ T r : ℝ} (hT : 0 < T) (hr : T < |r|) : g δ T r = 0 := by
  simp [g, tri_eq_zero hT hr.le]

/-- **`g` is Lipschitz** with constant `e^{1/2}(8 C_d log(2 + T) + 20)` for `T ≥ 1`, `δ ∈ (0, 1]`. -/
theorem lipschitz_g {δ T Cd : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T) (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|)) (r r' : ℝ) :
    ‖g δ T r - g δ T r'‖ ≤ Real.exp (1 / 2) * (8 * Cd * Real.log (2 + T) + 20) * |r - r'| := by
  have hT0 : 0 < T := by linarith
  set e := Real.exp (1 / 2)
  have he : 0 < e := Real.exp_pos _
  set M := Cd * Real.log (2 + T)
  have hM : 0 ≤ M := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + T by linarith); positivity
  -- `a = tri·G` (real), `b = K̂·u`
  set a : ℝ → ℝ := fun s => tri T s * EF.gammaBracket s
  set b : ℝ → ℂ := fun s => Khat δ s * ((1 / 2 : ℂ) + I * s)⁻¹
  have hgab : ∀ s, g δ T s = (a s : ℂ) * b s := fun s => by
    simp only [g, fRL, a, b]; push_cast; field_simp
  have hGT : ∀ s : ℝ, |s| < T → |EF.gammaBracket s| ≤ M := fun s hs =>
    (hG s).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hCd.le)
  have ha_sup : ∀ s, |a s| ≤ M := by
    intro s
    by_cases hs : |s| < T
    · simp only [a, abs_mul, abs_of_nonneg (tri_nonneg s)]
      calc tri T s * |EF.gammaBracket s| ≤ 1 * M :=
            mul_le_mul (tri_le_one hT0 s) (hGT s hs) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · simp [a, tri_eq_zero hT0 (not_lt.mp hs), hM]
  have ha_lip : |a r - a r'| ≤ (M / T + 10) * |r - r'| := by
    have hG' := LeanClassics.DigammaLip.abs_gammaBracket_sub_le r r'
    have htr := abs_tri_sub_le hT0 r r'
    by_cases hr : |r| < T
    · have hGr : |EF.gammaBracket r| ≤ M := hGT r hr
      have e1 : a r - a r' = (tri T r - tri T r') * EF.gammaBracket r +
          tri T r' * (EF.gammaBracket r - EF.gammaBracket r') := by simp only [a]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (tri_nonneg r')]
      have h1 : |tri T r - tri T r'| * |EF.gammaBracket r| ≤ |r - r'| / T * M :=
        mul_le_mul htr hGr (abs_nonneg _) (by positivity)
      have h2 : tri T r' * |EF.gammaBracket r - EF.gammaBracket r'| ≤ 1 * (10 * |r - r'|) :=
        mul_le_mul (tri_le_one hT0 r') hG' (abs_nonneg _) zero_le_one
      calc _ ≤ |r - r'| / T * M + 1 * (10 * |r - r'|) := add_le_add h1 h2
        _ = (M / T + 10) * |r - r'| := by ring
    · have htr0 : tri T r = 0 := tri_eq_zero hT0 (not_lt.mp hr)
      by_cases hr' : |r'| < T
      · have hGr : |EF.gammaBracket r'| ≤ M := hGT r' hr'
        have e1 : a r - a r' = (tri T r - tri T r') * EF.gammaBracket r' := by
          simp only [a, htr0]; ring
        rw [e1, abs_mul]
        calc |tri T r - tri T r'| * |EF.gammaBracket r'| ≤ |r - r'| / T * M :=
              mul_le_mul htr hGr (abs_nonneg _) (by positivity)
          _ ≤ (M / T + 10) * |r - r'| := by
              have : |r - r'| / T * M = M / T * |r - r'| := by ring
              rw [this]; nlinarith [abs_nonneg (r - r')]
      · have : a r - a r' = 0 := by simp [a, htr0, tri_eq_zero hT0 (not_lt.mp hr')]
        rw [this, abs_zero]; positivity
  have hb_sup : ∀ s, ‖b s‖ ≤ 2 * e := by
    intro s
    simp only [b, norm_mul]
    calc ‖Khat δ s‖ * ‖((1 / 2 : ℂ) + I * s)⁻¹‖ ≤ e * 2 :=
          mul_le_mul (norm_Khat_le hδ hδ1 s) (norm_u_le s) (norm_nonneg _) he.le
      _ = 2 * e := by ring
  have hb_lip : ‖b r - b r'‖ ≤ 6 * e * |r - r'| := by
    have e1 : b r - b r' = (Khat δ r - Khat δ r') * ((1 / 2 : ℂ) + I * r)⁻¹ +
        Khat δ r' * (((1 / 2 : ℂ) + I * r)⁻¹ - ((1 / 2 : ℂ) + I * r')⁻¹) := by simp only [b]; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (norm_Khat_sub_le hδ hδ1 r r') (norm_u_le r) (norm_nonneg _)
      (by positivity)
    have h2 := mul_le_mul (norm_Khat_le hδ hδ1 r') (norm_u_sub_le r r') (norm_nonneg _) he.le
    linarith
  rw [hgab, hgab]
  have e2 : (a r : ℂ) * b r - (a r' : ℂ) * b r' = ((a r - a r' : ℝ) : ℂ) * b r + (a r' : ℂ) * (b r - b r') := by
    push_cast; ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (((a r - a r' : ℝ)) : ℂ), norm_mul ((a r' : ℝ) : ℂ), Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul ha_lip (hb_sup r) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (ha_sup r') hb_lip (norm_nonneg _) hM
  have hMT : M / T ≤ M := div_le_self hM hT
  have hd := abs_nonneg (r - r')
  calc _ ≤ (M / T + 10) * |r - r'| * (2 * e) + M * (6 * e * |r - r'|) := add_le_add h1 h2
    _ ≤ (M + 10) * |r - r'| * (2 * e) + M * (6 * e * |r - r'|) := by gcongr
    _ = e * (8 * M + 20) * |r - r'| := by ring
    _ = _ := by simp only [M]; ring

/-- **The Γ-term after Fejér averaging is `O(T log T / v)`.** For `T ≥ 1`, `δ ∈ (0, 1]`, `v ≥ π`:
`‖∫ f_RL,δ(r) tri_T(r) e^{ivr} dr‖ ≤ e^{1/2}(8 C_d log(2 + T) + 20)(T + 1)π/v`. -/
theorem norm_integral_g_le {δ T Cd v : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T) (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|)) (hv : π ≤ v) :
    ‖∫ r, g δ T r * cexp (I * v * r)‖ ≤
      Real.exp (1 / 2) * (8 * Cd * Real.log (2 + T) + 20) * (T + 1) * π / v := by
  have hl : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  exact norm_integral_mul_cexp_le (by positivity) (by linarith)
    (lipschitz_g hδ hδ1 hT hCd hG) (fun r hr => g_eq_zero (by linarith) hr) hv

/-! ### Fubini: the Fejér average of a Fourier transform -/

/-- **Fejér average of `paperFT f`.** `∫ W_T(y) f̂(v + y) dy = ∫ f(r) tri_T(r) e^{ivr} dr` for integrable `f`. -/
theorem integral_W_mul_paperFT {f : ℝ → ℂ} (hf : Integrable f) {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ∫ y, ((W T y : ℝ) : ℂ) * paperFT f ((v + y : ℝ) : ℂ) = ∫ r, f r * (tri T r : ℂ) * cexp (I * v * r) := by
  set F : ℝ → ℝ → ℂ := fun y r => ((W T y : ℝ) : ℂ) * (f r * cexp (I * ((v + y : ℝ) : ℂ) * r))
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine Integrable.mono' ((integrable_W hT).mul_prod hf.norm) ?_ (Eventually.of_forall fun z => ?_)
    · refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (measurable_W.aestronglyMeasurable)).comp_fst).mul (hf.1.comp_snd.mul ?_)
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (W_nonneg hT _)]
      rw [show I * ((v + z.1 : ℝ) : ℂ) * (z.2 : ℂ) = (((v + z.1) * z.2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hL : ∀ y, ((W T y : ℝ) : ℂ) * paperFT f ((v + y : ℝ) : ℂ) = ∫ r, F y r := fun y => by
    rw [paperFT_def, ← integral_const_mul]
  have hR : ∀ r, ∫ y, F y r = f r * (tri T r : ℂ) * cexp (I * v * r) := fun r => by
    calc ∫ y, F y r = ∫ y, (f r * cexp (I * v * r)) * (((W T y : ℝ) : ℂ) * cexp (I * r * y)) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [F]
          rw [show I * ((v + y : ℝ) : ℂ) * (r : ℂ) = I * v * r + I * r * y by push_cast; ring,
            Complex.exp_add]
          ring
      _ = f r * (tri T r : ℂ) * cexp (I * v * r) := by
          rw [integral_const_mul, integral_W_mul_cexp hT]; ring
  simp_rw [hL, ← hR]
  exact integral_integral_swap hF

end LeanClassics.PiLiRL
