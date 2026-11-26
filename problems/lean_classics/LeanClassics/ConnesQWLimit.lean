import LeanClassics.ConnesQW
import LeanClassics.VonKoch
import LeanClassics.SelbergGamma

/-!
# RH ⇒ Connes' `QW_λ^N` is positive semidefinite, with no extra hypothesis (route 2, rung b)

`LeanClassics.ConnesQW.QW_posSemidef_of_RH` needed the named hypothesis `TrigWindowEF L` (Weil's explicit formula for
the window kernels `U_m ⋆ Ũ_n`, which are not C²). This file removes it without proving that explicit formula:

* mollify the basis: `U^j_n = ϕ_j ⋆ U_n` (`trigJ`), `ϕ_j` the normed Mathlib bump of radius `1/(j+1)` (`moll`);
  `U^j_n` is C^∞ with compact support, so zeta23's explicit formula applies to `U^j_m ⋆ Ũ^j_n`;
* the mollified Gram matrices `QWJ L N j` are positive semidefinite under RH (`QWJ_posSemidef`, via
  `star_dotProduct_gram` and `W_self_nonneg`);
* every entry converges, `QWJ L N j → QW L N` (`tendsto_weilForm_trigJ`): the terms `h(±i/2)` by
  `ĥ_{f⋆g̃} = ĥ_f · conj ĥ_g` (`paperFT_convolution`, `paperFT_weilTest_of_integrable`) and `ϕ̂_j → 1`; the prime terms
  (a fixed finite sum) by dominated convergence for `k^j(y) → k(y)` (`tendsto_kJ_apply`); the archimedean integral by
  dominated convergence with `|ϕ̂_j| ≤ 1`, `|Û_n(r)| ≤ B/(1 + |r|)` (`norm_paperFT_trigBasis_le_div`) and
  `|Re ψ(1/4 + ir/2) − log π| ≪ log(2 + |r|)` (`VonKoch.gammaBracket_bound`) (`tendsto_arch_kJ`);
* positive semidefiniteness is closed under entrywise limits: **`QW_posSemidef_of_RH'`: RH ⇒ `(QW L N).PosSemidef`
  for every `L > 0` and every `N`**.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set Matrix
open scoped ComplexConjugate ComplexOrder Real Convolution

namespace LeanClassics.ConnesQW

open Zeta23 Zeta23.EF LeanClassics.Weil

/-! ### C1: the Fourier transform of a convolution -/

/-- `paperFT (f ⋆ g) z = paperFT f z · paperFT g z` whenever `f e^{iz·}` and `g e^{iz·}` are integrable. -/
theorem paperFT_convolution {f g : ℝ → ℂ} (z : ℂ)
    (hf : Integrable (fun t : ℝ => f t * cexp (I * z * t)))
    (hg : Integrable (fun t : ℝ => g t * cexp (I * z * t))) :
    paperFT (f ⋆[ContinuousLinearMap.mul ℝ ℂ] g) z = paperFT f z * paperFT g z := by
  set F := fun t : ℝ => f t * cexp (I * z * t) with hF
  set G := fun t : ℝ => g t * cexp (I * z * t) with hG
  have hint : Integrable (Function.uncurry fun (x t : ℝ) => F t * G (x - t)) (volume.prod volume) := by
    have := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hg (μ := volume) (ν := volume)
    exact this
  have hpt : ∀ x t : ℝ, f t * g (x - t) * cexp (I * z * x) = F t * G (x - t) := by
    intro x t
    simp only [hF, hG]
    have : I * z * (x : ℂ) = I * z * (t : ℂ) + I * z * ((x - t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.exp_add]; ring
  calc paperFT (f ⋆[ContinuousLinearMap.mul ℝ ℂ] g) z
      = ∫ x : ℝ, ∫ t : ℝ, F t * G (x - t) := by
        simp only [paperFT, convolution_def, ContinuousLinearMap.mul_apply']
        congr 1; ext x
        rw [← cintegral_mul_const]
        congr 1; ext t; exact hpt x t
    _ = ∫ t : ℝ, ∫ x : ℝ, F t * G (x - t) := integral_integral_swap hint
    _ = ∫ t : ℝ, F t * ∫ v : ℝ, G v := by
        congr 1; ext t
        rw [cintegral_const_mul, integral_sub_right_eq_self (fun v => G v) t]
    _ = paperFT f z * paperFT g z := by
        rw [cintegral_mul_const]; rfl

/-! ### C3: decay of the basis transform -/

lemma trigBasis_eq (L : ℝ) (n : ℤ) (y : ℝ) :
    trigBasis L n y = Set.indicator (Set.Icc (-(L / 2)) (L / 2))
      (fun y : ℝ => ((Real.sqrt L)⁻¹ : ℂ) * cexp (2 * π * I * n * ((y : ℂ) + L / 2) / L)) y := rfl

/-- The transform of `U_n` as an interval integral. -/
lemma paperFT_trigBasis (L : ℝ) (hL : 0 < L) (n : ℤ) (z : ℂ) :
    paperFT (trigBasis L n) z = ((Real.sqrt L)⁻¹ : ℂ) * cexp (π * I * n) *
      ∫ y in (-(L / 2))..(L / 2), cexp ((I * z + 2 * π * I * n / L) * y) := by
  unfold paperFT
  have h : (fun u : ℝ => trigBasis L n u * cexp (I * z * u)) = Set.indicator (Set.Icc (-(L / 2)) (L / 2))
      (fun u : ℝ => ((Real.sqrt L)⁻¹ : ℂ) * cexp (π * I * n) * cexp ((I * z + 2 * π * I * n / L) * u)) := by
    funext u
    simp only [trigBasis, Set.indicator]
    split_ifs
    · have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      simp only [mul_assoc, ← Complex.exp_add]
      congr 2
      field_simp
      ring
    · simp
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]

lemma norm_cexp_I_mul_real (a : ℝ) : ‖cexp (I * a)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `|Û_n(r)| ≤ (√L)⁻¹ · L` and, for `r + c_n ≠ 0`, `|Û_n(r)| ≤ (√L)⁻¹ · 2/|r + c_n|`, `c_n = 2πn/L`. -/
lemma norm_paperFT_trigBasis_le (L : ℝ) (hL : 0 < L) (n : ℤ) (r : ℝ) :
    ‖paperFT (trigBasis L n) r‖ ≤ (Real.sqrt L)⁻¹ * L ∧
    (r + 2 * π * n / L ≠ 0 → ‖paperFT (trigBasis L n) r‖ ≤ (Real.sqrt L)⁻¹ * (2 / |r + 2 * π * n / L|)) := by
  set c : ℝ := r + 2 * π * n / L with hc
  have hw : (I * (r : ℂ) + 2 * π * I * n / L) = I * (c : ℂ) := by
    simp only [hc]; push_cast; ring
  have hpre : ‖((Real.sqrt L)⁻¹ : ℂ) * cexp (π * I * n)‖ = (Real.sqrt L)⁻¹ := by
    rw [norm_mul, show (π : ℂ) * I * n = I * ((π * n : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_real]
    simp [abs_of_nonneg (Real.sqrt_nonneg L)]
  rw [paperFT_trigBasis L hL n, hw, norm_mul, hpre]
  have hsq : 0 ≤ (Real.sqrt L)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg L)
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hsq
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(L / 2)) (b := L / 2) (C := 1)
      (f := fun y : ℝ => cexp (I * (c : ℂ) * y)) (fun y _ => by
        rw [show I * (c : ℂ) * y = I * ((c * y : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_real])
    calc _ ≤ 1 * |L / 2 - -(L / 2)| := h
      _ = L := by rw [abs_of_pos (by linarith)]; ring
  · intro hc0
    refine mul_le_mul_of_nonneg_left ?_ hsq
    have hIc : I * (c : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hc0)
    rw [integral_exp_mul_complex hIc, norm_div]
    have hden : ‖I * (c : ℂ)‖ = |c| := by simp
    rw [hden]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    calc ‖cexp (I * c * (L / 2 : ℝ)) - cexp (I * c * (-(L / 2) : ℝ))‖
        ≤ ‖cexp (I * c * (L / 2 : ℝ))‖ + ‖cexp (I * c * (-(L / 2) : ℝ))‖ := norm_sub_le _ _
      _ = 2 := by
        rw [show I * (c : ℂ) * ((L / 2 : ℝ) : ℂ) = I * ((c * (L / 2)) : ℝ) by push_cast; ring,
          show I * (c : ℂ) * ((-(L / 2) : ℝ) : ℂ) = I * ((c * (-(L / 2))) : ℝ) by push_cast; ring,
          norm_cexp_I_mul_real, norm_cexp_I_mul_real]; norm_num

/-- **C3**: `|Û_n(r)| ≤ B/(1 + |r|)` for real `r`. -/
lemma norm_paperFT_trigBasis_le_div (L : ℝ) (hL : 0 < L) (n : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, ‖paperFT (trigBasis L n) r‖ ≤ B / (1 + |r|) := by
  set c : ℝ := 2 * π * n / L
  refine ⟨(Real.sqrt L)⁻¹ * (2 * L * (1 + |c|) + 4), by positivity, fun r => ?_⟩
  have h1 := (norm_paperFT_trigBasis_le L hL n r)
  have hsq : 0 ≤ (Real.sqrt L)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg L)
  have hr1 : 0 < 1 + |r| := by positivity
  rw [le_div_iff₀ hr1]
  by_cases hsmall : |r| ≤ 2 * |c| + 1
  · calc ‖paperFT (trigBasis L n) r‖ * (1 + |r|) ≤ (Real.sqrt L)⁻¹ * L * (2 * (1 + |c|)) := by
          apply mul_le_mul h1.1 (by linarith) hr1.le (by positivity)
      _ ≤ _ := by
          rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hsq; nlinarith [abs_nonneg c]
  · replace hsmall := not_le.mp hsmall
    have hrc : (1 + |r|) / 2 ≤ |r + c| := by
      have := abs_sub_abs_le_abs_sub r (-c); rw [abs_neg, sub_neg_eq_add] at this; linarith
    have hne : r + c ≠ 0 := by
      intro h; rw [h, abs_zero] at hrc; linarith
    have h2 := h1.2 hne
    have hpos : 0 < |r + c| := abs_pos.2 hne
    calc ‖paperFT (trigBasis L n) r‖ * (1 + |r|) ≤ (Real.sqrt L)⁻¹ * (2 / |r + c|) * (1 + |r|) :=
          mul_le_mul_of_nonneg_right h2 hr1.le
      _ ≤ (Real.sqrt L)⁻¹ * 4 := by
          rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hsq
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; linarith
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hsq; nlinarith [abs_nonneg c, hL]

/-! ### C4: the mollifiers -/

/-- The bump with support radius `1/(j+1)`. -/
def bumpJ (j : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * (j + 1)), 1 / (j + 1), by positivity, by
    apply one_div_lt_one_div_of_lt (by positivity); linarith⟩

/-- The mollifier `ϕ_j` (nonnegative, integral `1`, support in `[−1/(j+1), 1/(j+1)]`), as a complex function. -/
def moll (j : ℕ) : ℝ → ℂ := fun x => ((bumpJ j).normed volume x : ℂ)

lemma moll_contDiff (j : ℕ) {n : ℕ∞} : ContDiff ℝ n (moll j) :=
  Complex.ofRealCLM.contDiff.comp (bumpJ j).contDiff_normed

lemma moll_hasCompactSupport (j : ℕ) : HasCompactSupport (moll j) :=
  (bumpJ j).hasCompactSupport_normed.comp_left Complex.ofReal_zero

lemma integrable_moll_mul_cexp (j : ℕ) (z : ℂ) :
    Integrable (fun t : ℝ => moll j t * cexp (I * z * t)) :=
  ((moll_contDiff j (n := 0)).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
    ((moll_hasCompactSupport j).mul_right)

lemma norm_paperFT_moll_le (j : ℕ) (r : ℝ) : ‖paperFT (moll j) r‖ ≤ 1 := by
  unfold paperFT
  calc ‖∫ t : ℝ, moll j t * cexp (I * r * t)‖ ≤ ∫ t : ℝ, ‖moll j t * cexp (I * r * t)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, (bumpJ j).normed volume t := by
        congr 1; ext t
        rw [norm_mul, show I * (r : ℂ) * t = I * ((r * t : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_real,
          mul_one, moll, Complex.norm_real, Real.norm_of_nonneg ((bumpJ j).nonneg_normed t)]
    _ = 1 := (bumpJ j).integral_normed

lemma tendsto_bumpJ_rOut : Tendsto (fun j : ℕ => (bumpJ j).rOut) atTop (𝓝 0) := by
  show Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma tendsto_paperFT_moll (z : ℂ) : Tendsto (fun j => paperFT (moll j) z) atTop (𝓝 1) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := bumpJ)
    tendsto_bumpJ_rOut (g := fun t : ℝ => cexp (-(I * z * t))) (by fun_prop) 0
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at h
  refine h.congr fun j => ?_
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, paperFT, moll, zero_sub]
  congr 1; ext t
  rw [Complex.real_smul]; push_cast; ring_nf

/-! ### C2, C6: the mollified basis -/

/-- `U^j_n = ϕ_j ⋆ U_n`: smooth, compactly supported. -/
def trigJ (L : ℝ) (j : ℕ) (n : ℤ) : ℝ → ℂ := moll j ⋆[ContinuousLinearMap.mul ℝ ℂ] trigBasis L n

lemma integrable_trigBasis (L : ℝ) (n : ℤ) : Integrable (trigBasis L n) := by
  simpa using integrable_trigBasis_mul_cexp L n 0

lemma moll_conv_eq (j : ℕ) (g : ℝ → ℂ) :
    moll j ⋆[ContinuousLinearMap.mul ℝ ℂ] g = (bumpJ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  simp only [convolution_def, ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply, moll,
    Complex.real_smul]

lemma trigJ_contDiff (L : ℝ) (j : ℕ) (n : ℤ) {k : ℕ∞} : ContDiff ℝ k (trigJ L j n) :=
  (moll_hasCompactSupport j).contDiff_convolution_left _ (moll_contDiff j)
    (integrable_trigBasis L n).locallyIntegrable

lemma trigBasis_hasCompactSupport (L : ℝ) (n : ℤ) : HasCompactSupport (trigBasis L n) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) fun y hy => ?_
  simp [trigBasis, Set.indicator, hy]

lemma trigJ_hasCompactSupport (L : ℝ) (j : ℕ) (n : ℤ) : HasCompactSupport (trigJ L j n) :=
  (moll_hasCompactSupport j).convolution _ (trigBasis_hasCompactSupport L n)

lemma norm_trigBasis_le (L : ℝ) (n : ℤ) (y : ℝ) : ‖trigBasis L n y‖ ≤ (Real.sqrt L)⁻¹ := by
  simp only [trigBasis, Set.indicator]
  split_ifs
  · rw [norm_mul, show 2 * (π : ℂ) * I * n * ((y : ℂ) + L / 2) / L = I * ((2 * π * n * (y + L / 2) / L : ℝ) : ℂ) by
      push_cast; ring, norm_cexp_I_mul_real, mul_one]
    simp [abs_of_nonneg (Real.sqrt_nonneg L)]
  · simp

lemma trigBasis_eq_zero (L : ℝ) (n : ℤ) {y : ℝ} (hy : L / 2 < |y|) : trigBasis L n y = 0 := by
  simp only [trigBasis, Set.indicator, Set.mem_Icc]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact absurd (abs_le.2 ⟨h1, h2⟩) (not_le.2 hy)

lemma moll_eq_zero {j : ℕ} {t : ℝ} (ht : 1 ≤ |t|) : moll j t = 0 := by
  have : t ∉ Function.support ((bumpJ j).normed volume) := by
    rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
    refine le_trans ?_ ht
    show 1 / ((j : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  simp only [moll, Function.mem_support, not_not] at this ⊢
  rw [this]; simp

lemma trigJ_apply (L : ℝ) (j : ℕ) (n : ℤ) (y : ℝ) :
    trigJ L j n y = ∫ t : ℝ, moll j t * trigBasis L n (y - t) := by
  simp only [trigJ, convolution_def, ContinuousLinearMap.mul_apply']

lemma trigJ_eq_zero (L : ℝ) (j : ℕ) (n : ℤ) {y : ℝ} (hy : L / 2 + 1 < |y|) : trigJ L j n y = 0 := by
  rw [trigJ_apply]
  convert integral_zero ℝ ℂ using 1
  congr 1; ext t
  by_cases ht : 1 ≤ |t|
  · rw [moll_eq_zero ht, zero_mul]
  · rw [trigBasis_eq_zero L n, mul_zero]
    have := abs_sub_abs_le_abs_sub y t
    linarith [not_le.1 ht]

lemma norm_trigJ_le (L : ℝ) (j : ℕ) (n : ℤ) (y : ℝ) : ‖trigJ L j n y‖ ≤ (Real.sqrt L)⁻¹ := by
  rw [trigJ_apply]
  calc ‖∫ t : ℝ, moll j t * trigBasis L n (y - t)‖ ≤ ∫ t : ℝ, (bumpJ j).normed volume t * (Real.sqrt L)⁻¹ := by
        refine norm_integral_le_of_norm_le ((bumpJ j).integrable_normed.mul_const _) (ae_of_all _ fun t => ?_)
        rw [norm_mul, moll, Complex.norm_real, Real.norm_of_nonneg ((bumpJ j).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (norm_trigBasis_le L n _) ((bumpJ j).nonneg_normed t)
    _ = (Real.sqrt L)⁻¹ := by rw [integral_mul_const, (bumpJ j).integral_normed, one_mul]

lemma continuousAt_trigBasis (L : ℝ) (n : ℤ) {y : ℝ} (hy1 : y ≠ L / 2) (hy2 : y ≠ -(L / 2)) :
    ContinuousAt (trigBasis L n) y := by
  have hc : Continuous (fun y : ℝ => ((Real.sqrt L)⁻¹ : ℂ) * cexp (2 * π * I * n * ((y : ℂ) + L / 2) / L)) := by
    fun_prop
  by_cases hin : y ∈ Set.Icc (-(L / 2)) (L / 2)
  · have hIoo : y ∈ Set.Ioo (-(L / 2)) (L / 2) := ⟨lt_of_le_of_ne hin.1 (Ne.symm hy2), lt_of_le_of_ne hin.2 hy1⟩
    refine (hc.continuousAt).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hIoo] with u hu
    simp [trigBasis, Set.indicator, Set.Ioo_subset_Icc_self hu]
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hin] with u hu
    simp [trigBasis, Set.indicator, show u ∉ Set.Icc (-(L / 2)) (L / 2) from hu]

lemma tendsto_trigJ (L : ℝ) (n : ℤ) {y : ℝ} (hy1 : y ≠ L / 2) (hy2 : y ≠ -(L / 2)) :
    Tendsto (fun j => trigJ L j n y) atTop (𝓝 (trigBasis L n y)) := by
  simp only [trigJ, moll_conv_eq]
  exact ContDiffBump.convolution_tendsto_right tendsto_bumpJ_rOut
    (Eventually.of_forall fun _ => (integrable_trigBasis L n).aestronglyMeasurable)
    ((continuousAt_trigBasis L n hy1 hy2).tendsto.comp tendsto_snd) tendsto_const_nhds

lemma paperFT_trigJ (L : ℝ) (j : ℕ) (n : ℤ) (z : ℂ) :
    paperFT (trigJ L j n) z = paperFT (moll j) z * paperFT (trigBasis L n) z :=
  paperFT_convolution z (integrable_moll_mul_cexp j z) (integrable_trigBasis_mul_cexp L n z)

/-! ### C2: the transform of `f ⋆ g̃` without continuity -/

lemma integrable_indicator_mul_cexp (a b : ℝ) {φ : ℝ → ℂ} (hφ : Continuous φ) (z : ℂ) :
    Integrable (fun t : ℝ => Set.indicator (Set.Icc a b) φ t * cexp (I * z * t)) := by
  have h : (fun t : ℝ => Set.indicator (Set.Icc a b) φ t * cexp (I * z * t))
      = Set.indicator (Set.Icc a b) (fun t : ℝ => φ t * cexp (I * z * t)) := by
    funext t; simp only [Set.indicator]; split_ifs <;> simp
  rw [h, integrable_indicator_iff measurableSet_Icc]
  exact (hφ.mul (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc

lemma tilde_trigBasis (L : ℝ) (n : ℤ) : tilde (trigBasis L n) = Set.indicator (Set.Icc (-(L / 2)) (L / 2))
    (fun y : ℝ => conj (((Real.sqrt L)⁻¹ : ℂ) * cexp (2 * π * I * n * (((-y : ℝ) : ℂ) + L / 2) / L))) := by
  funext y
  simp only [tilde, trigBasis, Set.indicator, Set.mem_Icc]
  by_cases h : -(L / 2) ≤ y ∧ y ≤ L / 2
  · rw [if_pos ⟨by linarith [h.2], by linarith [h.1]⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩), if_neg h, map_zero]

lemma integrable_tilde_trigBasis_mul_cexp (L : ℝ) (n : ℤ) (z : ℂ) :
    Integrable (fun t : ℝ => tilde (trigBasis L n) t * cexp (I * z * t)) := by
  rw [tilde_trigBasis]; exact integrable_indicator_mul_cexp _ _ (by fun_prop) z

lemma integrable_of_continuous_compact_mul_cexp {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (z : ℂ) : Integrable (fun t : ℝ => f t * cexp (I * z * t)) :=
  (hf.mul (by fun_prop)).integrable_of_hasCompactSupport hfc.mul_right

lemma integrable_tilde_trigJ_mul_cexp (L : ℝ) (j : ℕ) (n : ℤ) (z : ℂ) :
    Integrable (fun t : ℝ => tilde (trigJ L j n) t * cexp (I * z * t)) :=
  integrable_of_continuous_compact_mul_cexp (continuous_tilde (trigJ_contDiff L j n (k := 0)).continuous)
    (hasCompactSupport_tilde (trigJ_hasCompactSupport L j n)) z

theorem paperFT_weilTest_of_integrable {f g : ℝ → ℂ} (z : ℂ)
    (hf : Integrable (fun t : ℝ => f t * cexp (I * z * t)))
    (hg : Integrable (fun t : ℝ => tilde g t * cexp (I * z * t))) :
    paperFT (weilTest f g) z = paperFT f z * conj (paperFT g (conj z)) := by
  rw [weilTest, paperFT_convolution z hf hg, paperFT_tilde]

lemma paperFT_kWin (L : ℝ) (m n : ℤ) (z : ℂ) :
    paperFT (weilTest (trigBasis L m) (trigBasis L n)) z
      = paperFT (trigBasis L m) z * conj (paperFT (trigBasis L n) (conj z)) :=
  paperFT_weilTest_of_integrable z (integrable_trigBasis_mul_cexp L m z) (integrable_tilde_trigBasis_mul_cexp L n z)

lemma paperFT_kJ (L : ℝ) (j : ℕ) (m n : ℤ) (z : ℂ) :
    paperFT (weilTest (trigJ L j m) (trigJ L j n)) z
      = (paperFT (moll j) z * conj (paperFT (moll j) (conj z)))
        * (paperFT (trigBasis L m) z * conj (paperFT (trigBasis L n) (conj z))) := by
  rw [paperFT_weilTest_of_integrable z (integrable_of_continuous_compact_mul_cexp
      (trigJ_contDiff L j m (k := 0)).continuous (trigJ_hasCompactSupport L j m) z)
      (integrable_tilde_trigJ_mul_cexp L j n z), paperFT_trigJ, paperFT_trigJ, map_mul]
  ring

/-! ### C6: pointwise convergence of the kernels (the prime terms) -/

lemma weilTest_apply' (f g : ℝ → ℂ) (y : ℝ) : weilTest f g y = ∫ t : ℝ, f t * conj (g (t - y)) := by
  simp only [weilTest, convolution_def, ContinuousLinearMap.mul_apply', tilde, neg_sub]

theorem tendsto_kJ_apply (L : ℝ) (m n : ℤ) (y : ℝ) :
    Tendsto (fun j => weilTest (trigJ L j m) (trigJ L j n) y) atTop
      (𝓝 (weilTest (trigBasis L m) (trigBasis L n) y)) := by
  simp only [weilTest_apply']
  set C := (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹
  refine tendsto_integral_of_dominated_convergence
    (Set.indicator (Set.Icc (-(L / 2 + 1)) (L / 2 + 1)) (fun _ => C)) (fun j => ?_) ?_ (fun j => ?_) ?_
  · exact ((trigJ_contDiff L j m (k := 0)).continuous.mul (Complex.continuous_conj.comp
      ((trigJ_contDiff L j n (k := 0)).continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  · refine ae_of_all _ fun t => ?_
    by_cases ht : L / 2 + 1 < |t|
    · rw [trigJ_eq_zero L j m ht, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) t
    · have ht' : t ∈ Set.Icc (-(L / 2 + 1)) (L / 2 + 1) := abs_le.1 (not_lt.1 ht)
      rw [Set.indicator_of_mem ht', norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_trigJ_le L j m t) (norm_trigJ_le L j n _) (norm_nonneg _)
        (inv_nonneg.2 (Real.sqrt_nonneg L))
  · have hfin : ({L / 2, -(L / 2), y + L / 2, y - L / 2} : Set ℝ).Finite := by simp [Set.toFinite]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)] with t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    refine (tendsto_trigJ L m h1 h2).mul ((Complex.continuous_conj.tendsto _).comp
      (tendsto_trigJ L n (fun h => h3 (by linarith)) (fun h => h4 (by linarith))))

/-! ### C7: the three terms of the Weil distribution converge -/

lemma continuous_paperFT_real {f : ℝ → ℂ} (hf : Integrable f) : Continuous (fun r : ℝ => paperFT f r) := by
  unfold paperFT
  refine continuous_of_dominated (bound := fun u => ‖f u‖)
    (fun r => hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun r => ae_of_all _ fun u => ?_) hf.norm (ae_of_all _ fun u => by fun_prop)
  rw [norm_mul, show I * ((r : ℂ)) * (u : ℂ) = I * ((r * u : ℝ) : ℂ) by push_cast; ring,
    norm_cexp_I_mul_real, mul_one]

lemma integrable_moll (j : ℕ) : Integrable (moll j) := by simpa using integrable_moll_mul_cexp j 0

/-- `h(±i/2)`-type terms: the transform at any fixed point converges. -/
theorem tendsto_paperFT_kJ (L : ℝ) (m n : ℤ) (z : ℂ) :
    Tendsto (fun j => paperFT (weilTest (trigJ L j m) (trigJ L j n)) z) atTop
      (𝓝 (paperFT (weilTest (trigBasis L m) (trigBasis L n)) z)) := by
  simp only [paperFT_kJ, paperFT_kWin]
  have h1 : Tendsto (fun j => paperFT (moll j) z * conj (paperFT (moll j) (conj z))) atTop (𝓝 1) := by
    have := (tendsto_paperFT_moll z).mul ((Complex.continuous_conj.tendsto _).comp (tendsto_paperFT_moll (conj z)))
    simpa using this
  simpa using h1.mul_const (paperFT (trigBasis L m) z * conj (paperFT (trigBasis L n) (conj z)))

/-- The archimedean term converges (dominated convergence: `|ϕ̂_j| ≤ 1`, `|Û| ≪ 1/(1+|r|)`, `|bracket| ≪ log`). -/
theorem tendsto_arch_kJ (L : ℝ) (hL : 0 < L) (m n : ℤ) :
    Tendsto (fun j => ∫ r : ℝ, paperFT (weilTest (trigJ L j m) (trigJ L j n)) r * (gammaBracket r : ℂ)) atTop
      (𝓝 (∫ r : ℝ, paperFT (weilTest (trigBasis L m) (trigBasis L n)) r * (gammaBracket r : ℂ))) := by
  obtain ⟨Bm, hBm, hm⟩ := norm_paperFT_trigBasis_le_div L hL m
  obtain ⟨Bn, hBn, hn⟩ := norm_paperFT_trigBasis_le_div L hL n
  obtain ⟨Cd, hCd, hG⟩ := LeanClassics.VonKoch.gammaBracket_bound
  set K := Bm * Bn * (Cd * (2 / (1 / 2)))
  have hcont_moll : ∀ j, Continuous (fun r : ℝ => paperFT (moll j) r) :=
    fun j => continuous_paperFT_real (integrable_moll j)
  have hcont_U : ∀ k : ℤ, Continuous (fun r : ℝ => paperFT (trigBasis L k) r) :=
    fun k => continuous_paperFT_real (integrable_trigBasis L k)
  have hbr : Continuous (fun r : ℝ => (gammaBracket r : ℂ)) :=
    Complex.continuous_ofReal.comp LeanClassics.Selberg.continuous_gammaBracket
  -- the bound on the limit integrand
  have hH : ∀ r : ℝ, ‖paperFT (trigBasis L m) r * conj (paperFT (trigBasis L n) (conj (r : ℂ)))
      * (gammaBracket r : ℂ)‖ ≤ K * (1 + ‖r‖) ^ (-(3 / 2 : ℝ)) := by
    intro r
    rw [Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hp : 0 < 1 + |r| := by positivity
    have h2 := (hG r).trans (mul_le_mul_of_nonneg_left
      (LeanClassics.VonKoch.log_le_rpow_one_add (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) r) hCd.le)
    have e : (1 + |r|) ^ (1 / 2 : ℝ) / ((1 + |r|) * (1 + |r|)) = (1 + |r|) ^ (-(3 / 2 : ℝ)) := by
      rw [show (1 + |r|) * (1 + |r|) = (1 + |r|) ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_sub hp]
      norm_num
    calc ‖paperFT (trigBasis L m) r‖ * ‖paperFT (trigBasis L n) r‖ * |gammaBracket r|
        ≤ (Bm / (1 + |r|)) * (Bn / (1 + |r|)) * (Cd * (2 / (1 / 2) * (1 + |r|) ^ (1 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul (hm r) (hn r) (norm_nonneg _) (by positivity)) h2 (abs_nonneg _) (by positivity)
      _ = K * ((1 + |r|) ^ (1 / 2 : ℝ) / ((1 + |r|) * (1 + |r|))) := by
          simp only [K]; field_simp
      _ = K * (1 + |r|) ^ (-(3 / 2 : ℝ)) := by rw [e]
  have hM : ∀ j (r : ℝ), ‖paperFT (moll j) r * conj (paperFT (moll j) (conj (r : ℂ)))‖ ≤ 1 := by
    intro j r
    rw [Complex.conj_ofReal, norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (norm_paperFT_moll_le j r) (norm_nonneg _) (norm_paperFT_moll_le j r)
  refine tendsto_integral_of_dominated_convergence (fun r => K * (1 + ‖r‖) ^ (-(3 / 2 : ℝ)))
    (fun j => ?_) ?_ (fun j => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
  · simp only [paperFT_kJ, Complex.conj_ofReal]
    exact ((((hcont_moll j).mul (Complex.continuous_conj.comp (hcont_moll j))).mul
      ((hcont_U m).mul (Complex.continuous_conj.comp (hcont_U n)))).mul hbr).aestronglyMeasurable
  · exact (integrable_one_add_norm (by simp; norm_num)).const_mul K
  · rw [paperFT_kJ, mul_assoc, norm_mul]
    calc _ ≤ 1 * ‖paperFT (trigBasis L m) r * conj (paperFT (trigBasis L n) (conj (r : ℂ)))
          * (gammaBracket r : ℂ)‖ := mul_le_mul (hM j r) le_rfl (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact hH r
  · rw [paperFT_kWin]
    simp only [paperFT_kJ]
    have h1 : Tendsto (fun j => paperFT (moll j) r * conj (paperFT (moll j) (conj (r : ℂ)))) atTop (𝓝 1) := by
      have := (tendsto_paperFT_moll (r : ℂ)).mul
        ((Complex.continuous_conj.tendsto _).comp (tendsto_paperFT_moll (conj (r : ℂ))))
      simpa using this
    have h2 := (h1.mul_const (paperFT (trigBasis L m) r * conj (paperFT (trigBasis L n) (conj (r : ℂ))))).mul_const
      (gammaBracket r : ℂ)
    rw [one_mul] at h2
    exact h2

lemma weilTest_eq_zero_of_support {f g : ℝ → ℂ} {A : ℝ} (hf : ∀ t, A < |t| → f t = 0)
    (hg : ∀ t, A < |t| → g t = 0) {y : ℝ} (hy : 2 * A < |y|) : weilTest f g y = 0 := by
  rw [weilTest_apply']
  convert integral_zero ℝ ℂ using 1
  congr 1; ext t
  by_cases ht : A < |t|
  · rw [hf t ht, zero_mul]
  · rw [hg (t - y) ?_, map_zero, mul_zero]
    have := abs_sub_abs_le_abs_sub y t
    rw [abs_sub_comm] at this
    linarith [not_lt.1 ht]

lemma trigBasis_eq_zero' (L : ℝ) (n : ℤ) (t : ℝ) (ht : L / 2 + 1 < |t|) : trigBasis L n t = 0 :=
  trigBasis_eq_zero L n (by linarith)

/-- The prime sums of `k^j` and `k` are the same finite sum. -/
lemma tsum_prime_eq_sum {k : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L) (hk : ∀ y, L + 2 < |y| → k y = 0) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n))
      = ∑ n ∈ Finset.range (⌈Real.exp (L + 2)⌉₊ + 1),
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n)) := by
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  have hn' : Real.exp (L + 2) < n := by
    have := Nat.le_ceil (Real.exp (L + 2))
    have h2 : ((⌈Real.exp (L + 2)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hpos : (0 : ℝ) < n := lt_trans (Real.exp_pos _) hn'
  have hlog : L + 2 < Real.log n := (Real.lt_log_iff_exp_lt hpos).2 hn'
  have habs : |Real.log n| = Real.log n := abs_of_pos (by linarith)
  rw [hk _ (by rw [habs]; exact hlog), hk _ (by rw [abs_neg, habs]; exact hlog), add_zero, mul_zero]

/-- **Entrywise convergence**: `W(U^j_m ⋆ Ũ^j_n) → W(U_m ⋆ Ũ_n)`. -/
theorem tendsto_weilForm_trigJ (L : ℝ) (hL : 0 < L) (m n : ℤ) :
    Tendsto (fun j => weilForm (trigJ L j m) (trigJ L j n)) atTop
      (𝓝 (weilForm (trigBasis L m) (trigBasis L n))) := by
  have hJ : ∀ j, ∀ y, L + 2 < |y| → weilTest (trigJ L j m) (trigJ L j n) y = 0 := fun j y hy =>
    weilTest_eq_zero_of_support (A := L / 2 + 1) (fun t ht => trigJ_eq_zero L j m ht)
      (fun t ht => trigJ_eq_zero L j n ht) (by linarith)
  have hW : ∀ y, L + 2 < |y| → weilTest (trigBasis L m) (trigBasis L n) y = 0 := fun y hy =>
    weilTest_eq_zero_of_support (A := L / 2 + 1) (trigBasis_eq_zero' L m) (trigBasis_eq_zero' L n)
      (by linarith)
  simp only [weilForm, weilDistribution, literatureRHS]
  simp only [tsum_prime_eq_sum hL.le (hJ _), tsum_prime_eq_sum hL.le hW]
  refine (((tendsto_paperFT_kJ L m n _).add (tendsto_paperFT_kJ L m n _)).sub
    (tendsto_finset_sum _ fun i _ => ?_)).add ((tendsto_arch_kJ L hL m n).const_mul _)
  exact ((tendsto_kJ_apply L m n _).add (tendsto_kJ_apply L m n _)).const_mul _

/-! ### C8: the mollified matrices are PSD under RH -/

/-- Gram identity for any family `b` of test functions with integrable transforms and summable zero sides. -/
theorem star_dotProduct_gram {N : ℕ} (b : Idx N → ℝ → ℂ)
    (hb : ∀ m z, Integrable (fun t : ℝ => b m t * cexp (I * z * t)))
    (hs : ∀ m n, Summable (fun ρ : Z.carrier => Z.Wsummand (b m) (b n) ρ)) (x : Idx N → ℂ) :
    star x ⬝ᵥ ((Matrix.of fun n m => Z.W (b m) (b n)) *ᵥ x)
      = Z.W (fun y => ∑ m, x m * b m y) (fun y => ∑ m, x m * b m y) := by
  have hFT : ∀ z, paperFT (fun y => ∑ m, x m * b m y) z = ∑ m, x m * paperFT (b m) z := by
    intro z
    simp only [paperFT, Finset.sum_mul]
    rw [integral_finsetSum _ (fun m _ => by simpa [mul_assoc] using (hb m z).const_mul (x m))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]
    congr 1; funext u; ring
  have hWs : ∀ ρ : ℂ, Z.Wsummand (fun y => ∑ m, x m * b m y) (fun y => ∑ m, x m * b m y) ρ
      = ∑ n : Idx N, conj (x n) * ∑ m : Idx N, Z.Wsummand (b m) (b n) ρ * x m := by
    intro ρ
    simp only [ZeroConfig.Wsummand, hFT, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have hs' : ∀ n m : Idx N, Summable (fun ρ : Z.carrier => Z.Wsummand (b m) (b n) ρ * x m) :=
    fun n m => (hs m n).mul_right _
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def]
  rw [ZeroConfig.W]
  simp_rw [hWs]
  rw [Summable.tsum_finsetSum (fun (n : Idx N) _ => (summable_sum fun (m : Idx N) _ => hs' n m).mul_left _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun (m : Idx N) _ => hs' n m)]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ZeroConfig.W, tsum_mul_right]

/-- The mollified Connes matrix `Q^j`, entry `(n, m) = QW(U^j_m, U^j_n)`. -/
def QWJ (L : ℝ) (N : ℕ) (j : ℕ) : Matrix (Idx N) (Idx N) ℂ :=
  fun n m => weilForm (trigJ L j m) (trigJ L j n)

lemma QWJ_eq_W (L : ℝ) (N j : ℕ) : QWJ L N j = Matrix.of fun (n m : Idx N) => Z.W (trigJ L j m) (trigJ L j n) := by
  ext n m
  exact weilDistribution_weilTest (trigJ_contDiff L j m) (trigJ_contDiff L j n)
    (trigJ_hasCompactSupport L j m) (trigJ_hasCompactSupport L j n)

theorem QWJ_posSemidef (hRH : RiemannHypothesis) (L : ℝ) (N j : ℕ) : (QWJ L N j).PosSemidef := by
  rw [QWJ_eq_W]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext n m
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
    rw [W_swap]; simp
  · rw [star_dotProduct_gram (fun m => trigJ L j m)
      (fun m z => integrable_of_continuous_compact_mul_cexp (trigJ_contDiff L j m (k := 0)).continuous
        (trigJ_hasCompactSupport L j m) z)
      (fun m n => summable_Wsummand (trigJ_contDiff L j m) (trigJ_contDiff L j n)
        (trigJ_hasCompactSupport L j m) (trigJ_hasCompactSupport L j n))]
    exact W_self_nonneg hRH _

/-! ### C9: PSD passes to the limit -/

/-- **RH ⇒ Connes' matrix `QW_λ^N` is positive semidefinite**, for every window `L > 0` and every `N`.
No hypothesis beyond RH: the matrix is the entrywise limit of the Gram matrices of the mollified bases, to which
zeta23's explicit formula (C²_c) applies. -/
theorem QW_posSemidef_of_RH' (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (N : ℕ) :
    (QW L N).PosSemidef := by
  have hlim : ∀ n m : Idx N, Tendsto (fun j => QWJ L N j n m) atTop (𝓝 (QW L N n m)) :=
    fun n m => tendsto_weilForm_trigJ L hL m n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext n m
    simp only [Matrix.conjTranspose_apply, RCLike.star_def]
    have h1 : Tendsto (fun j => conj (QWJ L N j m n)) atTop (𝓝 (conj (QW L N m n))) :=
      (Complex.continuous_conj.tendsto _).comp (hlim m n)
    have h2 : (fun j => conj (QWJ L N j m n)) = fun j => QWJ L N j n m := by
      funext j
      have := congrFun (congrFun (QWJ_posSemidef hRH L N j).1 n) m
      simpa [Matrix.conjTranspose_apply] using this
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hlim n m)
  · have ht : Tendsto (fun j => star x ⬝ᵥ (QWJ L N j *ᵥ x)) atTop (𝓝 (star x ⬝ᵥ (QW L N *ᵥ x))) := by
      simp only [dotProduct, mulVec]
      exact tendsto_finset_sum _ fun n _ => (tendsto_finset_sum _ fun m _ =>
        (hlim n m).mul_const _).const_mul _
    exact ge_of_tendsto' ht fun j => (QWJ_posSemidef hRH L N j).dotProduct_mulVec_nonneg x

/-- `TrigWindowEF` is not needed: the conclusion of `QW_posSemidef_of_RH` holds without it. -/
theorem QW_posSemidef_of_RH_noEF (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (N : ℕ) :
    (QW L N).PosSemidef := QW_posSemidef_of_RH' hRH hL N

end LeanClassics.ConnesQW
