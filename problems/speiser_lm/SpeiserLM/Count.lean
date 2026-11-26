/-
**The Levinson–Montgomery count under Speiser's condition** (piece 4 of `problems/speiser/LM_PLAN.md`).

On the rectangle `R = [1/2 + ε, 2] × [T₁, T₂]` (`T₁ ≥ t₁`, `T₁, T₂` good heights, `ε` small), zeta23's argument
principle (`Zeta23.Analytic.rectangleIntegral'_mul_logDeriv`, weight `1`) gives
`(1/2πi) ∮ ζ′/ζ = Σ ord ζ` over the zeros of `ζ` in `R` and `(1/2πi) ∮ Ψ′/Ψ = 0`, since under Speiser's condition
`Ψ = −χ ζ′(1 − s)` has no zero in `R` (`1/2 < σ < 1`: Speiser; `1 ≤ σ ≤ 2`: `Ψ = ζF`, `Re F > 1`). So
`2π · N = Im ∮ (ζ′/ζ − Ψ′/Ψ)`. On the vertical sides `ζ′/ζ − Ψ′/Ψ = −F′/F` with `Re F > 0`, so each side moves
the argument by at most `π` (zeta23 `abs_im_integral_logDeriv_vertical_le_pi`); on the horizontal sides each of
`ζ`, `Ψ` contributes `O(log T₂)` (`SpeiserLM.horizontal_zeta`, `SpeiserLM.horizontal_Psi`). Hence

  **`count_bound`**: every finite set of zeros of `ζ` with `1/2 < β < 1`, `T₁ < γ < T₂` has at most
  `1 + C log(T₂ + 3)` elements.

No zero of `ζ` lies on the left side because `ε` is below every offset `|β − 1/2|` of the finitely many off-line
zeros near the height range (`re_logDeriv_xi_left_ge`).
-/
import SpeiserLM.Horizontal

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate

noncomputable section

namespace SpeiserLM

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.Hardy Zeta23.XiPrime.ZeroCount Zeta23.Analytic

/-- a height is **good** if neither `ζ` nor `Ψ` vanishes on `[1/2, 2] + iT`. -/
def GoodHeight (T : ℝ) : Prop :=
  ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → riemannZeta (σ + T * I) ≠ 0 ∧ Psi (σ + T * I) ≠ 0

theorem eq_re_add_im' (s : ℂ) : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm

/-- **Levinson–Montgomery count under Speiser's condition.** -/
theorem count_bound (hS : SpeiserCondition) : ∃ C t₁ : ℝ, 0 < C ∧ t₀ ≤ t₁ ∧
    ∀ T₁ T₂ : ℝ, t₁ ≤ T₁ → T₁ ≤ T₂ → GoodHeight T₁ → GoodHeight T₂ →
    ∀ Zs : Finset ℂ, (∀ ρ ∈ Zs, riemannZeta ρ = 0 ∧ 1 / 2 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im < T₂) →
    (Zs.card : ℝ) ≤ 1 + C * Real.log (T₂ + 3) := by
  classical
  obtain ⟨Cz, tz, hCz, htz, hz⟩ := horizontal_zeta
  obtain ⟨Cp, tp, hCp, htp, hp⟩ := horizontal_Psi
  refine ⟨(Cz + Cp) / Real.pi, max t₀ (max tz tp), by positivity, le_max_left _ _,
    fun T₁ T₂ hT₁ h12 hg1 hg2 Zs hZs => ?_⟩
  have ht₀ : t₀ ≤ T₁ := (le_max_left _ _).trans hT₁
  have htz : tz ≤ T₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₁
  have htp : tp ≤ T₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT₁
  have h2t₀ := two_le_t₀
  have hT₁pos : 0 < T₁ := by linarith
  obtain ⟨ε₀, hε₀, hε⟩ := re_logDeriv_xi_left_ge T₁ T₂
  set ε : ℝ := min ε₀ (1 / 4) with hεdef
  have hεpos : 0 < ε := lt_min hε₀ (by norm_num)
  have hε14 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨hsep, hleft⟩ := hε ε hεpos (min_le_left _ _)
  set a : ℝ := 1 / 2 + ε with ha
  have ha1 : 1 / 2 < a := by linarith
  have ha2 : a ≤ 3 / 4 := by linarith
  -- pointwise facts on the closed rectangle
  have him_abs : ∀ s : ℂ, T₁ ≤ s.im → t₀ ≤ |s.im| := fun s h => by
    rw [abs_of_pos (by linarith)]; linarith
  have him_ne : ∀ s : ℂ, T₁ ≤ s.im → s.im ≠ 0 := fun s h => by linarith
  -- ζ on the left side
  have hζleft : ∀ s : ℂ, s.re = a → T₁ ≤ s.im → s.im ≤ T₂ → riemannZeta s ≠ 0 := by
    intro s hre h1 h2 h0
    have hnt : IsNontrivialZero s := ⟨h0, by rw [hre]; linarith, by rw [hre]; linarith⟩
    have hb : s ∈ badSet T₁ T₂ := ⟨hnt, ⟨by linarith, by linarith⟩, by rw [hre]; linarith⟩
    have := hsep s hb
    rw [hre, show a - 1 / 2 = ε by rw [ha]; ring, abs_of_pos hεpos] at this
    linarith
  have hζright : ∀ s : ℂ, 1 ≤ s.re → riemannZeta s ≠ 0 := fun s h =>
    riemannZeta_ne_zero_of_one_le_re h
  -- Ψ has no zero on the rectangle
  have hΨne : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → T₁ ≤ s.im → Psi s ≠ 0 := by
    intro s h1 h2 h3
    by_cases hs1 : s.re < 1
    · exact Psi_ne_zero_of_speiser hS (him_ne s h3) (by linarith) hs1
    · push Not at hs1
      rw [Psi_eq_zeta_mul_F (hζright s hs1)]
      refine mul_ne_zero (hζright s hs1) fun h => ?_
      have := one_lt_re_F hs1 h2 (him_abs s h3)
      rw [h] at this; simp at this; linarith
  -- Re F > 0 on both vertical sides
  have hFleft : ∀ s : ℂ, s.re = a → T₁ ≤ s.im → s.im ≤ T₂ → 0 < (F s).re := by
    intro s hre h1 h2
    have hζ := hζleft s hre h1 h2
    have h := re_F_ge (by rw [hre]; linarith) (by rw [hre]; linarith) (him_abs s h1) hζ
    have hxi : xi s ≠ 0 :=
      xi_ne_zero_of_re_pos (by rw [hre]; linarith) (ne_one_of_im_ne_zero (him_ne s h1)) hζ
    have e : s = ((1 / 2 + ε : ℝ) : ℂ) + (s.im : ℂ) * I := by
      conv_lhs => rw [eq_re_add_im' s]
      rw [hre]
    have hl := hleft s.im h1 h2 (by rw [← e]; exact hxi)
    rw [← e] at hl
    linarith
  have hFright : ∀ s : ℂ, s.re = 2 → T₁ ≤ s.im → 0 < (F s).re := by
    intro s hre h1
    have := one_lt_re_F (by rw [hre]; norm_num) (by rw [hre]) (him_abs s h1)
    linarith
  -- the rectangle
  set z : ℂ := (a : ℂ) + (T₁ : ℂ) * I with hzdef
  set w : ℂ := (2 : ℂ) + (T₂ : ℂ) * I with hwdef
  have hzre : z.re = a := by simp [hzdef]
  have hzim : z.im = T₁ := by simp [hzdef]
  have hwre : w.re = 2 := by simp [hwdef]
  have hwim : w.im = T₂ := by simp [hwdef]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have him : z.im ≤ w.im := by rw [hzim, hwim]; exact h12
  have hmem : ∀ s ∈ Rectangle z w, a ≤ s.re ∧ s.re ≤ 2 ∧ T₁ ≤ s.im ∧ s.im ≤ T₂ := by
    intro s hs
    rw [Rectangle, Complex.mem_reProdIm, hzre, hwre, hzim, hwim, uIcc_of_le (by linarith),
      uIcc_of_le h12] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2⟩
  have hbord : ∀ s ∈ RectangleBorder z w, a ≤ s.re ∧ s.re ≤ 2 ∧ T₁ ≤ s.im ∧ s.im ≤ T₂ ∧
      (s.re = a ∨ s.re = 2 ∨ s.im = T₁ ∨ s.im = T₂) := by
    intro s hs
    have hsR := hmem s (rectangleBorder_subset_rectangle z w hs)
    refine ⟨hsR.1, hsR.2.1, hsR.2.2.1, hsR.2.2.2, ?_⟩
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      hzre, hwre, hzim, hwim] at hs
    rcases hs with ((h | h) | h) | h
    · exact Or.inr (Or.inr (Or.inl h.2))
    · exact Or.inl h.1
    · exact Or.inr (Or.inr (Or.inr h.2))
    · exact Or.inr (Or.inl h.1)
  have hζA : AnalyticOnNhd ℂ riemannZeta (Rectangle z w) := fun s hs =>
    Hardy.analyticAt_riemannZeta (ne_one_of_im_ne_zero (him_ne s (hmem s hs).2.2.1))
  have hΨA : AnalyticOnNhd ℂ Psi (Rectangle z w) := fun s hs =>
    Psi_analyticAt (him_ne s (hmem s hs).2.2.1)
  have h1A : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) (Rectangle z w) := fun _ _ => analyticAt_const
  -- ζ ≠ 0 on the border
  have hζbord : ∀ s ∈ RectangleBorder z w, riemannZeta s ≠ 0 := by
    intro s hs
    obtain ⟨h1, h2, h3, h4, hside⟩ := hbord s hs
    rcases hside with h | h | h | h
    · exact hζleft s h h3 h4
    · exact hζright s (by rw [h]; norm_num)
    · rw [eq_re_add_im' s, h]; exact (hg1 s.re (by linarith) h2).1
    · rw [eq_re_add_im' s, h]; exact (hg2 s.re (by linarith) h2).1
  have hΨbord : ∀ s ∈ RectangleBorder z w, Psi s ≠ 0 := fun s hs =>
    hΨne s (hbord s hs).1 (hbord s hs).2.1 (hbord s hs).2.2.1
  have hwR : w ∈ Rectangle z w := by
    rw [Rectangle, Complex.mem_reProdIm, hwre, hwim]
    exact ⟨right_mem_uIcc, right_mem_uIcc⟩
  have hfin := finite_zeros_rectangle hζA hwR (hζright w (by rw [hwre]; norm_num))
  have hRζ := rectangleIntegral'_mul_logDeriv hre him hζA h1A hζbord hfin.toFinset
    (fun s hs => by simp [Set.Finite.mem_toFinset, hs]) (fun s hs => by
      rw [Set.Finite.coe_toFinset] at hs; exact hs.1)
  have hRΨ := rectangleIntegral'_mul_logDeriv hre him hΨA h1A hΨbord ∅
    (fun s hs => by
      simp only [Finset.notMem_empty, iff_false]
      exact hΨne s (hmem s hs).1 (hmem s hs).2.1 (hmem s hs).2.2.1) (by simp)
  simp only [one_mul, mul_one, Finset.sum_empty] at hRζ hRΨ
  set Nr : ℝ := ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) with hNr
  -- the count is at most Nr
  have hcard : (Zs.card : ℝ) ≤ Nr := by
    have hsub : Zs ⊆ hfin.toFinset := by
      intro ρ hρ
      obtain ⟨h0, hb1, hb2, hg1', hg2'⟩ := hZs ρ hρ
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, h0⟩
      rw [Rectangle, Complex.mem_reProdIm, hzre, hwre, hzim, hwim, uIcc_of_le (by linarith),
        uIcc_of_le h12]
      have hb : ρ ∈ badSet T₁ T₂ := ⟨⟨h0, by linarith, hb2⟩, ⟨by linarith, by linarith⟩, by linarith⟩
      have := hsep ρ hb
      rw [abs_of_pos (by linarith)] at this
      exact ⟨⟨by linarith, by linarith⟩, ⟨hg1'.le, hg2'.le⟩⟩
    have hone : ∀ ρ ∈ Zs, (1 : ℝ) ≤ analyticOrderNatAt riemannZeta ρ := by
      intro ρ hρ
      obtain ⟨h0, hb1, hb2, -, -⟩ := hZs ρ hρ
      have := ZetaSeam.one_le_mult_holds ρ ⟨h0, by linarith, hb2⟩
      exact_mod_cast this
    calc (Zs.card : ℝ) = ∑ ρ ∈ Zs, (1 : ℝ) := by simp
      _ ≤ ∑ ρ ∈ Zs, (analyticOrderNatAt riemannZeta ρ : ℝ) := Finset.sum_le_sum hone
      _ ≤ Nr := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hπI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hunfold : ∀ (f : ℂ → ℂ) (c : ℂ), RectangleIntegral' f z w = c →
      RectangleIntegral f z w = 2 * Real.pi * I * c := by
    intro f c h
    rw [← h, RectangleIntegral', smul_eq_mul]
    field_simp
  have hEζ := hunfold _ _ hRζ
  have hEΨ := hunfold _ _ hRΨ
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul, hzre, hzim, hwre, hwim] at hEζ hEΨ
  -- the vertical sides
  have hvert : ∀ σ : ℝ, (σ = a ∨ σ = 2) →
      (∫ y in T₁..T₂, logDeriv riemannZeta (↑σ + ↑y * I)) - (∫ y in T₁..T₂, logDeriv Psi (↑σ + ↑y * I))
        = -∫ y in T₁..T₂, logDeriv F (↑σ + ↑y * I) ∧
      |(∫ y in T₁..T₂, logDeriv F (↑σ + ↑y * I)).re| ≤ Real.pi := by
    intro σ hσ
    have hpt : ∀ y ∈ Icc T₁ T₂, ((σ : ℂ) + y * I).im ≠ 0 ∧ riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
        0 < (F ((σ : ℂ) + y * I)).re := by
      intro y hy
      have hre' : ((σ : ℂ) + y * I).re = σ := by simp
      have him' : ((σ : ℂ) + y * I).im = y := by simp
      refine ⟨by rw [him']; linarith [hy.1], ?_, ?_⟩
      · rcases hσ with h | h
        · exact hζleft _ (by rw [hre', h]) (by rw [him']; exact hy.1) (by rw [him']; exact hy.2)
        · exact hζright _ (by rw [hre', h]; norm_num)
      · rcases hσ with h | h
        · exact hFleft _ (by rw [hre', h]) (by rw [him']; exact hy.1) (by rw [him']; exact hy.2)
        · exact hFright _ (by rw [hre', h]) (by rw [him']; exact hy.1)
    have hFne : ∀ y ∈ Icc T₁ T₂, F ((σ : ℂ) + y * I) ≠ 0 := fun y hy h => by
      have := (hpt y hy).2.2; rw [h] at this; simp at this
    have hpath : Continuous (fun y : ℝ => (σ : ℂ) + y * I) := by fun_prop
    have hcont : ∀ g : ℂ → ℂ, (∀ y ∈ Icc T₁ T₂, AnalyticAt ℂ g ((σ : ℂ) + y * I) ∧ g ((σ : ℂ) + y * I) ≠ 0) →
        ContinuousOn (fun y : ℝ => logDeriv g ((σ : ℂ) + y * I)) (uIcc T₁ T₂) := by
      intro g hg y hy
      rw [uIcc_of_le h12] at hy
      exact ((continuousAt_logDeriv_of_analyticAt (hg y hy).1 (hg y hy).2).comp
        (f := fun y : ℝ => (σ : ℂ) + y * I) (x := y) hpath.continuousAt).continuousWithinAt
    have hcζ := hcont riemannZeta fun y hy =>
      ⟨Hardy.analyticAt_riemannZeta (ne_one_of_im_ne_zero (hpt y hy).1), (hpt y hy).2.1⟩
    have hcΨ := hcont Psi fun y hy => ⟨Psi_analyticAt (hpt y hy).1, by
      rw [Psi_eq_zeta_mul_F (hpt y hy).2.1]; exact mul_ne_zero (hpt y hy).2.1 (hFne y hy)⟩
    refine ⟨?_, ?_⟩
    · rw [← integral_sub hcζ.intervalIntegrable hcΨ.intervalIntegrable, ← intervalIntegral.integral_neg]
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le h12] at hy
      rw [logDeriv_Psi_eq (hpt y hy).1 (hpt y hy).2.1 (hFne y hy)]
      ring
    · have h := abs_im_integral_logDeriv_vertical_le_pi (f := F) (σ := σ) h12
        (fun y hy => F_analyticAt (hpt y hy).1 (hpt y hy).2.1) (fun y hy => (hpt y hy).2.2)
      rw [intervalIntegral.integral_mul_const, Complex.mul_im, I_re, I_im] at h
      simpa using h
  obtain ⟨hva, hva'⟩ := hvert a (Or.inl rfl)
  obtain ⟨hv2, hv2'⟩ := hvert 2 (Or.inr rfl)
  -- the horizontal sides
  have hTabs1 : tz ≤ |T₁| ∧ tp ≤ |T₁| := by rw [abs_of_pos hT₁pos]; exact ⟨htz, htp⟩
  have hTabs2 : tz ≤ |T₂| ∧ tp ≤ |T₂| := by
    rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hz1 := hz a ha1.le (by linarith) T₁ hTabs1.1 fun σ h1 h2 => (hg1 σ (by linarith) h2).1
  have hz2 := hz a ha1.le (by linarith) T₂ hTabs2.1 fun σ h1 h2 => (hg2 σ (by linarith) h2).1
  have hp1 := hp a ha1.le (by linarith) T₁ hTabs1.2 fun σ h1 h2 => (hg1 σ (by linarith) h2).2
  have hp2 := hp a ha1.le (by linarith) T₂ hTabs2.2 fun σ h1 h2 => (hg2 σ (by linarith) h2).2
  have hlog : Real.log (|T₁| + 3) ≤ Real.log (T₂ + 3) := by
    rw [abs_of_pos hT₁pos]; exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log (|T₂| + 3) = Real.log (T₂ + 3) := by rw [abs_of_pos (by linarith)]
  rw [hlog2] at hz2 hp2
  -- combine
  set Hz1 := ∫ x in a..2, logDeriv riemannZeta (↑x + ↑T₁ * I)
  set Hz2 := ∫ x in a..2, logDeriv riemannZeta (↑x + ↑T₂ * I)
  set Hp1 := ∫ x in a..2, logDeriv Psi (↑x + ↑T₁ * I)
  set Hp2 := ∫ x in a..2, logDeriv Psi (↑x + ↑T₂ * I)
  set VFa := ∫ y in T₁..T₂, logDeriv F (↑a + ↑y * I)
  set VF2 := ∫ y in T₁..T₂, logDeriv F (↑(2 : ℝ) + ↑y * I)
  have hkey : (Hz1 - Hp1) - (Hz2 - Hp2) - I * VF2 + I * VFa = 2 * Real.pi * I * Nr := by
    have h := congrArg₂ (· - ·) hEζ hEΨ
    rw [hNr]; push_cast
    linear_combination h - I * hv2 + I * hva
  have him := congrArg Complex.im hkey
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, I_re, I_im, zero_mul, one_mul,
    sub_zero, zero_add, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat] at him
  have hL0 : 0 ≤ Real.log (T₂ + 3) := Real.log_nonneg (by linarith)
  have hNr2 : 2 * Real.pi * Nr ≤ 2 * (Cz + Cp) * Real.log (T₂ + 3) + 2 * Real.pi := by
    have e1 := abs_le.mp hz1; have e2 := abs_le.mp hz2; have e3 := abs_le.mp hp1
    have e4 := abs_le.mp hp2; have e5 := abs_le.mp hva'; have e6 := abs_le.mp hv2'
    have hCz1 : Cz * Real.log (|T₁| + 3) ≤ Cz * Real.log (T₂ + 3) := mul_le_mul_of_nonneg_left hlog hCz.le
    have hCp1 : Cp * Real.log (|T₁| + 3) ≤ Cp * Real.log (T₂ + 3) := mul_le_mul_of_nonneg_left hlog hCp.le
    linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2]
  have hNr : Nr ≤ 1 + (Cz + Cp) / Real.pi * Real.log (T₂ + 3) := by
    have hπ := Real.pi_pos
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hπ]
    nlinarith
  linarith

end SpeiserLM
