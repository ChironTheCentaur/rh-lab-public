/-
**Clear heights beyond every bound under Speiser's condition** (piece 5 of `problems/speiser/LM_PLAN.md`).

`speiser_imp_clear : SpeiserCondition → ∀ M, ∃ T ≥ M, ClearHeight T`.

For large `T` pick good heights `T₁ ∈ [T − 2, T − 1]`, `T₂ ∈ [2T + 1, 2T + 2]` (`exists_goodHeight`: on a
box `[1/2, 2] × [u, u + 1]` the zeros of `ζ·Ψ` are finitely many). By `count_bound` the zeros with
`1/2 < β < 1`, `T₁ < γ < T₂` are at most `K = 1 + C log(T₂ + 3) < T`. A height `T* ∈ [T, 2T]` is clear unless
it lies in one of the discs' height ranges `(γ − |β − 1/2|, γ + |β − 1/2|)`, each of length `< 1`; a zero left
of the line has the same range as its reflection `1 − ρ̄`, which is right of it. These `≤ K` intervals have
total length `< T = |[T, 2T]|`, so some `T* ∈ [T, 2T]` is clear.

`ClearHeight` is the verbatim definition of `problems/speiser/Speiser/Converse.lean`, so this is exactly the
hypothesis of `Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear'` (proved there on another pin).
-/
import SpeiserLM.Count

open Complex Set Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace SpeiserLM

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.Hardy Zeta23.XiPrime.ZeroCount Zeta23.Analytic

/-- every interval `[u, u + 1]` with `u ≥ t₀` contains a good height. -/
theorem exists_goodHeight {u : ℝ} (hu : t₀ ≤ u) : ∃ T ∈ Icc u (u + 1), GoodHeight T := by
  have h2t₀ := two_le_t₀
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I with hz
  set w : ℂ := (2 : ℂ) + ((u + 1 : ℝ) : ℂ) * I with hw
  have hmem : ∀ s ∈ Rectangle z w, u ≤ s.im := by
    intro s hs
    rw [Rectangle, Complex.mem_reProdIm] at hs
    have h := hs.2
    simp only [hz, hw, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, I_im,
      I_re, mul_one, mul_zero, add_zero, zero_add, Complex.im_ofNat] at h
    rw [uIcc_of_le (by linarith)] at h
    exact h.1
  set f : ℂ → ℂ := fun s => riemannZeta s * Psi s with hf
  have hfA : AnalyticOnNhd ℂ f (Rectangle z w) := fun s hs => by
    have him : s.im ≠ 0 := by have := hmem s hs; linarith
    exact (Hardy.analyticAt_riemannZeta (ne_one_of_im_ne_zero him)).mul (Psi_analyticAt him)
  have hwR : w ∈ Rectangle z w := by
    rw [Rectangle, Complex.mem_reProdIm]; exact ⟨right_mem_uIcc, right_mem_uIcc⟩
  have hwre : w.re = 2 := by simp [hw]
  have hwim : w.im = u + 1 := by simp [hw]
  have hfw : f w ≠ 0 := by
    have hζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hwre]; norm_num)
    refine mul_ne_zero hζ ?_
    rw [Psi_eq_zeta_mul_F hζ]
    refine mul_ne_zero hζ fun h => ?_
    have := one_lt_re_F (by rw [hwre]; norm_num) (by rw [hwre]) (by
      rw [hwim, abs_of_pos (by linarith)]; linarith)
    rw [h] at this; simp at this; linarith
  have hfin := finite_zeros_rectangle hfA hwR hfw
  have himg : (Complex.im '' (Rectangle z w ∩ f ⁻¹' {0})).Finite := hfin.image _
  obtain ⟨T, hT, hTn⟩ := ((Set.Icc_infinite (show u < u + 1 by linarith)).sdiff himg).nonempty
  refine ⟨T, hT, fun σ h1 h2 => ?_⟩
  have hsR : ((σ : ℂ) + (T : ℂ) * I) ∈ Rectangle z w := by
    rw [Rectangle, Complex.mem_reProdIm]
    simp only [hz, hw, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
      Complex.re_ofNat, Complex.im_ofNat]
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by linarith)]
    exact ⟨⟨h1, h2⟩, hT⟩
  have hne : f ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := fun h0 =>
    hTn ⟨(σ : ℂ) + (T : ℂ) * I, ⟨hsR, h0⟩, by simp⟩
  exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

/-- `log x ≤ √x` style growth: `1 + C log(2T + 5) < T` for all large `T`. -/
theorem eventually_log_lt (C : ℝ) (hC : 0 < C) : ∃ T₀ : ℝ, ∀ T ≥ T₀, 1 + C * Real.log (2 * T + 5) < T := by
  -- log y ≤ y^{1/2}·2 ... use log y ≤ √y (Real.log_le_rpow_div) in the crude form log y ≤ 2√y
  have key : ∀ y : ℝ, 0 < y → Real.log y ≤ 2 * Real.sqrt y := by
    intro y hy
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
    rw [Real.log_sqrt hy.le] at h
    nlinarith [Real.sqrt_nonneg y]
  refine ⟨(8 * C + 4) ^ 2 + 5, fun T hT => ?_⟩
  have hT5 : 5 ≤ T := by nlinarith [sq_nonneg (8 * C + 4)]
  have hy : 0 < 2 * T + 5 := by linarith
  have h1 := key _ hy
  have hs : Real.sqrt (2 * T + 5) ≤ 2 * Real.sqrt T := by
    rw [show 2 * Real.sqrt T = Real.sqrt (4 * T) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsT : 8 * C + 4 ≤ Real.sqrt T := by
    rw [show 8 * C + 4 = Real.sqrt ((8 * C + 4) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by linarith)
  have hlog : C * Real.log (2 * T + 5) ≤ 4 * C * Real.sqrt T := by
    have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : 2 * Real.sqrt (2 * T + 5) ≤ 4 * Real.sqrt T))
      hC.le
    linarith
  nlinarith [Real.sqrt_nonneg T]

/-- **Speiser's condition gives clear heights beyond every bound.** -/
theorem speiser_imp_clear (hS : SpeiserCondition) : ∀ M : ℝ, ∃ T ≥ M, ClearHeight T := by
  classical
  intro M
  obtain ⟨C, t₁, hC, ht₁, hcount⟩ := count_bound hS
  obtain ⟨T₀, hT₀⟩ := eventually_log_lt C hC
  have h2t₀ := two_le_t₀
  set T : ℝ := max (max M T₀) (t₁ + 2) with hT
  have hTM : M ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT₀ : T₀ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTt₁ : t₁ + 2 ≤ T := le_max_right _ _
  obtain ⟨T₁, hT₁, hg1⟩ := exists_goodHeight (u := T - 2) (by linarith)
  obtain ⟨T₂, hT₂, hg2⟩ := exists_goodHeight (u := 2 * T + 1) (by linarith)
  -- the zeros right of the line in the window
  set Zset : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 1 / 2 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im < T₂} with hZset
  have hZfin : Zset.Finite := by
    refine (badSet_finite T₁ T₂).subset ?_
    rintro ρ ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨h0, by linarith, h2⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  set Zs := hZfin.toFinset with hZs
  have hcard := hcount T₁ T₂ (by linarith [hT₁.1]) (by linarith [hT₁.2, hT₂.1]) hg1 hg2 Zs
    (fun ρ hρ => by rw [Set.Finite.mem_toFinset] at hρ; exact hρ)
  have hKT : (Zs.card : ℝ) < T := by
    have hlog : Real.log (T₂ + 3) ≤ Real.log (2 * T + 5) :=
      Real.log_le_log (by linarith [hT₂.1]) (by linarith [hT₂.2])
    have := hT₀ T hTT₀
    nlinarith
  -- the covering intervals
  set J : ℂ → Set ℝ := fun ρ => Ioo (ρ.im - (ρ.re - 1 / 2)) (ρ.im + (ρ.re - 1 / 2)) with hJ
  have hvol : volume (⋃ ρ ∈ Zs, J ρ) < volume (Icc T (2 * T)) := by
    calc volume (⋃ ρ ∈ Zs, J ρ) ≤ ∑ ρ ∈ Zs, volume (J ρ) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ρ ∈ Zs, (1 : ENNReal) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [Set.Finite.mem_toFinset] at hρ
          obtain ⟨-, h1, h2, -, -⟩ := hρ
          rw [hJ, Real.volume_Ioo, ENNReal.ofReal_le_one]
          linarith
      _ = (Zs.card : ENNReal) := by simp
      _ < volume (Icc T (2 * T)) := by
          rw [Real.volume_Icc, show 2 * T - T = T by ring]
          rw [show ((Zs.card : ℕ) : ENNReal) = ENNReal.ofReal (Zs.card : ℝ) by simp]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hKT
  obtain ⟨Ts, hTs, hTsn⟩ : ∃ Ts ∈ Icc T (2 * T), Ts ∉ ⋃ ρ ∈ Zs, J ρ := by
    by_contra hcon
    push Not at hcon
    exact absurd (measure_mono hcon) (not_le.mpr hvol)
  refine ⟨Ts, hTM.trans hTs.1, fun ρ h0 h1 h2 => ?_⟩
  by_contra hlt
  push Not at hlt
  -- |Ts − γ| < |β − 1/2| < 1/2
  have hβ : (ρ.re - 1 / 2) ^ 2 < 1 / 4 := by nlinarith
  have hγ : (Ts - ρ.im) ^ 2 < 1 / 4 := by linarith
  have hγ' : |Ts - ρ.im| < 1 / 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith
  rw [abs_lt] at hγ'
  -- the zero on the right of the line with the same ordinate and offset
  set ρ' : ℂ := if 1 / 2 < ρ.re then ρ else 1 - conj ρ with hρ'
  have hnt : IsNontrivialZero ρ := ⟨h0, h1, h2⟩
  have hρ'nt : IsNontrivialZero ρ' := by
    by_cases h : 1 / 2 < ρ.re
    · simp only [hρ', if_pos h]; exact hnt
    · simp only [hρ', if_neg h]
      have := zetaZeroConfig.reflect_mem ρ (by rw [zetaZeroConfig_carrier]; exact hnt)
      rw [zetaZeroConfig_carrier] at this
      exact this
  have hne : ρ.re ≠ 1 / 2 := fun h => by rw [h] at hlt; nlinarith [sq_nonneg (Ts - ρ.im)]
  have hρ'im : ρ'.im = ρ.im := by
    by_cases h : 1 / 2 < ρ.re
    · simp only [hρ', if_pos h]
    · simp only [hρ', if_neg h]; simp
  have hρ're : ρ'.re - 1 / 2 = |ρ.re - 1 / 2| := by
    by_cases h : 1 / 2 < ρ.re
    · simp only [hρ', if_pos h]; rw [abs_of_pos (by linarith)]
    · simp only [hρ', if_neg h]
      push Not at h
      rw [abs_of_nonpos (by linarith)]
      simp; ring
  have hpos : 0 < |ρ.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmemZ : ρ' ∈ Zs := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨hρ'nt.1, by linarith, hρ'nt.2.2, ?_, ?_⟩
    · rw [hρ'im]; linarith [hT₁.2, hTs.1]
    · rw [hρ'im]; linarith [hT₂.1, hTs.2]
  apply hTsn
  rw [Set.mem_iUnion₂]
  refine ⟨ρ', hmemZ, ?_⟩
  have hd : |Ts - ρ.im| < |ρ.re - 1 / 2| := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]; exact hlt
  rw [abs_lt] at hd
  simp only [hJ, Set.mem_Ioo, hρ'im, hρ're]
  constructor <;> linarith [hd.1, hd.2]

end SpeiserLM
