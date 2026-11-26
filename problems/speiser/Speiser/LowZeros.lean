/-
**No zeros of `ζ` with `|Im ρ| ≤ 12`**, unconditionally, from the certified exterior bounds.

At `s = k + iτ` (`k ≥ 2`) the zero sum `2 Re L(s) = Σ_ρ [Re 1/(s - ρ) - Re 1/(1 - conj s - ρ)]`
(`Speiser.hasSum_re_L`, no RH) has the summand
`(c - u)/((c - u)² + y²) + (c + u)/((c + u)² + y²)`, `c = k - 1/2`, `u = β - 1/2`, `y = τ - γ`,
which is positive for every zero. One summand is therefore at most `2 U` when `Re L(s) ≤ U`
(`Speiser.D.ext_*`, kernel-checked LeanCert certificates). For `|u| ≤ 1/2` and `|y| ≤ d` the summand
exceeds `2U` once two rational inequalities hold at `u² = 0` and `u² = 1/4` (`pair_lower`: the
cleared form is concave in `u²`). Three windows, `τ = 3, 17/2, 23/2` with `d = 341/100, 253/100, 11/10`,
cover `0 ≤ γ ≤ 12`; conjugation covers `γ < 0`.

This is the unconditional form of the package's `zero_ge_12` (which assumed RH and used only
`u = 0`), and gives `Speiser.Converse.RHUpTo 12` with no hypothesis.
-/
import Speiser.DataExt
import Speiser.ConverseIff

open Complex ComplexConjugate Filter Topology Complex.Hadamard

noncomputable section

namespace Speiser.LowZeros

open Speiser

/-- Every zero of `ξ` is the point of some index of PNT+'s enumeration. -/
theorem exists_zero_index {ρ : ℂ} (hρ : riemannXi ρ = 0) : ∃ p : Zero, zr p = ρ := by
  have hA : AnalyticOnNhd ℂ riemannXi Set.univ :=
    differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ
  have hne : analyticOrderAt riemannXi ρ ≠ 0 := (hA ρ trivial).analyticOrderAt_ne_zero.mpr hρ
  have htop : analyticOrderAt riemannXi ρ ≠ ⊤ := by
    intro h
    have hev := analyticOrderAt_eq_top.mp h
    have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hev
      (Set.mem_univ 0)
    rw [riemannXi_zero] at this
    norm_num at this
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  have hn1 : n ≠ 0 := by rintro rfl; exact hne (by rw [← hn]; rfl)
  have hdiv : MeromorphicOn.divisor riemannXi Set.univ ρ = n := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA trivial, ← hn]; simp
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [riemannXi_zero] at hρ; norm_num at hρ
  have hlt : 0 < Int.toNat (MeromorphicOn.divisor riemannXi Set.univ ρ) := by
    rw [hdiv]; simp; omega
  exact ⟨⟨⟨ρ, ⟨0, hlt⟩⟩, hρ0⟩, rfl⟩

/-- **Pair lower bound.** With `c > 1`, `u² ≤ 1/4`, and the two endpoint inequalities,
`2U < (c - u)/((c - u)² + d²) + (c + u)/((c + u)² + d²)`. -/
theorem pair_lower (c u d U : ℝ) (hc : 1 < c) (hu : u ^ 2 ≤ 1 / 4) (hU : 0 < U)
    (h0 : U * (c ^ 2 + d ^ 2) ^ 2 < c * (c ^ 2 + d ^ 2))
    (h1 : U * ((c ^ 2 + d ^ 2 + 1 / 4) ^ 2 - c ^ 2) < c * (c ^ 2 + d ^ 2 - 1 / 4)) :
    2 * U < (c - u) / ((c - u) ^ 2 + d ^ 2) + (c + u) / ((c + u) ^ 2 + d ^ 2) := by
  have hcu : 0 < c - u := by nlinarith [sq_nonneg (u + 1 / 2), sq_nonneg (u - 1 / 2)]
  have hcu' : 0 < c + u := by nlinarith [sq_nonneg (u + 1 / 2), sq_nonneg (u - 1 / 2)]
  have hA : 0 < (c - u) ^ 2 + d ^ 2 := by positivity
  have hB : 0 < (c + u) ^ 2 + d ^ 2 := by positivity
  rw [div_add_div _ _ hA.ne' hB.ne', lt_div_iff₀ (by positivity)]
  set v := u ^ 2 with hv
  have hv0 : 0 ≤ v := sq_nonneg u
  have hD : ((c - u) ^ 2 + d ^ 2) * ((c + u) ^ 2 + d ^ 2) = (c ^ 2 + d ^ 2 + v) ^ 2 - 4 * c ^ 2 * v := by
    rw [hv]; ring
  have hN : (c - u) * ((c + u) ^ 2 + d ^ 2) + ((c - u) ^ 2 + d ^ 2) * (c + u)
      = 2 * c * (c ^ 2 + d ^ 2 - v) := by rw [hv]; ring
  rw [hD, hN]
  set A0 := c * (c ^ 2 + d ^ 2) - U * (c ^ 2 + d ^ 2) ^ 2 with hA0
  set A1 := c * (c ^ 2 + d ^ 2 - 1 / 4) - U * ((c ^ 2 + d ^ 2 + 1 / 4) ^ 2 - c ^ 2) with hA1
  have hid : c * (c ^ 2 + d ^ 2 - v) - U * ((c ^ 2 + d ^ 2 + v) ^ 2 - 4 * c ^ 2 * v)
      = (1 - 4 * v) * A0 + 4 * v * A1 + U * v * (1 / 4 - v) := by
    rw [hA0, hA1]; ring
  have hA0p : 0 < A0 := by rw [hA0]; linarith
  have hA1p : 0 < A1 := by rw [hA1]; linarith
  have hconv : 0 < (1 - 4 * v) * A0 + 4 * v * A1 := by
    rcases le_or_gt v (1 / 8) with h | h
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * v) hA1p.le]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 4 * v) hA0p.le]
  have hcor : 0 ≤ U * v * (1 / 4 - v) :=
    mul_nonneg (mul_nonneg hU.le hv0) (by linarith)
  nlinarith

/-- **Unconditional zero-free window.** If `Re L(s) ≤ U` at `s = k + iτ`, `k ≥ 2`, and the two
endpoint inequalities hold with `c = k - 1/2`, then no zero of `ξ` has `|Im ρ - τ| ≤ d`. -/
theorem no_zero_window (s : ℂ) (k : ℝ) (hk : 2 ≤ k) (hre : s.re = k) (U d : ℝ) (hU0 : 0 < U)
    (hU : (L s).re ≤ U)
    (h0 : U * ((k - 1 / 2) ^ 2 + d ^ 2) ^ 2 < (k - 1 / 2) * ((k - 1 / 2) ^ 2 + d ^ 2))
    (h1 : U * (((k - 1 / 2) ^ 2 + d ^ 2 + 1 / 4) ^ 2 - (k - 1 / 2) ^ 2) <
      (k - 1 / 2) * ((k - 1 / 2) ^ 2 + d ^ 2 - 1 / 4))
    {ρ : ℂ} (hρ : riemannXi ρ = 0) : ¬ |ρ.im - s.im| ≤ d := by
  intro hd
  obtain ⟨p, hp⟩ := exists_zero_index hρ
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hS := hasSum_re_L (riemannXi_ne_of_one_lt hs1)
  -- the summand of a zero, in real form
  have hterm : ∀ q : Zero, (1 / (s - zr q)).re - (1 / ((1 - conj s) - zr q)).re =
      (k - (zr q).re) / ((k - (zr q).re) ^ 2 + (s.im - (zr q).im) ^ 2) +
      (k - 1 + (zr q).re) / ((k - 1 + (zr q).re) ^ 2 + (s.im - (zr q).im) ^ 2) := by
    intro q
    rw [SpeiserLean.re_one_div, SpeiserLean.re_one_div]
    have e1 : (s - zr q).re = k - (zr q).re := by simp [hre]
    have e2 : (s - zr q).im = s.im - (zr q).im := by simp
    have e3 : ((1 - conj s) - zr q).re = -(k - 1 + (zr q).re) := by simp [hre]; ring
    have e4 : ((1 - conj s) - zr q).im = s.im - (zr q).im := by simp
    rw [e1, e2, e3, e4, neg_sq, neg_div]
    ring
  have hnn : ∀ q : Zero, 0 ≤ (1 / (s - zr q)).re - (1 / ((1 - conj s) - zr q)).re := by
    intro q
    rw [hterm q]
    have hb0 := SpeiserLean.riemannXi_zero_re_pos (riemannXi_zr q)
    have hb1 := SpeiserLean.riemannXi_zero_re_lt_one (riemannXi_zr q)
    have : 0 < k - (zr q).re := by linarith
    have : 0 < k - 1 + (zr q).re := by linarith
    positivity
  have hle := le_hasSum hS p (fun q _ => hnn q)
  rw [hterm p, hp] at hle
  -- lower bound for the summand of `ρ`
  have hb0 := SpeiserLean.riemannXi_zero_re_pos hρ
  have hb1 := SpeiserLean.riemannXi_zero_re_lt_one hρ
  set c := k - 1 / 2 with hc
  set u := ρ.re - 1 / 2 with hu
  have hu2 : u ^ 2 ≤ 1 / 4 := by rw [hu]; nlinarith
  have hy : (s.im - ρ.im) ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hcu : 0 < c - u := by rw [hc, hu]; linarith
  have hcu' : 0 < c + u := by rw [hc, hu]; linarith
  have m1 : (c - u) / ((c - u) ^ 2 + d ^ 2) ≤ (c - u) / ((c - u) ^ 2 + (s.im - ρ.im) ^ 2) :=
    div_le_div_of_nonneg_left hcu.le (by positivity) (by linarith)
  have m2 : (c + u) / ((c + u) ^ 2 + d ^ 2) ≤ (c + u) / ((c + u) ^ 2 + (s.im - ρ.im) ^ 2) :=
    div_le_div_of_nonneg_left hcu'.le (by positivity) (by linarith)
  have key := pair_lower c u d U (by rw [hc]; linarith) hu2 hU0 h0 h1
  have e1 : k - ρ.re = c - u := by rw [hc, hu]; ring
  have e2 : k - 1 + ρ.re = c + u := by rw [hc, hu]; ring
  rw [e1, e2] at hle
  linarith

theorem re_three (τ : ℝ) : ((3 : ℕ) + (τ : ℂ) * I).re = 3 := by simp
theorem im_three (τ : ℝ) : ((3 : ℕ) + (τ : ℂ) * I).im = τ := by simp

/-- **No zero of `ξ` with `|Im ρ| ≤ 12`** (unconditional). -/
theorem twelve_lt_abs_im {ρ : ℂ} (hρ : riemannXi ρ = 0) : 12 < |ρ.im| := by
  -- reduce to `Im ρ ≥ 0`
  have hpos : ∀ ρ : ℂ, riemannXi ρ = 0 → 0 ≤ ρ.im → 12 < ρ.im := by
    intro ρ hρ hγ
    by_contra hle
    push Not at hle
    have w1 := no_zero_window _ 3 (by norm_num) (re_three 3) (341 / 2500) (341 / 100)
      (by norm_num) (by simpa [Speiser.D.P_3_3] using Speiser.D.ext_3_3)
      (by norm_num) (by norm_num) hρ
    have w2 := no_zero_window _ 3 (by norm_num) (re_three (17 / 2)) (1933 / 10000) (253 / 100)
      (by norm_num) (by simpa [Speiser.D.P_3_17o2] using Speiser.D.ext_3_17o2)
      (by norm_num) (by norm_num) hρ
    have w3 := no_zero_window _ 3 (by norm_num) (re_three (23 / 2)) (837 / 2500) (11 / 10)
      (by norm_num) (by simpa [Speiser.D.P_3_23o2] using Speiser.D.ext_3_23o2)
      (by norm_num) (by norm_num) hρ
    rw [im_three, abs_le] at w1 w2 w3
    push Not at w1 w2 w3
    rcases le_or_gt ρ.im (641 / 100) with h | h
    · exact absurd (w1 (by linarith)) (by linarith)
    rcases le_or_gt ρ.im (1103 / 100) with h' | h'
    · exact absurd (w2 (by linarith)) (by linarith)
    · exact absurd (w3 (by linarith)) (by linarith)
  rcases le_total 0 ρ.im with hγ | hγ
  · rw [abs_of_nonneg hγ]; exact hpos ρ hρ hγ
  · have hc : riemannXi (conj ρ) = 0 := by rw [SpeiserLean.riemannXi_conj, hρ, map_zero]
    have := hpos (conj ρ) hc (by simp; linarith)
    rw [abs_of_nonpos hγ]; simpa using this

/-- **RH up to height 12**, vacuously: no zero of `ζ` in the strip has `|Im ρ| ≤ 12`. -/
theorem rhUpTo_twelve : Speiser.Converse.RHUpTo 12 := by
  intro ρ hζ h0 _ hle
  have := twelve_lt_abs_im (Speiser.Converse.riemannXi_eq_zero_of_riemannZeta hζ h0 ‹_›)
  linarith

/-- **Speiser's converse modulo clear heights**, with the low-height hypothesis discharged. -/
theorem riemannHypothesis_of_speiser_of_clear (hS : Speiser.Converse.SpeiserCondition)
    (hclear : ∀ M : ℝ, ∃ T ≥ M, Speiser.Converse.ClearHeight T) : RiemannHypothesis :=
  Speiser.Converse.riemannHypothesis_of_speiser hS (fun ρ hζ h0 h1 hle =>
    rhUpTo_twelve ρ hζ h0 h1 (by linarith)) hclear

/-- **RH ⇔ Speiser's condition ∧ clear heights beyond every bound** (unconditional). -/
theorem riemannHypothesis_iff_speiser_and_clear' :
    RiemannHypothesis ↔ Speiser.Converse.SpeiserCondition ∧
      ∀ M : ℝ, ∃ T ≥ M, Speiser.Converse.ClearHeight T :=
  Speiser.Converse.riemannHypothesis_iff_speiser_and_clear (fun ρ hζ h0 h1 hle =>
    rhUpTo_twelve ρ hζ h0 h1 (by linarith))

end Speiser.LowZeros
