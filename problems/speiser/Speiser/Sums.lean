/-
Zero sums for `L = ξ'/ξ` that need no Hadamard constant.

PNT+ writes `L(z) = P' + Σ_ρ (1/(z - ρ) + 1/ρ)` with one fixed polynomial `P` of degree `≤ 1`, so the
difference `L(u) - L(v)` is the absolutely summable `Σ_ρ (1/(u - ρ) - 1/(v - ρ))`. Taking
`v = 1 - conj u` (functional equation) isolates `2 Re L(u)`; taking `v = conj u` (conjugation)
isolates `2 Im L(u)`. Under the Riemann hypothesis (`Re ρ = 1/2` for every zero of `ξ`), with
`u = 1/2 + x + i t` and `ρ = 1/2 + i γ`, the summands are explicit:

  Re:  2 x / (x² + (t - γ)²),
  Im:  (γ - t)/(x² + (t - γ)²) - (γ + t)/(x² + (t + γ)²).

Zeros are counted with multiplicity by PNT+'s `divisorZeroIndex₀`.
-/
import Mathlib
import SpeiserLean.Speiser

open Complex ComplexConjugate

namespace Speiser

open Complex.Hadamard

/-- PNT+'s enumeration of the zeros of `ξ`, with multiplicity. -/
abbrev Zero := divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)

/-- The zero of `ξ` at an index. -/
noncomputable abbrev zr (p : Zero) : ℂ := divisorZeroIndex₀_val p

/-- `L = ξ'/ξ`. -/
noncomputable abbrev L (s : ℂ) : ℂ := logDeriv riemannXi s

theorem riemannXi_zr (p : Zero) : riemannXi (zr p) = 0 :=
  SpeiserLean.riemannXi_divisorZeroIndex₀_val p

/-- The difference of two values of `L` as an absolutely summable zero sum. -/
theorem hasSum_L_sub {u v : ℂ} (hu : riemannXi u ≠ 0) (hv : riemannXi v ≠ 0) :
    HasSum (fun p : Zero => 1 / (u - zr p) - 1 / (v - zr p)) (L u - L v) := by
  obtain ⟨P, hdeg, hfac⟩ := riemannXi_hadamard_factorization_no_monomial
  have hz : ∀ p : Zero, u ≠ zr p := fun p h => hu (h ▸ riemannXi_zr p)
  have hz' : ∀ p : Zero, v ≠ zr p := fun p h => hv (h ▸ riemannXi_zr p)
  have e1 := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hz
  have e2 := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hz'
  have hsum1 := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hz
  have hsum2 := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hz'
  have h := (hsum1.sub hsum2).hasSum
  have hval : L u - L v = ∑' p : Zero, ((1 / (u - zr p) + 1 / zr p) - (1 / (v - zr p) + 1 / zr p)) := by
    rw [hsum1.tsum_sub hsum2, L, L, e1, e2,
      SpeiserLean.polynomial_derivative_eval_eq hdeg v u]
    ring
  have hf : (fun p : Zero => 1 / (u - zr p) - 1 / (v - zr p)) =
      fun p : Zero => (1 / (u - zr p) + 1 / zr p) - (1 / (v - zr p) + 1 / zr p) := by
    funext p; ring
  rw [hval, hf]
  exact h

theorem riemannXi_conj_ne {s : ℂ} (hs : riemannXi s ≠ 0) : riemannXi (conj s) ≠ 0 := by
  rw [SpeiserLean.riemannXi_conj]; exact (map_ne_zero _).mpr hs

theorem riemannXi_refl_ne {s : ℂ} (hs : riemannXi s ≠ 0) : riemannXi (1 - conj s) ≠ 0 := by
  rw [riemannXi_one_sub]; exact riemannXi_conj_ne hs

/-- `2 Re L(s)` as a zero sum (reflection `s ↦ 1 - conj s`). -/
theorem hasSum_re_L {s : ℂ} (hs : riemannXi s ≠ 0) :
    HasSum (fun p : Zero => (1 / (s - zr p)).re - (1 / ((1 - conj s) - zr p)).re)
      (2 * (L s).re) := by
  have h := (hasSum_L_sub hs (riemannXi_refl_ne hs)).mapL Complex.reCLM
  have hrefl : L (1 - conj s) = -conj (L s) := SpeiserLean.logDeriv_riemannXi_one_sub_conj s
  simp only [Complex.reCLM_apply, Complex.sub_re, hrefl, Complex.neg_re, Complex.conj_re] at h
  convert h using 1
  ring

/-- `2 Im L(s)` as a zero sum (conjugation `s ↦ conj s`). -/
theorem hasSum_im_L {s : ℂ} (hs : riemannXi s ≠ 0) :
    HasSum (fun p : Zero => (1 / (s - zr p)).im - (1 / (conj s - zr p)).im)
      (2 * (L s).im) := by
  have h := (hasSum_L_sub hs (riemannXi_conj_ne hs)).mapL Complex.imCLM
  have hc : L (conj s) = conj (L s) := SpeiserLean.logDeriv_riemannXi_conj s
  simp only [Complex.imCLM_apply, Complex.sub_im, hc, Complex.conj_im] at h
  convert h using 1
  ring

/-- `Re L` is symmetric under conjugation. -/
theorem re_L_conj (s : ℂ) : (L (conj s)).re = (L s).re := by
  simp [L, SpeiserLean.logDeriv_riemannXi_conj]

/-- Under RH every zero of `ξ` has real part `1/2`. -/
theorem re_zr_of_RH (hRH : RiemannHypothesis) (p : Zero) : (zr p).re = 1 / 2 := by
  have hρ := riemannXi_zr p
  have h0 := SpeiserLean.riemannXi_zero_re_pos hρ
  have h1 := SpeiserLean.riemannXi_zero_re_lt_one hρ
  apply hRH _ (SpeiserLean.riemannZeta_eq_zero_of_riemannXi hρ h0)
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rintro h; rw [h] at h1; simp at h1

/-- The real summand under RH. -/
theorem re_term_of_re_half (s ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    (1 / (s - ρ)).re - (1 / ((1 - conj s) - ρ)).re =
      2 * ((s.re - 1 / 2) / ((s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2)) := by
  simp only [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, hρ]
  ring_nf

/-- The imaginary summand under RH. -/
theorem im_term_of_re_half (s ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    (1 / (s - ρ)).im - (1 / (conj s - ρ)).im =
      (ρ.im - s.im) / ((s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2) -
        (ρ.im + s.im) / ((s.re - 1 / 2) ^ 2 + (s.im + ρ.im) ^ 2) := by
  simp only [one_div, Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, hρ]
  ring_nf

/-- **Re L under RH**: `Re L(s) = Σ_ρ x/(x² + (t - γ)²)`, `x = Re s - 1/2`. -/
theorem hasSum_re_L_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : riemannXi s ≠ 0) :
    HasSum (fun p : Zero => (s.re - 1 / 2) / ((s.re - 1 / 2) ^ 2 + (s.im - (zr p).im) ^ 2))
      (L s).re := by
  have h := (hasSum_re_L hs).div_const 2
  simp only [re_term_of_re_half s _ (re_zr_of_RH hRH _)] at h
  have e1 : (L s).re = 2 * (L s).re / 2 := by ring
  rw [e1]
  refine h.congr_fun ?_
  intro p; ring

/-- **Im L under RH**: `2 Im L(s) = Σ_ρ [(γ - t)/(x² + (t - γ)²) - (γ + t)/(x² + (t + γ)²)]`. -/
theorem hasSum_im_L_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : riemannXi s ≠ 0) :
    HasSum (fun p : Zero =>
      ((zr p).im - s.im) / ((s.re - 1 / 2) ^ 2 + (s.im - (zr p).im) ^ 2) -
        ((zr p).im + s.im) / ((s.re - 1 / 2) ^ 2 + (s.im + (zr p).im) ^ 2))
      (2 * (L s).im) := by
  have h := hasSum_im_L hs
  simp only [im_term_of_re_half s _ (re_zr_of_RH hRH _)] at h
  exact h

end Speiser
