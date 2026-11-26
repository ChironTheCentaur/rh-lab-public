/-
**RH ⇒ Speiser's condition.** Under the Riemann hypothesis, `ζ'(s) ≠ 0` for `0 < Re s < 1/2`.

* `|Im s| ≥ 8`: `SpeiserLean.speiser_upto` (Hadamard log-derivative, `Re G > 0` there).
* `|Im s| < 8`: `ζ'/ζ = L - G`, and the kernel-checked certificates in `Speiser.Data` separate `L` from
  `G`: `Re L > Re G` for `t ≤ 5` and `Im L < Im G` for `5 ≤ t < 8`. The zero sums for `L` are bounded
  per zero by values of `Re L` at the exterior points `3 + iτ`, `4 + iτ` (Dirichlet series data); no
  value of `ζ` inside the critical strip is used.
* `Im s < 0`: conjugation.
-/
import Speiser.Data

open Complex ComplexConjugate LeanCert LeanCert.Core Speiser.D

namespace Speiser

theorem deriv_ne_zero_upper (hRH : RiemannHypothesis) (s : ℂ) (h0 : 0 < s.re)
    (h1 : s.re < 1 / 2) (ht0 : 0 ≤ s.im) : deriv riemannZeta s ≠ 0 := by
  rcases le_or_gt 8 s.im with h8 | h8
  · refine SpeiserLean.speiser_upto (s.im + 1) (by linarith) ?_ s h0 h1
      (by rw [abs_of_nonneg ht0]; exact h8) (by rw [abs_of_nonneg ht0]; linarith)
    intro ρ hρ hpos _
    refine hRH ρ hρ ?_ ?_
    · rintro ⟨n, hn⟩
      have := congrArg Complex.im hn
      simp at this
      linarith
    · rintro rfl; simp at hpos
  have hζ := zeta_ne_of_RH hRH h0 h1
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1; linarith
  have hξ : riemannXi s ≠ 0 := SpeiserLean.riemannXi_ne_zero_of_riemannZeta h0 hs1 hζ
  have hz := zero_ge_12 hRH
  have hσ : 0 ≤ s.re := h0.le
  intro hd
  have hLG : L s = Gf s := by
    have h := SpeiserLean.logDeriv_riemannZeta_eq h0 hs1 hζ
    rw [hd, zero_div] at h
    rw [L, Gf]
    exact (sub_eq_zero.mp h.symm)
  have hσm : ((0 : ℚ) : ℝ) ≤ s.re := by simpa using hσ
  have hσM : s.re ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith
  rcases le_or_gt s.im 5 with h5 | h5
  · have hR := re_region hRH l_r0 valid_r0 k_r0 5 (by norm_num) 16 pz_r0 hz h0 h1
      (by rw [abs_of_nonneg ht0]; exact_mod_cast h5) hξ
    have hc := low2_sound _ _ 10 0 (1 / 2) 0 5 rg_r0 s.re s.im hσm hσM (by simpa using ht0)
      (by exact_mod_cast h5)
    simp only [Expr.eval, E.eval_exprA, E.eval_exprEps] at hc
    have hG := (abs_le.mp (abs_re_Gf_sub_Aval_le s hσ)).2
    have hwb : (wbound l_r0 : ℝ) < c_r0 := by exact_mod_cast wb_r0
    rw [hLG] at hR
    linarith
  have hB := Bval_sub_le_im_Gf s hσ ht0
  rcases le_or_gt s.im 6 with h6 | h6
  · have hI := im_region hRH l_r1 valid_r1 k_r1 6 (by norm_num) (by norm_num) 16 pz_r1 hz h0 h1
      ht0 (by exact_mod_cast h6) hξ
    have hc := low2_sound _ _ 10 0 (1 / 2) 5 6 rg_r1 s.re s.im hσm hσM
      (by push_cast; linarith) (by exact_mod_cast h6)
    simp only [E.eval_sub, E.eval_exprB, E.eval_exprEps] at hc
    have hwb : (wbound l_r1 : ℝ) < c_r1 := by exact_mod_cast wb_r1
    rw [hLG] at hI
    linarith
  rcases le_or_gt s.im 7 with h7 | h7
  · have hI := im_region hRH l_r2 valid_r2 k_r2 7 (by norm_num) (by norm_num) 16 pz_r2 hz h0 h1
      ht0 (by exact_mod_cast h7) hξ
    have hc := low2_sound _ _ 10 0 (1 / 2) 6 7 rg_r2 s.re s.im hσm hσM
      (by push_cast; linarith) (by exact_mod_cast h7)
    simp only [E.eval_sub, E.eval_exprB, E.eval_exprEps] at hc
    have hwb : (wbound l_r2 : ℝ) < c_r2 := by exact_mod_cast wb_r2
    rw [hLG] at hI
    linarith
  · have hI := im_region hRH l_r3 valid_r3 k_r3 8 (by norm_num) (by norm_num) 16 pz_r3 hz h0 h1
      ht0 (by exact_mod_cast h8.le) hξ
    have hc := low2_sound _ _ 10 0 (1 / 2) 7 8 rg_r3 s.re s.im hσm hσM
      (by push_cast; linarith) (by exact_mod_cast h8.le)
    simp only [E.eval_sub, E.eval_exprB, E.eval_exprEps] at hc
    have hwb : (wbound l_r3 : ℝ) < c_r3 := by exact_mod_cast wb_r3
    rw [hLG] at hI
    linarith

/-- **Speiser's criterion, forward direction.** The Riemann hypothesis implies that `ζ'` has no
zeros in the open strip `0 < Re s < 1/2`. -/
theorem riemannHypothesis_imp_deriv_riemannZeta_ne_zero :
    RiemannHypothesis → ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → deriv riemannZeta s ≠ 0 := by
  intro hRH s h0 h1
  rcases le_or_gt 0 s.im with ht | ht
  · exact deriv_ne_zero_upper hRH s h0 h1 ht
  · intro hd
    apply deriv_ne_zero_upper hRH (conj s) (by simpa using h0) (by simpa using h1)
      (by simp; linarith)
    rw [deriv_riemannZeta_conj, hd, map_zero]

end Speiser
