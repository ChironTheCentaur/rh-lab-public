/-
Generic glue between checked certificates and the zero sums.
-/
import Speiser.PerZero

open Complex ComplexConjugate LeanCert LeanCert.Core

namespace Speiser

/-- An exterior certificate gives `Re L(k + iτ) ≤ U`. -/
theorem ext_of_check (k : ℕ) (hk : 3 ≤ k) (ms : ℕ → ℤ) (τ U : ℚ) (o : LeanCert.EvalOptions)
    (h : lowerOK (.neg (E.exprP k ms)) [ival k k, ival τ τ] (-U) o = true) :
    (L ((k : ℂ) + ((τ : ℝ) : ℂ) * I)).re ≤ U := by
  have h1 := lowerOK_sound h (env2 k τ)
    (boxEnvMem_env2 (by push_cast; rfl) (by push_cast; rfl) le_rfl le_rfl)
  have h2 := E.re_L_le_exprP k hk ms τ
  simp only [Expr.eval] at h1
  push_cast at h1
  linarith

/-- Under RH, `ξ(s) ≠ 0` and `ζ(s) ≠ 0` off the critical line in the strip. -/
theorem zeta_ne_of_RH (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have := hRH s hz (by
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by rintro rfl; simp at h1; linarith)
  linarith

/-- **Real-part region.** `-Re L(s) ≤ Σ 2 λ U` for `0 < σ < 1/2`, `|t| ≤ T`. -/
theorem re_region (hRH : RiemannHypothesis) (l : List (Pt × ℚ)) (hv : ExtValid l)
    (hk : ∀ e ∈ l, 1 ≤ e.1.1) (T : ℚ) (hT : (T : ℝ) + 1 ≤ 12) (n : ℕ)
    (hc : low1 (E.sub (E.wsumE l) (E.rWE T)) 0 n 0 (1 / 12) = true)
    (hz : ∀ p : Zero, 12 ≤ |(zr p).im|) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1 / 2)
    (ht : |s.im| ≤ T) (hξ : riemannXi s ≠ 0) : -(L s).re ≤ wbound l := by
  have hA := (hasSum_re_L_RH hRH hξ).neg
  refine sum_le_wbound hRH l hv hA (fun p => ?_)
  have m1 := maj_re (s.re - 1 / 2) s.im (zr p).im T (by linarith) (by linarith) ht
    (by linarith [hz p])
  have m2 := perzero_re l hk T n hc (zr p).im (hz p)
  simp only [neg_div] at m1 ⊢
  linarith

/-- **Imaginary-part region.** `Im L(s) ≤ Σ 2 λ U` for `0 < σ < 1/2`, `0 ≤ t ≤ T`. -/
theorem im_region (hRH : RiemannHypothesis) (l : List (Pt × ℚ)) (hv : ExtValid l)
    (hk : ∀ e ∈ l, 1 ≤ e.1.1) (T : ℚ) (hT : (T : ℝ) + 1 ≤ 12) (hT0 : 0 ≤ (T : ℝ)) (n : ℕ)
    (hc : low1 (E.sub (E.wsumE l) (E.bWE T)) 0 n 0 (1 / 12) = true)
    (hz : ∀ p : Zero, 12 ≤ |(zr p).im|) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1 / 2)
    (ht0 : 0 ≤ s.im) (ht : s.im ≤ T) (hξ : riemannXi s ≠ 0) : (L s).im ≤ wbound l := by
  have hA := (hasSum_im_L_RH hRH hξ).div_const 2
  rw [show 2 * (L s).im / 2 = (L s).im by ring] at hA
  refine sum_le_wbound hRH l hv hA (fun p => ?_)
  have hx : (s.re - 1 / 2) ^ 2 < 1 / 4 := by nlinarith
  have m1 := maj_im (s.re - 1 / 2) s.im (zr p).im T hx ht0 ht (by linarith [hz p])
  have m2 := perzero_im l hk T (by linarith) hT0 n hc (zr p).im (hz p)
  linarith

end Speiser
