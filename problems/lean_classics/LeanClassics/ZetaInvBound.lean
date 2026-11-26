import LeanClassics.ZetaRealBounds

/-!
# For `σ > 1`, `1/|ζ(σ + it)| ≤ ζ(σ) ≤ σ/(σ − 1)`

`norm_inv_zeta_le`: for `σ > 1` and real `t`, `|ζ(σ + it)|⁻¹ ≤ |ζ(σ)|`, and
`norm_inv_zeta_le_div`: `|ζ(σ + it)|⁻¹ ≤ σ/(σ − 1)` (with
`ZetaRealBounds.norm_zeta_le_div_sub_one`).

Proof. Euler factors: with `x = p^{−σ} < 1`, `|1 − p^{−σ−it}| ≤ 1 + x ≤ (1 − x)⁻¹`; multiply over
`p < n` and let `n → ∞` (Mathlib's `riemannZeta_eulerProduct`, inverted since `ζ(σ + it) ≠ 0`).
-/

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.ZetaInvBound

/-- One Euler factor. -/
lemma factor_le {p : ℕ} (hp : 2 ≤ p) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖1 - (p : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤ ‖(1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  set x : ℝ := (p : ℝ) ^ (-σ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hp0 _
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have e1 : (p : ℂ) ^ (-(σ : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_neg, hx, Complex.ofReal_cpow hp0.le]; push_cast; ring_nf
  have hnorm : ‖(p : ℂ) ^ (-((σ : ℂ) + t * I))‖ = x := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp [hx]
  have h2 : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [e1, norm_inv, h2]
  calc ‖1 - (p : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-((σ : ℂ) + t * I))‖ :=
        norm_sub_le _ _
    _ = 1 + x := by rw [norm_one, hnorm]
    _ ≤ (1 - x)⁻¹ := by
        rw [le_inv_comm₀ (by linarith) (by linarith), inv_eq_one_div,
          le_div_iff₀ (by linarith)]
        nlinarith

/-- **`|ζ(σ + it)|⁻¹ ≤ |ζ(σ)|` for `σ > 1`.** -/
theorem norm_inv_zeta_le {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖⁻¹ ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hs : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have hne : riemannZeta ((σ : ℂ) + t * I) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have h1 := ((riemannZeta_eulerProduct hs).inv₀ hne).norm
  have h0 := (riemannZeta_eulerProduct (s := (σ : ℂ)) (by simpa using hσ)).norm
  rw [← norm_inv]
  refine le_of_tendsto_of_tendsto' h1 h0 fun n => ?_
  rw [← Finset.prod_inv_distrib]
  simp only [inv_inv, norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  exact factor_le (Nat.mem_primesBelow.mp hp).2.two_le (by linarith) t

/-- **`|ζ(σ + it)|⁻¹ ≤ σ/(σ − 1)` for `σ > 1`.** -/
theorem norm_inv_zeta_le_div {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖⁻¹ ≤ σ / (σ - 1) :=
  (norm_inv_zeta_le hσ t).trans (ZetaRealBounds.norm_zeta_le_div_sub_one hσ)

end LeanClassics.ZetaInvBound
