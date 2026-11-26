import LeanClassics.PsiSchmidt
import LeanClassics.PNT

/-!
# `θ(x) − x = Ω₋(√x)`

`theta_sub_lt_neg_sqrt`: for every `c < 1`, `θ(n) − n < −c √n` for infinitely many `n`.
`theta_sub_omega_minus_sqrt_of_zero`: if `ρ` is a zero of ζ on the critical line, `0 ≤ c'` with
`c' |ρ| < 1` and `c < c' + 1`, the same holds with this `c`. `theta_sub_omega_minus_sqrt`: some
`c > 1` works. Unconditional.

Proof. `ψ(x) − θ(x) ≥ ψ(√x)` (Mathlib's `Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi`) and
`ψ(y) ~ y` (`PNT.psi_isEquivalent`), so `θ(n) − n ≤ ψ(n) − n − a √n` for all large `n`, for any
`a < 1`. Combine with `ψ(n) < n` infinitely often (`PsiSign`) or `ψ(n) − n < −c' √n` infinitely
often (`PsiSchmidt`).
-/

open Filter Topology Asymptotics

noncomputable section

namespace LeanClassics.ThetaSchmidt

/-- For `a < 1`, `a √n < ψ(√n)` for all large `n`. -/
lemma psi_sqrt_eventually {a : ℝ} (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ^ (1 / 2 : ℝ) < Chebyshev.psi ((n : ℝ) ^ (2 : ℝ)⁻¹) := by
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 : ℝ)⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hz : ∀ᶠ x : ℝ in atTop, id x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx using hx.ne'
  have ht := (isEquivalent_iff_tendsto_one hz).mp PNT.psi_isEquivalent
  set a' := max a 0 with ha'
  have ha'1 : a' < 1 := max_lt ha (by norm_num)
  have hev := (ht.comp hy).eventually (lt_mem_nhds ha'1)
  filter_upwards [hev, hy.eventually (eventually_gt_atTop 0)] with n hn hpos
  simp only [Function.comp, Pi.div_apply, id] at hn
  have h2 : (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (2 : ℝ)⁻¹ := by norm_num
  rw [h2]
  rw [lt_div_iff₀ hpos] at hn
  nlinarith [le_max_left a 0]

/-- If `ψ(n) − n < −c' √n` for infinitely many `n` and `c < c' + 1`, then `θ(n) − n < −c √n` for
infinitely many `n`. -/
lemma theta_of_psi {c c' : ℝ} (hc : c < c' + 1)
    (h : ∃ᶠ n : ℕ in atTop, Chebyshev.psi n - n < -(c' * (n : ℝ) ^ (1 / 2 : ℝ))) :
    ∃ᶠ n : ℕ in atTop, Chebyshev.theta n - n < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) := by
  refine (h.and_eventually (psi_sqrt_eventually (a := c - c') (by linarith))).mono ?_
  rintro n ⟨h1, h2⟩
  have h3 := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi (x := (n : ℝ)) (Nat.cast_nonneg n)
  have h4 := Chebyshev.psi_nonneg ((n : ℝ) ^ (3 : ℝ)⁻¹)
  have h5 := Chebyshev.psi_nonneg ((n : ℝ) ^ (7 : ℝ)⁻¹)
  nlinarith

/-- **`θ(n) − n < −c √n` for infinitely many `n`**, for every `c < 1`. -/
theorem theta_sub_lt_neg_sqrt {c : ℝ} (hc : c < 1) :
    ∃ᶠ n : ℕ in atTop, Chebyshev.theta n - n < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) :=
  theta_of_psi (c' := 0) (by linarith) (PsiSign.psi_sub_sign_change.1.mono fun n hn => by
    simp only [zero_mul, neg_zero]; linarith)

/-- **`θ(x) − x = Ω₋(√x)` with an explicit constant**: if `ρ` is a zero of ζ on the critical line,
`0 ≤ c'`, `c' |ρ| < 1` and `c < c' + 1`, then `θ(n) − n < −c √n` for infinitely many `n`. -/
theorem theta_sub_omega_minus_sqrt_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0)
    (hρre : ρ.re = 1 / 2) {c' c : ℝ} (hc'0 : 0 ≤ c') (hc' : c' * ‖ρ‖ < 1) (hc : c < c' + 1) :
    ∃ᶠ n : ℕ in atTop, Chebyshev.theta n - n < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) :=
  theta_of_psi hc (PsiSchmidt.psi_sub_omega_pm_sqrt_of_zero hρ hρre hc'0 hc').2

/-- **`θ(x) − x = Ω₋(√x)` with a constant above 1**: for some `c > 1`, `θ(n) − n < −c √n` for
infinitely many `n`. -/
theorem theta_sub_omega_minus_sqrt : ∃ c : ℝ, 1 < c ∧
    ∃ᶠ n : ℕ in atTop, Chebyshev.theta n - n < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨ρ, hρ0, hρre⟩ := riemannZeta_zeros_on_critical_line_infinite.nonempty
  have hρ : ρ ≠ 0 := by rintro rfl; simp at hρre
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  set c' := 1 / (2 * ‖ρ‖) with hc'
  have hc'0 : 0 < c' := by positivity
  have hc'1 : c' * ‖ρ‖ < 1 := by
    rw [hc', div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  exact ⟨1 + c' / 2, by linarith, theta_sub_omega_minus_sqrt_of_zero hρ0 hρre hc'0.le hc'1
    (by linarith)⟩

end LeanClassics.ThetaSchmidt
