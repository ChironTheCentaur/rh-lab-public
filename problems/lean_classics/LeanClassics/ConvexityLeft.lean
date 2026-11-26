import LeanClassics.Convexity

/-!
# The Lindelöf hypothesis gives `|ζ(σ + it)| ≪_ε |t|^{1/2 − σ + ε}` for `0 ≤ σ ≤ 1/2`

`zeta_bound_left_of_lindelof`: if `|ζ(1/2 + it)| ≪_ε |t|^ε`, then for every `ε > 0` there is `C`
with `|ζ(σ + it)| ≤ C |t|^{1/2 − σ + ε}` for all `0 ≤ σ ≤ 1/2` and `|t| ≥ 3`. Together with
`Convexity.zeta_bound_of_lindelof` this gives `μ(σ) ≤ max(1/2 − σ, 0)` on `[0, 1]` under the
Lindelöf hypothesis.

Proof. `Convexity.convexity_of_F_lines` between `σ = 0`, where
`|F(it)| ≪ (1 + |t|)^{3/2} log(|t| + 3)` (`Lindelof.F_line_bounds`, from the functional equation),
and `σ = 1/2`.
-/

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.ConvexityLeft

open LeanClassics.Convexity (convexity_of_F_lines F_line_of_zeta)

/-- **The Lindelöf hypothesis on `Re s = 1/2` gives `|ζ(σ + it)| ≪_ε |t|^{1/2 − σ + ε}` uniformly
for `0 ≤ σ ≤ 1/2`.** -/
theorem zeta_bound_left_of_lindelof
    (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 2 → ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ (1 / 2 - σ + ε) := by
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have := min_le_right ε 1; linarith
  have hδε : 2 * δ ≤ ε := by
    have := min_le_left ε 1; linarith
  obtain ⟨C₂, hC₂⟩ := hLH δ hδ0
  obtain ⟨K₂, -, hF₂⟩ := F_line_of_zeta (σ' := 1 / 2) (by norm_num) (by norm_num) hδ0.le
    (fun t ht => by simpa using hC₂ t ht)
  obtain ⟨K₁, hK₁, hF₁⟩ := Lindelof.F_line_bounds
  obtain ⟨C, hC⟩ := convexity_of_F_lines (σ₁ := 0) (σ₂ := 1 / 2) (a₁ := 1 / 2) (a₂ := δ)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ0.le (by linarith) hK₁
    (fun t => by
      have e0 : ((0 : ℝ) : ℂ) + t * I = t * I := by simp
      rw [e0, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
      exact (hF₁ t).2)
    (fun t => by simpa using hF₂ t) hδ0
  have hC0 : 0 ≤ C := by
    have h := hC 0 le_rfl (by norm_num) 3 (by norm_num)
    have h3 : 0 < |(3 : ℝ)| ^ (1 / 2 + (δ - 1 / 2) * (0 - 0) / (1 / 2 - 0) + δ) := by positivity
    by_contra hc
    have : C * |(3 : ℝ)| ^ (1 / 2 + (δ - 1 / 2) * (0 - 0) / (1 / 2 - 0) + δ) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hc) h3
    linarith [norm_nonneg (riemannZeta ((0 : ℝ) + (3 : ℝ) * I))]
  refine ⟨C, fun σ hσ0 hσ1 t ht => (hC σ hσ0 hσ1 t ht).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have e : 1 / 2 + (δ - 1 / 2) * (σ - 0) / (1 / 2 - 0) + δ = 1 / 2 - σ + 2 * δ * σ + δ := by ring
  rw [e]
  nlinarith

end LeanClassics.ConvexityLeft
