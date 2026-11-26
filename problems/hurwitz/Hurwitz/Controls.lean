import Hurwitz.Basic

/-!
# Sanity controls for `Hurwitz.Basic`

Proved statements showing that the conclusions bite and that the hypotheses "not identically
zero" and "holomorphic" cannot be dropped.
-/

open Complex Metric Filter Topology Set

namespace Hurwitz.Controls

theorem tendsto_inv_succ : Tendsto (fun n : ℕ => (1 : ℂ) / (n + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The constants `1/(n+1)` are zero-free and converge uniformly on `ℂ` to `0`, which takes the
"identically zero" branch of `Hurwitz.hurwitz`: that alternative cannot be dropped. -/
theorem const_counterexample :
    TendstoUniformly (fun (n : ℕ) (_ : ℂ) => (1 : ℂ) / (n + 1)) (fun _ => 0) atTop ∧
      (∀ n : ℕ, Differentiable ℂ (fun _ : ℂ => (1 : ℂ) / (n + 1))) ∧
      (∀ (n : ℕ) (_ : ℂ), (1 : ℂ) / (n + 1) ≠ 0) ∧ (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
  refine ⟨tendsto_inv_succ.tendstoUniformly_const, fun n => differentiable_const _,
    fun n _ => ?_, rfl⟩
  simp only [one_div, ne_eq, inv_eq_zero]
  exact_mod_cast Nat.succ_ne_zero n

/-- Holomorphy cannot be dropped: `z ↦ ‖z‖ + 1/(n+1)` is zero-free and converges uniformly on `ℂ`
to `z ↦ ‖z‖`, which vanishes at `0` without vanishing identically. -/
theorem norm_counterexample :
    TendstoUniformly (fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) + 1 / (n + 1)) (fun z => (‖z‖ : ℂ))
        atTop ∧
      (∀ (n : ℕ) (z : ℂ), (‖z‖ : ℂ) + 1 / (n + 1) ≠ 0) ∧ ((‖(0 : ℂ)‖ : ℝ) : ℂ) = 0 ∧
      ((‖(1 : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
  refine ⟨?_, fun n z => ?_, by simp, by simp⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp tendsto_inv_succ) ε hε] with n hn z
    simpa [dist_eq_norm] using hn
  · have : (‖z‖ : ℂ) + 1 / (n + 1) = ((‖z‖ + 1 / (n + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_ne_zero]
    positivity

/-- The conclusion bites: no family of entire functions with only real zeros converges locally
uniformly on `ℂ` to `z ↦ z ^ 2 + 1` (whose zeros are `± i`). -/
theorem no_real_rooted_approximants_of_sq_add_one {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hreal : ∀ n z, F n z = 0 → z.im = 0) :
    ¬ TendstoLocallyUniformly F (fun z => z ^ 2 + 1) atTop := by
  intro hconv
  have h := im_eq_zero_of_tendstoLocallyUniformly (Filter.Eventually.of_forall hF) hconv
    (Filter.Eventually.of_forall hreal) ⟨0, by norm_num⟩ (z₀ := I) (by simp)
  simp at h

/-- The zeros-attract form is not vacuous: `z - 1/(n+1) → z`, and the theorem places a zero of
`z - 1/(n+1)` in every ball about `0` for large `n`. -/
theorem shift_has_zero_near_zero {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ z ∈ (univ : Set ℂ) ∩ ball 0 ε, z - 1 / ((n : ℂ) + 1) = 0 := by
  have hconv : TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) => z - 1 / ((n : ℂ) + 1))
      (fun z => z) atTop univ := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (TendstoUniformly.tendstoUniformlyOn ?_)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp tendsto_inv_succ) ε hε] with n hn z
    simpa [dist_eq_norm] using hn
  exact eventually_exists_zero (F := fun (n : ℕ) (z : ℂ) => z - 1 / ((n : ℂ) + 1)) isOpen_univ
    isPreconnected_univ (Filter.Eventually.of_forall fun n => by fun_prop) hconv
    (fun h => one_ne_zero (h 1 (mem_univ _))) (mem_univ 0) rfl hε

end Hurwitz.Controls
