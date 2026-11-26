import LeanClassics.PartialLiWindow
-- Control for PartialLiWindow (critic path P3 rung R2): every line marked FAIL must fail (pinned in
-- controls/plant_partial_li_window.sh); the positive controls after them must not.
open Real LeanClassics.PartialLi
-- 1. the scaling lemma is bound to the window v ≤ 2π: at t = 2/3, v = 3π it would claim 8/9 ≤ 0
example : (2 / 3 : ℝ) ^ 2 * (1 - Real.cos (3 * π)) ≤ 1 - Real.cos (2 / 3 * (3 * π)) := one_sub_cos_scale (by norm_num) (by norm_num) (by positivity) (by linarith [pi_pos]) -- FAIL
-- 2. and to t ≤ 1
example : (2 : ℝ) ^ 2 * (1 - Real.cos π) ≤ 1 - Real.cos (2 * π) := one_sub_cos_scale (by norm_num) (by norm_num) (by positivity) (by linarith [pi_pos]) -- FAIL
-- 3. the unimodal minimum is bound to b ≤ 2π: on [π, 4π] the point 2π has 1 − cos = 0 < 2
example : min (1 - Real.cos π) (1 - Real.cos (4 * π)) ≤ 1 - Real.cos (2 * π) := one_sub_cos_ge_min (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos]) -- FAIL
-- 4. posW_le needs n ≤ N
example (ρ : ℂ) (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) : posW 1 2 ρ ≤ 2 * (1 - Real.cos (2 * Complex.arg (1 - 1 / ρ))) := by exact_mod_cast posW_le h0 h1 (by norm_num) (by norm_num) -- FAIL

-- Positive controls: the true statements, retyped
example : (1 / 2 : ℝ) ^ 2 * (1 - Real.cos (2 * π)) ≤ 1 - Real.cos (1 / 2 * (2 * π)) := one_sub_cos_scale (by norm_num) (by norm_num) (by positivity) le_rfl
example : min (1 - Real.cos (π / 2)) (1 - Real.cos (2 * π)) ≤ 1 - Real.cos π := one_sub_cos_ge_min (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos]) le_rfl
example (ρ : ℂ) (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) : posW 2 1 ρ ≤ 2 * (1 - Real.cos ((1 : ℕ) * Complex.arg (1 - 1 / ρ))) := posW_le h0 h1 (by norm_num) (by norm_num)
