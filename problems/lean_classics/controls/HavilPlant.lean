import LeanClassics.Havil
-- Control for Havil.lean: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_havil.sh); the positive controls after it MUST NOT.
open Complex Filter Topology Finset LeanClassics.Havil

-- 1. k = 0 (s = 1: the alternating harmonic series, whose sum is -log 2, not 0)
example : Tendsto (fun N : ℕ => ∑ n ∈ Ioc 0 N, (-1 : ℂ) ^ n * ((n : ℝ) : ℂ) ^ (-(1 + (2 * Real.pi * (0 : ℤ) / Real.log 2 : ℝ) * I))) atTop (𝓝 0) := tendsto_alternating_cpow 0 (by norm_num)
-- 2. the block bound without 2^w = 1
example {w : ℂ} (hw : w.re = 0) (hw0 : w ≠ 0) {N : ℕ} (hN : 1 ≤ N) : ‖∑ n ∈ Ico N (2 * N), ((n : ℝ) : ℂ) ^ (w - 1)‖ ≤ ‖w - 1‖ / N := norm_block_le hw hw0 (by simp) hN
-- 3. the step bound with n^3 in place of n^2
example {w : ℂ} (hw : w.re = 0) {n : ℝ} (hn : 1 ≤ n) : ‖((n + 1 : ℝ) : ℂ) ^ w - (n : ℂ) ^ w - w * (n : ℂ) ^ (w - 1)‖ ≤ ‖w‖ * ‖w - 1‖ / n ^ 3 := norm_step_le hw hn
-- 4. the counterexample used against conclusion "a = 1" (Sondow's weakened form), which it does not refute
example : ¬ (∀ a b : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ) ^ a * Real.cos (b * Real.log n)) atTop (𝓝 0) → a = 1) := fun h => by obtain ⟨h1, -⟩ := havil_sums 1 one_ne_zero; exact absurd (h 1 _ (by simpa using h1)) (by norm_num)

-- Positive controls: the true statements, retyped
example : ¬ HavilConjecture := not_havilConjecture
example (k : ℤ) (hk : k ≠ 0) : Tendsto (fun N : ℕ => ∑ n ∈ Ioc 0 N, (-1 : ℂ) ^ n * ((n : ℝ) : ℂ) ^ (-(1 + (2 * Real.pi * k / Real.log 2 : ℝ) * I))) atTop (𝓝 0) := tendsto_alternating_cpow k hk
example {w : ℂ} (hw : w.re = 0) (hw0 : w ≠ 0) (h2 : (2 : ℂ) ^ w = 1) {N : ℕ} (hN : 1 ≤ N) : ‖∑ n ∈ Ico N (2 * N), ((n : ℝ) : ℂ) ^ (w - 1)‖ ≤ ‖w - 1‖ / N := norm_block_le hw hw0 h2 hN
example {w : ℂ} (hw : w.re = 0) {n : ℝ} (hn : 1 ≤ n) : ‖((n + 1 : ℝ) : ℂ) ^ w - (n : ℂ) ^ w - w * (n : ℂ) ^ (w - 1)‖ ≤ ‖w‖ * ‖w - 1‖ / n ^ 2 := norm_step_le hw hn
