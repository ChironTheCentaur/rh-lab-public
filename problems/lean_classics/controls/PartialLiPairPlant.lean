import LeanClassics.PartialLiPair
-- Control for PartialLiPair (per-zero inequalities for partial Li): every line marked FAIL must fail (pinned in
-- controls/plant_partial_li_pair.sh); the positive controls after them must not.
open Complex LeanClassics.PartialLi

-- 1. 1 − cos x ≥ 2x²/π² without x ≤ π
example {x : ℝ} (h0 : 0 ≤ x) : 2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := one_sub_cos_ge h0 (by linarith) -- FAIL
-- 2. the pair bound with the off-line loss dropped
example {w : ℂ} (hw : w ≠ 0) (n : ℕ) : 2 * (1 - Real.cos (n * arg w)) ≤ (1 - w ^ n).re + (1 - ((starRingEnd ℂ) w)⁻¹ ^ n).re := by linarith [pair_lower_polar hw n] -- FAIL
-- 3. Brown's false radius bound r² ≤ 1 + 1/|ρ|² (claimed from our 1 + 1/γ²)
example {ρ : ℂ} (hre : 0 ≤ ρ.re) (him : ρ.im ≠ 0) : Complex.normSq (1 - 1 / ρ) ≤ 1 + 1 / Complex.normSq ρ := le_trans (normSq_w_le hre him) (by simp) -- FAIL
-- 4. arg bound 1/γ claimed from the weaker γ/(γ² − 1/4)
example {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : 1 ≤ ρ.im) : arg (1 - 1 / ρ) ≤ 1 / ρ.im := arg_w_le hre0 hre1 him -- FAIL
-- 5. A ≤ 1/(2γ²) without 0 ≤ Re ρ
example {ρ : ℂ} (hre1 : ρ.re ≤ 1) (him : ρ.im ≠ 0) : |Real.log ‖1 - 1 / ρ‖| ≤ 1 / (2 * ρ.im ^ 2) := abs_log_norm_w_le (by positivity) hre1 him -- FAIL

-- Positive controls: the true statements, retyped
example {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi) : 2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := one_sub_cos_ge h0 h1
example {w : ℂ} (hw : w ≠ 0) (n : ℕ) : 2 * (1 - Real.cos (n * arg w)) - (‖w‖ ^ n + (‖w‖ ^ n)⁻¹ - 2) ≤ (1 - w ^ n).re + (1 - ((starRingEnd ℂ) w)⁻¹ ^ n).re := pair_lower_polar hw n
example {ρ : ℂ} (hre : 0 ≤ ρ.re) (him : ρ.im ≠ 0) : Complex.normSq (1 - 1 / ρ) ≤ 1 + 1 / ρ.im ^ 2 := normSq_w_le hre him
example {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : 1 ≤ ρ.im) : Real.arctan (1 / ρ.im) ≤ arg (1 - 1 / ρ) ∧ arg (1 - 1 / ρ) ≤ ρ.im / (ρ.im ^ 2 - 1 / 4) := ⟨arctan_le_arg_w hre0 hre1 him, arg_w_le hre0 hre1 him⟩
example {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : ρ.im ≠ 0) : |Real.log ‖1 - 1 / ρ‖| ≤ 1 / (2 * ρ.im ^ 2) := abs_log_norm_w_le hre0 hre1 him
example {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) : 1 - 1 / (1 - (starRingEnd ℂ) ρ) = ((starRingEnd ℂ) (1 - 1 / ρ))⁻¹ := w_refl h0 h1
