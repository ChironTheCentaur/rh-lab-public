import DbnConverse
-- Control for DobnerShift/DobnerZeta: the lines marked FAIL must each fail; nothing else may.
open Complex Filter Topology DbnConverse.Dobner

-- 1. the zero of ζ_t claimed for t > 0 (the lemma needs t < 0)
example {t : ℝ} (ht : 0 < t) : ∃ s : ℂ, zetaT t s = 0 := exists_zero_zetaT ht -- FAIL
-- 2. the zero of ζ_t claimed at t = 0 (ζ_0 = ζ, whose series diverges on Re s ≤ 1)
example : ∃ s : ℂ, zetaT 0 s = 0 := exists_zero_zetaT (by norm_num) -- FAIL
-- 3. ζ_t claimed zero-free for t < 0
example {t : ℝ} (ht : t < 0) : ∀ s : ℂ, zetaT t s ≠ 0 := exists_zero_zetaT ht -- FAIL
-- 4. ζ_t claimed entire for t = 1
example : Differentiable ℂ (zetaT 1) := differentiable_zetaT (by norm_num) -- FAIL
-- 5. ζ_t(σ) → 0 in place of → 1
example {t : ℝ} (ht : t < 0) : Tendsto (fun x : ℝ => zetaT t x) atTop (𝓝 0) := tendsto_zetaT_atTop ht -- FAIL
-- 6. Bohr's almost periodicity claimed on all of ℂ, not just Re s ≥ α
example {f : ℕ → ℂ} {α : ℝ} (hf : LSeriesSummable f α) {ε : ℝ} (hε : 0 < ε) (T : ℝ) : ∃ τ : ℝ, T ≤ τ ∧ ∀ s : ℂ, ‖LSeries f (s + τ * I) - LSeries f s‖ < ε := LSeries_almostPeriodic hf hε T -- FAIL
-- 7. the shift lemma with tolerance δ = 0
example (N : ℕ) (T : ℝ) : ∃ τ : ℝ, T ≤ τ ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖(n : ℂ) ^ (-(τ * I)) - 1‖ < 0 := exists_shift N (le_refl 0) T -- FAIL
-- 8. the shift argument without `G ≢ 0` (G = 0 would give zeros of every h)
example {G h : ℂ → ℂ} (hG : Differentiable ℂ G) {s₀ : ℂ} (hG0 : G s₀ = 0) {r : ℝ} (hr : 0 < r) (hap : ∀ ε > 0, ∀ T : ℝ, ∃ τ : ℝ, T ≤ τ ∧ ∀ s : ℂ, |s.re - s₀.re| ≤ r → ‖G (s + τ * I) - G s‖ < ε) (hh : DifferentiableOn ℂ h {s | 0 < s.im}) (happrox : ∀ ε > 0, ∃ Y : ℝ, ∀ s : ℂ, |s.re - s₀.re| ≤ r → Y ≤ s.im → ‖h s - G s‖ < ε) (Y : ℝ) : ∃ s : ℂ, |s.re - s₀.re| < r ∧ Y < s.im ∧ h s = 0 := exists_zero_high hG hG0 hr hap hh happrox Y -- FAIL
-- 9. the deduction step with the approximation hypothesis dropped
example {t : ℝ} (ht : t < 0) : ∃ σ₀ r : ℝ, 0 < r ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h {s | 0 < s.im} → ∀ Y : ℝ, ∃ s : ℂ, |s.re - σ₀| < r ∧ Y < s.im ∧ h s = 0 := exists_zero_high_of_approx ht -- FAIL

-- Positive controls: the true statements, retyped, are accepted.
example : ∃ s : ℂ, zetaT (-1) s = 0 := exists_zero_zetaT (by norm_num)
example {t : ℝ} (ht : t < 0) : Tendsto (fun x : ℝ => zetaT t x) atTop (𝓝 1) := tendsto_zetaT_atTop ht
example : Differentiable ℂ (zetaT (-2)) := differentiable_zetaT (by norm_num)
example : ct (-1) 1 = 1 := by simp [ct]
example {t : ℝ} (ht : t < 0) : Complex.Hadamard.EntireOfOrderAtMost 2 (zetaT t) := entireOfOrderAtMost_two ht
