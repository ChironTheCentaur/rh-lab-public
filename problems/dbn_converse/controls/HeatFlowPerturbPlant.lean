import DbnConverse
-- Control for HeatFlowPerturb: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Perturb Complex Metric Filter Topology LSeries

-- 1. η₂ with 1/r instead of 2/r² (8e-5 is too small)
example {E : ℂ → ℂ} {z₀ : ℂ} (hE : DifferentiableOn ℂ E (closedBall z₀ (1 / 20))) (hb : ∀ z ∈ closedBall z₀ (1 / 20), ‖E z‖ ≤ 2 / 10 ^ 6) : ‖deriv (deriv E) z₀‖ ≤ 8 / 10 ^ 5 := (cauchy_eta hE hb).2 -- FAIL
-- 2. η₁ halved
example {E : ℂ → ℂ} {z₀ : ℂ} (hE : DifferentiableOn ℂ E (closedBall z₀ (1 / 20))) (hb : ∀ z ∈ closedBall z₀ (1 / 20), ‖E z‖ ≤ 2 / 10 ^ 6) : ‖deriv E z₀‖ ≤ 2 / 10 ^ 5 := (cauchy_eta hE hb).1 -- FAIL
-- 3. Cauchy order two with M/r² (factorial dropped)
example {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r)) (hM : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) : ‖deriv (deriv f) c‖ ≤ M / r ^ 2 := (cauchy_two hr hf hM).2 -- FAIL
-- 4. L'' = −L(log²·c) (sign flipped)
example {c : ℕ → ℂ} {w : ℂ} (h : abscissaOfAbsConv c < w.re) : deriv (deriv (LSeries c)) w = -LSeries (logMul (logMul c)) w := (LSeries_derivs h).2 -- FAIL
-- 5. P_N − ζ = L(pc) without Re s > 1
example (t : ℝ) (N : ℕ) {s : ℂ} : PN t N s - riemannZeta s = LSeries (pc t N) s := PN_sub_zeta t N -- FAIL
-- 6. coefficient beyond N claimed 0 (that would drop the zeta tail)
example (t : ℝ) (N : ℕ) : pc t N (N + 1) = 0 := by refine (by simp [pc] : pc t N (N + 1) = 0) -- FAIL
-- 7. second-derivative bound without the κA₁ term
example {t : ℝ} {N : ℕ} {s : ℂ → ℂ} {z₀ : ℂ} {σ c1 c2 κ : ℝ} (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (h1 : 1 < σ) (hσ : σ ≤ (s z₀).re) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2) (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) : ‖deriv (deriv fun z => PN t N (s z) - riemannZeta (s z)) z₀‖ ≤ c2 * ∑' n, ‖term (logMul (logMul (pc t N))) σ n‖ := (perturb_bounds hs h1 hσ hs1 hs1sq hs2).2.2 -- FAIL
-- 8. perturbation bounds at σ = 1 (no absolute convergence)
example {t : ℝ} {N : ℕ} {s : ℂ → ℂ} {z₀ : ℂ} {c1 c2 κ : ℝ} (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (hσ : 1 ≤ (s z₀).re) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2) (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) : ‖PN t N (s z₀) - riemannZeta (s z₀)‖ ≤ ∑' n, ‖term (pc t N) 1 n‖ := by refine (perturb_bounds hs ?_ hσ hs1 hs1sq hs2).1 -- FAIL
-- passing controls
example {E : ℂ → ℂ} {z₀ : ℂ} (hE : DifferentiableOn ℂ E (closedBall z₀ (1 / 20))) (hb : ∀ z ∈ closedBall z₀ (1 / 20), ‖E z‖ ≤ 2 / 10 ^ 6) : ‖deriv (deriv E) z₀‖ ≤ 16 / 10 ^ 4 := (cauchy_eta hE hb).2
example (t : ℝ) (N : ℕ) {s : ℂ} (hs : 1 < s.re) : PN t N s - riemannZeta s = LSeries (pc t N) s := PN_sub_zeta t N hs
