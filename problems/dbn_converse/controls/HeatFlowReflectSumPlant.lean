import DbnConverse
-- Control for HeatFlowReflectSum: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb Complex Filter Topology LSeries

-- 1. s_A' with −i/2 (that is s_B's sign)
example (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) : deriv (sA t) z = -I / 2 * (1 + t / 2 * α₁ (vOf z)) := (deriv_sA t hx).1 -- FAIL
-- 2. s_A'' = +(t/8)α''(v)
example (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) : deriv (deriv (sA t)) z = (t / 8) * α₂ (vOf z) := (deriv_sA t hx).2 -- FAIL
-- 3. γ'/γ with β(v) − β(w)
example (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) : HasDerivAt (gam t) (I / 2 * (β t (vOf z) - β t (wOf z)) * gam t z) z := hasDerivAt_gam t hx -- FAIL
-- 4. γ derivative on the line Re z = 0 allowed
example (t : ℝ) {z : ℂ} : HasDerivAt (gam t) (bγ t z * gam t z) z := by refine hasDerivAt_gam t ?_ -- FAIL
-- 5. M_t nonvanishing with no condition
example (t : ℝ) {s : ℂ} : Mt t s ≠ 0 := by refine Mt_ne_zero_im t ?_ -- FAIL
-- 6. γ'' without the b² term
example (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) : deriv (deriv (gam t)) z = (-(β₁ t (vOf z) - β₁ t (wOf z)) / 4) * gam t z := (deriv2_gam t hx).2 -- FAIL
-- 7. reflected sum, first derivative without the G₁A₀ term
example {t : ℝ} {N : ℕ} {g s : ℂ → ℂ} {z₀ : ℂ} {σ c1 c2 κ G0 G1 G2 : ℝ} (hg : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g z) (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (hσ : σ ≤ (s z₀).re) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2) (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) (hG0 : ‖g z₀‖ ≤ G0) (hG1 : ‖deriv g z₀‖ ≤ G1) (hG2 : ‖deriv (deriv g) z₀‖ ≤ G2) : ‖deriv (fun z => g z * PN t N (s z)) z₀‖ ≤ G0 * (c1 * ∑' n, ‖term (logMul (pf t N)) σ n‖) := (reflect_bounds hg hs hσ hs1 hs1sq hs2 hG0 hG1 hG2).2.1 -- FAIL
-- 8. P_N coefficient beyond N claimed nonzero
example (t : ℝ) (N : ℕ) : pf t N (N + 1) = 1 := by refine (by simp [pf] : pf t N (N + 1) = 1) -- FAIL
-- passing controls
example (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) : deriv (sA t) z = I / 2 * (1 + t / 2 * α₁ (vOf z)) := (deriv_sA t hx).1
example (t : ℝ) (N : ℕ) (s : ℂ) : PN t N s = LSeries (pf t N) s := PN_eq_LSeries t N s
