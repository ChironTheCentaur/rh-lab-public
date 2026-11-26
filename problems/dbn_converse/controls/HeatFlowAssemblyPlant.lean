import DbnConverse
-- Control for HeatFlowAssembly: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb Complex Filter Topology

-- 1. T = F − ζ(s_B) claimed WITHOUT the error term E
example (t : ℝ) (N : ℕ) : Tq t = fun z => (PN t N (sB t z) - riemannZeta (sB t z)) + gam t z * PN t N (sA t z) := Tq_eq t N -- FAIL
-- 2. B_t nonvanishing below the band (Im z = 0)
example (t : ℝ) : Bt t 0 ≠ 0 := by refine Bt_ne_zero t ?_; norm_num -- FAIL
-- 3. the disk reaches below Im z₀ − 1/20
example {z₀ z : ℂ} (hz : z ∈ Metric.closedBall z₀ (1 / 20)) : z₀.im - 1 / 40 ≤ z.im := mem_ball_im hz -- FAIL
-- 4. the centre x + ip with x = 0 admitted
example : 1 / 20 < (⟨0, DbnConverse.HeatFlow.Certificate.p⟩ : ℂ).re := (centre_ok (x := 0) (by norm_num)).2 -- FAIL
-- 5. ApproxDisk with 10⁻⁷ at the centre (stronger than HB's 10⁻⁶)
example {X t x : ℝ} (h : ApproxDisk X) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 5)) (hx : X ≤ x) : ‖Eerr t (Nz t x) ⟨x, DbnConverse.HeatFlow.Certificate.p⟩‖ ≤ 1 / 10 ^ 7 := (approxDisk_at h ht hx).1 -- FAIL
-- 6. second derivative of a sum with the h term dropped
example {f g h : ℂ → ℂ} {z₀ : ℂ} (hf : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f z) (hg : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g z) (hh : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ h z) : deriv (deriv fun z => f z + g z + h z) z₀ = deriv (deriv f) z₀ + deriv (deriv g) z₀ := (deriv_add3 hf hg hh).2 -- FAIL
-- 7. ζ nonvanishing at Re s = 1/2 claimed from the helper
example : riemannZeta (1 / 2) ≠ 0 := by refine zeta_ne_of_re ?_; norm_num -- FAIL
-- 8. P_N differentiable claimed equal to ζ
example (t : ℝ) (N : ℕ) : PN t N = riemannZeta := by funext w; simp [PN] -- FAIL
-- passing controls
example (t : ℝ) (N : ℕ) : Tq t = fun z => (PN t N (sB t z) - riemannZeta (sB t z)) + gam t z * PN t N (sA t z) + Eerr t N z := Tq_eq t N
example {x : ℝ} (hx : 1 / 20 < x) : 1 / 20 < (⟨x, DbnConverse.HeatFlow.Certificate.p⟩ : ℂ).re := (centre_ok hx).2
