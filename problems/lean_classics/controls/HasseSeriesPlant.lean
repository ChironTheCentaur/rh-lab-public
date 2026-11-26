import LeanClassics.HasseSeries
-- Control for HasseSeries.lean: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_hasse_series.sh); the positive controls after it MUST NOT.
open Filter Topology LeanClassics.HasseSeries

-- 1. (s + 1) ζ(s) in place of (s - 1) ζ(s)
example {s : ℂ} (hs : 1 < s.re) : Tendsto (fun N => hasseSum N s) atTop (𝓝 ((s + 1) * riemannZeta s)) := hasse_tendsto hs
-- 2. unconditional theorem on the wider half-plane 0 < Re s
example {s : ℂ} (hs : 0 < s.re) : Tendsto (fun N => hasseSum N s) atTop (𝓝 ((s - 1) * riemannZeta s)) := hasse_tendsto hs
-- 3. global form without the global-convergence hypothesis
example {s : ℂ} (hs : s ≠ 1) : Tendsto (fun N => hasseSum N s) atTop (𝓝 ((s - 1) * riemannZeta s)) := hasse_tendsto_of_globalConvergence (by assumption) hs
-- 4. value 0 at s = 1 in place of the residue 1
example (H : HasseGlobalConvergence) : Tendsto (fun N => hasseSum N 1) atTop (𝓝 (0 : ℂ)) := hasse_tendsto_one_of_globalConvergence H

-- Positive controls: the true statements, retyped
example {s : ℂ} (hs : 1 < s.re) : Tendsto (fun N => hasseSum N s) atTop (𝓝 ((s - 1) * riemannZeta s)) := hasse_tendsto hs
example {s : ℂ} (hs : 1 < s.re) : Tendsto (fun N => 1 / (s - 1) * hasseSum N s) atTop (𝓝 (riemannZeta s)) := riemannZeta_eq_hasse hs
example (H : HasseGlobalConvergence) {s : ℂ} (hs : s ≠ 1) : Tendsto (fun N => hasseSum N s) atTop (𝓝 ((s - 1) * riemannZeta s)) := hasse_tendsto_of_globalConvergence H hs
example (H : HasseGlobalConvergence) : Tendsto (fun N => hasseSum N 1) atTop (𝓝 (1 : ℂ)) := hasse_tendsto_one_of_globalConvergence H
example (H : HasseGlobalConvergence) {s : ℂ} (hs : s ≠ 1) : Tendsto (fun N => 1 / (s - 1) * hasseSum N s) atTop (𝓝 (riemannZeta s)) := riemannZeta_eq_hasse_of_globalConvergence H hs
example (n : ℕ) (s : ℂ) : hasseTerm n s = 1 / ((n : ℂ) + 1) * ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((k : ℂ) + 1) ^ (1 - s) := rfl
example : HasseGlobalConvergence = ∃ F : ℂ → ℂ, TendstoLocallyUniformly (fun N s => hasseSum N s) F atTop := rfl
