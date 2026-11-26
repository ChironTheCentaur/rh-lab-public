import DbnConverse
-- Control for HeatFlowPerturbDelta: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Perturb Complex Filter Topology LSeries

-- 1. A_le without the heat-gain condition
example {t tp u u8 σ : ℝ} {N N1 : ℕ} (k : ℕ) (ht : 0 ≤ t) (htp : t ≤ tp) (hu : u ≤ σ) (hu8 : u8 ≤ σ) (h1 : 1 < u8) (hN : N1 ≤ N) : ∑' n, ‖term (logMul^[k] (pc t N)) σ n‖ ≤ finPart tp u N1 k + tailPart u8 N1 k := by refine A_le k ht htp hu hu8 h1 hN ?_ -- FAIL
-- 2. A_le with t⁺ < t allowed
example {t tp u u8 σ : ℝ} {N N1 : ℕ} (k : ℕ) (ht : 0 ≤ t) (hu : u ≤ σ) (hu8 : u8 ≤ σ) (h1 : 1 < u8) (hN : N1 ≤ N) (hg : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ σ - u8) : ∑' n, ‖term (logMul^[k] (pc t N)) σ n‖ ≤ finPart tp u N1 k + tailPart u8 N1 k := by refine A_le k ht ?_ hu hu8 h1 hN hg -- FAIL
-- 3. A_le with the tail dropped
example {t tp u u8 σ : ℝ} {N N1 : ℕ} (k : ℕ) (ht : 0 ≤ t) (htp : t ≤ tp) (hu : u ≤ σ) (hu8 : u8 ≤ σ) (h1 : 1 < u8) (hN : N1 ≤ N) (hg : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ σ - u8) : ∑' n, ‖term (logMul^[k] (pc t N)) σ n‖ ≤ finPart tp u N1 k := A_le k ht htp hu hu8 h1 hN hg -- FAIL
-- 4. A_le with u₈ = 1 (tail diverges)
example {t tp u σ : ℝ} {N N1 : ℕ} (k : ℕ) (ht : 0 ≤ t) (htp : t ≤ tp) (hu : u ≤ σ) (hu8 : 1 ≤ σ) (hN : N1 ≤ N) (hg : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ σ - 1) : ∑' n, ‖term (logMul^[k] (pc t N)) σ n‖ ≤ finPart tp u N1 k + tailPart 1 N1 k := by refine A_le k ht htp hu hu8 ?_ hN hg -- FAIL
-- 5. cutoff below N₁ allowed
example {t tp u u8 σ : ℝ} {N N1 : ℕ} (k : ℕ) (ht : 0 ≤ t) (htp : t ≤ tp) (hu : u ≤ σ) (hu8 : u8 ≤ σ) (h1 : 1 < u8) (hg : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ σ - u8) : ∑' n, ‖term (logMul^[k] (pc t N)) σ n‖ ≤ finPart tp u N1 k + tailPart u8 N1 k := by refine A_le k ht htp hu hu8 h1 ?_ hg -- FAIL
-- 6. norm_term_iter with (log n)^(k+1)
example (c : ℕ → ℂ) (σ : ℝ) (k : ℕ) {n : ℕ} (hn : n ≠ 0) : ‖term (logMul^[k] c) σ n‖ = ‖c n‖ * Real.log n ^ (k + 1) * (n : ℝ) ^ (-σ) := norm_term_iter c σ k hn -- FAIL
-- 7. h_n ≥ 1 for negative t
example (n : ℕ) : 1 ≤ hw (-1) n := by refine one_le_hw ?_ n -- FAIL
-- 8. perturb_delta second derivative without the κ term
example {t tp u u8 : ℝ} {N N1 : ℕ} {s : ℂ → ℂ} {z₀ : ℂ} {c1 c2 κ : ℝ} (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (ht : 0 ≤ t) (htp : t ≤ tp) (hu : u ≤ (s z₀).re) (hu8 : u8 ≤ (s z₀).re) (h1 : 1 < u8) (hN : N1 ≤ N) (hg : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ (s z₀).re - u8) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2) (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) : ‖deriv (deriv fun z => PN t N (s z) - riemannZeta (s z)) z₀‖ ≤ c2 * (finPart tp u N1 2 + tailPart u8 N1 2) := (perturb_delta hs ht htp hu hu8 h1 hN hg hs1 hs1sq hs2).2.2 -- FAIL
-- passing controls
example {t tp u u8 σ : ℝ} {N N1 : ℕ} (k : ℕ) (ht : 0 ≤ t) (htp : t ≤ tp) (hu : u ≤ σ) (hu8 : u8 ≤ σ) (h1 : 1 < u8) (hN : N1 ≤ N) (hg : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ σ - u8) : ∑' n, ‖term (logMul^[k] (pc t N)) σ n‖ ≤ finPart tp u N1 k + tailPart u8 N1 k := A_le k ht htp hu hu8 h1 hN hg
example (n : ℕ) : 1 ≤ hw 0 n := one_le_hw le_rfl n
