import DbnConverse
-- Control for HeatFlowTailIntegral: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Perturb Set

-- 1. closed tail bound with u₈ = 1 (divergent)
example {N1 k : ℕ} (hk : k ≤ 2) (hN : Real.exp (k / 1) ≤ N1) : tailPart 1 N1 k ≤ (N1 : ℝ) ^ (-(1 - 1 : ℝ)) * tailPoly (1 - 1) k (Real.log N1) := by refine tailPart_le_closed ?_ hk hN -- FAIL
-- 2. closed tail bound for k = 3 (no polynomial given)
example {u8 : ℝ} {N1 : ℕ} (hu : 1 < u8) (hN : Real.exp (3 / u8) ≤ N1) : tailPart u8 N1 3 ≤ (N1 : ℝ) ^ (-(u8 - 1)) * tailPoly (u8 - 1) 3 (Real.log N1) := by refine tailPart_le_closed hu ?_ (by exact_mod_cast hN) -- FAIL
-- 3. closed tail bound without N₁ ≥ e^{k/u₈}
example {u8 : ℝ} {N1 k : ℕ} (hu : 1 < u8) (hk : k ≤ 2) : tailPart u8 N1 k ≤ (N1 : ℝ) ^ (-(u8 - 1)) * tailPoly (u8 - 1) k (Real.log N1) := by refine tailPart_le_closed hu hk ?_ -- FAIL
-- 4. p₁ with 1/b instead of 1/b²
example (b L : ℝ) : tailPoly b 1 L = L / b + 1 / b := rfl -- FAIL
-- 5. antitone from e^{k/a} with a = 0
example (k : ℕ) : AntitoneOn (fun y : ℝ => Real.log y ^ k * y ^ (-(0 : ℝ))) (Ici (Real.exp (k / 0))) := by refine logpow_rpow_antitoneOn ?_ k -- FAIL
-- 6. integral test without antitone
example {f : ℝ → ℝ} {N1 : ℕ} {I : ℝ} (h0 : ∀ y : ℝ, (N1 : ℝ) ≤ y → 0 ≤ f y) (hI : ∀ b : ℕ, N1 ≤ b → ∫ y in (N1 : ℝ)..(b : ℝ), f y ≤ I) : ∑' n : ℕ, (if N1 < n then f n else 0) ≤ I := by refine tail_le_of_antitone ?_ h0 hI -- FAIL
-- 7. integral test summing from n = N₁ (one term too many)
example {f : ℝ → ℝ} {N1 : ℕ} {I : ℝ} (hf : AntitoneOn f (Ici (N1 : ℝ))) (h0 : ∀ y : ℝ, (N1 : ℝ) ≤ y → 0 ≤ f y) (hI : ∀ b : ℕ, N1 ≤ b → ∫ y in (N1 : ℝ)..(b : ℝ), f y ≤ I) : ∑' n : ℕ, (if N1 ≤ n then f n else 0) ≤ I := tail_le_of_antitone hf h0 hI -- FAIL
-- 8. closed-form integral with the boundary terms swapped
example {p p' : ℝ → ℝ} {b N X : ℝ} {k : ℕ} (hN : 0 < N) (hNX : N ≤ X) (hp : ∀ L, HasDerivAt p (p' L) L) (hrel : ∀ L, b * p L - p' L = L ^ k) : ∫ y in N..X, Real.log y ^ k * y ^ (-(1 + b)) = X ^ (-b) * p (Real.log X) - N ^ (-b) * p (Real.log N) := integral_logpow_rpow hN hNX hp hrel -- FAIL
-- passing controls
example {u8 : ℝ} {N1 k : ℕ} (hu : 1 < u8) (hk : k ≤ 2) (hN : Real.exp (k / u8) ≤ N1) : tailPart u8 N1 k ≤ (N1 : ℝ) ^ (-(u8 - 1)) * tailPoly (u8 - 1) k (Real.log N1) := tailPart_le_closed hu hk hN
example (b L : ℝ) : tailPoly b 1 L = L / b + 1 / b ^ 2 := rfl
