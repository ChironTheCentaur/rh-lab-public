import LeanClassics.Hecke.InfTypeFE
-- Control for HeckeInfTypeFE: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_hecke_inftype_fe.sh); the positive controls after it MUST NOT.
open HeckeInfType OAI.SevenEighths.HeckeFamily

-- 1. functional equation with a sign (a root number -1 claimed)
example {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (s : ℂ) : (pairL w σ l hl).Λ (1 + l - s) = -(pairL w σ l hl).symm.Λ s := pairL_functional_equation w σ l hl s
-- 2. functional equation with the wrong weight (k = ℓ instead of 1 + ℓ)
example {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (s : ℂ) : (pairL w σ l hl).Λ (l - s) = (pairL w σ l hl).symm.Λ s := pairL_functional_equation w σ l hl s
-- 3. dual series claimed on Re s > ℓ (outside its proved range)
example {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) {s : ℂ} (hs : (l : ℝ) < s.re) : HasSum (fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (w q.1.1 * (gridCellPair N σ l hl q.1).ε * dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2) / ((cellQHat N (Real.sqrt 3 * N) q.2 : ℝ) : ℂ) ^ s) ((pairL w σ l hl).symm.Λ s) := hasSum_pairL_symm_Λ w σ l hl hs
-- 4. strip bound claimed for an arbitrary weak FE-pair (no strong hypothesis)
example (P : WeakFEPair ℂ) (a b : ℝ) : ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ s‖ ≤ C := IsStrongFEPair.norm_Λ_le P a b
-- 5. dual lattice sum claimed convergent at r > 1/2 + ℓ/2
example (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {r : ℝ} (hr : 1 / 2 + (l : ℝ) / 2 < r) : Summable fun mn : ℤ × ℤ => ‖cellZeta lam mu mn‖ ^ l / cellQHat lam mu mn ^ r := summable_dual_rpow lam mu hlam hmu l hr
-- 6. ε of the pair claimed to be -1
example {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) : (pairL w σ l hl).ε = -1 := pairL_ε w σ l hl

-- Positive controls (retyped true statements; MUST be accepted)
example {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (s : ℂ) : (pairL w σ l hl).Λ (1 + l - s) = (pairL w σ l hl).symm.Λ s := pairL_functional_equation w σ l hl s
example {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) {s : ℂ} (hs : 1 + (l : ℝ) < s.re) : HasSum (fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (w q.1.1 * (gridCellPair N σ l hl q.1).ε * dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2) / ((cellQHat N (Real.sqrt 3 * N) q.2 : ℝ) : ℂ) ^ s) ((pairL w σ l hl).symm.Λ s) := hasSum_pairL_symm_Λ w σ l hl hs
example (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {r : ℝ} (hr : 1 + (l : ℝ) / 2 < r) : Summable fun mn : ℤ × ℤ => ‖cellZeta lam mu mn‖ ^ l / cellQHat lam mu mn ^ r := summable_dual_rpow lam mu hlam hmu l hr
example {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) : (pairL w σ l hl).ε = 1 := pairL_ε w σ l hl
