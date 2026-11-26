import LeanClassics.IdonealL1PartBSquare
-- Control for IdonealL1PartBSquare: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_l1_partb_square.sh); the positive controls after it MUST NOT. Each is a near miss restated
-- with the same proof term.
open LeanClassics.IdonealL1 Zeta23 Zeta23.ThmE Zeta23.XiPrime.ZeroFree

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ}
  (hΛs : completedLSym χ s ≠ 0) (hs : s.re ≠ 1 / 2) {R : ℝ} (hR : ‖s‖ + 2 ≤ R)
  (hL : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 → DirichletCharacter.LFunction χ p ≠ 0)

-- 1. + Λ′/Λ(s) instead of − Λ′/Λ(s)
example : ∃ Z : Finset ℂ, ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
    RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc R) (wc R)
      = (∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * wt s ρ) + logDeriv (completedLSym χ) s
        + logDeriv (completedLSym χ) (reflect s) := square_identity_chi hq hprim hΛs hs hR hL
-- 2. the closed window |Im ρ| ≤ R
example : ∃ Z : Finset ℂ, ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R ≤ ρ.im ∧ ρ.im ≤ R}) ∧
    RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc R) (wc R)
      = (∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * wt s ρ) - logDeriv (completedLSym χ) s
        + logDeriv (completedLSym χ) (reflect s) := square_identity_chi hq hprim hΛs hs hR hL
-- 3. the second pole at 1 − s instead of 1 − s̄
example : ∃ Z : Finset ℂ, ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
    RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc R) (wc R)
      = (∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * wt s ρ) - logDeriv (completedLSym χ) s
        + logDeriv (completedLSym χ) (1 - s) := square_identity_chi hq hprim hΛs hs hR hL
-- 4. L ≠ 0 assumed only on 1 ≤ Re ≤ 2 of the horizontals
example (hL1 : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 ≤ p.re → p.re ≤ 2 → DirichletCharacter.LFunction χ p ≠ 0) :
    ∃ Z : Finset ℂ, ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
    RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc R) (wc R)
      = (∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * wt s ρ) - logDeriv (completedLSym χ) s
        + logDeriv (completedLSym χ) (reflect s) := square_identity_chi hq hprim hΛs hs hR hL1

-- Positive controls
example : ∃ Z : Finset ℂ, ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
    RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc R) (wc R)
      = (∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * wt s ρ) - logDeriv (completedLSym χ) s
        + logDeriv (completedLSym χ) (reflect s) := square_identity_chi hq hprim hΛs hs hR hL
example : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → completedLSym χ p ≠ 0 :=
  completedLSym_ne_zero_on_horizontals hq hprim hL
