import LeanClassics.AtlasFranel
import LeanClassics.AtlasZeroFree
-- Control for AtlasFranel / AtlasZeroFree: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_atlas_bridge.sh); the positive controls after it MUST NOT.
open LeanClassics.AtlasFranel LeanClassics.AtlasZeroFree

-- 1. Franel with exponent -1/2 + ε (a weaker right side is not what was proved, and not equivalent by this proof)
example : RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => atlasSum N) =O[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ (-2 + ε)) := franel_landau
-- 2. the bridge off by the k = 0 term
example (N : ℕ) : atlasSum N = LeanClassics.Farey.D2 N + 1 := atlasSum_eq_D2 N
-- 3. atlas' Farey set without 0
example (N : ℕ) (hN : 1 ≤ N) : (Farey.fareyFinset N).card = LeanClassics.Farey.Φ N := card_fareyFinset hN
-- 4. zero-free region at the fixed constant c = 1
example : ∀ s : ℂ, s ≠ 1 → 1 - 1 / Real.log (2 + |s.im|) < s.re → riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_classical_zero_free_region
-- 5. zero-free region with the s ≠ 1 hypothesis dropped (not the statement proved)
example : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 - c / Real.log (2 + |s.im|) < s.re → riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_classical_zero_free_region

-- Positive controls: the true statements, retyped, are accepted.
example (N : ℕ) : atlasSum N = LeanClassics.Farey.D2 N := atlasSum_eq_D2 N
example (N : ℕ) (hN : 1 ≤ N) : (Farey.fareyFinset N).card = LeanClassics.Farey.Φ N + 1 := card_fareyFinset hN
example : ∃ c : ℝ, 0 < c ∧
    ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (2 + |s.im|) < s.re → riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_classical_zero_free_region
