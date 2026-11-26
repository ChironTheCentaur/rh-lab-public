import Zeta23.Unconditional
import Zeta23.FinalMult
import Zeta23.Main

/-!
# Levinson's one third and Conrey's two fifths, from zeta23's two thirds

The zeta23 library (anthropics/zeta-23-lean) proves, for every `ε > 0` and all large `T`,
`N₀*(0,T) ≥ (2/3 − ε) N(0,T)` (`Zeta23.thmA₀_cumulative`) and `N₀ˢ(0,T) ≥ (2/3 − ε) N(0,T)`
(`Zeta23.thmB₀_mult_cumulative`), where `N(0,T)` counts the nontrivial zeros with `0 < Im ρ ≤ T`
with multiplicity, `N₀*` counts the DISTINCT ones on the line `Re ρ = 1/2`, and `N₀ˢ` the distinct
ones on the line that are SIMPLE (`analyticOrderAt riemannZeta ρ = 1`).

Taking `ε = 1/6` (any `0 < ε < 4/15` would do) gives the proportions in

* Levinson, "More than one third of zeros of Riemann's zeta-function are on σ = 1/2", Advances in
  Math. 13 (1974), 383-436 (title, journal and `N₀(T) > N(T)/3` as read on the paper's first page):
  `levinson_more_than_one_third`, some `κ > 1/3` with `N₀*(0,T) ≥ κ N(0,T)` for all large `T`;
* Conrey, "More than two-fifths of the zeros of the Riemann zeta-function are on the critical line",
  J. Reine Angew. Math. 399 (1989), 1-26 (as listed in Conrey's own publication list):
  `conrey_more_than_two_fifths`, the same with `κ > 2/5`.

The same proportions for zeros that are on the line AND simple (`more_than_one_third_simple`,
`more_than_two_fifths_simple`) come from zeta23's simple-zero theorem; they are not attributed to
Levinson or Conrey here (their simple-zero statements were not checked).

Nothing here reproduces Levinson's or Conrey's methods or their numerical constants: these are
corollaries of zeta23's stronger theorem. Counting distinct zeros on the line against all zeros
with multiplicity is the stronger form of each statement.
-/

open Zeta23

namespace LeanClassics.Levinson

/-- From zeta23's `2/3 − ε` with `ε = 1/6`: a proportion `κ = 1/2` beats any `c < 1/2`. -/
private lemma of_two_thirds {f : ℝ → ℕ} {c : ℝ} (hc : c < 1 / 2)
    (h : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 / 3 - ε) * (Ncount 0 T : ℝ) ≤ f T) :
    ∃ κ : ℝ, c < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ f T := by
  obtain ⟨T₀, hT₀⟩ := h (1 / 6) (by norm_num)
  refine ⟨1 / 2, hc, T₀, fun T hT => ?_⟩
  have := hT₀ T hT
  have e : (2 / 3 - 1 / 6 : ℝ) = 1 / 2 := by norm_num
  rwa [e] at this

/-- **More than one third of the zeros are on the critical line** (the proportion in Levinson's
1974 title): some `κ > 1/3` has `N₀*(0,T) ≥ κ N(0,T)` for all large `T`. -/
theorem levinson_more_than_one_third :
    ∃ κ : ℝ, 1 / 3 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ N0star 0 T :=
  of_two_thirds (by norm_num) thmA₀_cumulative

/-- **More than two fifths of the zeros are on the critical line** (the proportion in Conrey's 1989
title): some `κ > 2/5` has `N₀*(0,T) ≥ κ N(0,T)` for all large `T`. -/
theorem conrey_more_than_two_fifths :
    ∃ κ : ℝ, 2 / 5 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ N0star 0 T :=
  of_two_thirds (by norm_num) thmA₀_cumulative

/-- **More than two fifths of the zeros are simple and on the critical line**: some `κ > 2/5` has
`N₀ˢ(0,T) ≥ κ N(0,T)` for all large `T`. -/
theorem more_than_two_fifths_simple :
    ∃ κ : ℝ, 2 / 5 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ N0simple 0 T :=
  of_two_thirds (by norm_num) thmB₀_mult_cumulative

/-- **More than one third of the zeros are simple and on the critical line.** -/
theorem more_than_one_third_simple :
    ∃ κ : ℝ, 1 / 3 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ N0simple 0 T :=
  of_two_thirds (by norm_num) thmB₀_mult_cumulative

end LeanClassics.Levinson
