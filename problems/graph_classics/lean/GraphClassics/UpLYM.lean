import Mathlib.Combinatorics.SetFamily.LYM

/-!
# The upward local LYM inequality

For a family `𝒜` of `r`-subsets of an `n`-element type, the upper shadow `∂⁺ 𝒜` (the
`(r + 1)`-sets containing a member of `𝒜`) takes up at least as large a share of the
`(r + 1)`-sets as `𝒜` does of the `r`-sets: `#𝒜 (n - r) ≤ #(∂⁺ 𝒜) (r + 1)`
(`GraphClassics.UpLYM.card_mul_le_card_upShadow_mul`) and, for `r < n`,
`#𝒜 / C(n, r) ≤ #(∂⁺ 𝒜) / C(n, r + 1)` (`GraphClassics.UpLYM.card_div_choose_le_card_upShadow_div`).
Mathlib's `Combinatorics/SetFamily/LYM.lean` proves the downward inequality and lists "Prove upward
local LYM." under TODO.

## Proof

Complementation sends `𝒜` to a family of `(n - r)`-sets whose shadow is the complement family of
`∂⁺ 𝒜` (Mathlib's `shadow_compls`); apply the downward inequality to it.
-/

open Finset
open scoped FinsetFamily

namespace GraphClassics.UpLYM

variable {α : Type*} [DecidableEq α] [Fintype α] {𝒜 : Finset (Finset α)} {r : ℕ}

/-- **Upward local LYM, with cancelled denominators.** -/
theorem card_mul_le_card_upShadow_mul (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    #𝒜 * (Fintype.card α - r) ≤ #(∂⁺ 𝒜) * (r + 1) := by
  rcases le_or_gt r (Fintype.card α) with hr | hr
  · have := local_lubell_yamamoto_meshalkin_inequality_mul h𝒜.compls
    rwa [card_compls, shadow_compls, card_compls, Nat.sub_sub_self hr] at this
  · rw [Nat.sub_eq_zero_of_le hr.le, mul_zero]
    exact Nat.zero_le _

/-- **Upward local LYM.** For `r < n`, `#𝒜 / C(n, r) ≤ #(∂⁺ 𝒜) / C(n, r + 1)`. -/
theorem card_div_choose_le_card_upShadow_div {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (hr : r < Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    (#𝒜 : 𝕜) / (Fintype.card α).choose r ≤ #(∂⁺ 𝒜) / (Fintype.card α).choose (r + 1) := by
  have := local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := 𝕜) (by omega) h𝒜.compls
  rwa [card_compls, shadow_compls, card_compls, Nat.choose_symm hr.le,
    show Fintype.card α - r - 1 = Fintype.card α - (r + 1) by omega,
    Nat.choose_symm (by omega : r + 1 ≤ Fintype.card α)] at this

end GraphClassics.UpLYM
