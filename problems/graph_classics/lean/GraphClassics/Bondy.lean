import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.ZMod.Basic

/-!
# Bondy's theorem on distinct traces

If at most `n` distinct subsets of an `n`-element set `X` are given, some element `x ∈ X` can be
deleted from all of them and they stay distinct (Bondy 1972): `exists_erase_injOn_of_card_le`.

## Proof

Suppose every `x` fails, witnessed by `A ≠ B` with `A \ {x} = B \ {x}`; then `χ_A - χ_B = e_x`
over `ZMod 2`. Fix `A₀ ∈ F`. Every `e_x` is a difference of two vectors `χ_A - χ_{A₀}`, so the
`n` independent unit vectors lie in the span of the at most `n - 1` nonzero vectors
`χ_A - χ_{A₀}`, which is impossible. (This replaces Bondy's graph argument by linear algebra.)
-/

open Finset

/-- **Bondy**: at most `n` distinct subsets of an `n`-set have an element whose deletion keeps them
distinct. -/
theorem exists_erase_injOn_of_card_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (F : Finset (Finset α)) (hF : #F ≤ Fintype.card α) :
    ∃ x, Set.InjOn (fun A : Finset α => A.erase x) F := by
  by_contra hno
  have hall : ∀ x, ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A.erase x = B.erase x := by
    intro x
    by_contra h
    push Not at h
    exact hno ⟨x, fun A hA B hB hAB => by
      by_contra hne
      exact h A hA B hB hne hAB⟩
  choose A hA B hB hne heq using hall
  obtain ⟨A0, hA0⟩ : F.Nonempty := ⟨_, hA (Classical.arbitrary α)⟩
  let χ : Finset α → α → ZMod 2 := fun S a => if a ∈ S then 1 else 0
  have hkey : ∀ x, χ (A x) - χ (B x) = Pi.single x 1 := by
    intro x
    have hmem : ∀ a, a ≠ x → (a ∈ A x ↔ a ∈ B x) := fun a hax => by
      have := congrArg (a ∈ ·) (heq x)
      simpa [mem_erase, hax] using this
    have hx : ¬ (x ∈ A x ↔ x ∈ B x) := fun hiff => hne x (by
      ext a
      by_cases hax : a = x
      · subst hax; exact hiff
      · exact hmem a hax)
    funext a
    by_cases hax : a = x
    · subst hax
      simp only [χ, Pi.sub_apply, Pi.single_eq_same]
      by_cases h1 : a ∈ A a <;> by_cases h2 : a ∈ B a <;> simp_all
    · simp only [χ, Pi.sub_apply, Pi.single_eq_of_ne hax, (hmem a hax)]
      simp
  let s : Finset (α → ZMod 2) := F.image fun S => χ S - χ A0
  have h0 : (0 : α → ZMod 2) ∈ s := mem_image.2 ⟨A0, hA0, sub_self _⟩
  let w := s.erase 0
  have hspan : ∀ S ∈ F, χ S - χ A0 ∈ Submodule.span (ZMod 2) (w : Set (α → ZMod 2)) := by
    intro S hS
    by_cases hz : χ S - χ A0 = 0
    · rw [hz]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (mem_coe.2 (mem_erase.2 ⟨hz, mem_image.2 ⟨S, hS, rfl⟩⟩))
  have hrange : Set.range (fun x : α => (Pi.single x (1 : ZMod 2) : α → ZMod 2)) ≤
      Submodule.span (ZMod 2) (w : Set (α → ZMod 2)) := by
    rintro _ ⟨x, rfl⟩
    show Pi.single x (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (w : Set (α → ZMod 2))
    rw [← hkey x, show χ (A x) - χ (B x) = (χ (A x) - χ A0) - (χ (B x) - χ A0) by abel]
    exact Submodule.sub_mem _ (hspan _ (hA x)) (hspan _ (hB x))
  have hle := linearIndependent_le_span_aux' _ (Pi.linearIndependent_single_one α (ZMod 2))
    (w : Set (α → ZMod 2)) hrange
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
  rw [card_erase_of_mem h0] at hle
  have : #s ≤ #F := card_image_le
  have : 1 ≤ #F := card_pos.2 ⟨A0, hA0⟩
  omega
