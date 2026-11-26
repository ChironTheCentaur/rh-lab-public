import GraphClassics.Szele
import Mathlib.Tactic.Ring

/-!
# Erdős's Property B bound

A `k`-uniform hypergraph (`k ≥ 1`) with fewer than `2^(k-1)` edges is 2-colourable: some
colouring of the vertices leaves no edge monochromatic (Erdős 1963):
`GraphClassics.exists_two_coloring_of_card_lt_two_pow`.

## Proof

Among all `2^n` colourings, a fixed `k`-edge is monochromatic in exactly `2 · 2^(n-k)` of them
(all `true` or all `false` on the edge), so fewer than `2^(k-1) · 2 · 2^(n-k) = 2^n` colourings
have a monochromatic edge.
-/

open Finset

namespace GraphClassics

/-- **Property B (Erdős 1963).** A `k`-uniform family of fewer than `2^(k-1)` sets, `k ≥ 1`,
has a 2-colouring of the ground set with no monochromatic member. -/
theorem exists_two_coloring_of_card_lt_two_pow {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) {k : ℕ} (hk : 1 ≤ k) (hF : ∀ e ∈ F, #e = k) (hcard : #F < 2 ^ (k - 1)) :
    ∃ c : V → Bool, ∀ e ∈ F, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y := by
  classical
  -- colourings with `e` monochromatic
  let mono : Finset V → Finset (V → Bool) := fun e =>
    (univ.filter fun c : V → Bool => ∀ a ∈ e, c a = (fun _ => true) a) ∪
      (univ.filter fun c : V → Bool => ∀ a ∈ e, c a = (fun _ => false) a)
  have hmono : ∀ e ∈ F, #(mono e) * 2 ^ k ≤ 2 * 2 ^ Fintype.card V := by
    intro e he
    have h1 := Szele.card_filter_mul_two_pow e (fun _ => true)
    have h2 := Szele.card_filter_mul_two_pow e (fun _ => false)
    rw [hF e he] at h1 h2
    calc #(mono e) * 2 ^ k ≤ (#(univ.filter fun c : V → Bool => ∀ a ∈ e, c a = true) +
          #(univ.filter fun c : V → Bool => ∀ a ∈ e, c a = false)) * 2 ^ k :=
          Nat.mul_le_mul_right _ (card_union_le _ _)
      _ = 2 * 2 ^ Fintype.card V := by rw [add_mul, h1, h2]; ring
  by_contra hno
  push Not at hno
  -- every colouring lies in some `mono e`
  have hcover : (univ : Finset (V → Bool)) ⊆ F.biUnion mono := by
    intro c _
    obtain ⟨e, he, hc⟩ := hno c
    rw [mem_biUnion]
    refine ⟨e, he, ?_⟩
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.1 (by rw [hF e he]; omega)
    cases hcx : c x
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun a ha => by
        rw [hc a ha x hx, hcx]⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun a ha => by
        rw [hc a ha x hx, hcx]⟩)
  have hle := card_le_card hcover
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at hle
  have hsum : #(F.biUnion mono) * 2 ^ k ≤ #F * (2 * 2 ^ Fintype.card V) := by
    calc #(F.biUnion mono) * 2 ^ k ≤ (∑ e ∈ F, #(mono e)) * 2 ^ k :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ e ∈ F, #(mono e) * 2 ^ k := sum_mul _ _ _
      _ ≤ ∑ _e ∈ F, 2 * 2 ^ Fintype.card V := sum_le_sum hmono
      _ = #F * (2 * 2 ^ Fintype.card V) := by rw [sum_const]; rfl
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have : 2 ^ Fintype.card V * 2 ^ k ≤ #F * (2 * 2 ^ Fintype.card V) :=
    (Nat.mul_le_mul_right _ hle).trans hsum
  rw [hk2] at this
  have hpos : 0 < 2 * 2 ^ Fintype.card V := Nat.mul_pos two_pos (Nat.two_pow_pos _)
  have : 2 ^ (k - 1) * (2 * 2 ^ Fintype.card V) ≤ #F * (2 * 2 ^ Fintype.card V) := by
    calc 2 ^ (k - 1) * (2 * 2 ^ Fintype.card V) = 2 ^ Fintype.card V * (2 * 2 ^ (k - 1)) := by ring
      _ ≤ _ := this
  exact absurd (Nat.le_of_mul_le_mul_right this hpos) (by omega)

end GraphClassics
