import GraphClassics.MatchingRamsey
import Mathlib.Data.Nat.Find

/-!
# The Ramsey number of a matching and a clique

For `n ≥ 1` and `m ≥ 2`, `R(n K₂, K_m) = 2n + m - 2`: every red/blue colouring of the edges of `K_N`
with `N ≥ 2n + m - 2` has `n` pairwise disjoint red edges or a blue `K_m`, and `K_(2n + m - 3)` has
a colouring with neither. The attribution of this value was not checked.

Red edges are a graph `G` and blue edges its complement, so a blue `K_m` is an independent set of
size `m` in `G`. `HasMatching` and `red` are from `GraphClassics.MatchingRamsey`.

* `GraphClassics.MatchingCliqueRamsey.upper_bound`
* `GraphClassics.MatchingCliqueRamsey.lower_bound`
* `GraphClassics.MatchingCliqueRamsey.ramsey`: both together.

## Proof

Take a largest matching, of `j ≤ n - 1` edges. The `N - 2j ≥ m` vertices it misses are pairwise
non-adjacent, since an edge between two of them would extend it. For the lower bound, colour red
the edges inside a set of `2n - 1` vertices: red matchings stay inside it, and an independent set
has at most one vertex there and at most `m - 2` outside.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.MatchingCliqueRamsey

open Finset SimpleGraph GraphClassics.MatchingRamsey

variable {V : Type*}

/-- An independent set of size `m` in `G`, i.e. a blue `K_m`. -/
def HasIndep (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ s : Finset V, #s = m ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y

/-- **Upper bound for the Ramsey number of a matching and a clique**: a graph on at least
`2n + m - 2` vertices (`n ≥ 1`) has `n` disjoint edges or an independent set of size `m`. -/
theorem upper_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n m : ℕ} (hn : 1 ≤ n)
    (hV : 2 * n + m - 2 ≤ Fintype.card V) : HasMatching G n ∨ HasIndep G m := by
  classical
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.findGreatest (HasMatching G) n := ⟨_, rfl⟩
  have hj : HasMatching G j :=
    hjdef ▸ Nat.findGreatest_spec (Nat.zero_le n) (hasMatchingIn_zero G ∅).hasMatching
  have hjn : j ≤ n := hjdef ▸ Nat.findGreatest_le n
  by_cases hjn' : j = n
  · exact Or.inl (hjn' ▸ hj)
  have hnot : ¬ HasMatching G (j + 1) :=
    Nat.findGreatest_is_greatest (P := HasMatching G) (by rw [← hjdef]; omega) (by omega)
  right
  obtain ⟨f, g, hi, ha⟩ := hj
  obtain ⟨T, hTdef⟩ : ∃ T, T = univ.image (Sum.elim f g) := ⟨_, rfl⟩
  have hT : #T = 2 * j := by
    rw [hTdef, card_image_of_injective _ hi, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
  have hmemT : ∀ a, Sum.elim f g a ∈ T := fun a => hTdef ▸ mem_image_of_mem _ (mem_univ a)
  have hTm : HasMatchingIn G T j :=
    ⟨f, g, hi, ha, fun i => ⟨hmemT (Sum.inl i), hmemT (Sum.inr i)⟩⟩
  have hTc : m ≤ #Tᶜ := by rw [card_compl]; omega
  obtain ⟨s, hs, hsm⟩ := exists_subset_card_eq hTc
  refine ⟨s, hsm, fun x hx y hy hxy hadj => hnot ?_⟩
  exact (hTm.cons hadj (mem_compl.mp (hs hx)) (mem_compl.mp (hs hy)) (mem_univ _) (mem_univ _)
    (subset_univ _)).hasMatching

/-- In `red a b` an independent set has at most one vertex in the left part. -/
lemma card_le_of_indep (a b : ℕ) (s : Finset (Fin a ⊕ Fin b))
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ (red a b).Adj x y) : #s ≤ b + 1 := by
  rw [← card_filter_add_card_filter_not (fun x : Fin a ⊕ Fin b => x.isLeft = true)]
  have h1 : #(s.filter fun x => x.isLeft = true) ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    rw [mem_filter] at hx hy
    by_contra hxy
    exact hs x hx.1 y hy.1 hxy ⟨hxy, hx.2, hy.2⟩
  have h2 : #(s.filter fun x => ¬ x.isLeft = true) ≤ b := by
    calc #(s.filter fun x => ¬ x.isLeft = true)
        ≤ #(univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b)) := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx
          rcases x with x | x
          · simp at hx
          · exact mem_image_of_mem _ (mem_univ x)
      _ = b := by rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  omega

/-- **Lower bound for the Ramsey number of a matching and a clique**: for `n ≥ 1`, `m ≥ 2`, the
graph `red (2n - 1) (m - 2)` on `2n + m - 3` vertices has no `n` disjoint edges and no independent
set of size `m`. -/
theorem lower_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    ¬ HasMatching (red (2 * n - 1) (m - 2)) n ∧ ¬ HasIndep (red (2 * n - 1) (m - 2)) m := by
  refine ⟨?_, ?_⟩
  · have := (MatchingRamsey.lower_bound (n := n) (m := m - 1) hn (by omega)).1
    rwa [show m - 1 - 1 = m - 2 by omega] at this
  · rintro ⟨s, hsm, hs⟩
    have := card_le_of_indep _ _ s hs
    omega

/-- **The Ramsey number of a matching and a clique**: for `n ≥ 1` and `m ≥ 2`,
`R(n K₂, K_m) = 2n + m - 2`. -/
theorem ramsey {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      2 * n + m - 2 ≤ Fintype.card W → HasMatching G n ∨ HasIndep G m) ∧
    Fintype.card (Fin (2 * n - 1) ⊕ Fin (m - 2)) = 2 * n + m - 3 ∧
      ¬ HasMatching (red (2 * n - 1) (m - 2)) n ∧ ¬ HasIndep (red (2 * n - 1) (m - 2)) m := by
  refine ⟨fun W _ _ G hW => upper_bound G hn hW, ?_, lower_bound hn hm⟩
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

end GraphClassics.MatchingCliqueRamsey
