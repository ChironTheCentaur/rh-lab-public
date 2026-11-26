import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# The Sauer–Spencer packing theorem

Two graphs `G` and `H` on the same `n` vertices pack when some permutation `σ` of the vertices maps
no edge of `G` onto an edge of `H`. If every degree in `G` is at most `dG`, every degree in `H` is
at most `dH`, and `2 dG dH < n`, then `G` and `H` pack (Sauer and Spencer; statement as quoted in
"Packing graphs of bounded codegree", arXiv:1605.05599, read 2026-10-14, which notes that the
condition is sharp when one graph is a perfect matching).

* `GraphClassics.SauerSpencer.exists_pack`: the theorem.
* `GraphClassics.SauerSpencer.top_two_control`: `K₂` does not pack with itself, although
  `dG dH = 1 < 2 = n`, so the factor `2` cannot be dropped.

## Proof

Take `σ` with the fewest conflicts (ordered pairs adjacent in `G` whose images are adjacent in
`H`) and suppose `(u, v)` is one. Call `w` bad when some `G`-neighbour `x` of `u` has `σ x` adjacent
to `σ w` (at most `dG dH` such `w`), or some `G`-neighbour `y` of `w` has `σ y` adjacent to `σ u`
(at most `dH dG`). Both sets contain `u`, so with `v` added there are at most `2 dG dH < n` bad
choices. Swapping the images of `u` and a good `w` creates no conflict at `u` or `w` against a third
vertex, keeps the others, and removes `(u, v)`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.SauerSpencer

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj]
  [DecidableRel H.Adj]

/-- The conflicts of `σ`: ordered pairs `(p, q)` adjacent in `G` whose images are adjacent in
`H`. -/
def conflicts (σ : Equiv.Perm V) : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ H.Adj (σ p.1) (σ p.2)

/-- Swapping the images of `u` and a good `w` removes the conflict `(u, v)` and creates none. -/
lemma conflicts_swap_ssubset {σ : Equiv.Perm V} {u v w : V} (huv : (u, v) ∈ conflicts G H σ)
    (hw1 : ∀ x, G.Adj u x → ¬ H.Adj (σ x) (σ w)) (hw2 : ∀ y, G.Adj w y → ¬ H.Adj (σ y) (σ u))
    (hwv : w ≠ v) :
    conflicts G H (σ * Equiv.swap u w) ⊂ conflicts G H σ := by
  simp only [conflicts, mem_filter, mem_univ, true_and] at huv
  obtain ⟨hGuv, hHuv⟩ := huv
  have hwu : w ≠ u := fun h => hw1 v hGuv (h ▸ hHuv.symm)
  -- a conflict of the new map at `u` or `w` against a third vertex is impossible
  have key : ∀ p q, G.Adj p q → H.Adj ((σ * Equiv.swap u w) p) ((σ * Equiv.swap u w) q) →
      p = u ∨ p = w → q = u ∨ q = w := by
    intro p q hpq hH hp
    by_contra hq
    rw [not_or] at hq
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hq.1 hq.2] at hH
    rcases hp with rfl | rfl
    · rw [Equiv.swap_apply_left] at hH
      exact hw1 q hpq hH.symm
    · rw [Equiv.swap_apply_right] at hH
      exact hw2 q hpq hH.symm
  have hsub : conflicts G H (σ * Equiv.swap u w) ⊆ conflicts G H σ := by
    intro ⟨p, q⟩ hpq
    simp only [conflicts, mem_filter, mem_univ, true_and] at hpq ⊢
    obtain ⟨hG, hH⟩ := hpq
    refine ⟨hG, ?_⟩
    by_cases hp : p = u ∨ p = w
    · have hq := key p q hG hH hp
      have hpq : p ≠ q := hG.ne
      simp only [Equiv.Perm.mul_apply] at hH
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq
      · rwa [Equiv.swap_apply_left, Equiv.swap_apply_right, H.adj_comm] at hH
      · rwa [Equiv.swap_apply_right, Equiv.swap_apply_left, H.adj_comm] at hH
      · exact absurd rfl hpq
    · by_cases hq : q = u ∨ q = w
      · exact absurd (key q p hG.symm hH.symm hq) hp
      · rw [not_or] at hp hq
        simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp.1 hp.2,
          Equiv.swap_apply_of_ne_of_ne hq.1 hq.2] using hH
  refine ssubset_of_subset_of_ne hsub fun h => ?_
  have : (u, v) ∈ conflicts G H σ := by
    simp only [conflicts, mem_filter, mem_univ, true_and]; exact ⟨hGuv, hHuv⟩
  rw [← h] at this
  simp only [conflicts, mem_filter, mem_univ, true_and] at this
  have hv : v ≠ u := hGuv.ne.symm
  have := key u v this.1 this.2 (Or.inl rfl)
  rcases this with h' | h'
  · exact hv h'
  · exact hwv h'.symm

/-- **Sauer–Spencer packing theorem**. If `G` and `H` on the same `n` vertices have maximum
degrees at most `dG` and `dH` with `2 dG dH < n`, then some permutation `σ` packs them: no edge of
`G` is mapped onto an edge of `H`. -/
theorem exists_pack {dG dH : ℕ} (hG : ∀ v, G.degree v ≤ dG) (hH : ∀ v, H.degree v ≤ dH)
    (hn : 2 * dG * dH < Fintype.card V) :
    ∃ σ : Equiv.Perm V, ∀ u v, G.Adj u v → ¬ H.Adj (σ u) (σ v) := by
  obtain ⟨σ, -, hmin⟩ := exists_min_image (univ : Finset (Equiv.Perm V))
    (fun σ => #(conflicts G H σ)) univ_nonempty
  refine ⟨σ, fun u v huv hH' => ?_⟩
  have hc : (u, v) ∈ conflicts G H σ := by
    simp only [conflicts, mem_filter, mem_univ, true_and]; exact ⟨huv, hH'⟩
  -- the bad choices of `w`
  set B1 := (G.neighborFinset u).biUnion fun x => (H.neighborFinset (σ x)).image σ.symm
  set B2 := ((H.neighborFinset (σ u)).image σ.symm).biUnion fun y => G.neighborFinset y
  have hB1 : #B1 ≤ dG * dH := by
    refine card_biUnion_le.trans ?_
    calc ∑ x ∈ G.neighborFinset u, #((H.neighborFinset (σ x)).image σ.symm)
        ≤ ∑ _x ∈ G.neighborFinset u, dH :=
          sum_le_sum fun x _ => card_image_le.trans (hH (σ x))
      _ = G.degree u * dH := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
      _ ≤ dG * dH := Nat.mul_le_mul_right _ (hG u)
  have hB2 : #B2 ≤ dG * dH := by
    refine card_biUnion_le.trans ?_
    calc ∑ y ∈ (H.neighborFinset (σ u)).image σ.symm, #(G.neighborFinset y)
        ≤ ∑ _y ∈ (H.neighborFinset (σ u)).image σ.symm, dG := sum_le_sum fun y _ => hG y
      _ = #((H.neighborFinset (σ u)).image σ.symm) * dG := by rw [sum_const, smul_eq_mul]
      _ ≤ dH * dG := Nat.mul_le_mul_right _ (card_image_le.trans (hH (σ u)))
      _ = dG * dH := Nat.mul_comm _ _
  have huB1 : u ∈ B1 := by
    simp only [B1, mem_biUnion, mem_image, mem_neighborFinset]
    exact ⟨v, huv, σ u, hH'.symm, by simp⟩
  have huB2 : u ∈ B2 := by
    simp only [B2, mem_biUnion, mem_image, mem_neighborFinset]
    exact ⟨v, ⟨σ v, hH', by simp⟩, huv.symm⟩
  have hbad : #(insert v (B1 ∪ B2)) < Fintype.card V := by
    have h1 := card_union_add_card_inter B1 B2
    have h2 : 1 ≤ #(B1 ∩ B2) := card_pos.mpr ⟨u, mem_inter.mpr ⟨huB1, huB2⟩⟩
    have h3 := card_insert_le v (B1 ∪ B2)
    have h4 : 2 * dG * dH = dG * dH + dG * dH := by ring
    omega
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card (s := insert v (B1 ∪ B2))
    (t := univ) (by rw [card_univ]; exact hbad)
  simp only [mem_insert, mem_union, not_or] at hw
  obtain ⟨hwv, hw1, hw2⟩ := hw
  have hlt := card_lt_card (conflicts_swap_ssubset G H hc
    (fun x hx hxw => hw1 (by
      simp only [B1, mem_biUnion, mem_image, mem_neighborFinset]
      exact ⟨x, hx, σ w, hxw, by simp⟩))
    (fun y hy hyu => hw2 (by
      simp only [B2, mem_biUnion, mem_image, mem_neighborFinset]
      exact ⟨y, ⟨σ y, hyu.symm, by simp⟩, hy.symm⟩)) hwv)
  exact absurd (hmin _ (mem_univ _)) (not_le.mpr hlt)

/-- Control: `K₂` does not pack with itself, though `1 · 1 < 2`. -/
theorem top_two_control :
    ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v →
      ¬ (⊤ : SimpleGraph (Fin 2)).Adj (σ u) (σ v) := by
  rintro ⟨σ, h⟩
  exact h 0 1 (by simp) (by simp)

end GraphClassics.SauerSpencer
