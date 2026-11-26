import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.EquivFin

/-!
# Kneser graphs are `(n - 2k + 2)`-colourable

The Kneser graph `KG(n, k)` has the `k`-subsets of an `n`-set as vertices, two adjacent when
disjoint. For `1 ≤ k` and `2k ≤ n` it is `(n - 2k + 2)`-colourable (Kneser 1955):
`GraphClassics.Kneser.colorable`. This is the easy half of Kneser's conjecture; Lovász's theorem that
`n - 2k + 2` colours are needed is not proved here.

## Proof

Number the points `0, …, n - 1` and colour a `k`-set by its least point, capped at `n - 2k + 1`. Two
sets with the same uncapped colour share their least point. Two sets with the capped colour lie
inside the last `2k - 1` points, so they cannot be disjoint.
-/

open Finset

namespace GraphClassics.Kneser

/-- The Kneser graph on the `k`-subsets of `α`: adjacent when disjoint. -/
def kneser (α : Type*) (k : ℕ) : SimpleGraph {A : Finset α // #A = k} where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Kneser**: `KG(n, k)` is `(n - 2k + 2)`-colourable for `1 ≤ k`, `2k ≤ n`. -/
theorem colorable {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (hk : 1 ≤ k)
    (hkn : 2 * k ≤ Fintype.card α) :
    (kneser α k).Colorable (Fintype.card α - 2 * k + 2) := by
  set n := Fintype.card α
  set M := n - 2 * k + 1
  let e : α ≃ Fin n := Fintype.equivFin α
  have hne : ∀ A : {A : Finset α // #A = k}, (A.1.image fun x => (e x).val).Nonempty :=
    fun A => (card_pos.1 (by rw [A.2]; omega)).image _
  let v : {A : Finset α // #A = k} → ℕ := fun A => (A.1.image fun x => (e x).val).min' (hne A)
  have hvmem : ∀ A, ∃ x ∈ A.1, (e x).val = v A := fun A => by
    obtain ⟨x, hx, hxv⟩ := mem_image.1 (min'_mem _ (hne A))
    exact ⟨x, hx, hxv⟩
  have hvle : ∀ A, ∀ x ∈ A.1, v A ≤ (e x).val := fun A x hx =>
    min'_le _ _ (mem_image_of_mem _ hx)
  let col : {A : Finset α // #A = k} → Fin (n - 2 * k + 2) := fun A =>
    ⟨min (v A) M, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk col fun {A B} hAB hcol => ?_⟩
  obtain ⟨-, hdisj⟩ := hAB
  have hcol' : min (v A) M = min (v B) M := congrArg Fin.val hcol
  by_cases hA : v A < M
  · -- equal least points
    have hv : v A = v B := by omega
    obtain ⟨x, hxA, hx⟩ := hvmem A
    obtain ⟨y, hyB, hy⟩ := hvmem B
    have hxy : x = y := e.injective (Fin.ext (hx.trans (hv.trans hy.symm)))
    exact disjoint_left.1 hdisj hxA (hxy ▸ hyB)
  · -- both inside the last `2k - 1` points
    have hB : M ≤ v B := by omega
    have hsub : (A.1 ∪ B.1).image (fun x => (e x).val) ⊆ Ico M n := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      refine mem_Ico.2 ⟨?_, (e x).isLt⟩
      rcases mem_union.1 hx with hx | hx
      · exact (not_lt.1 hA).trans (hvle A x hx)
      · exact hB.trans (hvle B x hx)
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun x y h => e.injective (Fin.ext h)),
      card_union_of_disjoint hdisj, A.2, B.2, Nat.card_Ico] at h1
    omega

end GraphClassics.Kneser
