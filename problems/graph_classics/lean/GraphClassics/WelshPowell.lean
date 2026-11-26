import GraphClassics.Greedy
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Welsh–Powell bound

For a graph `G` on `n` vertices listed as `v₁, …, vₙ`, `χ(G) ≤ maxᵢ min(i, d(vᵢ) + 1)`:
`GraphClassics.WelshPowell.welsh_powell`, with positions counted from `0` in Lean, so the bound
reads `maxᵢ min(d(vᵢ), i) + 1`. The bound holds for every listing; Welsh and Powell state it for
the listing by non-increasing degree, `GraphClassics.WelshPowell.welsh_powell_sorted`. The
statement and its attribution are as in arXiv:1609.08919 (Section 2, equation (2)), read
2026-10-14, citing D. J. A. Welsh and M. B. Powell, The Computer Journal 10 (1967) 85–86, which was
not checked.

* `GraphClassics.WelshPowell.triangle` and `GraphClassics.WelshPowell.control`: for the triangle
  the bound is 3 and the triangle is not 2-colourable, so the `+ 1` cannot be dropped.

## Proof

The graph is `k`-degenerate for `k = maxᵢ min(d(vᵢ), i)`: in a nonempty vertex set `S`, the vertex
`vᵢ` of largest position has its neighbours in `S` among `v₀, …, vᵢ₋₁`, so it has at most
`min(d(vᵢ), i) ≤ k` of them. The Szekeres–Wilf bound `GraphClassics.Greedy`
(`SimpleGraph.colorable_succ_of_degenerate`) then colours `G` with `k + 1` colours.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.WelshPowell

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Welsh–Powell number of a listing `σ` of the vertices: `maxᵢ min(d(σ i), i)`. -/
def bound {n : ℕ} (σ : Fin n ≃ V) : ℕ :=
  univ.sup fun i : Fin n => min (G.degree (σ i)) i

/-- Any nonempty vertex set has a vertex with at most `bound G σ` neighbours in it. -/
lemma degenerate {n : ℕ} (σ : Fin n ≃ V) (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, #(S.filter (G.Adj v)) ≤ bound G σ := by
  obtain ⟨i, hidef⟩ : ∃ i, i = (S.image σ.symm).max' (hS.image _) := ⟨_, rfl⟩
  have hiS : σ i ∈ S := by
    have := hidef ▸ (S.image σ.symm).max'_mem (hS.image _)
    obtain ⟨v, hv, hvi⟩ := mem_image.mp this
    rw [← hvi, Equiv.apply_symm_apply]; exact hv
  refine ⟨σ i, hiS, ?_⟩
  have hdeg : #(S.filter (G.Adj (σ i))) ≤ G.degree (σ i) := by
    rw [← card_neighborFinset_eq_degree]
    apply card_le_card
    intro x hx
    rw [mem_filter] at hx
    exact (mem_neighborFinset _ _ _).mpr hx.2
  have hpos : #(S.filter (G.Adj (σ i))) ≤ i := by
    calc #(S.filter (G.Adj (σ i))) = #((S.filter (G.Adj (σ i))).image σ.symm) :=
          (card_image_of_injective _ σ.symm.injective).symm
      _ ≤ #(Iio i) := by
          apply card_le_card
          intro j hj
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
          rw [mem_filter] at hx
          rw [mem_Iio]
          have hle : σ.symm x ≤ i := hidef ▸ (S.image σ.symm).le_max' _ (mem_image_of_mem _ hx.1)
          refine lt_of_le_of_ne hle fun he => G.loopless.irrefl x ?_
          have hx2 := hx.2
          rwa [← he, Equiv.apply_symm_apply] at hx2
      _ = i := Fin.card_Iio i
  calc #(S.filter (G.Adj (σ i))) ≤ min (G.degree (σ i)) i := le_min hdeg hpos
    _ ≤ bound G σ := le_sup (f := fun i : Fin n => min (G.degree (σ i)) (i : ℕ)) (mem_univ i)

/-- **The Welsh–Powell bound**, for any listing `σ` of the vertices:
`G` is `(maxᵢ min(d(σ i), i) + 1)`-colourable. -/
theorem welsh_powell {n : ℕ} (σ : Fin n ≃ V) : G.Colorable (bound G σ + 1) :=
  G.colorable_succ_of_degenerate (bound G σ) (degenerate G σ)

/-- **The Welsh–Powell bound** as stated for the listing by non-increasing degree. -/
theorem welsh_powell_sorted {n : ℕ} (σ : Fin n ≃ V) (_ : Antitone fun i => G.degree (σ i)) :
    G.Colorable (bound G σ + 1) :=
  welsh_powell G σ

/-- Example: for the triangle in its natural listing the bound is `2 + 1 = 3`. -/
theorem triangle : bound (⊤ : SimpleGraph (Fin 3)) (Equiv.refl _) = 2 := by
  decide

/-- Control: the triangle is not `2`-colourable, so the bound `bound + 1` is attained there and
the `+ 1` cannot be dropped. -/
theorem control : ¬ (⊤ : SimpleGraph (Fin 3)).Colorable 2 := by
  intro h
  have := h.card_le_of_pairwise_adj id (fun _ _ h => h)
  simp at this

end GraphClassics.WelshPowell
