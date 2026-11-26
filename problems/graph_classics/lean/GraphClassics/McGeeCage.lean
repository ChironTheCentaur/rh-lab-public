import GraphClassics.CubicCages
import GraphClassics.MooreTree22
import GraphClassics.MooreSearch22

/-!
# `n(3, 7) = 24`: no cubic graph of girth 7 on 22 vertices

`no_cubic_girth_ge_seven_22`: no cubic graph on `Fin 22` has every cycle longer than `6`. Hence
`not_mem_cubicGirth_seven_22 : 22 ∉ cubicGirth 7`, and with the McGee graph (`CubicCages.lean`)
`cage_seven : IsLeast (cubicGirth 7) 24`, with no hypothesis.

## Proof

`MooreTree22.exists_relabel` relabels `G` so that it contains the depth-3 cubic tree on `0, …, 21`. The
relabelled graph `H = G.comap σ` is isomorphic to `G`, so it is cubic and its cycles are longer than `6`.
The tree saturates `0, …, 9`, so every remaining edge of `H` joins two leaves `10, …, 21`. The kernel-run search
`MooreSearch22.search22` returns `true` from the tree, and `MooreSearch.search_sound` turns that into
`False`.
-/

namespace GraphClassics.CubicCages

open SimpleGraph GraphClassics.MooreSearch GraphClassics.MooreTree22

/-- The tree table is symmetric. -/
lemma symm_treeMask : Symm 22 (treeMask 22) := by
  unfold Symm
  decide +kernel

/-- In the tree, every non-leaf already lists three vertices. -/
lemma deg_treeMask_inner : ∀ x : Fin 22, (x : ℕ) < 10 → deg 22 (treeMask 22) x = 3 := by
  decide +kernel

/-- No cubic graph on 22 vertices has all cycles longer than 6. -/
theorem no_cubic_girth_ge_seven_22 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hg : ∀ (x : Fin 22) (w : G.Walk x x), w.IsCycle → 6 < w.length) :
    False := by
  obtain ⟨e, he⟩ := exists_relabel hreg hg
  classical
  have iso : G.comap e ≃g G := Iso.comap e G
  have hdeg : ∀ x, (G.comap e).degree x = 3 := fun x => by
    rw [← iso.degree_eq x]
    exact hreg _
  have hcyc : ∀ (a : Fin 22) (c : (G.comap e).Walk a a), c.IsCycle → 5 + 1 < c.length := by
    intro a c hc
    have := hg _ (c.map iso.toHom) (hc.map iso.injective)
    simpa using this
  refine search_sound (H := G.comap e) 5 L22 (fun x hx => by simp at hx; omega) 12 M0 search22
    symm_treeMask he ?_ hdeg hcyc
  intro x hx y hxy
  have hx10 : (x : ℕ) < 10 := by simp at hx; omega
  refine adj_of_degree_le he ?_ hxy
  rw [hdeg x, ← deg_eq symm_treeMask, deg_treeMask_inner x hx10]

/-- `22` is not the order of a cubic graph of girth 7. -/
theorem not_mem_cubicGirth_seven_22 : 22 ∉ cubicGirth 7 := by
  rintro ⟨G, _, hreg, hg⟩
  refine no_cubic_girth_ge_seven_22 G hreg fun x w hw => ?_
  have h7 : ((7 : ℕ) : ℕ∞) ≤ G.egirth := by rw [hg]
  have := (le_egirth.mp h7) x w hw
  have : 7 ≤ w.length := by exact_mod_cast this
  omega

/-- **`n(3, 7) = 24`**: the McGee graph is a smallest cubic graph of girth 7. No hypothesis. -/
theorem cage_seven : IsLeast (cubicGirth 7) 24 :=
  cage_seven_of_not_mem not_mem_cubicGirth_seven_22

end GraphClassics.CubicCages
