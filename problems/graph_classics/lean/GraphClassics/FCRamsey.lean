/- rh-lab attribution notice: this file contains text from another repository.
* two definitions and four statements, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
  files `FormalConjectures/Wikipedia/RamseyNumbers.lean`, `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import GraphClassics.Ramsey
import GraphClassics.SmallRamsey
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# The formal-conjectures statements of `R(3,3)`, `R(3,4)`, `R(3,5)` and `R(4,4)`

`google-deepmind/formal-conjectures` (commit `9097e2f90e66`, file `FormalConjectures/Wikipedia/RamseyNumbers.lean`,
lines 130-166) states `R(3,3) = 6`, `R(3,4) = 9`, `R(3,5) = 14` and `R(4,4) = 18` as `@[category research solved]`
with the proofs left open, where `R(k, l)` is `SimpleGraph.classicalRamsey k l` from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`.

The two definitions below are copied from that file **verbatim** (only the namespace differs), so that the four
theorems here are the formal-conjectures statements, proved from `GraphClassics.SmallRamsey` and
`GraphClassics.Ramsey`. This is a private comparator adapter: nothing is submitted anywhere.

Earlier proofs exist: b-mehta/exponential-ramsey (Lean 3, `src/prereq/ramsey_small.lean`) proves `R(3,3) = 6`,
`R(3,4) = 9` and `R(4,4) = 18`. No earlier formal proof of `R(3,5) = 14` was found by GitHub code search (2026-11-26).
-/

namespace GraphClassics.FCRamsey

open SimpleGraph

/-- formal-conjectures `SimpleGraph.graphRamsey`, verbatim. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- formal-conjectures `SimpleGraph.classicalRamsey`, verbatim. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

/-- `K_k ⊑ C` is exactly "not `k`-clique-free". -/
lemma completeGraph_isContained_iff {n : ℕ} (k : ℕ) (C : SimpleGraph (Fin n)) :
    (completeGraph (Fin k)).IsContained C ↔ ¬ C.CliqueFree k := by
  rw [not_cliqueFree_iff_top_isContained]

/-- The Ramsey number equals `r` as soon as every graph on `Fin r` has a `k`-clique or an `l`-anticlique, and some
graph on `Fin (r - 1)` has neither. -/
theorem classicalRamsey_eq {k l r : ℕ} (hr : 0 < r)
    (hup : ∀ C : SimpleGraph (Fin r), ¬ C.CliqueFree k ∨ ¬ Cᶜ.CliqueFree l)
    (hlow : ∃ G : SimpleGraph (Fin (r - 1)), G.CliqueFree k ∧ Gᶜ.CliqueFree l) :
    classicalRamsey k l = r := by
  unfold classicalRamsey graphRamsey
  simp only [completeGraph_isContained_iff]
  have hmem : r ∈ { n : ℕ | ∀ C : SimpleGraph (Fin n), ¬ C.CliqueFree k ∨ ¬ Cᶜ.CliqueFree l } := hup
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨r, hmem⟩ fun m hm => ?_)
  by_contra hlt'
  have hlt := Nat.lt_of_not_le hlt'
  obtain ⟨G, hG, hGc⟩ := hlow
  let e : Fin m ↪ Fin (r - 1) := Fin.castLEEmb (by omega)
  let H : SimpleGraph (Fin m) := G.comap e
  have emb : H ↪g G := Embedding.comap e G
  have embc : Hᶜ ↪g Gᶜ := (Embedding.complEquiv (G := H) (H := G)).toFun emb
  rcases hm H with h | h
  · exact h (CliqueFree.comap emb.isContained hG)
  · exact h (CliqueFree.comap embc.isContained hGc)

/-- **formal-conjectures `RamseyNumbers.ramsey_number_three_three`**: `R(3, 3) = 6`. -/
theorem ramsey_number_three_three : classicalRamsey 3 3 = 6 :=
  classicalRamsey_eq (by decide)
    (fun C => C.not_cliqueFree_three_or_not_cliqueFree_three_compl (by simp))
    exists_ramsey_three_three_lower

/-- **formal-conjectures `RamseyNumbers.ramsey_number_three_four`**: `R(3, 4) = 9`. -/
theorem ramsey_number_three_four : classicalRamsey 3 4 = 9 :=
  classicalRamsey_eq (by decide) (fun C => C.ramsey_three_four (by simp))
    exists_ramsey_three_four_lower

/-- **formal-conjectures `RamseyNumbers.ramsey_number_three_five`**: `R(3, 5) = 14`. -/
theorem ramsey_number_three_five : classicalRamsey 3 5 = 14 :=
  classicalRamsey_eq (by decide) (fun C => C.ramsey_three_five (by simp))
    exists_ramsey_three_five_lower

/-- **formal-conjectures `RamseyNumbers.ramsey_number_four_four`**: `R(4, 4) = 18`. -/
theorem ramsey_number_four_four : classicalRamsey 4 4 = 18 :=
  classicalRamsey_eq (by decide) (fun C => C.ramsey_four_four (by simp))
    exists_ramsey_four_four_lower

end GraphClassics.FCRamsey
