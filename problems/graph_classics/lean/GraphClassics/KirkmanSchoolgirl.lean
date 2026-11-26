import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Kirkman's schoolgirl problem

Kirkman (1850): fifteen schoolgirls walk out three abreast for seven days; arrange them so that no
two walk together twice. Equivalently, a resolvable Steiner triple system on 15 points (a Kirkman
triple system KTS(15)).

* `GraphClassics.KirkmanSchoolgirl.kirkman_schoolgirls`: a schedule exists, as a map
  `day → row → position → girl` in which every day is a partition of the girls into five rows and
  every two girls share a row on exactly one day.

The schedule below is a packing of the lines of PG(3, 2) into seven spreads, found by a search
script and checked here by `decide`. The general existence of Kirkman triple systems for all
`v ≡ 3 (mod 6)` (Ray-Chaudhuri and Wilson 1971) is not proved here.
-/

open Finset

namespace GraphClassics.KirkmanSchoolgirl

/-- The schedule: `S d r` is the row `r` of day `d`. -/
def S : Fin 7 → Fin 5 → Fin 3 → Fin 15 :=
  ![![![0, 1, 2], ![3, 7, 11], ![4, 9, 14], ![5, 10, 12], ![6, 8, 13]],
    ![![0, 3, 4], ![1, 7, 9], ![2, 12, 13], ![5, 8, 14], ![6, 10, 11]],
    ![![0, 5, 6], ![1, 8, 10], ![2, 11, 14], ![3, 9, 13], ![4, 7, 12]],
    ![![0, 7, 8], ![1, 11, 13], ![2, 4, 5], ![3, 10, 14], ![6, 9, 12]],
    ![![0, 9, 10], ![1, 12, 14], ![2, 3, 6], ![4, 8, 11], ![5, 7, 13]],
    ![![0, 11, 12], ![1, 3, 5], ![2, 8, 9], ![4, 10, 13], ![6, 7, 14]],
    ![![0, 13, 14], ![1, 4, 6], ![2, 7, 10], ![3, 8, 12], ![5, 9, 11]]]

/-- Every day is a partition of the fifteen girls into five rows of three. -/
theorem day_bijective : ∀ d, Function.Bijective fun p : Fin 5 × Fin 3 => S d p.1 p.2 := by
  decide

/-- Every two girls walk in the same row on exactly one day. -/
theorem pair_once : ∀ x y : Fin 15, x ≠ y →
    #(univ.filter fun q : Fin 7 × Fin 5 => (∃ i, S q.1 q.2 i = x) ∧ ∃ j, S q.1 q.2 j = y) = 1 := by
  decide

/-- **Kirkman's schoolgirl problem has a solution.** -/
theorem kirkman_schoolgirls : ∃ S : Fin 7 → Fin 5 → Fin 3 → Fin 15,
    (∀ d, Function.Bijective fun p : Fin 5 × Fin 3 => S d p.1 p.2) ∧
    ∀ x y : Fin 15, x ≠ y →
      #(univ.filter fun q : Fin 7 × Fin 5 => (∃ i, S q.1 q.2 i = x) ∧ ∃ j, S q.1 q.2 j = y) = 1 :=
  ⟨S, day_bijective, pair_once⟩

/-- The schedule with two girls swapped on the first day. -/
def S' : Fin 7 → Fin 5 → Fin 3 → Fin 15 :=
  ![![![3, 1, 2], ![0, 7, 11], ![4, 9, 14], ![5, 10, 12], ![6, 8, 13]],
    ![![0, 3, 4], ![1, 7, 9], ![2, 12, 13], ![5, 8, 14], ![6, 10, 11]],
    ![![0, 5, 6], ![1, 8, 10], ![2, 11, 14], ![3, 9, 13], ![4, 7, 12]],
    ![![0, 7, 8], ![1, 11, 13], ![2, 4, 5], ![3, 10, 14], ![6, 9, 12]],
    ![![0, 9, 10], ![1, 12, 14], ![2, 3, 6], ![4, 8, 11], ![5, 7, 13]],
    ![![0, 11, 12], ![1, 3, 5], ![2, 8, 9], ![4, 10, 13], ![6, 7, 14]],
    ![![0, 13, 14], ![1, 4, 6], ![2, 7, 10], ![3, 8, 12], ![5, 9, 11]]]

/-- Control: swapping two girls on one day keeps every day a partition but breaks the pair
condition, so `pair_once` discriminates. -/
theorem swap_control : (∀ d, Function.Bijective fun p : Fin 5 × Fin 3 => S' d p.1 p.2) ∧
    ¬ ∀ x y : Fin 15, x ≠ y →
      #(univ.filter fun q : Fin 7 × Fin 5 => (∃ i, S' q.1 q.2 i = x) ∧ ∃ j, S' q.1 q.2 j = y) = 1 := by
  decide

end GraphClassics.KirkmanSchoolgirl
