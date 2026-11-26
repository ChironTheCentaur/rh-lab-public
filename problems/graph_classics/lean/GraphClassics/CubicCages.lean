import GraphClassics.Moore
import GraphClassics.MooreEven
import GraphClassics.CubicCageGraphs

/-!
# Cubic cages of girth 5, 6, 7 and 8

`cubicGirth g` is the set of `n` for which some cubic (3-regular) graph on `Fin n` has girth exactly
`g`; the cage number `n(3, g)` is its least element.

* `cage_five`  : `n(3, 5) = 10`  (Petersen graph)
* `cage_six`   : `n(3, 6) = 14`  (Heawood graph)
* `cage_eight` : `n(3, 8) = 30`  (Tutte–Coxeter graph)
* `cage_seven_bounds` : `24 ∈ cubicGirth 7` (McGee graph) and every member is even and at least `22`;
  `cage_seven_of_not_mem` : if `22 ∉ cubicGirth 7` then `n(3, 7) = 24`. The fact `22 ∉ cubicGirth 7` is proved
  in `McGeeCage.lean` (`cage_seven`, no hypothesis); `problems/cubic_cages` also certifies it with DRAT/LRAT.
* `card_ge_of_cubic` : the general lower bounds for every `g ≤ 10` on any finite vertex type, from the
  Moore bound (`Moore.lean`, `MooreEven.lean`), together with evenness of the order of a cubic graph.

The upper bounds are the explicit graphs of `CubicCageGraphs.lean`, checked by the kernel.
-/

namespace GraphClassics.CubicCages

open SimpleGraph Finset

/-- Orders of cubic graphs of girth exactly `g`. -/
def cubicGirth (g : ℕ) : Set ℕ :=
  {n | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree 3 ∧ G.egirth = g}

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cubic graph has an even number of vertices. -/
theorem even_card_of_cubic (h : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [h.degree_eq, sum_const, card_univ, smul_eq_mul] at hs
  rw [Nat.even_iff]
  omega

/-- Odd girth `2k + 1`: a cubic graph with at least one vertex has at least `1 + 3 (2^k - 1)` vertices. -/
theorem card_ge_odd [Nonempty V] (h : G.IsRegularOfDegree 3) {k : ℕ}
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth) :
    1 + 3 * ∑ i ∈ range k, 2 ^ i ≤ Fintype.card V := by
  have := G.moore_bound_girth (d := 3) (k := k) h.minDegree_eq.ge hg
  simpa using this

/-- Even girth `2k`: a cubic graph with at least one vertex has at least `2 (2^k - 1)` vertices. -/
theorem card_ge_even [Nonempty V] (h : G.IsRegularOfDegree 3) {k : ℕ}
    (hg : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth) :
    2 * ∑ i ∈ range k, 2 ^ i ≤ Fintype.card V := by
  have := G.moore_bound_girth_even (d := 3) (k := k) (by norm_num) h.minDegree_eq.ge hg
  simpa using this

/-- The Moore lower bounds for cubic graphs of girth at least `5, …, 10` (with at least one vertex). -/
theorem card_ge_of_cubic [Nonempty V] (h : G.IsRegularOfDegree 3) :
    ((5 : ℕ∞) ≤ G.egirth → 10 ≤ Fintype.card V) ∧
    ((6 : ℕ∞) ≤ G.egirth → 14 ≤ Fintype.card V) ∧
    ((7 : ℕ∞) ≤ G.egirth → 22 ≤ Fintype.card V) ∧
    ((8 : ℕ∞) ≤ G.egirth → 30 ≤ Fintype.card V) ∧
    ((9 : ℕ∞) ≤ G.egirth → 46 ≤ Fintype.card V) ∧
    ((10 : ℕ∞) ≤ G.egirth → 62 ≤ Fintype.card V) := by
  refine ⟨fun hg => ?_, fun hg => ?_, fun hg => ?_, fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
  · simpa [sum_range_succ] using card_ge_odd h (k := 2) (by exact_mod_cast hg)
  · simpa [sum_range_succ] using card_ge_even h (k := 3) (by exact_mod_cast hg)
  · simpa [sum_range_succ] using card_ge_odd h (k := 3) (by exact_mod_cast hg)
  · simpa [sum_range_succ] using card_ge_even h (k := 4) (by exact_mod_cast hg)
  · simpa [sum_range_succ] using card_ge_odd h (k := 4) (by exact_mod_cast hg)
  · simpa [sum_range_succ] using card_ge_even h (k := 5) (by exact_mod_cast hg)

/-- A graph of finite girth has a vertex. -/
lemma nonempty_of_egirth_eq {n g : ℕ} {G : SimpleGraph (Fin n)} (h : G.egirth = g) :
    Nonempty (Fin n) := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  have : G.egirth = ⊤ := egirth_eq_top.mpr fun a => isEmptyElim a
  rw [this] at h
  exact ENat.top_ne_natCast g h

/-- Every member of `cubicGirth g` satisfies the Moore lower bound and is even. -/
theorem le_of_mem {g n : ℕ} (hn : n ∈ cubicGirth g) :
    Even n ∧ (5 ≤ g → 10 ≤ n) ∧ (6 ≤ g → 14 ≤ n) ∧ (7 ≤ g → 22 ≤ n) ∧ (8 ≤ g → 30 ≤ n) := by
  obtain ⟨G, _, hreg, hg⟩ := hn
  have := nonempty_of_egirth_eq hg
  have hev := even_card_of_cubic hreg
  obtain ⟨h5, h6, h7, h8, -, -⟩ := card_ge_of_cubic hreg
  simp only [Fintype.card_fin] at hev h5 h6 h7 h8
  refine ⟨hev, fun hg5 => h5 ?_, fun hg6 => h6 ?_, fun hg7 => h7 ?_, fun hg8 => h8 ?_⟩ <;>
    rw [hg] <;> exact_mod_cast (by omega)

/-- `n(3, 5) = 10`, attained by the Petersen graph. -/
theorem cage_five : IsLeast (cubicGirth 5) 10 :=
  ⟨⟨petersen, inferInstance, petersen_isRegularOfDegree, petersen_egirth⟩,
    fun _ hn => (le_of_mem hn).2.1 le_rfl⟩

/-- `n(3, 6) = 14`, attained by the Heawood graph. -/
theorem cage_six : IsLeast (cubicGirth 6) 14 :=
  ⟨⟨heawood, inferInstance, heawood_isRegularOfDegree, heawood_egirth⟩,
    fun _ hn => (le_of_mem hn).2.2.1 le_rfl⟩

/-- `n(3, 8) = 30`, attained by the Tutte–Coxeter graph. -/
theorem cage_eight : IsLeast (cubicGirth 8) 30 :=
  ⟨⟨tutte8, inferInstance, tutte8_isRegularOfDegree, tutte8_egirth⟩,
    fun _ hn => (le_of_mem hn).2.2.2.2 le_rfl⟩

/-- Girth 7: the McGee graph gives `24`, and every cubic graph of girth 7 has an even number of vertices,
at least `22`. -/
theorem cage_seven_bounds :
    24 ∈ cubicGirth 7 ∧ ∀ n ∈ cubicGirth 7, Even n ∧ 22 ≤ n :=
  ⟨⟨mcgee, inferInstance, mcgee_isRegularOfDegree, mcgee_egirth⟩,
    fun _ hn => ⟨(le_of_mem hn).1, (le_of_mem hn).2.2.2.1 le_rfl⟩⟩

/-- `n(3, 7) = 24` once `22` is excluded (proved in `McGeeCage.lean`: `cage_seven`). -/
theorem cage_seven_of_not_mem (h22 : 22 ∉ cubicGirth 7) : IsLeast (cubicGirth 7) 24 := by
  refine ⟨cage_seven_bounds.1, fun n hn => ?_⟩
  obtain ⟨hev, hge⟩ := cage_seven_bounds.2 n hn
  rcases Nat.lt_or_ge n 24 with hlt | hle
  · have : n = 22 ∨ n = 23 := by omega
    rcases this with rfl | rfl
    · exact absurd hn h22
    · exact absurd hev (by decide)
  · exact hle

end GraphClassics.CubicCages
