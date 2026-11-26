import GraphClassics.C4Free
import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.Field.ZMod

/-!
# The Erdős–Rényi–Sós / Brown polarity graph

Over a finite field `K` with `q` elements, the orthogonal polarity graph has the points of the
projective plane `ℙ K (Fin 3 → K)` as vertices, two distinct points adjacent when their coordinate
vectors have dot product `0`. It has `n = q² + q + 1` vertices, no 4-cycle, and every degree is `q`
or `q + 1`, so it has between `q n / 2` and `(q + 1) n / 2` edges
(`GraphClassics.PolarityGraph.polarity_graph`). Reiman's bound for graphs without 4-cycles,
`4 e² ≤ n² (n - 1) + 2 n e` (`GraphClassics.C4Free`, applied here as
`GraphClassics.PolarityGraph.reiman_bound`), solves to `e ≤ (n / 4) (1 + √(4n - 3))`, which is
`(q + 1) n / 2` when `n = q² + q + 1`; that algebra is not formalized here. So on these `n` the
graph is within `n / 2` edges of Reiman's bound. The construction is due independently to Brown
and to Erdős, Rényi and Sós (1966), as stated in M. Tait and C. Timmons, "Orthogonal polarity
graphs and Sidon sets", arXiv:1403.4489 (read 2026-10-14); the 1966 papers were not checked. The
exact edge count `q (q + 1)² / 2` quoted there is not proved here.

* `GraphClassics.PolarityGraph.fano_example`: `q = 2`, 7 vertices and between 7 and 10 edges.

## Proof

Mathlib makes `ℙ K (Fin 3 → K)` a projective plane with incidence given by orthogonality
(`Configuration.ofField`): two distinct points lie on exactly one common line, so two distinct
vertices have at most one common neighbour, which rules out a 4-cycle. A line has `N + 1` points
for the order `N` (`Configuration.ProjectivePlane.pointCount_eq`); comparing
`N² + N + 1` points (`card_points`) with `q² + q + 1` (`Projectivization.card_of_finrank`) gives
`N = q`. The neighbours of `v` are the points of the line `v` other than `v` itself.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.PolarityGraph

open Finset SimpleGraph Projectivization Configuration
open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

noncomputable instance : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite _

/-- The orthogonal polarity graph: points of the projective plane over `K`, two distinct points
adjacent when their coordinate vectors have dot product `0`. -/
def G : SimpleGraph (ℙ K (Fin 3 → K)) where
  Adj a b := a ≠ b ∧ a.orthogonal b
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, orthogonal_comm.mp h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance : DecidableRel (G K).Adj := Classical.decRel _

noncomputable instance : DecidableEq (ℙ K (Fin 3 → K)) := Classical.decEq _

noncomputable instance (v : ℙ K (Fin 3 → K)) :
    DecidablePred fun w : ℙ K (Fin 3 → K) => w.orthogonal v := Classical.decPred _

variable {K}

/-- Two distinct points have at most one common neighbour. -/
lemma eq_of_common {a c b d : ℙ K (Fin 3 → K)} (hac : a ≠ c) (hba : (G K).Adj b a)
    (hbc : (G K).Adj b c) (hda : (G K).Adj d a) (hdc : (G K).Adj d c) : b = d := by
  rcases Configuration.ofField.eq_or_eq_of_orthogonal (orthogonal_comm.mp hba.2)
    (orthogonal_comm.mp hbc.2) (orthogonal_comm.mp hda.2) (orthogonal_comm.mp hdc.2) with h | h
  · exact absurd h hac
  · exact h

/-- **The polarity graph has no 4-cycle.** -/
theorem no_four_cycle (a : ℙ K (Fin 3 → K)) (c : (G K).Walk a a) (hc : c.IsCycle) :
    c.length ≠ 4 := by
  intro hlen
  cases c with
  | nil => simp at hlen
  | @cons _ b _ h1 c =>
  cases c with
  | nil => simp at hlen
  | @cons _ x _ h2 c =>
  cases c with
  | nil => simp at hlen
  | @cons _ d _ h3 c =>
  cases c with
  | nil => simp at hlen
  | @cons _ y _ h4 c =>
  cases c with
  | cons _ _ => simp at hlen
  | nil =>
  have hnd := hc.support_nodup
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  exact hnd.1.2.1 (eq_of_common (Ne.symm hnd.2.1.2) h1.symm h2 h4 h3.symm)

variable (K)

/-- The order of the projective plane over `K`. -/
noncomputable abbrev N : ℕ := ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))

/-- Every line has `N + 1` points: `#{w | w ⊥ v} = N + 1`. -/
lemma card_orthogonal (v : ℙ K (Fin 3 → K)) :
    #{w : ℙ K (Fin 3 → K) | w.orthogonal v} = N K + 1 := by
  rw [← ProjectivePlane.pointCount_eq (ℙ K (Fin 3 → K)) v, pointCount, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by
    simp [Configuration.ofField.mem_iff])

/-- The order is `q = |K|`. -/
lemma N_eq : N K = Fintype.card K := by
  have h1 := ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  have h2 := Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h1] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h2
  set q := Fintype.card K
  show ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = q
  set M := ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  rcases lt_trichotomy M q with h | h | h
  · have : M ^ 2 < q ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    omega
  · exact h
  · have : q ^ 2 < M ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    omega

lemma card_vertices : Fintype.card (ℙ K (Fin 3 → K)) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)), ← N_eq]

lemma neighborFinset_eq (v : ℙ K (Fin 3 → K)) :
    (G K).neighborFinset v = (univ.filter fun w : ℙ K (Fin 3 → K) => w.orthogonal v).erase v := by
  ext w
  rw [mem_neighborFinset, mem_erase, mem_filter]
  simp only [mem_univ, true_and]
  show v ≠ w ∧ v.orthogonal w ↔ _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h1, orthogonal_comm.mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h1, orthogonal_comm.mp h2⟩

/-- Every degree is `q` or `q + 1`. -/
lemma degree_bounds (v : ℙ K (Fin 3 → K)) :
    Fintype.card K ≤ (G K).degree v ∧ (G K).degree v ≤ Fintype.card K + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq, ← N_eq]
  have h := card_orthogonal K v
  set L := univ.filter fun w : ℙ K (Fin 3 → K) => w.orthogonal v
  have h1 := pred_card_le_card_erase (s := L) (a := v)
  have h2 := card_erase_le (s := L) (a := v)
  omega

/-- **Erdős–Rényi–Sós / Brown**: the orthogonal polarity graph over a finite field with `q`
elements has `n = q² + q + 1` vertices, no 4-cycle, and between `q n / 2` and `(q + 1) n / 2`
edges. -/
theorem polarity_graph :
    Fintype.card (ℙ K (Fin 3 → K)) = Fintype.card K ^ 2 + Fintype.card K + 1 ∧
    (∀ (a : ℙ K (Fin 3 → K)) (c : (G K).Walk a a), c.IsCycle → c.length ≠ 4) ∧
    Fintype.card K * (Fintype.card K ^ 2 + Fintype.card K + 1) ≤ 2 * #(G K).edgeFinset ∧
    2 * #(G K).edgeFinset ≤ (Fintype.card K + 1) * (Fintype.card K ^ 2 + Fintype.card K + 1) := by
  have hsum := (G K).sum_degrees_eq_twice_card_edges
  refine ⟨card_vertices K, no_four_cycle, ?_, ?_⟩
  · rw [← hsum, ← card_vertices K, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun v _ => (degree_bounds K v).1
  · rw [← hsum, ← card_vertices K, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun v _ => (degree_bounds K v).2

/-- Reiman's bound (`GraphClassics.C4Free`) applied to the polarity graph:
`4 e² ≤ n² (n - 1) + 2 n e`. -/
theorem reiman_bound :
    4 * #(G K).edgeFinset ^ 2 ≤ Fintype.card (ℙ K (Fin 3 → K)) ^ 2 *
      (Fintype.card (ℙ K (Fin 3 → K)) - 1) +
        2 * Fintype.card (ℙ K (Fin 3 → K)) * #(G K).edgeFinset :=
  (G K).four_mul_sq_card_edgeFinset_le_of_no_four_cycle no_four_cycle

/-- Example: over `ZMod 2` (the Fano plane) the graph has `7` vertices and between `7` and `10`
edges. -/
theorem fano_example :
    Fintype.card (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 7 ∧ 7 ≤ #(G (ZMod 2)).edgeFinset ∧
      #(G (ZMod 2)).edgeFinset ≤ 10 := by
  obtain ⟨h1, -, h2, h3⟩ := polarity_graph (ZMod 2)
  rw [ZMod.card] at h1 h2 h3
  refine ⟨h1, by omega, by omega⟩

end GraphClassics.PolarityGraph
