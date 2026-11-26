import GraphClassics.KST
import GraphClassics.PolarityGraph
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Field.ZMod

/-!
# Reiman's bound for `K_{2,2}`-free bipartite graphs, attained by projective planes

A bipartite graph with parts `V`, `W` and no `K_{2,2}` has `e` edges with
`e² ≤ |W| |V| (|V| - 1) + |W| e` (`GraphClassics.ZarankiewiczPlane.sq_le`). When
`|V| = |W| = n = q² + q + 1` this gives `e ≤ n (q + 1)` (`le_of_card`), and when `q` is the size
of a finite field the point-line incidence graph of the projective plane over it has exactly
`n (q + 1)` edges and no `K_{2,2}` (`attains`). So the Zarankiewicz number `z(n, n; 2, 2)` equals
`n (q + 1)` for these `n`, in the form "every such graph has at most `n (q + 1)` edges and one has
exactly that many"; Mathlib's `SimpleGraph.zarankiewicz` function is not used, because its file
imports the real numbers, which this project does not build. Bound and sharpness are due to
Reiman, as stated in Z. Füredi and M. Simonovits, "The history of degenerate (bipartite) extremal
graph problems", arXiv:1306.5167, §3.1, Theorem 3.2 and (3.5) (read 2026-10-14); Reiman's papers
were not checked.

* `GraphClassics.ZarankiewiczPlane.fano_example`: `q = 2`, 21 edges.

## Proof

Two vertices of `V` have at most one common neighbour (otherwise `K_{2,2}`, via
`GraphClassics.KST.isContained_of_complete_between`), so `∑_w d(w) (d(w) - 1) ≤ |V| (|V| - 1)`;
Cauchy–Schwarz gives `e² ≤ |W| ∑ d(w)²`. With `n = q² + q + 1`, `e = n (q + 1) + 1` already
violates the bound. In the incidence graph, two points lie on one common line
(`Configuration.ofField.eq_or_eq_of_orthogonal`), and each of the `n` lines has `q + 1` points
(`GraphClassics.PolarityGraph.card_orthogonal`, `N_eq`).
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.ZarankiewiczPlane

open Finset SimpleGraph

section Bound

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]

/-- The neighbours in `V` of `w ∈ W`. -/
def nbr (w : W) : Finset V := univ.filter fun v => G.Adj (.inl v) (.inr w)

variable {G}

lemma degree_inr (hG : G ≤ completeBipartiteGraph V W) (w : W) :
    G.degree (.inr w) = #(nbr G w) := by
  rw [← card_neighborFinset_eq_degree]
  have : G.neighborFinset (.inr w) = (nbr G w).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W) := by
    ext x
    simp only [mem_neighborFinset, mem_map, nbr, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h
      rcases x with v | w'
      · exact ⟨v, h.symm, rfl⟩
      · have := hG h; simp at this
    · rintro ⟨v, hv, rfl⟩; exact hv.symm
  rw [this, card_map]

lemma degree_inl (hG : G ≤ completeBipartiteGraph V W) (v : V) :
    G.degree (.inl v) = #(univ.filter fun w : W => G.Adj (.inl v) (.inr w)) := by
  rw [← card_neighborFinset_eq_degree]
  have : G.neighborFinset (.inl v) = (univ.filter fun w : W => G.Adj (.inl v) (.inr w)).map
      (⟨Sum.inr, Sum.inr_injective⟩ : W ↪ V ⊕ W) := by
    ext x
    simp only [mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h
      rcases x with v' | w
      · have := hG h; simp at this
      · exact ⟨w, h, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
  rw [this, card_map]

/-- A bipartite graph has `∑_{w ∈ W} deg w` edges. -/
lemma card_edgeFinset (hG : G ≤ completeBipartiteGraph V W) :
    #G.edgeFinset = ∑ w, #(nbr G w) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_inl hG, degree_inr hG, nbr, card_filter] at hsum ⊢
  rw [Finset.sum_comm] at hsum
  omega

/-- Two distinct vertices of `V` have at most one common neighbour in a `K_{2,2}`-free graph. -/
lemma card_common_le_one (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) {a a' : V}
    (h : a ≠ a') : #(univ.filter fun w => a ∈ nbr G w ∧ a' ∈ nbr G w) ≤ 1 := by
  refine card_le_one.mpr fun w hw w' hw' => ?_
  by_contra hne
  simp only [nbr, mem_filter, mem_univ, true_and] at hw hw'
  apply hfree
  refine KST.isContained_of_complete_between {.inl a, .inl a'} {.inr w, .inr w'}
    (by rw [card_pair (by simpa using h)]) (by rw [card_pair (by simpa using hne)]) ?_
  simp only [mem_insert, mem_singleton]
  rintro x (rfl | rfl) y (rfl | rfl)
  exacts [hw.1, hw'.1, hw.2, hw'.2]

/-- `∑_w d(w) (d(w) - 1) ≤ |V| (|V| - 1)`. -/
lemma sum_mul_pred_le (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) :
    ∑ w, #(nbr G w) * (#(nbr G w) - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  have h1 : ∀ w, #(nbr G w) * (#(nbr G w) - 1) =
      ∑ p ∈ (univ : Finset V).offDiag, if p.1 ∈ nbr G w ∧ p.2 ∈ nbr G w then 1 else 0 := by
    intro w
    rw [show #(nbr G w) * (#(nbr G w) - 1) = #(nbr G w).offDiag by
      rw [offDiag_card, Nat.mul_sub_one], sum_boole, Nat.cast_id]
    congr 1
    ext p
    simp only [mem_offDiag, mem_filter, mem_univ, true_and]
    tauto
  simp only [h1]
  rw [Finset.sum_comm]
  calc ∑ p ∈ (univ : Finset V).offDiag, ∑ w, (if p.1 ∈ nbr G w ∧ p.2 ∈ nbr G w then 1 else 0)
      ≤ ∑ p ∈ (univ : Finset V).offDiag, 1 := by
        refine sum_le_sum fun p hp => ?_
        rw [sum_boole, Nat.cast_id]
        exact card_common_le_one hfree (mem_offDiag.mp hp).2.2
    _ = Fintype.card V * (Fintype.card V - 1) := by
        rw [sum_const, smul_eq_mul, mul_one, offDiag_card, card_univ, Nat.mul_sub_one]

/-- **Reiman's bound**: a `K_{2,2}`-free bipartite graph with parts `V` and `W` has `e` edges with
`e² ≤ |W| |V| (|V| - 1) + |W| e`. -/
theorem sq_le (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) :
    #G.edgeFinset ^ 2 ≤ Fintype.card W * (Fintype.card V * (Fintype.card V - 1)) +
      Fintype.card W * #G.edgeFinset := by
  rw [card_edgeFinset hG]
  set d := fun w => #(nbr G w)
  have hcs : (∑ w, d w) ^ 2 ≤ Fintype.card W * ∑ w, d w ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset W)) (f := d)
  have hsq : ∑ w, d w ^ 2 = ∑ w, d w * (d w - 1) + ∑ w, d w := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rcases Nat.eq_zero_or_pos (d w) with h | h
    · simp [h]
    · rw [sq, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h)]
  have hch := sum_mul_pred_le hfree
  calc (∑ w, d w) ^ 2 ≤ Fintype.card W * ∑ w, d w ^ 2 := hcs
    _ = Fintype.card W * ∑ w, d w * (d w - 1) + Fintype.card W * ∑ w, d w := by
        rw [hsq, mul_add]
    _ ≤ _ := by gcongr

/-- With `|V| = |W| = q² + q + 1`, Reiman's bound gives `e ≤ (q² + q + 1)(q + 1)`. -/
theorem le_of_card {q : ℕ} (hV : Fintype.card V = q ^ 2 + q + 1)
    (hW : Fintype.card W = q ^ 2 + q + 1) (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) :
    #G.edgeFinset ≤ (q ^ 2 + q + 1) * (q + 1) := by
  have h := sq_le hG hfree
  rw [hV, hW, show q ^ 2 + q + 1 - 1 = q * (q + 1) by ring_nf; omega] at h
  by_contra hlt
  push Not at hlt
  set e := #G.edgeFinset
  set n := q ^ 2 + q + 1
  have he : n * (q + 1) + 1 ≤ e := hlt
  have h2 : (n * (q + 1) + 1) * (n * (q + 1) + 1 - n) ≤ e * (e - n) :=
    Nat.mul_le_mul he (by omega)
  have h3 : e ^ 2 = e * (e - n) + n * e := by
    have : n ≤ e := by nlinarith
    zify [this]; ring
  have h4 : n * (q + 1) + 1 - n = n * q + 1 := by
    have : n * (q + 1) = n * q + n := by ring
    omega
  rw [h4] at h2
  nlinarith

end Bound

section Plane

open Projectivization PolarityGraph
open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- Point `p` is incident with line `l`: `p ⊥ l`. -/
def inc : ℙ K (Fin 3 → K) ⊕ ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K) ⊕ ℙ K (Fin 3 → K) → Prop
  | .inl p, .inr l => p.orthogonal l
  | _, _ => False

/-- The point-line incidence graph of the projective plane over `K`. -/
def I : SimpleGraph (ℙ K (Fin 3 → K) ⊕ ℙ K (Fin 3 → K)) := SimpleGraph.fromRel (inc K)

noncomputable instance : DecidableRel (I K).Adj := Classical.decRel _

variable {K}

lemma I_adj_inl_inr (p l : ℙ K (Fin 3 → K)) : (I K).Adj (.inl p) (.inr l) ↔ p.orthogonal l := by
  simp [I, inc]

lemma I_le : I K ≤ completeBipartiteGraph (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  intro x y h
  rcases x with p | l <;> rcases y with p' | l' <;> simp [I, inc] at h ⊢

lemma I_free : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (I K) := by
  rintro ⟨f⟩
  have hadj : ∀ i j, (I K).Adj (f (.inl i)) (f (.inr j)) := fun i j =>
    f.toHom.map_adj (by simp)
  have hne0 : f (.inl 0) ≠ f (.inl 1) := fun h => by simpa using f.injective h
  have hne1 : f (.inr 0) ≠ f (.inr 1) := fun h => by simpa using f.injective h
  have h00 := hadj 0 0
  have h01 := hadj 0 1
  have h10 := hadj 1 0
  have h11 := hadj 1 1
  generalize f (.inl 0) = a at *
  generalize f (.inl 1) = b at *
  generalize f (.inr 0) = c at *
  generalize f (.inr 1) = d at *
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    simp only [I, fromRel_adj, inc, ne_eq, reduceCtorEq, not_false_eq_true, true_and, or_false,
      false_or, and_false, Sum.inl.injEq, Sum.inr.injEq] at h00 h01 h10 h11 hne0 hne1
  · exact (Configuration.ofField.eq_or_eq_of_orthogonal h00 h10 h01 h11).elim hne0 hne1
  · exact (Configuration.ofField.eq_or_eq_of_orthogonal h00 h01 h10 h11).elim hne1 hne0

lemma nbr_I (l : ℙ K (Fin 3 → K)) :
    nbr (I K) l = univ.filter fun p : ℙ K (Fin 3 → K) => p.orthogonal l := by
  ext p; simp [nbr, I_adj_inl_inr]

/-- The incidence graph has `(q² + q + 1)(q + 1)` edges. -/
lemma card_edgeFinset_I :
    #(I K).edgeFinset = (Fintype.card K ^ 2 + Fintype.card K + 1) * (Fintype.card K + 1) := by
  rw [card_edgeFinset I_le]
  simp only [nbr_I, card_orthogonal, N_eq, sum_const, card_univ, card_vertices, smul_eq_mul]

/-- **Reiman**: for `n = q² + q + 1` with `q` the size of a finite field, the largest
`K_{2,2}`-free bipartite graph with two parts of size `n` has exactly `n (q + 1)` edges: the bound
`le_of_card` holds for every such graph and the incidence graph of the projective plane attains
it. -/
theorem attains :
    Fintype.card (ℙ K (Fin 3 → K)) = Fintype.card K ^ 2 + Fintype.card K + 1 ∧
    I K ≤ completeBipartiteGraph (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ∧
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (I K) ∧
    #(I K).edgeFinset = (Fintype.card K ^ 2 + Fintype.card K + 1) * (Fintype.card K + 1) :=
  ⟨card_vertices K, I_le, I_free, card_edgeFinset_I⟩

/-- Example: the Fano plane (`q = 2`) gives a `K_{2,2}`-free bipartite graph with parts of size
`7` and `21` edges, the most allowed by `le_of_card`. -/
theorem fano_example : #(I (ZMod 2)).edgeFinset = 21 := by
  rw [card_edgeFinset_I, ZMod.card]
  rfl

end Plane

end GraphClassics.ZarankiewiczPlane
