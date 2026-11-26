import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Euler's theorem: even degrees give an Eulerian circuit

A finite connected graph in which every vertex has even degree has a closed walk using every edge
exactly once (Euler 1736, Hierholzer 1873). Mathlib proves the converse direction
(`SimpleGraph.Walk.IsEulerian.even_degree_iff`); this file proves the existence direction.

## Proof

Take a trail `p` of maximum length (trails have at most `|E|` edges).
* `p` is closed: if it ends at `v` other than its start, it uses an odd number of edges at `v`
  (`IsTrail.even_countP_edges_iff`), while `deg v` is even, so an unused edge at `v` extends it.
* `p` uses every edge: otherwise, walking from the start of `p` to an unused edge, the first unused
  edge met starts at a vertex `w` of `p`. Rotating the closed trail `p` to start at `w` and
  appending that edge gives a longer trail.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Euler

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A trail ending away from its start leaves an unused edge at its end, when that end has even
degree. -/
lemma exists_unused_edge_at_end {u v : V} (p : G.Walk u v) (hp : p.IsTrail) (huv : u ≠ v)
    (heven : Even (G.degree v)) : ∃ w, G.Adj v w ∧ s(v, w) ∉ p.edges := by
  have hodd : ¬ Even (p.edges.countP fun e => v ∈ e) := by
    rw [hp.even_countP_edges_iff]
    simp [huv]
  by_contra! hall
  apply hodd
  have hset : (p.edges.filter fun e => v ∈ e).toFinset = G.incidenceFinset v := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_incidenceFinset,
      incidenceSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨he, hv⟩
      exact ⟨p.edges_subset_edgeSet he, hv⟩
    · rintro ⟨he, hv⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ⟨hall w he, hv⟩
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _),
    hset, card_incidenceFinset_eq_degree]
  exact heven

/-- Along any walk from a vertex of `p` that uses an edge outside `p`, some edge outside `p`
starts at a vertex of `p`. -/
lemma exists_unused_edge_of_walk {u v : V} (p : G.Walk u v) :
    ∀ {y z : V} (q : G.Walk y z), y ∈ p.support → (∃ e ∈ q.edges, e ∉ p.edges) →
      ∃ w ∈ p.support, ∃ x, G.Adj w x ∧ s(w, x) ∉ p.edges := by
  intro y z q
  induction q with
  | nil => simp
  | @cons a b c h q ih =>
    intro ha hq
    by_cases hm : s(a, b) ∈ p.edges
    · refine ih (p.snd_mem_support_of_mem_edges hm) ?_
      obtain ⟨e, he, hne⟩ := hq
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact absurd hm hne
      · exact ⟨e, he, hne⟩
    · exact ⟨a, ha, b, h, hm⟩

end GraphClassics.Euler

open GraphClassics.Euler Finset in
/-- **Euler's theorem** (existence direction): a finite connected graph in which every vertex has
even degree has an Eulerian circuit, a closed walk using every edge exactly once. -/
theorem SimpleGraph.exists_isEulerian_of_connected_of_even_degree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (heven : ∀ v, Even (G.degree v)) :
    ∃ (u : V) (p : G.Walk u u), p.IsEulerian := by
  classical
  let P : ℕ → Prop := fun n => ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n
  obtain ⟨v₀⟩ := hc.nonempty
  have hP0 : P 0 := ⟨v₀, v₀, .nil, by simp, rfl⟩
  have hbound : ∀ {a b : V} (q : G.Walk a b), q.IsTrail → q.length ≤ #G.edgeFinset :=
    fun q hq => hq.length_le_card_edgeFinset
  obtain ⟨u, v, p, hp, hpl⟩ : P (Nat.findGreatest P #G.edgeFinset) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ {a b : V} (q : G.Walk a b), q.IsTrail →
      q.length ≤ Nat.findGreatest P #G.edgeFinset :=
    fun q hq => Nat.le_findGreatest (hbound q hq) ⟨_, _, q, hq, rfl⟩
  have huv : u = v := by
    by_contra huv
    obtain ⟨w, hvw, hnot⟩ := exists_unused_edge_at_end p hp huv (heven v)
    have := hmax (p.concat hvw) (hp.concat hvw hnot)
    rw [Walk.length_concat] at this
    omega
  subst huv
  refine ⟨u, p, hp.isEulerian_of_forall_mem fun e he => ?_⟩
  by_contra hne
  obtain ⟨w, hw, x, hwx, hnot⟩ : ∃ w ∈ p.support, ∃ x, G.Adj w x ∧ s(w, x) ∉ p.edges := by
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨r⟩ := hc.preconnected u a
      refine exists_unused_edge_of_walk p (r.append (.cons (G.mem_edgeSet.mp he) .nil))
        p.start_mem_support ⟨s(a, b), ?_, hne⟩
      simp
  let r := p.rotate w hw
  have hr : r.IsTrail := (Walk.isTrail_rotate hw).mpr hp
  have hnot' : s(w, x) ∉ r.edges := fun h => hnot ((p.rotate_edges w hw).perm.mem_iff.mp h)
  have := hmax (r.concat hwx) (hr.concat hwx hnot')
  rw [Walk.length_concat, Walk.length_rotate] at this
  omega
