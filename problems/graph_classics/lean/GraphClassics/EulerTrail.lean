import GraphClassics.Euler

/-!
# Eulerian trails between the two odd vertices

A finite connected graph with exactly two vertices `a ≠ b` of odd degree has a walk from `a` to `b`
using every edge exactly once (Euler 1736):
`SimpleGraph.exists_isEulerian_of_connected_of_odd_degree`.
With `SimpleGraph.exists_isEulerian_of_connected_of_even_degree` this gives
`SimpleGraph.exists_isEulerian_iff_card_odd_degree`: a finite connected graph has an Eulerian walk
exactly when it has `0` or `2` vertices of odd degree. Mathlib proves the "only if" direction
(`SimpleGraph.Walk.IsEulerian.card_odd_degree`) and lists the "if" direction as a TODO in
`Combinatorics/SimpleGraph/Trails.lean`.

## Proof

Take a longest trail `p` starting at `a`. Counting the edges of `p` at its end against the degree
there shows that `p` ends at `b`, or it could be extended. If an edge is unused, connectivity puts
an unused edge at a vertex `w` of `p`. Take a longest trail `q` from `w` avoiding the edges of `p`.
At its end, the edges of `p` and `q` together have the wrong parity unless `q` is closed, so `q`
is a closed trail at `w`, and splicing it into `p` at `w` gives a longer trail from `a`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.EulerTrail

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If a duplicate-free list of edges of `G` meets `y` with the wrong parity, some edge of `G` at
`y` is missing from it. -/
lemma exists_unused_of_parity (L : List (Sym2 V)) (hL : L.Nodup) (hsub : ∀ e ∈ L, e ∈ G.edgeSet)
    (y : V) (hpar : ¬ (Even (L.countP fun e => y ∈ e) ↔ Even (G.degree y))) :
    ∃ z, G.Adj y z ∧ s(y, z) ∉ L := by
  by_contra! hall
  apply hpar
  have hset : (L.filter fun e => y ∈ e).toFinset = G.incidenceFinset y := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_incidenceFinset,
      incidenceSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, hy⟩
      exact ⟨hsub e he, hy⟩
    · rintro ⟨he, hy⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hy
      exact ⟨hall w he, hy⟩
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hL.filter _), hset,
    card_incidenceFinset_eq_degree]

/-- A longest trail from `a` in a connected graph whose odd vertices are exactly `a ≠ b` is an
Eulerian trail from `a` to `b`. -/
lemma exists_isEulerian (hc : G.Connected) {a b : V} (hab : a ≠ b)
    (hodd : ∀ v, ¬ Even (G.degree v) ↔ v = a ∨ v = b) : ∃ p : G.Walk a b, p.IsEulerian := by
  classical
  have hbound : ∀ {x y : V} (q : G.Walk x y), q.IsTrail → q.length ≤ #G.edgeFinset :=
    fun q hq => hq.length_le_card_edgeFinset
  let P : ℕ → Prop := fun n => ∃ (v : V) (p : G.Walk a v), p.IsTrail ∧ p.length = n
  have hP0 : P 0 := ⟨a, .nil, by simp, rfl⟩
  obtain ⟨v, p, hp, hpl⟩ : P (Nat.findGreatest P #G.edgeFinset) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ {y : V} (q : G.Walk a y), q.IsTrail →
      q.length ≤ Nat.findGreatest P #G.edgeFinset :=
    fun q hq => Nat.le_findGreatest (hbound q hq) ⟨_, q, hq, rfl⟩
  have hsubp : ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e he => p.edges_subset_edgeSet he
  -- an unused edge at the end would extend `p`
  have hext : ∀ z, G.Adj v z → s(v, z) ∉ p.edges → False := by
    intro z hz hnot
    have := hmax (p.concat hz) (hp.concat hz hnot)
    rw [Walk.length_concat] at this
    omega
  -- `p` ends at `b`
  have hvb : v = b := by
    by_contra hvb
    have hcnt := hp.even_countP_edges_iff v
    obtain ⟨z, hz, hnot⟩ := exists_unused_of_parity p.edges hp.edges_nodup hsubp v (by
      rw [hcnt]
      by_cases hva : v = a
      · subst hva
        have := (hodd v).2 (Or.inl rfl)
        tauto
      · have : Even (G.degree v) := by
          by_contra h
          rcases (hodd v).1 h with h | h
          · exact hva h
          · exact hvb h
        simp only [ne_eq, Ne.symm hva, not_false_eq_true, true_implies, not_true_eq_false,
          and_false]
        tauto)
    exact hext z hz hnot
  subst hvb
  refine ⟨p, hp.isEulerian_of_forall_mem fun e he => ?_⟩
  by_contra hne
  -- an unused edge at a vertex `w` of `p`
  obtain ⟨w, hw, x, hwx, hnotx⟩ : ∃ w ∈ p.support, ∃ x, G.Adj w x ∧ s(w, x) ∉ p.edges := by
    induction e using Sym2.ind with
    | h c d =>
      obtain ⟨r⟩ := hc.preconnected a c
      refine GraphClassics.Euler.exists_unused_edge_of_walk p
        (r.append (.cons (G.mem_edgeSet.mp he) .nil)) p.start_mem_support ⟨s(c, d), ?_, hne⟩
      simp
  -- a longest trail from `w` avoiding the edges of `p`
  let Q : ℕ → Prop := fun n => ∃ (y : V) (q : G.Walk w y), q.IsTrail ∧
    (∀ e ∈ q.edges, e ∉ p.edges) ∧ q.length = n
  have hQ1 : Q 1 := ⟨x, .cons hwx .nil, by simp, by simpa using hnotx, rfl⟩
  obtain ⟨y, q, hq, hqp, hql⟩ : Q (Nat.findGreatest Q #G.edgeFinset) :=
    Nat.findGreatest_spec (hbound _ (show (Walk.cons hwx .nil : G.Walk w x).IsTrail by simp)) hQ1
  have hqmax : ∀ {y' : V} (q' : G.Walk w y'), q'.IsTrail → (∀ e ∈ q'.edges, e ∉ p.edges) →
      q'.length ≤ Nat.findGreatest Q #G.edgeFinset :=
    fun q' hq' hq'p => Nat.le_findGreatest (hbound q' hq') ⟨_, q', hq', hq'p, rfl⟩
  have hq1 : 1 ≤ q.length := by
    rw [hql]
    exact Nat.le_findGreatest (hbound _ (show (Walk.cons hwx .nil : G.Walk w x).IsTrail by simp))
      hQ1
  have hdisj : ∀ e ∈ q.edges, e ∉ p.edges := hqp
  have hnodup : (p.edges ++ q.edges).Nodup :=
    List.nodup_append.2 ⟨hp.edges_nodup, hq.edges_nodup, fun e he f hf hef => hdisj f hf (hef ▸ he)⟩
  -- `q` is closed
  have hyw : y = w := by
    by_contra hyw
    obtain ⟨z, hz, hnot⟩ := exists_unused_of_parity (p.edges ++ q.edges) hnodup
      (fun e he => by
        rcases List.mem_append.1 he with he | he
        · exact p.edges_subset_edgeSet he
        · exact q.edges_subset_edgeSet he) y (by
      rw [List.countP_append, Nat.even_add, hp.even_countP_edges_iff y,
        hq.even_countP_edges_iff y]
      have h1 := hodd y
      simp only [ne_eq, hab, not_false_eq_true, true_implies, Ne.symm hyw, not_true_eq_false,
        and_false, iff_false]
      tauto)
    have hzq : s(y, z) ∉ q.edges := fun h => hnot (List.mem_append_right _ h)
    have hzp : s(y, z) ∉ p.edges := fun h => hnot (List.mem_append_left _ h)
    have := hqmax (q.concat hz) (hq.concat hz hzq) (by
      intro e he
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hdisj e he
      · exact hzp)
    rw [Walk.length_concat] at this
    omega
  subst hyw
  -- splice `q` into `p` at `y`
  let p₁ := p.takeUntil y hw
  let p₂ := p.dropUntil y hw
  have hspec : p₁.append p₂ = p := p.take_spec hw
  let r := p₁.append (q.append p₂)
  have hperm : r.edges.Perm (p.edges ++ q.edges) := by
    have : p.edges = p₁.edges ++ p₂.edges := by rw [← hspec, Walk.edges_append]
    simp only [r, Walk.edges_append, this]
    exact List.perm_append_comm.append_left _ |>.trans (by simp [List.append_assoc])
  have hr : r.IsTrail := by
    rw [Walk.isTrail_def]
    exact hperm.nodup_iff.2 hnodup
  have := hmax r hr
  have hrl : r.length = p.length + q.length := by
    simpa [Walk.length_edges] using hperm.length_eq
  omega

end GraphClassics.EulerTrail

open GraphClassics.EulerTrail in
/-- **Euler's theorem for trails.** A finite connected graph whose vertices of odd degree are
exactly `a ≠ b` has an Eulerian trail from `a` to `b`: a walk using every edge exactly once. -/
theorem SimpleGraph.exists_isEulerian_of_connected_of_odd_degree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) {a b : V}
    (hab : a ≠ b) (hodd : ∀ v, Odd (G.degree v) ↔ v = a ∨ v = b) : ∃ p : G.Walk a b, p.IsEulerian :=
  exists_isEulerian hc hab fun v => by rw [Nat.not_even_iff_odd]; exact hodd v

/-- **Euler's theorem, both cases** (the converse of Mathlib's
`SimpleGraph.Walk.IsEulerian.card_odd_degree`). A finite connected graph has an Eulerian walk
exactly when it has `0` or `2` vertices of odd degree. -/
theorem SimpleGraph.exists_isEulerian_iff_card_odd_degree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) :
    (∃ (u v : V) (p : G.Walk u v), p.IsEulerian) ↔
      Fintype.card { v | Odd (G.degree v) } = 0 ∨ Fintype.card { v | Odd (G.degree v) } = 2 := by
  classical
  refine ⟨fun ⟨u, v, p, hp⟩ => hp.card_odd_degree, fun h => ?_⟩
  simp only [← Set.toFinset_card] at h
  rcases h with h | h
  · obtain ⟨u, p, hp⟩ := G.exists_isEulerian_of_connected_of_even_degree hc fun v => by
      by_contra hv
      rw [Finset.card_eq_zero] at h
      have : v ∈ ({ v | Odd (G.degree v) } : Set V).toFinset := by
        simpa [Nat.not_even_iff_odd] using hv
      simp [h] at this
    exact ⟨u, u, p, hp⟩
  · obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.1 h
    obtain ⟨p, hp⟩ := G.exists_isEulerian_of_connected_of_odd_degree hc hab fun v => by
      have : v ∈ ({ v | Odd (G.degree v) } : Set V).toFinset ↔ v ∈ ({a, b} : Finset V) := by
        rw [hset]
      simpa using this
    exact ⟨a, b, p, hp⟩
