import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A graph is bipartite exactly when it has no odd cycle

Kőnig (1936). For any simple graph `G`, finite or not:

* `SimpleGraph.isBipartite_iff_forall_even_length`: `G` is bipartite exactly when every closed
  walk has even length;
* `SimpleGraph.isBipartite_iff_forall_isCycle_even_length`: `G` is bipartite exactly when every
  cycle has even length;
* `SimpleGraph.isBipartite_iff_forall_cycleGraph_free`: `G` is bipartite exactly when it contains
  no copy of `cycleGraph (2n + 1)` for `n ≥ 1`, via Mathlib's `cycleGraph_isContained_iff`.

Mathlib's `Bipartite.lean` lists the last form as a TODO.

## Proof

A 2-colouring alternates along every walk (Mathlib's `Coloring.even_length_iff_congr`). Conversely,
if every closed walk is even, fix a vertex in each connected component and colour each vertex by
the parity of the length of some walk to it from its component's vertex; two such walks differ by
a closed walk, so the parity does not depend on the walk, and an edge changes it. A shortest odd
closed walk is a cycle: a repeated vertex would split it into two shorter closed walks, one of them
odd.
-/

namespace GraphClassics.OddCycle

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If every closed walk has even length, `G` is 2-colourable. -/
lemma colorable_two_of_forall_even (h : ∀ v (p : G.Walk v v), Even p.length) : G.Colorable 2 := by
  classical
  let r : G.ConnectedComponent → V := fun C => C.out
  have hr : ∀ v, G.Reachable (r (G.connectedComponentMk v)) v := fun v =>
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
  let w : ∀ v, G.Walk (r (G.connectedComponentMk v)) v := fun v => (hr v).some
  let c : V → Bool := fun v => decide (Even (w v).length)
  have hvalid : ∀ {u v : V}, G.Adj u v → c u ≠ c v := by
    intro u v huv hc
    have heq : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.2 huv.reachable
    let q : G.Walk (r (G.connectedComponentMk v)) (r (G.connectedComponentMk v)) :=
      (((w u).copy (congrArg r heq) rfl).concat huv).append (w v).reverse
    have hq := h _ q
    simp only [q, Walk.length_append, Walk.length_concat, Walk.length_copy,
      Walk.length_reverse] at hq
    simp only [c, decide_eq_decide] at hc
    rw [Nat.even_add, Nat.even_add_one] at hq
    tauto
  have := (SimpleGraph.Coloring.mk c hvalid).colorable
  simpa using this

/-- A shortest odd closed walk is a cycle. -/
lemma exists_odd_isCycle {v : V} (p : G.Walk v v) (hp : Odd p.length) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ Odd c.length := by
  classical
  have hex : ∃ n, ∃ u, ∃ c : G.Walk u u, c.length = n ∧ Odd n := ⟨_, v, p, rfl, hp⟩
  obtain ⟨u, c, hcn, hodd⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ∀ u (c : G.Walk u u), c.length = m → ¬ Odd m :=
    fun m hm u c hc ho => Nat.find_min hex hm ⟨u, c, hc, ho⟩
  generalize Nat.find hex = n at hcn hodd hmin
  subst hcn
  refine ⟨u, c, ?_, hodd⟩
  have hpos : 0 < c.length := hodd.pos
  -- length one would be a loop
  have h3 : 3 ≤ c.length := by
    by_contra hlt
    have h1 : c.length = 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hadj := c.adj_getVert_succ (i := 0) hpos
    rw [zero_add, show 1 = c.length from h1.symm, Walk.getVert_length, Walk.getVert_zero] at hadj
    exact G.loopless.irrefl u hadj
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, h3⟩
  rw [← Walk.IsPath.getVert_injOn_iff]
  -- a repeated vertex at positions `i < j` splits `c` into two shorter closed walks
  have key : ∀ i j, 0 < i → i < j → j ≤ c.length → c.getVert i = c.getVert j → False := by
    intro i j hi hij hjn heq
    let c₁ : G.Walk (c.getVert i) (c.getVert i) :=
      ((c.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert,
        show i + (j - i) = j by omega, heq])
    let c₂ : G.Walk u u := (c.take i).append ((c.drop j).copy heq.symm rfl)
    have hl₁ : c₁.length = j - i := by
      simp only [c₁, Walk.length_copy, Walk.take_length, Walk.drop_length]
      omega
    have hl₂ : c₂.length = i + (c.length - j) := by
      simp only [c₂, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length]
      omega
    have hsum : c₁.length + c₂.length = c.length := by omega
    rcases Nat.even_or_odd c₁.length with he | ho
    · refine hmin c₂.length (by omega) u c₂ rfl ?_
      have : Odd (c₁.length + c₂.length) := hsum ▸ hodd
      rw [Nat.odd_add'] at this
      exact this.2 he
    · exact hmin c₁.length (by omega) _ c₁ rfl ho
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq, Walk.length_tail] at ha hb
  simp only [Walk.getVert_tail] at hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key (a + 1) (b + 1) (by omega) (by omega) (by omega) hab
  · exact key (b + 1) (a + 1) (by omega) (by omega) (by omega) hab.symm

end GraphClassics.OddCycle

open GraphClassics.OddCycle in
/-- **Bipartite graphs and closed walks.** A simple graph is bipartite (2-colourable) exactly
when every closed walk has even length. -/
theorem SimpleGraph.isBipartite_iff_forall_even_length {V : Type*} {G : SimpleGraph V} :
    G.IsBipartite ↔ ∀ v (p : G.Walk v v), Even p.length := by
  refine ⟨fun hG v p => ?_, colorable_two_of_forall_even⟩
  have c : G.Coloring Bool := hG.toColoring (by simp)
  exact (c.even_length_iff_congr p).2 Iff.rfl

open GraphClassics.OddCycle in
/-- **Kőnig's theorem on bipartite graphs** (1936). A simple graph is bipartite exactly when it
has no odd cycle. -/
theorem SimpleGraph.isBipartite_iff_forall_isCycle_even_length {V : Type*}
    {G : SimpleGraph V} : G.IsBipartite ↔ ∀ v (p : G.Walk v v), p.IsCycle → Even p.length := by
  rw [SimpleGraph.isBipartite_iff_forall_even_length]
  refine ⟨fun h v p _ => h v p, fun h v p => ?_⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨u, c, hc, hco⟩ := exists_odd_isCycle p hodd
  exact (Nat.not_even_iff_odd.2 hco) (h u c hc)

/-- **Kőnig's theorem, in the form of Mathlib's TODO.** A simple graph is bipartite exactly when
it contains no copy of an odd cycle graph `C (2n + 1)`, `n ≥ 1`. (The TODO in Mathlib's
`Bipartite.lean` quantifies over all `n`, but `cycleGraph 1` is a single vertex, contained in
every nonempty graph; hence `1 ≤ n` here.) -/
theorem SimpleGraph.isBipartite_iff_forall_cycleGraph_free {V : Type*} {G : SimpleGraph V} :
    G.IsBipartite ↔ ∀ n, 1 ≤ n → (cycleGraph (2 * n + 1)).Free G := by
  rw [SimpleGraph.isBipartite_iff_forall_isCycle_even_length]
  constructor
  · intro h n hn hc
    obtain ⟨v, p, hp, hlen⟩ := (cycleGraph_isContained_iff (by omega)).1 hc
    have := h v p hp
    rw [hlen] at this
    exact (Nat.not_even_iff_odd.2 ⟨n, rfl⟩) this
  · intro h v p hp
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨n, hn⟩ := hodd
    have h3 := hp.three_le_length
    exact h n (by omega) ((cycleGraph_isContained_iff (by omega)).2 ⟨v, p, hp, hn⟩)
