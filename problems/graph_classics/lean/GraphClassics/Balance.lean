import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Harary's balance theorem for signed graphs

A signed graph is a simple graph `G` with a sign on each edge, here `σ : Sym2 V → Bool` (`true`
for a negative edge). It is balanced when the vertices split into two camps with every negative
edge running between the camps and every positive edge inside one
(`GraphClassics.Balance.IsBalanced`). Harary's theorem (1953; Cartwright–Harary 1956):

* `GraphClassics.Balance.isBalanced_iff_forall_even`: `(G, σ)` is balanced exactly when every
  closed walk has an even number of negative edges (counted with multiplicity);
* `GraphClassics.Balance.isBalanced_iff_forall_isCycle_even`: exactly when every cycle has an
  even number of negative edges.

With every edge negative this is Kőnig's characterization of bipartite graphs.

## Proof

Along an edge the camp changes exactly when the edge is negative, so a closed walk crosses an even
number of negative edges. Conversely, fix a vertex in each connected component and put each vertex
in the camp given by the parity of the negative edges on some walk to it; two walks differ by a
closed walk, so the parity is well defined, and an edge changes it exactly when negative. A
shortest closed walk with an odd number of negative edges is a cycle: a closed walk of length 2
uses one edge twice, and a repeated vertex would split it into two shorter closed walks, one of
them odd.
-/

namespace GraphClassics.Balance

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (σ : Sym2 V → Bool)

/-- The number of negative edges of a walk, with multiplicity. -/
def negCount {u v : V} (p : G.Walk u v) : ℕ := p.edges.countP σ

/-- `(G, σ)` is balanced: some 2-camp assignment `f` makes exactly the negative edges run between
camps. -/
def IsBalanced (G : SimpleGraph V) : Prop :=
  ∃ f : V → Bool, ∀ u v, G.Adj u v → σ s(u, v) = xor (f u) (f v)

variable {σ}

lemma negCount_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    negCount σ (Walk.cons h p) = negCount σ p + if σ s(u, v) then 1 else 0 := by
  simp [negCount, Walk.edges_cons, List.countP_cons]

lemma negCount_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    negCount σ (p.append q) = negCount σ p + negCount σ q := by
  simp [negCount, Walk.edges_append, List.countP_append]

lemma negCount_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    negCount σ (p.copy hu hv) = negCount σ p := by
  simp [negCount]

lemma negCount_reverse {u v : V} (p : G.Walk u v) : negCount σ p.reverse = negCount σ p := by
  simp [negCount, Walk.edges_reverse, List.countP_reverse]

lemma negCount_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    negCount σ (p.concat h) = negCount σ p + if σ s(v, w) then 1 else 0 := by
  simp [negCount, Walk.edges_concat, List.countP_append]

/-- In a balanced signed graph, a walk has an even number of negative edges exactly when its ends
are in the same camp. -/
lemma even_negCount_iff {f : V → Bool} (hf : ∀ u v, G.Adj u v → σ s(u, v) = xor (f u) (f v))
    {u v : V} (p : G.Walk u v) : Even (negCount σ p) ↔ f u = f v := by
  induction p with
  | nil => simp [negCount]
  | @cons a b c h p ih =>
    rw [negCount_cons, hf a b h]
    cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
      simp_all [Nat.even_add_one]

/-- **Harary's balance theorem, closed-walk form**: a signed graph is balanced exactly when every
closed walk has an even number of negative edges. -/
theorem isBalanced_iff_forall_even :
    IsBalanced σ G ↔ ∀ v (p : G.Walk v v), Even (negCount σ p) := by
  constructor
  · rintro ⟨f, hf⟩ v p
    exact (even_negCount_iff hf p).2 rfl
  · intro h
    classical
    let r : G.ConnectedComponent → V := fun C => C.out
    have hr : ∀ v, G.Reachable (r (G.connectedComponentMk v)) v := fun v =>
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
    let w : ∀ v, G.Walk (r (G.connectedComponentMk v)) v := fun v => (hr v).some
    refine ⟨fun v => decide (Odd (negCount σ (w v))), fun u v huv => ?_⟩
    have heq : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.2 huv.reachable
    let q : G.Walk (r (G.connectedComponentMk v)) (r (G.connectedComponentMk v)) :=
      (((w u).copy (congrArg r heq) rfl).concat huv).append (w v).reverse
    have hq := h _ q
    simp only [q, negCount_append, negCount_concat, negCount_copy, negCount_reverse] at hq
    show σ s(u, v) = xor (decide (Odd (negCount σ (w u)))) (decide (Odd (negCount σ (w v))))
    generalize negCount σ (w u) = a at hq ⊢
    generalize negCount σ (w v) = b at hq ⊢
    cases hs : σ s(u, v) <;> rw [hs] at hq <;>
      rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
      simp_all [Nat.even_add, Nat.even_add_one, ← Nat.not_even_iff_odd]

lemma countP_split {α : Type*} (p : α → Bool) (l : List α) {i j : ℕ} (hij : i ≤ j) :
    l.countP p = (l.take i).countP p + ((l.drop i).take (j - i)).countP p +
      (l.drop j).countP p := by
  conv_lhs => rw [← List.take_append_drop i l, ← List.take_append_drop (j - i) (l.drop i)]
  rw [List.drop_drop, show i + (j - i) = j by omega, List.countP_append, List.countP_append]
  omega

/-- A closed walk of length 2 uses one edge twice. -/
lemma even_negCount_of_length_two {u : V} (c : G.Walk u u) (h : c.length = 2) :
    Even (negCount σ c) := by
  match c with
  | .nil => simp at h
  | .cons _ .nil => simp at h
  | .cons _ (.cons _ .nil) =>
    simp only [negCount, Walk.edges_cons, Walk.edges_nil, Sym2.eq_swap (a := u),
      List.countP_cons, List.countP_nil]
    split_ifs <;> decide
  | .cons _ (.cons _ (.cons _ _)) => simp at h

/-- A shortest closed walk with an odd number of negative edges is a cycle. -/
lemma exists_odd_isCycle {v : V} (p : G.Walk v v) (hp : Odd (negCount σ p)) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ Odd (negCount σ c) := by
  classical
  have hex : ∃ n, ∃ u, ∃ c : G.Walk u u, c.length = n ∧ Odd (negCount σ c) :=
    ⟨_, v, p, rfl, hp⟩
  obtain ⟨u, c, hcn, hodd⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ∀ u (c : G.Walk u u), c.length = m →
      ¬ Odd (negCount σ c) :=
    fun m hm u c hc ho => Nat.find_min hex hm ⟨u, c, hc, ho⟩
  generalize Nat.find hex = n at hcn hodd hmin
  subst hcn
  refine ⟨u, c, ?_, hodd⟩
  have hpos : 0 < c.length := by
    by_contra h0
    have : c.edges = [] := by
      rw [← List.length_eq_zero_iff, Walk.length_edges]
      omega
    simp [negCount, this] at hodd
  have h3 : 3 ≤ c.length := by
    by_contra hlt
    rcases (show c.length = 1 ∨ c.length = 2 by omega) with h1 | h2
    · have hadj := c.adj_getVert_succ (i := 0) hpos
      rw [zero_add, show 1 = c.length from h1.symm, Walk.getVert_length, Walk.getVert_zero] at hadj
      exact G.loopless.irrefl u hadj
    · exact (Nat.not_even_iff_odd.2 hodd) (even_negCount_of_length_two c h2)
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, h3⟩
  rw [← Walk.IsPath.getVert_injOn_iff]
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
    have hsum : negCount σ c₁ + negCount σ c₂ = negCount σ c := by
      simp only [c₁, c₂, negCount_append, negCount_copy]
      simp only [negCount, Walk.edges_take, Walk.edges_drop]
      rw [countP_split σ c.edges hij.le]
      omega
    rcases Nat.even_or_odd (negCount σ c₁) with he | ho
    · refine hmin c₂.length (by omega) u c₂ rfl ?_
      have : Odd (negCount σ c₁ + negCount σ c₂) := hsum ▸ hodd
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

/-- **Harary's balance theorem** (1953): a signed graph is balanced exactly when every cycle has
an even number of negative edges. -/
theorem isBalanced_iff_forall_isCycle_even :
    IsBalanced σ G ↔ ∀ v (p : G.Walk v v), p.IsCycle → Even (negCount σ p) := by
  rw [isBalanced_iff_forall_even]
  refine ⟨fun h v p _ => h v p, fun h v p => ?_⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨u, c, hc, hco⟩ := exists_odd_isCycle p hodd
  exact (Nat.not_even_iff_odd.2 hco) (h u c hc)

/-- With every edge negative, balance is bipartiteness. -/
theorem isBalanced_true_iff : IsBalanced (fun _ => true) G ↔ G.IsBipartite := by
  constructor
  · rintro ⟨f, hf⟩
    refine (SimpleGraph.Coloring.mk f fun {u v} huv h => ?_).colorable.mono (by simp)
    have := hf u v huv
    rw [h] at this
    simp at this
  · intro hG
    have c : G.Coloring Bool := hG.toColoring (by simp)
    refine ⟨c, fun u v huv => ?_⟩
    have := c.valid huv
    cases hu : c u <;> cases hv : c v <;> simp_all

end GraphClassics.Balance
