import GraphClassics.Ore
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Logic.Relation

/-!
# The Bondy–Chvátal closure theorem

* `SimpleGraph.isHamiltonian_of_isHamiltonian_sup_edge` (Bondy–Chvátal lemma): if `u ≠ v` and
  `deg u + deg v ≥ n`, and `G` with the edge `uv` added is Hamiltonian, then so is `G`.
* `SimpleGraph.isHamiltonian_of_closure` (Bondy–Chvátal 1976): if `H` is obtained from `G` by
  repeatedly joining two non-adjacent vertices whose degree sum (in the current graph) is at
  least `n`, and `H` is Hamiltonian, then `G` is Hamiltonian. (In particular the closure of `G`
  is Hamiltonian iff `G` is; the converse direction is trivial since adding edges keeps a
  Hamiltonian cycle.)

## Proof

Take a Hamiltonian cycle of `G + uv` and rotate it to start at `u`. If it does not use `uv`, it
lies in `G`. Otherwise removing `uv` leaves a Hamiltonian path of `G` from `u` to `v` (or from
`v` to `u`), and the crossing argument from Ore's theorem closes it into a Hamiltonian cycle of
`G`, using `deg u + deg v ≥ n`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.BondyChvatal

open Finset SimpleGraph GraphClassics.Ore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cycle list can be rotated to start at any of its vertices. -/
lemma IsCycleList.rotate_to {G : SimpleGraph V} {c : List V} (hc : IsCycleList G c) {y : V}
    (hy : y ∈ c) : ∃ B : List V, IsCycleList G (y :: B) ∧ (y :: B).Perm c := by
  obtain ⟨⟨hnd, hch⟩, hne, hwrap⟩ := hc
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  have hperm : (y :: B ++ A).Perm (A ++ y :: B) := List.perm_append_comm
  cases A with
  | nil =>
    exact ⟨B, ⟨⟨by simpa using hnd, by simpa using hch⟩, List.cons_ne_nil _ _,
      by simpa using hwrap⟩, by simp⟩
  | cons a A =>
    refine ⟨B ++ a :: A, ⟨⟨hperm.nodup_iff.mpr hnd, ?_⟩, List.cons_ne_nil _ _, ?_⟩, hperm⟩
    · have hA := hch.left_of_append
      have hB := hch.right_of_append
      rw [← List.cons_append, List.isChain_append]
      refine ⟨hB, hA, fun x hx z hz => ?_⟩
      have hx' : x = (a :: A ++ y :: B).getLast hne := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y B), Option.mem_some_iff] at hx
        rw [← hx]
        simp
      have hz' : z = (a :: A ++ y :: B).head hne := by simp_all
      rw [hx', hz']
      exact hwrap
    · -- the new wrap edge is the old edge from the end of `a :: A` into `y`
      have hlast : (y :: (B ++ a :: A)).getLast (List.cons_ne_nil _ _) =
          (a :: A).getLast (List.cons_ne_nil _ _) := by
        simp
      rw [hlast, List.head_cons]
      have := hch
      rw [List.isChain_append] at this
      exact this.2.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) _ rfl

/-- The support of a Hamiltonian cycle, without its first vertex, is a cycle list through every
vertex. -/
lemma cycleList_of_isHamiltonianCycle {G : SimpleGraph V} {a : V} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) : IsCycleList G p.support.tail ∧ ∀ x, x ∈ p.support.tail := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one] at hp
  obtain ⟨hcyc, hcount⟩ := hp
  have hall : ∀ x, x ∈ p.support.tail := fun x =>
    List.count_pos_iff.mp (by rw [hcount x]; exact Nat.one_pos)
  have hne : p.support.tail ≠ [] := List.ne_nil_of_mem (hall a)
  have hch : (a :: p.support.tail).IsChain G.Adj := by
    rw [Walk.cons_tail_support]; exact p.isChain_adj_support
  refine ⟨⟨⟨hcyc.support_nodup, hch.tail⟩, hne, ?_⟩, hall⟩
  have hlast : p.support.tail.getLast hne = a := by
    rw [← List.getLast_cons (a := a) hne]
    simp only [Walk.cons_tail_support, Walk.getLast_support]
  rw [hlast]
  obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil hne
  simp only [hbt, List.head_cons]
  rw [hbt] at hch
  exact (List.isChain_cons_cons.mp hch).1

variable {G : SimpleGraph V} {u v : V}

lemma adj_of_adj_sup {x y : V} (h : (G ⊔ edge u v).Adj x y) (hx : x ≠ u) (hy : y ≠ u) :
    G.Adj x y := by
  rcases h with h | h
  · exact h
  · rw [edge_adj] at h
    rcases h.1 with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd rfl hx
    · exact absurd rfl hy

lemma adj_of_adj_sup' {x y : V} (h : (G ⊔ edge u v).Adj x y) (hy : y ≠ v) (hx : x ≠ v) :
    G.Adj x y := by
  rcases h with h | h
  · exact h
  · rw [edge_adj] at h
    rcases h.1 with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact absurd rfl hy
    · exact absurd rfl hx

/-- A `G + uv` chain avoiding `u` is a `G` chain. -/
lemma isChain_of_not_mem : ∀ l : List V, u ∉ l → l.IsChain (G ⊔ edge u v).Adj → l.IsChain G.Adj
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: t, hu, h => by
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨adj_of_adj_sup h.1 (fun e => hu (e ▸ List.mem_cons_self))
      (fun e => hu (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
    exact isChain_of_not_mem (b :: t) (fun h' => hu (List.mem_cons_of_mem _ h')) h.2

/-- The crossing step applied to a Hamiltonian path of `G` from `x` to `y`. -/
lemma isHamiltonian_of_path [DecidableRel G.Adj] {x : V} {m : List V} (hm : m ≠ [])
    (hp : IsPathList G (x :: m)) (hall : ∀ z, z ∈ x :: m) (h3 : 3 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ G.degree x + G.degree (m.getLast hm)) :
    ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  have hlen : (x :: m).length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hp.1]
    congr 1
    ext z
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hall z
  obtain ⟨c, hc, hcperm⟩ : ∃ c : List V, IsCycleList G c ∧ c.Perm (x :: m) := by
    by_cases hxy : G.Adj x (m.getLast hm)
    · refine ⟨x :: m, ⟨hp, List.cons_ne_nil _ _, ?_⟩, List.Perm.refl _⟩
      simpa [List.getLast_cons hm] using hxy.symm
    · exact exists_cycle_of_crossing hm hp (fun z _ => hall z) (fun z _ => hall z) hxy
        (hlen ▸ hdeg)
  have hall' : ∀ z, z ∈ c := fun z => hcperm.mem_iff.mpr (hall z)
  exact exists_isHamiltonianCycle_of_cycleList hc hall' (hcperm.length_eq ▸ hlen ▸ h3)

end GraphClassics.BondyChvatal

open GraphClassics.BondyChvatal GraphClassics.Ore SimpleGraph in
/-- **Bondy–Chvátal lemma**: if `deg u + deg v ≥ n` and `G + uv` is Hamiltonian, then `G` is
Hamiltonian. -/
theorem SimpleGraph.isHamiltonian_of_isHamiltonian_sup_edge {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    (hdeg : Fintype.card V ≤ G.degree u + G.degree v) (hH : (G ⊔ edge u v).IsHamiltonian) :
    G.IsHamiltonian := by
  by_cases hadj : G.Adj u v
  · rwa [sup_edge_of_adj G hadj] at hH
  intro hcard
  obtain ⟨a, p, hp⟩ := hH hcard
  -- `n ≥ 4`, since `u` and `v` are non-adjacent
  have hdu : G.degree u + 2 ≤ Fintype.card V := by
    rw [← card_neighborFinset_eq_degree]
    have : insert u (insert v (G.neighborFinset u)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_univ] at h1
    · exact h1
    · rw [mem_neighborFinset]; exact hadj
    · rw [Finset.mem_insert, mem_neighborFinset, not_or]
      exact ⟨huv, G.loopless.irrefl u⟩
  have hdv : G.degree v + 2 ≤ Fintype.card V := by
    rw [← card_neighborFinset_eq_degree]
    have : insert v (insert u (G.neighborFinset v)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_univ] at h1
    · exact h1
    · rw [mem_neighborFinset]; exact fun h => hadj h.symm
    · rw [Finset.mem_insert, mem_neighborFinset, not_or]
      exact ⟨huv.symm, G.loopless.irrefl v⟩
  have hn4 : 4 ≤ Fintype.card V := by omega
  obtain ⟨hc, hall⟩ := cycleList_of_isHamiltonianCycle hp
  obtain ⟨B, hB, hBperm⟩ := IsCycleList.rotate_to hc (hall u)
  have hallB : ∀ z, z ∈ u :: B := fun z => hBperm.mem_iff.mpr (hall z)
  have hlen : (u :: B).length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hB.1.1]
    congr 1
    ext z
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hallB z
  have huB : u ∉ B := (List.nodup_cons.mp hB.1.1).1
  have hBnd : B.Nodup := (List.nodup_cons.mp hB.1.1).2
  have hBne : B ≠ [] := by rintro rfl; simp at hlen; omega
  have hvB : v ∈ B := (List.mem_cons.mp (hallB v)).resolve_left huv.symm
  have hBchain : B.IsChain G.Adj := isChain_of_not_mem B huB hB.1.2.tail
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hBne
  have hwrap := hB.2.2
  simp only [List.head_cons, List.getLast_cons_cons] at hwrap
  have hlast_mem : (b :: B').getLast (List.cons_ne_nil _ _) ∈ b :: B' := List.getLast_mem _
  have hlast_ne_u : (b :: B').getLast (List.cons_ne_nil _ _) ≠ u := fun h => huB (h ▸ hlast_mem)
  have hB'len : 2 ≤ B'.length := by simp at hlen; omega
  by_cases hbv : b = v
  · -- the cycle starts `u, v, …`: the path `v, B', u` lies in `G`
    subst hbv
    have hB'ne : B' ≠ [] := by rintro rfl; simp at hB'len
    have hlast' : (b :: B').getLast (List.cons_ne_nil _ _) = B'.getLast hB'ne :=
      List.getLast_cons hB'ne
    have hvB' : b ∉ B' := (List.nodup_cons.mp hBnd).1
    have hlast_ne_v : B'.getLast hB'ne ≠ b := fun h => hvB' (h ▸ List.getLast_mem hB'ne)
    have hpath : IsPathList G (b :: (B' ++ [u])) := by
      refine ⟨?_, ?_⟩
      · have : (b :: (B' ++ [u])).Perm (u :: b :: B') := by
          rw [← List.cons_append]
          exact List.perm_append_singleton _ _
        exact this.nodup_iff.mpr hB.1.1
      · rw [← List.cons_append, List.isChain_append]
        refine ⟨hBchain, List.isChain_singleton _, fun x hx z hz => ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hz
        subst hx hz
        rw [hlast'] at hwrap ⊢
        exact adj_of_adj_sup' hwrap huv hlast_ne_v
    have hall' : ∀ z, z ∈ b :: (B' ++ [u]) := by
      intro z
      rcases List.mem_cons.mp (hallB z) with h | h
      · simp [h]
      · rcases List.mem_cons.mp h with h | h
        · simp [h]
        · simp [h]
    have hm : B' ++ [u] ≠ [] := by simp
    obtain ⟨x, q, hq⟩ := isHamiltonian_of_path hm hpath hall' (by omega)
      (by rw [List.getLast_append_singleton]; omega)
    exact ⟨x, q, hq⟩
  · by_cases hlv : (b :: B').getLast (List.cons_ne_nil _ _) = v
    · -- the cycle ends `…, v, u`: the path `u, b, B'` from `u` to `v` lies in `G`
      have hpath : IsPathList G (u :: b :: B') :=
        ⟨hB.1.1, List.isChain_cons_cons.mpr
          ⟨adj_of_adj_sup' (List.isChain_cons_cons.mp hB.1.2).1 hbv huv, hBchain⟩⟩
      obtain ⟨x, q, hq⟩ := isHamiltonian_of_path (List.cons_ne_nil _ _) hpath hallB (by omega)
        (by rw [hlv]; omega)
      exact ⟨x, q, hq⟩
    · -- the cycle avoids the edge `uv`
      have hcyc : IsCycleList G (u :: b :: B') :=
        ⟨⟨hB.1.1, List.isChain_cons_cons.mpr
          ⟨adj_of_adj_sup' (List.isChain_cons_cons.mp hB.1.2).1 hbv huv, hBchain⟩⟩,
          List.cons_ne_nil _ _, by
            rw [List.getLast_cons (List.cons_ne_nil _ _), List.head_cons]
            exact adj_of_adj_sup' hwrap huv hlv⟩
      have hall' : ∀ z, z ∈ u :: b :: B' := hallB
      exact exists_isHamiltonianCycle_of_cycleList hcyc hall' (hlen ▸ by omega)

open Classical in
/-- One closure step: join two distinct non-adjacent vertices with degree sum at least `n`. -/
def SimpleGraph.ClosureStep {V : Type*} [Fintype V] (G H : SimpleGraph V) : Prop :=
  ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ Fintype.card V ≤ G.degree u + G.degree v ∧ H = G ⊔ edge u v

/-- **Bondy–Chvátal closure theorem**: if `H` is reached from `G` by closure steps and `H` is
Hamiltonian, then `G` is Hamiltonian. -/
theorem SimpleGraph.isHamiltonian_of_closure {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (hGH : Relation.ReflTransGen SimpleGraph.ClosureStep G H)
    (hH : H.IsHamiltonian) : G.IsHamiltonian := by
  classical
  induction hGH using Relation.ReflTransGen.head_induction_on with
  | refl => exact hH
  | head hstep _ ih =>
    obtain ⟨u, v, huv, -, hdeg, rfl⟩ := hstep
    exact SimpleGraph.isHamiltonian_of_isHamiltonian_sup_edge _ huv (by convert hdeg) ih
