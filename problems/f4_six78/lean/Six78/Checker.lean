import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A verified cycle-length checker for graphs given by neighbour tables

A graph on `Fin n` is given by a table `T : List (List ℕ)`: row `i` lists the neighbours of `i`.
`graph n T` is the symmetric, loopless closure of the table (`SimpleGraph.fromRel`), so it is a
`SimpleGraph` whatever the table says; `symmB n T` checks that the table is already symmetric.

* `noCyc n T (L + 1)`: for every vertex `m`, no simple path of length `L` that starts at `m` and uses
  only vertices above `m` ends at a neighbour of `m`. `noCyc_sound`: if it returns `true`, the graph has
  no cycle (`Walk.IsCycle`) of length `L + 1`. Proof: rotate the cycle to its least vertex.
* `distB n T D`: the table `D` satisfies `D u u = 0`, `D u v ≠ 0` for `u ≠ v`, `D u v ≤ D w v + 1` for
  every neighbour `w` of `u`, and some neighbour attains it. `dist_eq`: then `D` is `SimpleGraph.dist`.
* `wiener G = ∑ u, ∑ v, G.dist u v`, invariant under graph isomorphism (`wiener_congr`).

All checks are `Bool` functions by structural recursion, meant to be evaluated by the kernel
(`decide +kernel`), not by compiled code.
-/

namespace Six78

open SimpleGraph

/-- Neighbours of `x` in the table `T`. -/
def nb (T : List (List ℕ)) (x : ℕ) : List ℕ := T.getD x []

/-- The graph of a table: `i ~ j` iff `i ≠ j` and the table lists one in the row of the other. -/
def graph (n : ℕ) (T : List (List ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (j : ℕ) ∈ nb T i

instance (n : ℕ) (T : List (List ℕ)) : DecidableRel (graph n T).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((j : ℕ) ∈ nb T i ∨ (i : ℕ) ∈ nb T j)))

/-- The table is symmetric on `0, …, n - 1`. -/
def symmB (n : ℕ) (T : List (List ℕ)) : Bool :=
  (List.range n).all fun i => (nb T i).all fun j => (nb T j).contains i

variable {n : ℕ} {T : List (List ℕ)}

theorem mem_nb_of_adj (hs : symmB n T = true) {u x : Fin n} (h : (graph n T).Adj u x) :
    (x : ℕ) ∈ nb T u := by
  rcases h with ⟨-, h | h⟩
  · exact h
  · simp only [symmB, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hs
    exact hs x x.2 u h

/-! ### Cycles -/

/-- Extend a reversed path (head = current end) by every neighbour above `m` not yet on it. -/
def ext (T : List (List ℕ)) (m : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | x :: p => ((nb T x).filter fun w => decide (m < w) && !((x :: p).contains w)).map (· :: x :: p)

/-- Reversed simple paths of length `k` from `m` through vertices above `m`. -/
def paths (T : List (List ℕ)) (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[m]]
  | k + 1 => (paths T m k).flatMap (ext T m)

/-- No path of `paths T m (L - 1)` ends at a neighbour of `m`. -/
def cycAt (T : List (List ℕ)) (L m : ℕ) : Bool :=
  (paths T m (L - 1)).all fun p => !((nb T (p.headD m)).contains m)

/-- `cycAt` holds at every vertex. -/
def noCyc (n : ℕ) (T : List (List ℕ)) (L : ℕ) : Bool :=
  (List.range n).all (cycAt T L)

/-- Glue for checks split into one kernel evaluation per vertex. -/
theorem noCyc_of_forall {L : ℕ} (h : ∀ m < n, cycAt T L m = true) : noCyc n T L = true := by
  simpa [noCyc, List.all_eq_true] using h

theorem mem_paths (hs : symmB n T = true) (m : Fin n) :
    ∀ {u : Fin n} (w : (graph n T).Walk u m), w.support.Nodup → (∀ x ∈ w.support, m ≤ x) →
      w.support.map Fin.val ∈ paths T m w.length
  | _, .nil, _, _ => by simp [paths]
  | u, .cons (v := x) h w, hnd, hge => by
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have ih := mem_paths hs m w hnd.2 fun y hy => hge y (List.mem_cons_of_mem _ hy)
    rw [Walk.length_cons, paths, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    have hux : (u : ℕ) ∈ nb T x := mem_nb_of_adj hs h.symm
    have hmu : m < u := by
      refine lt_of_le_of_ne (hge u List.mem_cons_self) ?_
      rintro rfl
      exact hnd.1 w.end_mem_support
    have hnot : (u : ℕ) ∉ w.support.map Fin.val := by
      rw [List.mem_map]
      rintro ⟨y, hy, hyu⟩
      exact hnd.1 (Fin.ext hyu ▸ hy)
    obtain ⟨rest, hrest⟩ : ∃ rest, w.support = x :: rest := ⟨_, w.cons_tail_support.symm⟩
    rw [hrest] at ih hnot
    rw [Walk.support_cons, hrest]
    simp only [List.map_cons] at ih hnot ⊢
    rw [Six78.ext]
    refine List.mem_map.2 ⟨u, List.mem_filter.2 ⟨hux, ?_⟩, rfl⟩
    have h1 : ((x : ℕ) :: rest.map Fin.val).contains (u : ℕ) = false := by
      rw [Bool.eq_false_iff]
      exact fun hc => hnot (List.contains_iff_mem.1 hc)
    rw [h1, Bool.not_false, Bool.and_true, decide_eq_true_eq]
    exact hmu

/-- **Soundness of `noCyc`.** -/
theorem noCyc_sound (hs : symmB n T = true) (L : ℕ) (hc : noCyc n T (L + 1) = true) {v : Fin n}
    (c : (graph n T).Walk v v) (hcyc : c.IsCycle) : c.length ≠ L + 1 := by
  have hne : c.support.toFinset.Nonempty := ⟨v, by simp⟩
  set m := c.support.toFinset.min' hne with hmdef
  have hm : m ∈ c.support := by simpa using c.support.toFinset.min'_mem hne
  have hmin : ∀ x ∈ (c.rotate m hm).support, m ≤ x := fun x hx =>
    c.support.toFinset.min'_le x (by simpa using (Walk.mem_support_rotate_iff c m hm).1 hx)
  rw [← Walk.length_rotate c m hm]
  have key : ∀ c' : (graph n T).Walk m m, c'.IsCycle → (∀ x ∈ c'.support, m ≤ x) →
      c'.length ≠ L + 1 := by
    intro c' hc' hge hlen
    cases c' with
    | nil => exact Walk.not_isCycle_nil hc'
    | cons h w =>
      rename_i x
      rw [Walk.cons_isCycle_iff] at hc'
      rw [Walk.length_cons, Nat.add_right_cancel_iff] at hlen
      have hp := mem_paths hs m w hc'.1.support_nodup
        fun y hy => hge y (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hy)
      rw [hlen] at hp
      simp only [noCyc, cycAt, List.all_eq_true, List.mem_range, Nat.add_sub_cancel] at hc
      have := hc m m.2 _ hp
      obtain ⟨rest, hrest⟩ : ∃ rest, w.support = x :: rest := ⟨_, w.cons_tail_support.symm⟩
      rw [hrest, List.map_cons, List.headD_cons] at this
      have h2 : (nb T x).contains m = true := List.contains_iff_mem.2 (mem_nb_of_adj hs h.symm)
      rw [h2] at this
      exact absurd this (by decide)
  exact key _ (hcyc.rotate hm) hmin

/-! ### Distances -/

/-- Entry `(u, v)` of a distance table. -/
def dT (D : List (List ℕ)) (u v : ℕ) : ℕ := (D.getD u []).getD v 0

/-- `D` satisfies the local characterisation of graph distance. -/
def distB (n : ℕ) (T D : List (List ℕ)) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    ((dT D u v == 0) == (u == v)) &&
    (nb T u).all (fun w => decide (dT D u v ≤ dT D w v + 1)) &&
    (u == v || (nb T u).any fun w => decide (w < n) && dT D w v + 1 == dT D u v)

theorem distB_spec (h : distB n T D = true) (u v : Fin n) :
    (dT D u v = 0 ↔ u = v) ∧ (∀ w ∈ nb T u, dT D u v ≤ dT D w v + 1) ∧
      (u ≠ v → ∃ w ∈ nb T u, w < n ∧ dT D w v + 1 = dT D u v) := by
  simp only [distB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h u u.2 v v.2
  refine ⟨?_, h2, ?_⟩
  · rw [Fin.ext_iff]
    simpa using h1
  · intro huv
    rcases h3 with h3 | ⟨w, hw, h3⟩
    · exact absurd (Fin.ext h3) huv
    · exact ⟨w, hw, by simpa using h3⟩

theorem dT_le_length (hs : symmB n T = true) (h : distB n T D = true) :
    ∀ {u v : Fin n} (p : (graph n T).Walk u v), dT D u v ≤ p.length
  | _, _, .nil => ((distB_spec h _ _).1.2 rfl).le
  | u, y, .cons (v := x) ha p => by
    have := (distB_spec h u y).2.1 _ (mem_nb_of_adj hs ha)
    have := dT_le_length hs h p
    simp only [Walk.length_cons]
    omega

theorem exists_walk (h : distB n T D = true) :
    ∀ (k : ℕ) (u v : Fin n), dT D u v = k → ∃ p : (graph n T).Walk u v, p.length = k
  | 0, u, v, hk => by
    obtain rfl := (distB_spec h u v).1.1 hk
    exact ⟨.nil, rfl⟩
  | k + 1, u, v, hk => by
    have huv : u ≠ v := by
      intro e; have := ((distB_spec h u v).1).2 e; omega
    obtain ⟨w, hw, hwn, hd⟩ := (distB_spec h u v).2.2 huv
    change dT D w v + 1 = dT D u v at hd
    obtain ⟨p, hp⟩ := exists_walk h k ⟨w, hwn⟩ v (by change dT D w v = k; omega)
    have hadj : (graph n T).Adj u ⟨w, hwn⟩ := by
      refine ⟨?_, Or.inl hw⟩
      intro e
      have e' : (u : ℕ) = w := congrArg Fin.val e
      rw [e'] at hd
      omega
    exact ⟨.cons hadj p, by simp [hp]⟩

/-- **The distance table is the graph distance.** -/
theorem dist_eq (hs : symmB n T = true) (h : distB n T D = true) (u v : Fin n) :
    (graph n T).dist u v = dT D u v := by
  obtain ⟨p, hp⟩ := exists_walk h _ u v rfl
  refine le_antisymm (hp ▸ dist_le p) ?_
  obtain ⟨q, hq⟩ := (Walk.reachable p).exists_walk_length_eq_dist
  exact hq ▸ dT_le_length hs h q

/-- A checked distance table makes the graph connected. -/
theorem connected (hn : 0 < n) (h : distB n T D = true) : (graph n T).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Connected.mk fun u v => (exists_walk h _ u v rfl).choose.reachable

/-! ### The Wiener index, an isomorphism invariant -/

/-- Sum of `G.dist u v` over all ordered pairs. -/
noncomputable def wiener {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := ∑ u, ∑ v, G.dist u v

theorem dist_le_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (u v : V) : H.dist (f u) (f v) ≤ G.dist u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    calc H.dist (f u) (f v) ≤ (p.map f.toHom).length := dist_le _
      _ = G.dist u v := by simp [hp]
  · have hr' : ¬ H.Reachable (f u) (f v) := fun ⟨q⟩ => hr ⟨by
      simpa using q.map f.symm.toHom⟩
    simp [dist_eq_zero_of_not_reachable hr']

theorem dist_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u v : V) :
    H.dist (f u) (f v) = G.dist u v := by
  refine le_antisymm (dist_le_of_iso f u v) ?_
  simpa using dist_le_of_iso f.symm (f u) (f v)

theorem wiener_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) : wiener H = wiener G := by
  unfold wiener
  rw [← Equiv.sum_comp f.toEquiv]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp f.toEquiv]
  exact Finset.sum_congr rfl fun v _ => dist_iso f u v

/-- The Wiener index computed from a checked distance table. -/
theorem wiener_eq (hs : symmB n T = true) (h : distB n T D = true) :
    wiener (graph n T) = ∑ u : Fin n, ∑ v : Fin n, dT D u v := by
  unfold wiener
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => dist_eq hs h u v

end Six78
