import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# A kernel-checkable completion search for cubic graphs of large girth

A partial graph on `Fin n` is stored as one natural number `m`: bit `n * x + y` set means `x` lists `y`.
`stateGraph n m` joins `x ≠ y` when each lists the other. The search only ever adds both bits of an edge, so
its tables are symmetric (`Symm`), and then "`x` lists `y`" is exactly adjacency.

`search n r f m` (fuel `f`) takes the least vertex `u` that lists fewer than `3` vertices and tries, as the
next edge at `u`, every `w` that lists fewer than `3` vertices and that the table cannot reach from `u` in at
most `r` steps (`ball`, a bitmask breadth-first search). It returns `true` when no branch reaches a table in
which every vertex lists at least `3`. Everything it evaluates is a natural-number bit operation, which the
kernel computes with GMP, so `decide +kernel` can run it.

`search_sound`: if `search n r f m = true` and `m` is symmetric, there is no cubic graph `H ≥ stateGraph n m`
all of whose cycles are longer than `r + 1`.

## Proof

Let `H` be such a graph and `u` the vertex chosen. `H` gives `u` three neighbours and the partial graph `S`
fewer, so some `H`-neighbour `w` of `u` is not an `S`-neighbour. `w` has `S`-degree `< 3`: otherwise its
`S`-neighbours are all of its `H`-neighbours, `u` among them. If the ball test reached `w`, a walk from `u` to
`w` of length `≤ r` in `S` shortens to a path, and that path plus the `H`-edge `wu` (not an `S`-edge) is a
cycle of `H` of length `≤ r + 1`. So the search recursed on `S + uw ≤ H`, which is again symmetric
(`w ≠ u` because `u` is in its own ball), and induction on the fuel finishes. Only the soundness of the
Boolean tests is used, never their completeness.
-/

namespace GraphClassics.MooreSearch

open SimpleGraph

/-- Bit `n * x + y` of `m`: in the table `m`, `x` lists `y`. -/
abbrev lists (n m x y : ℕ) : Prop := m.testBit (n * x + y) = true

/-- `x ≠ y` and each lists the other. -/
def stateGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ lists n m x y ∧ lists n m y x
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n m : ℕ) : DecidableRel (stateGraph n m).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The table is symmetric and lists no loops. -/
def Symm (n m : ℕ) : Prop := ∀ x y : Fin n, lists n m x y → x ≠ y ∧ lists n m y x

/-- How many vertices `x` lists. -/
def deg (n m x : ℕ) : ℕ := ((List.range n).filter fun y => m.testBit (n * x + y)).length

/-- `x` lists fewer than `3` vertices. -/
def isOpen (n m x : ℕ) : Bool := Nat.blt (deg n m x) 3

/-- Add the edge `uw` to the table. -/
def addEdge (n m u w : ℕ) : ℕ := m ||| 2 ^ (n * u + w) ||| 2 ^ (n * w + u)

/-- Row `x` of the table as a bitmask over `Fin n`. -/
def row (n m x : ℕ) : ℕ := (m >>> (n * x)) % 2 ^ n

/-- One breadth-first step: add the rows of the members of `b`. -/
def stepB (n m b : ℕ) : ℕ :=
  (List.range n).foldl (fun acc x => if b.testBit x then acc ||| row n m x else acc) b

/-- The vertices listed within `k` steps of `u`, as a bitmask. -/
def ball (n m : ℕ) : ℕ → ℕ → ℕ
  | 0, u => 2 ^ u
  | k + 1, u => stepB n m (ball n m k u)

/-- `true`: no completion of the table to one in which every vertex lists `3` avoids the pruned edges.
Only the vertices of `L` are scanned; the soundness theorem asks that every other vertex already has all
of its edges. -/
def search (n r : ℕ) (L : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m =>
    match L.find? (isOpen n m) with
    | none => false
    | some u =>
      L.all fun w => (ball n m r u).testBit w || !isOpen n m w || search n r L f (addEdge n m u w)

/-- Parent in the breadth-first labelling of the cubic tree: `1, 2, 3` hang from `0`, and from `4` on
the children of `p` are `2p + 2` and `2p + 3`. -/
def treePar (v : ℕ) : ℕ := if v ≤ 3 then 0 else 1 + (v - 4) / 2

/-- The cubic tree on `0, …, n - 1` (every `v ≥ 1` joined to `treePar v`) as a bit table. -/
def treeMask (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc v => if v = 0 then acc else addEdge n acc (treePar v) v) 0

/-- One level of the search unfolded, so that a large run can be checked one branch at a time. -/
lemma search_succ_of {n r f m u : ℕ} {L : List ℕ} (hu : L.find? (isOpen n m) = some u)
    (h : ∀ w ∈ L,
      ((ball n m r u).testBit w || !isOpen n m w || search n r L f (addEdge n m u w)) = true) :
    search n r L (f + 1) m = true := by
  simp only [search, hu]
  exact List.all_eq_true.mpr h

/-! ### Soundness of the Boolean pieces -/

lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

lemma deg_eq {n m : ℕ} (hm : Symm n m) (x : Fin n) : deg n m x = (stateGraph n m).degree x := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hfil : (Finset.univ.filter fun y => (stateGraph n m).Adj x y) =
      Finset.univ.filter fun y : Fin n => m.testBit (n * x + y) = true := by
    refine Finset.filter_congr fun y _ => ?_
    show (x ≠ y ∧ lists n m x y ∧ lists n m y x) ↔ _
    exact ⟨fun h => h.2.1, fun h => ⟨(hm x y h).1, h, (hm x y h).2⟩⟩
  rw [hfil]
  change _ = ((List.finRange n).filter fun y : Fin n => decide (m.testBit (n * x + y) = true)).length
  rw [deg, ← map_val_finRange, List.filter_map, List.length_map]
  simp [Function.comp_def]

lemma eq_of_mul_add {n a b c d : ℕ} (hb : b < n) (hd : d < n) (h : n * a + b = n * c + d) :
    a = c ∧ b = d := by
  have h1 : (n * a + b) % n = (n * c + d) % n := by rw [h]
  have h2 : (n * a + b) / n = (n * c + d) / n := by rw [h]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hd] at h1
  have hn : 0 < n := by omega
  rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.mul_add_div hn, Nat.div_eq_of_lt hd] at h2
  omega

lemma testBit_row {n m x y : ℕ} (h : (row n m x).testBit y = true) :
    y < n ∧ m.testBit (n * x + y) = true := by
  simp only [row, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h

lemma testBit_foldl {n m b y : ℕ} :
    ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun acc x => if b.testBit x then acc ||| row n m x else acc) acc).testBit y = true ↔
      acc.testBit y = true ∨ ∃ x ∈ l, b.testBit x = true ∧ (row n m x).testBit y = true := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hb : b.testBit x = true
    · simp only [hb, ite_true, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨z, hz, hz'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, Or.inl rfl, hb, h⟩
        · exact Or.inr ⟨z, Or.inr hz, hz'⟩
      · rintro (h | ⟨z, rfl | hz, hz'⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hz'.2)
        · exact Or.inr ⟨z, hz, hz'⟩
    · simp only [hb, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · rintro (h | ⟨z, hz, hz'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨z, Or.inr hz, hz'⟩
      · rintro (h | ⟨z, rfl | hz, hz'⟩)
        · exact Or.inl h
        · exact absurd hz'.1 hb
        · exact Or.inr ⟨z, hz, hz'⟩

lemma testBit_stepB {n m b y : ℕ} (h : (stepB n m b).testBit y = true) :
    b.testBit y = true ∨ ∃ x < n, b.testBit x = true ∧ y < n ∧ m.testBit (n * x + y) = true := by
  rcases (testBit_foldl _ _).mp h with h | ⟨x, hx, hb, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, List.mem_range.mp hx, hb, testBit_row hr⟩

lemma testBit_stepB_of {n m b y : ℕ} (h : b.testBit y = true) : (stepB n m b).testBit y = true :=
  (testBit_foldl _ _).mpr (Or.inl h)

lemma mem_ball_self (n m u : ℕ) : ∀ k, (ball n m k u).testBit u = true
  | 0 => by simp [ball]
  | k + 1 => testBit_stepB_of (mem_ball_self n m u k)

/-- In a symmetric table, every vertex in the ball is reached by a walk of the partial graph of length at
most the radius. -/
lemma walk_of_ball {n m : ℕ} (hm : Symm n m) (u : Fin n) :
    ∀ (k : ℕ) (y : Fin n), (ball n m k u).testBit y = true →
      ∃ p : (stateGraph n m).Walk u y, p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro y h
    simp only [ball, Nat.testBit_two_pow, decide_eq_true_eq] at h
    have : u = y := Fin.ext h
    subst this
    exact ⟨Walk.nil, le_rfl⟩
  | succ k ih =>
    intro y h
    rcases testBit_stepB h with h | ⟨x, hx, hb, -, hl⟩
    · obtain ⟨p, hp⟩ := ih y h
      exact ⟨p, by omega⟩
    · obtain ⟨p, hp⟩ := ih ⟨x, hx⟩ hb
      have hs := hm ⟨x, hx⟩ y hl
      have hadj : (stateGraph n m).Adj ⟨x, hx⟩ y := ⟨hs.1, hl, hs.2⟩
      exact ⟨p.concat hadj, by simp; omega⟩

lemma lists_addEdge {n m : ℕ} {u w : Fin n} (a b : Fin n) (hab : lists n (addEdge n m u w) a b) :
    lists n m a b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by
  simp only [lists, addEdge, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at hab
  rcases hab with (hab | hab) | hab
  · exact Or.inl hab
  · obtain ⟨h1, h2⟩ := eq_of_mul_add w.isLt b.isLt hab
    exact Or.inr (Or.inl ⟨(Fin.ext h1).symm, (Fin.ext h2).symm⟩)
  · obtain ⟨h1, h2⟩ := eq_of_mul_add u.isLt b.isLt hab
    exact Or.inr (Or.inr ⟨(Fin.ext h1).symm, (Fin.ext h2).symm⟩)

lemma lists_addEdge_self {n m : ℕ} (u w : Fin n) :
    lists n (addEdge n m u w) u w ∧ lists n (addEdge n m u w) w u := by
  simp [lists, addEdge, Nat.testBit_or, Nat.testBit_two_pow]

lemma symm_addEdge {n m : ℕ} (hm : Symm n m) {u w : Fin n} (huw : u ≠ w) :
    Symm n (addEdge n m u w) := by
  intro x y hxy
  have hself := lists_addEdge_self (m := m) u w
  rcases lists_addEdge x y hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨(hm x y h).1, ?_⟩
    have := (hm x y h).2
    simp only [lists, addEdge, Nat.testBit_or, Bool.or_eq_true] at this ⊢
    exact Or.inl (Or.inl this)
  · exact ⟨huw, hself.2⟩
  · exact ⟨huw.symm, hself.1⟩

lemma adj_addEdge {n m : ℕ} {u w x y : Fin n} (h : (stateGraph n (addEdge n m u w)).Adj x y)
    (hm : Symm n m) : (stateGraph n m).Adj x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  obtain ⟨hxy, h, -⟩ := h
  rcases lists_addEdge x y h with h | h | h
  · exact Or.inl ⟨hxy, h, (hm x y h).2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma stateGraph_le_addEdge {n m : ℕ} (u w : ℕ) : stateGraph n m ≤ stateGraph n (addEdge n m u w) := by
  intro x y h
  refine ⟨h.1, ?_, ?_⟩ <;>
  · simp only [lists, addEdge, Nat.testBit_or, Bool.or_eq_true]
    exact Or.inl (Or.inl (by first | exact h.2.1 | exact h.2.2))

/-! ### The search step -/

variable {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]

lemma exists_new_nbr {S : SimpleGraph (Fin n)} [DecidableRel S.Adj] {u : Fin n}
    (hH : H.degree u = 3) (hS : S.degree u < 3) : ∃ w, H.Adj u w ∧ ¬ S.Adj u w := by
  by_contra hc
  push Not at hc
  have hsub : H.neighborFinset u ⊆ S.neighborFinset u := by
    intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hc w hw
  have := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at this
  omega

lemma degree_lt_of_new_nbr {S : SimpleGraph (Fin n)} [DecidableRel S.Adj] (hSH : S ≤ H) {u w : Fin n}
    (hH : H.degree w = 3) (huw : H.Adj u w) (hS : ¬ S.Adj u w) : S.degree w < 3 := by
  by_contra hc
  have hsub : S.neighborFinset w ⊆ H.neighborFinset w := by
    intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact hSH hx
  have hcard : (H.neighborFinset w).card ≤ (S.neighborFinset w).card := by
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : u ∈ H.neighborFinset w := (mem_neighborFinset _ _ _).mpr huw.symm
  rw [← heq, mem_neighborFinset] at this
  exact hS this.symm

/-- A vertex whose degree in `S ≤ H` already equals its degree in `H` has no new neighbours. -/
lemma adj_of_degree_le {S : SimpleGraph (Fin n)} [DecidableRel S.Adj] (hSH : S ≤ H) {x y : Fin n}
    (hd : H.degree x ≤ S.degree x) (h : H.Adj x y) : S.Adj x y := by
  have hsub : S.neighborFinset x ⊆ H.neighborFinset x := by
    intro z hz
    rw [mem_neighborFinset] at hz ⊢
    exact hSH hz
  have hcard : (H.neighborFinset x).card ≤ (S.neighborFinset x).card := by
    rwa [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : y ∈ H.neighborFinset x := (mem_neighborFinset _ _ _).mpr h
  rwa [← heq, mem_neighborFinset] at this

omit [DecidableRel H.Adj] in
/-- A short walk of the partial graph closes a short cycle with a new edge of `H`. -/
lemma short_cycle {S : SimpleGraph (Fin n)} (hSH : S ≤ H) {u w : Fin n} (huw : H.Adj u w)
    (hS : ¬ S.Adj u w) (p : S.Walk u w) : ∃ (a : Fin n) (c : H.Walk a a), c.IsCycle ∧
      c.length ≤ p.length + 1 := by
  classical
  let q := (p.bypass).mapLe hSH
  have hq : q.IsPath := (p.bypass_isPath).mapLe hSH
  have hlen : q.length ≤ p.length := by
    simp only [q, Walk.length_mapLe]
    exact p.length_bypass_le_length
  refine ⟨w, Walk.cons huw.symm q, ?_, by simp; omega⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hq, fun he => hS ?_⟩
  simp only [q, Walk.mapLe, Walk.edges_map, List.mem_map] at he
  obtain ⟨e, he, hee⟩ := he
  have he' := p.edges_bypass_subset_edges he
  have hid : (⇑(Hom.ofLE hSH) : Fin n → Fin n) = id := rfl
  rw [hid, Sym2.map_id, id_eq] at hee
  subst hee
  exact (p.adj_of_mem_edges he').symm

/-- **Soundness.** If the search returns `true` on a symmetric table, and every vertex outside `L` already
has all of its `H`-edges, then no cubic graph `H` containing the partial graph has all cycles longer than
`r + 1`. -/
theorem search_sound (r : ℕ) (L : List ℕ) (hLn : ∀ x ∈ L, x < n) :
    ∀ (f m : ℕ), search n r L f m = true → Symm n m → stateGraph n m ≤ H →
      (∀ x : Fin n, (x : ℕ) ∉ L → ∀ y, H.Adj x y → (stateGraph n m).Adj x y) →
      (∀ x, H.degree x = 3) →
      (∀ (a : Fin n) (c : H.Walk a a), c.IsCycle → r + 1 < c.length) → False := by
  intro f
  induction f with
  | zero => intro m h; simp [search] at h
  | succ f ih =>
    intro m hs hm hSH hL hdeg hg
    simp only [search] at hs
    split at hs
    · simp at hs
    · rename_i u hu
      have hun : u < n := hLn u (List.mem_of_find?_eq_some hu)
      have hopen : isOpen n m u = true := List.find?_some hu
      have hdu : (stateGraph n m).degree ⟨u, hun⟩ < 3 := by
        rw [← deg_eq hm]
        exact Nat.blt_eq.mp hopen
      obtain ⟨w, huw, hnew⟩ := exists_new_nbr (hdeg _) hdu
      have hwL : (w : ℕ) ∈ L := by
        by_contra hw
        exact hnew (hL w hw _ huw.symm).symm
      have hw := List.all_eq_true.mp hs w hwL
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hw
      rcases hw with (hball | hclosed) | hrec
      · obtain ⟨p, hp⟩ := walk_of_ball hm ⟨u, hun⟩ r w hball
        obtain ⟨a, c, hc, hcl⟩ := short_cycle hSH huw hnew p
        have := hg a c hc
        omega
      · have := degree_lt_of_new_nbr hSH (hdeg w) huw hnew
        rw [← deg_eq hm] at this
        have h3 : isOpen n m w = true := Nat.blt_eq.mpr this
        rw [h3] at hclosed
        exact Bool.noConfusion hclosed
      · have huw' : (⟨u, hun⟩ : Fin n) ≠ w := H.ne_of_adj huw
        have hsym : Symm n (addEdge n m (⟨u, hun⟩ : Fin n) w) := symm_addEdge hm huw'
        refine ih (addEdge n m (⟨u, hun⟩ : Fin n) w) hrec hsym ?_ ?_ hdeg hg
        · intro x y hxy
          rcases adj_addEdge hxy hm with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hSH h
          · exact huw
          · exact huw.symm
        · intro x hx y hxy
          exact stateGraph_le_addEdge _ _ (hL x hx y hxy)

end GraphClassics.MooreSearch
