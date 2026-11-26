import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Rademacher: `⌊n²/4⌋ + 1` edges force `⌊n/2⌋` triangles

* `GraphClassics.Rademacher.card_cliqueFinset_three`: a simple graph on `n` vertices with at least
  `⌊n²/4⌋ + 1` edges has at least `⌊n/2⌋` triangles (Rademacher, unpublished; Erdős, "Some theorems
  on graphs", Riveon Lematematika 9 (1955), where the statement is credited to Rademacher).
* `GraphClassics.Rademacher.exists_triangle`: the same hypothesis gives a triangle (Mantel).
* The bound is attained for every `n ≥ 3` (`card_cliqueFinset_three_attained` and
  `isLeast_card_cliqueFinset_three`, in `RademacherSharp.lean`): the complete bipartite graph
  `K_{⌈n/2⌉,⌊n/2⌋}` with one edge added inside its larger part has `⌊n²/4⌋ + 1` edges and exactly
  `⌊n/2⌋` triangles.

## Proof

Count ordered adjacent pairs inside a vertex set `s` of size `n` (twice the number of edges) and
induct on `n` in steps of two. Mantel: take an edge `xy`; with no triangle, `x` and `y` have no
common neighbour, so `d(x) + d(y) ≤ n` and `s - {x, y}` still has more than `⌊(n-2)²/4⌋` edges.
Rademacher: take a triangle `xyz`. If one of its edges, say `xy`, has `d(x) + d(y) ≤ n`, then
`s - {x, y}` has `⌊(n-2)²/4⌋ + 1` edges, hence `⌊n/2⌋ - 1` triangles, and `xyz` is one more.
Otherwise `2(d(x) + d(y) + d(z)) ≥ 3n + 3`. A vertex `w ∉ {x, y, z}` adjacent to `k` of them lies in
`k(k-1)/2 ≥ k - 1` triangles `w` + two of `x, y, z`, all distinct, so the number of triangles is at
least `1 + (d(x) + d(y) + d(z) - 6) - (n - 3) = d(x) + d(y) + d(z) - n - 2 ≥ ⌊n/2⌋`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Rademacher

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbours of `v` inside `s`. -/
def deg (s : Finset V) (v : V) : ℕ := (s.filter (G.Adj v)).card

/-- The number of ordered adjacent pairs inside `s`: twice the number of edges of `G[s]`. -/
def pairs (s : Finset V) : ℕ := ∑ v ∈ s, deg G s v

/-- The number of triangles inside `s`. -/
def tri (s : Finset V) : ℕ := (s.powerset.filter (G.IsNClique 3)).card

lemma deg_erase {s : Finset V} {x : V} (hx : x ∈ s) (v : V) :
    deg G s v = deg G (s.erase x) v + if G.Adj v x then 1 else 0 := by
  unfold deg
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (mem_filter.2 ⟨hx, h⟩), Nat.sub_add_cancel]
    exact card_pos.2 ⟨x, mem_filter.2 ⟨hx, h⟩⟩
  · rw [Finset.erase_eq_self.2 (by simp [h]), add_zero]

lemma deg_eq_sum (s : Finset V) (x : V) :
    deg G s x = ∑ v ∈ s, if G.Adj x v then 1 else 0 := by
  rw [deg, card_filter]

lemma pairs_erase {s : Finset V} {x : V} (hx : x ∈ s) :
    pairs G s = pairs G (s.erase x) + 2 * deg G s x := by
  have h1 : ∑ v ∈ s.erase x, (if G.Adj v x then 1 else 0) = deg G s x := by
    rw [deg_eq_sum, ← sum_erase_add _ _ hx]
    simp [G.adj_comm]
  unfold pairs
  rw [← add_sum_erase _ _ hx, sum_congr rfl (fun v _ => deg_erase G hx v), sum_add_distrib, h1]
  ring

lemma sq_div_four (n : ℕ) (hn : 2 ≤ n) : n ^ 2 / 4 = (n - 2) ^ 2 / 4 + (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h : (m + 2) ^ 2 = m ^ 2 + (m + 1) * 4 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num), Nat.add_sub_cancel]
  omega

/-- Deleting both ends of an edge `xy` with `d(x) + d(y) ≤ n` keeps the hypothesis. -/
lemma step {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hxy : G.Adj x y)
    (hd : deg G s x + deg G s y ≤ s.card) (h : 2 * (s.card ^ 2 / 4) + 2 ≤ pairs G s) :
    2 * (((s.erase x).erase y).card ^ 2 / 4) + 2 ≤ pairs G ((s.erase x).erase y) := by
  have hne : y ≠ x := (G.ne_of_adj hxy).symm
  have hy' : y ∈ s.erase x := mem_erase.2 ⟨hne, hy⟩
  have h1 := pairs_erase G hx
  have h2 := pairs_erase G hy'
  have h3 := deg_erase G hx y
  simp only [hxy.symm, ↓reduceIte] at h3
  have hs2 : 2 ≤ s.card := by
    have := card_le_card (show {x, y} ⊆ s by
      intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
    rwa [card_pair hne.symm] at this
  have hc : ((s.erase x).erase y).card = s.card - 2 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx]; omega
  have hk := sq_div_four s.card hs2
  rw [hc]
  generalize s.card ^ 2 / 4 = A at *
  generalize (s.card - 2) ^ 2 / 4 = B at *
  omega

lemma exists_adj {s : Finset V} (h : 0 < pairs G s) : ∃ x ∈ s, ∃ y ∈ s, G.Adj x y := by
  obtain ⟨x, hx, hd⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨y, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero hd)
  rw [mem_filter] at hy
  exact ⟨x, hx, y, hy.1, hy.2⟩

lemma card_erase_erase_lt {s : Finset V} {x y : V} (hx : x ∈ s) :
    ((s.erase x).erase y).card < s.card :=
  lt_of_le_of_lt (card_erase_le) (card_erase_lt_of_mem hx)

lemma deg_add_deg_le {s : Finset V} {x y : V} (h : ∀ z ∈ s, G.Adj x z → ¬ G.Adj y z) :
    deg G s x + deg G s y ≤ s.card := by
  unfold deg
  rw [← card_union_of_disjoint (disjoint_filter.2 h)]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

lemma exists_triangle_aux (n : ℕ) : ∀ s : Finset V, s.card = n →
    2 * (s.card ^ 2 / 4) + 2 ≤ pairs G s →
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn h
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj G (s := s) (by omega)
  by_cases hz : ∃ z ∈ s, G.Adj x z ∧ G.Adj y z
  · obtain ⟨z, hz, h1, h2⟩ := hz
    exact ⟨x, hx, y, hy, z, hz, hxy, h1, h2⟩
  · push Not at hz
    have hd := deg_add_deg_le G hz
    obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ :=
      ih _ (hn ▸ card_erase_erase_lt hx) _ rfl (step G hx hy hxy hd h)
    exact ⟨a, mem_of_mem_erase (mem_of_mem_erase ha), b, mem_of_mem_erase (mem_of_mem_erase hb),
      c, mem_of_mem_erase (mem_of_mem_erase hc), h1, h2, h3⟩

/-- Mantel, in the counting form used here: `⌊n²/4⌋ + 1` edges inside `s` give a triangle. -/
theorem exists_triangle_of_pairs (s : Finset V) (h : 2 * (s.card ^ 2 / 4) + 2 ≤ pairs G s) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z :=
  exists_triangle_aux G _ s rfl h

/-- Case of a triangle edge `xy` with `d(x) + d(y) ≤ n`: one triangle more than `s - {x, y}`. -/
lemma tri_erase_lt {s : Finset V} {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    tri G ((s.erase x).erase y) < tri G s := by
  apply card_lt_card
  refine ⟨monotone_filter_left _ (powerset_mono.2 ((erase_subset _ _).trans (erase_subset _ _))),
    fun hsub => ?_⟩
  have hmem : ({x, y, z} : Finset V) ∈ s.powerset.filter (G.IsNClique 3) := by
    refine mem_filter.2 ⟨mem_powerset.2 ?_, G.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩⟩
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have := mem_powerset.1 (mem_filter.1 (hsub hmem)).1 (mem_insert_self x _)
  simp at this

lemma triple_inj {x y z w : V} (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) (hwx : w ≠ x)
    (hwy : w ≠ y) (_hwz : w ≠ z) (i j : Fin 3)
    (h : ({w, ![x, y, x] i, ![y, z, z] i} : Finset V) = {w, ![x, y, x] j, ![y, z, z] j}) :
    i = j := by
  have ex := Finset.ext_iff.1 h x
  have ey := Finset.ext_iff.1 h y
  have ez := Finset.ext_iff.1 h z
  fin_cases i <;> fin_cases j <;>
    simp [nxy, nxz, nyz, nxy.symm, nxz.symm, nyz.symm, hwx.symm, hwy.symm] at ex ey ez ⊢

/-- The count around a triangle `xyz`: `d(x) + d(y) + d(z) ≤ t + n + 2` with `t` triangles. -/
lemma deg_sum_le {s : Finset V} {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    deg G s x + deg G s y + deg G s z ≤ tri G s + s.card + 2 := by
  have nxy := G.ne_of_adj hxy
  have nxz := G.ne_of_adj hxz
  have nyz := G.ne_of_adj hyz
  set T : Finset V := {x, y, z} with hT
  have hTs : T ⊆ s := by
    intro v hv
    simp only [T, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  set t := s \ T with ht
  have hTc : T.card = 3 := by
    rw [hT, card_insert_of_notMem (by simp [nxy, nxz]), card_pair nyz]
  have htc : t.card = s.card - 3 := by rw [ht, card_sdiff_of_subset hTs, hTc]
  -- the degrees, split at `T`
  have hsplit : ∀ a, deg G s a = (∑ w ∈ t, if G.Adj a w then 1 else 0) +
      ∑ w ∈ T, if G.Adj a w then 1 else 0 := fun a => by
    rw [deg_eq_sum, sum_sdiff hTs]
  have hTx : (∑ w ∈ T, if G.Adj x w then 1 else 0) = 2 := by
    rw [hT, sum_insert (by simp [nxy, nxz]), sum_pair nyz]; simp [hxy, hxz]
  have hTy : (∑ w ∈ T, if G.Adj y w then 1 else 0) = 2 := by
    rw [hT, sum_insert (by simp [nxy, nxz]), sum_pair nyz]; simp [hxy.symm, hyz]
  have hTz : (∑ w ∈ T, if G.Adj z w then 1 else 0) = 2 := by
    rw [hT, sum_insert (by simp [nxy, nxz]), sum_pair nyz]; simp [hxz.symm, hyz.symm]
  -- triangles `w` + two of `x, y, z`
  let c : V → ℕ := fun w => (if G.Adj x w ∧ G.Adj y w then 1 else 0) +
    (if G.Adj y w ∧ G.Adj z w then 1 else 0) + (if G.Adj x w ∧ G.Adj z w then 1 else 0)
  have hk : ∀ w, (if G.Adj x w then 1 else 0) + (if G.Adj y w then 1 else 0) +
      (if G.Adj z w then 1 else 0) ≤ c w + 1 := fun w => by
    simp only [c]; split_ifs <;> simp_all
  let a : Fin 3 → V := ![x, y, x]
  let b : Fin 3 → V := ![y, z, z]
  let D := (t ×ˢ (univ : Finset (Fin 3))).filter fun p => G.Adj (a p.2) p.1 ∧ G.Adj (b p.2) p.1
  have hD : D.card = ∑ w ∈ t, c w := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun w _ => ?_
    rw [Fin.sum_univ_three]
    rfl
  let f : V × Fin 3 → Finset V := fun p => {p.1, a p.2, b p.2}
  have hab : ∀ i, a i ∈ T ∧ b i ∈ T := by
    intro i; fin_cases i <;> simp [T, a, b]
  have hnot : ∀ p ∈ D, p.1 ∉ T := fun p hp =>
    (mem_sdiff.1 (mem_product.1 (mem_filter.1 hp).1).1).2
  have hinj : Set.InjOn f D := by
    intro p hp q hq hpq
    have h1 : p.1 = q.1 := by
      have hm : p.1 ∈ f q := hpq ▸ (mem_insert_self _ _)
      simp only [f, mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact h
      · exact absurd (h ▸ (hab q.2).1) (hnot p hp)
      · exact absurd (h ▸ (hab q.2).2) (hnot p hp)
    have hw := hnot p hp
    have hpq' : ({p.1, a p.2, b p.2} : Finset V) = {p.1, a q.2, b q.2} := by
      simpa [f, h1] using hpq
    have hwx : p.1 ≠ x := fun h => hw (h ▸ by simp [T])
    have hwy : p.1 ≠ y := fun h => hw (h ▸ by simp [T])
    have hwz : p.1 ≠ z := fun h => hw (h ▸ by simp [T])
    refine Prod.ext h1 ?_
    exact triple_inj nxy nxz nyz hwx hwy hwz _ _ (by simpa [f, h1] using hpq')
  have hsub : insert T (D.image f) ⊆ s.powerset.filter (G.IsNClique 3) := by
    intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · exact mem_filter.2 ⟨mem_powerset.2 hTs, G.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩⟩
    · obtain ⟨⟨w, i⟩, hp, rfl⟩ := mem_image.1 hu
      have hp' := mem_filter.1 hp
      have hwt := (mem_product.1 hp'.1).1
      have hws := (mem_sdiff.1 hwt).1
      refine mem_filter.2 ⟨mem_powerset.2 ?_, ?_⟩
      · intro v hv
        simp only [f, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hws
        · exact hTs (hab i).1
        · exact hTs (hab i).2
      · refine G.is3Clique_triple_iff.2 ⟨hp'.2.1.symm, hp'.2.2.symm, ?_⟩
        fin_cases i <;> simpa [a, b]
  have hTnot : T ∉ D.image f := by
    intro hT'
    obtain ⟨p, hp, hpT⟩ := mem_image.1 hT'
    exact hnot p hp (hpT ▸ mem_insert_self _ _)
  have htri : (∑ w ∈ t, c w) + 1 ≤ tri G s := by
    have := card_le_card hsub
    rw [card_insert_of_notMem hTnot, card_image_of_injOn hinj, hD] at this
    exact this
  have hsum : ∑ w ∈ t, ((if G.Adj x w then 1 else 0) + (if G.Adj y w then 1 else 0) +
      (if G.Adj z w then 1 else 0)) ≤ ∑ w ∈ t, (c w + 1) := sum_le_sum fun w _ => hk w
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
  have hs3 : 3 ≤ s.card := hTc ▸ card_le_card hTs
  rw [hsplit x, hsplit y, hsplit z, hTx, hTy, hTz]
  omega

theorem card_div_two_le_tri_aux (n : ℕ) : ∀ s : Finset V, s.card = n →
    2 * (s.card ^ 2 / 4) + 2 ≤ pairs G s → s.card / 2 ≤ tri G s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := exists_triangle_of_pairs G s h
  -- deleting the two ends of a triangle edge with small degree sum
  have caseA : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, G.Adj a b → G.Adj a c → G.Adj b c →
      deg G s a + deg G s b ≤ s.card → s.card / 2 ≤ tri G s := by
    intro a ha b hb c hc hab hac hbc hd
    have hlt := tri_erase_lt G ha hb hc hab hac hbc
    have hih := ih _ (hn ▸ card_erase_erase_lt ha) _ rfl (step G ha hb hab hd h)
    have hb' : b ∈ s.erase a := mem_erase.2 ⟨(G.ne_of_adj hab).symm, hb⟩
    rw [card_erase_of_mem hb', card_erase_of_mem ha] at hih
    omega
  by_cases h1 : deg G s x + deg G s y ≤ s.card
  · exact caseA x hx y hy z hz hxy hxz hyz h1
  by_cases h2 : deg G s x + deg G s z ≤ s.card
  · exact caseA x hx z hz y hy hxz hxy hyz.symm h2
  by_cases h3 : deg G s y + deg G s z ≤ s.card
  · exact caseA y hy z hz x hx hyz hxy.symm hxz.symm h3
  have := deg_sum_le G hx hy hz hxy hxz hyz
  omega

/-- Rademacher's theorem inside a vertex set, in terms of ordered adjacent pairs. -/
theorem card_div_two_le_tri (s : Finset V) (h : 2 * (s.card ^ 2 / 4) + 2 ≤ pairs G s) :
    s.card / 2 ≤ tri G s :=
  card_div_two_le_tri_aux G _ s rfl h

lemma pairs_univ [Fintype V] : pairs G univ = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, pairs]
  refine sum_congr rfl fun v _ => ?_
  rw [deg, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

lemma tri_univ [Fintype V] : tri G univ = (G.cliqueFinset 3).card := by
  rw [tri, powerset_univ]
  rfl

/-- **Rademacher's theorem**: a simple graph on `n` vertices with at least `⌊n²/4⌋ + 1` edges
has at least `⌊n/2⌋` triangles. -/
theorem card_cliqueFinset_three [Fintype V]
    (h : Fintype.card V ^ 2 / 4 + 1 ≤ G.edgeFinset.card) :
    Fintype.card V / 2 ≤ (G.cliqueFinset 3).card := by
  rw [← tri_univ]
  apply card_div_two_le_tri
  rw [pairs_univ, card_univ]
  omega

/-- **Mantel's theorem** in the same form: `⌊n²/4⌋ + 1` edges give a triangle. -/
theorem exists_triangle [Fintype V] (h : Fintype.card V ^ 2 / 4 + 1 ≤ G.edgeFinset.card) :
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  obtain ⟨x, -, y, -, z, -, h⟩ := exists_triangle_of_pairs G univ (by
    rw [pairs_univ, card_univ]; omega)
  exact ⟨x, y, z, h⟩

end GraphClassics.Rademacher
