import GraphClassics.Ore
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Edge-count conditions for connectivity and Hamiltonicity

* `SimpleGraph.connected_of_choose_two_lt_card_edgeFinset`: a graph on `n ≥ 1` vertices with more
  than `C(n - 1, 2)` edges is connected (indeed any two non-adjacent vertices have a common
  neighbour).
* `SimpleGraph.isHamiltonian_of_choose_two_add_two_le_card_edgeFinset` (Ore 1961): a graph on
  `n ≥ 3` vertices with at least `C(n - 1, 2) + 2` edges is Hamiltonian.

Both bounds are sharp (a clique `K_{n-1}` plus an isolated vertex, resp. plus a pendant edge).

## Proof

For non-adjacent `u ≠ v`, every edge either meets `{u, v}` or lies among the other `n - 2` vertices,
so `|E| ≤ deg u + deg v + C(n - 2, 2)`. With `|E| > C(n - 1, 2)` this gives `deg u + deg v ≥ n - 1`,
so `u` and `v` share a neighbour; with `|E| ≥ C(n - 1, 2) + 2` it gives Ore's condition
`deg u + deg v ≥ n`.
-/

open Finset

namespace GraphClassics.EdgeCount

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

lemma key_identity (n : ℕ) (hn : 2 ≤ n) :
    2 * (n - 2) + (n - 2) * (n - 3) = (n - 1) * (n - 1 - 1) := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : n = 2 := by omega
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega,
      show m + 3 - 1 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
    ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For non-adjacent `u ≠ v`: `2|E| ≤ 2 (deg u + deg v) + (n - 2)(n - 3)`. -/
lemma two_mul_card_edgeFinset_le {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v) :
    2 * #G.edgeFinset ≤
      2 * (G.degree u + G.degree v) + (Fintype.card V - 2) * (Fintype.card V - 3) := by
  set n := Fintype.card V
  set S := (univ.erase u).erase v
  have hSu : u ∉ S := fun h => (mem_erase.1 (mem_erase.1 h).2).1 rfl
  have hSv : v ∉ S := fun h => (mem_erase.1 h).1 rfl
  have hcardS : #S = n - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨huv.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ]
    omega
  -- split the degree sum
  have hsum : ∑ w, G.degree w = G.degree u + G.degree v + ∑ w ∈ S, G.degree w := by
    rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ (mem_erase.2 ⟨huv.symm, mem_univ v⟩)]
    ring
  -- each `w ∈ S` has at most `n - 3` neighbours in `S`, plus possibly `u` and `v`
  have hw : ∀ w ∈ S, G.degree w ≤ (n - 3) + (if G.Adj u w then 1 else 0) +
      (if G.Adj v w then 1 else 0) := by
    intro w hwS
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset w ⊆ (S.erase w ∪ (if G.Adj u w then {u} else ∅)) ∪
        (if G.Adj v w then {v} else ∅) := by
      intro z hz
      rw [G.mem_neighborFinset] at hz
      by_cases hzu : z = u
      · subst hzu; simp [hz.symm]
      by_cases hzv : z = v
      · subst hzv; simp [hz.symm]
      refine mem_union_left _ (mem_union_left _ (mem_erase.2 ⟨fun h => G.irrefl (h ▸ hz), ?_⟩))
      exact mem_erase.2 ⟨hzv, mem_erase.2 ⟨hzu, mem_univ _⟩⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_
    · rw [card_erase_of_mem hwS, hcardS]; omega
    · split_ifs <;> simp
    · split_ifs <;> simp
  have hsumS := sum_le_sum hw
  rw [sum_add_distrib, sum_add_distrib, sum_const, hcardS, smul_eq_mul, sum_boole, sum_boole]
    at hsumS
  -- the neighbours of `u` and of `v` all lie in `S`
  have hNu : #(S.filter (G.Adj u)) = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [mem_filter, G.mem_neighborFinset]
    refine ⟨fun h => h.2, fun h => ⟨mem_erase.2 ⟨fun e => hadj (e ▸ h), mem_erase.2
      ⟨fun e => G.irrefl (e ▸ h), mem_univ _⟩⟩, h⟩⟩
  have hNv : #(S.filter (G.Adj v)) = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [mem_filter, G.mem_neighborFinset]
    refine ⟨fun h => h.2, fun h => ⟨mem_erase.2 ⟨fun e => G.irrefl (e ▸ h), mem_erase.2
      ⟨fun e => hadj (e ▸ h).symm, mem_univ _⟩⟩, h⟩⟩
  simp only [Nat.cast_id] at hsumS
  rw [hNu, hNv] at hsumS
  have := G.sum_degrees_eq_twice_card_edges
  have h3 : (n - 2) * (n - 3) = (n - 3) * (n - 2) := Nat.mul_comm _ _
  omega

end GraphClassics.EdgeCount

open GraphClassics.EdgeCount in
/-- A graph on `n ≥ 1` vertices with more than `C(n - 1, 2)` edges is connected. -/
theorem SimpleGraph.connected_of_choose_two_lt_card_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (Fintype.card V - 1).choose 2 < #G.edgeFinset) : G.Connected := by
  set n := Fintype.card V
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · exact huv ▸ Reachable.refl u
  by_cases hadj : G.Adj u v
  · exact hadj.reachable
  -- a common neighbour
  have hle := two_mul_card_edgeFinset_le G huv hadj
  change 2 * #G.edgeFinset ≤ 2 * (G.degree u + G.degree v) + (n - 2) * (n - 3) at hle
  have hc := two_mul_choose_two (n - 1)
  have hn : 2 ≤ n := by
    have := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
    omega
  have hcommon : ∃ w, G.Adj u w ∧ G.Adj w v := by
    by_contra hno
    push Not at hno
    -- the neighbourhoods are disjoint inside the other `n - 2` vertices
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) :=
      Finset.disjoint_left.2 fun w hu hv => hno w ((G.mem_neighborFinset _ _).1 hu)
        ((G.mem_neighborFinset _ _).1 hv).symm
    have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ (univ.erase u).erase v := by
      intro w hw
      rcases mem_union.1 hw with hw | hw <;> rw [G.mem_neighborFinset] at hw
      · exact mem_erase.2 ⟨fun e => hadj (e ▸ hw), mem_erase.2 ⟨fun e => G.irrefl (e ▸ hw),
          mem_univ _⟩⟩
      · exact mem_erase.2 ⟨fun e => G.irrefl (e ▸ hw), mem_erase.2
          ⟨fun e => hadj (e ▸ hw).symm, mem_univ _⟩⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ] at this
    -- `2|E| ≤ 2(n - 2) + (n - 2)(n - 3) = (n - 1)(n - 2) = 2 C(n - 1, 2)`
    have hkey := key_identity n hn
    have : 2 * #G.edgeFinset ≤ 2 * (n - 1).choose 2 := by
      rw [hc, ← hkey]
      have : 2 * (G.degree u + G.degree v) ≤ 2 * (n - 2) := by omega
      omega
    omega
  obtain ⟨w, huw, hwv⟩ := hcommon
  exact huw.reachable.trans hwv.reachable

open GraphClassics.EdgeCount in
/-- **Ore (1961)**: a graph on `n ≥ 3` vertices with at least `C(n - 1, 2) + 2` edges is
Hamiltonian. -/
theorem SimpleGraph.isHamiltonian_of_choose_two_add_two_le_card_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (h : (Fintype.card V - 1).choose 2 + 2 ≤ #G.edgeFinset) : G.IsHamiltonian := by
  refine G.isHamiltonian_of_ore hn fun u v huv hadj => ?_
  set n := Fintype.card V
  have hle := two_mul_card_edgeFinset_le G huv hadj
  have hc := two_mul_choose_two (n - 1)
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : n - 2 = m + 1 := by omega
  have e2 : n - 3 = m := by omega
  have e4 : n - 1 = m + 2 := by omega
  rw [e1, e2] at hle
  rw [e4, show m + 2 - 1 = m + 1 by omega] at hc
  rw [e4] at h
  -- `2 deg u + 2 deg v ≥ (m + 2)(m + 1) + 4 - (m + 1) m = 2m + 6`
  have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
  omega
