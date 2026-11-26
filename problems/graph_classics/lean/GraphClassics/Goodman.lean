import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Goodman's formula for monochromatic triangles

For a graph `G` on `n` vertices with degrees `d_v`,
`2 (t(G) + t(Gᶜ)) + ∑_v d_v (n - 1 - d_v) = n (n - 1) (n - 2) / 3`, where `t` counts triangles
(Goodman 1959). Consequently `t(G) + t(Gᶜ) ≥ n (n - 1) (n - 5) / 24`.

## Proof

Count ordered triples of distinct vertices. Call `(x, y, z)` *split at `x`* when exactly one of
`xy`, `xz` is an edge; there are `2 d_x (n - 1 - d_x)` such triples for each `x`. A triple with
all three pairs of one colour is split at none of its vertices, any other triple at exactly two.
Each triangle of `G` or `Gᶜ` is counted six times as an ordered triple.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Goodman

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Indicator of a triple of distinct vertices. -/
def dist (t : V × V × V) : ℕ := if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then 1 else 0

/-- Indicator of an ordered triangle of `H`. -/
def tri (H : SimpleGraph V) [DecidableRel H.Adj] (t : V × V × V) : ℕ :=
  if H.Adj t.1 t.2.1 ∧ H.Adj t.1 t.2.2 ∧ H.Adj t.2.1 t.2.2 then 1 else 0

/-- Indicator of a triple of distinct vertices split at its first vertex. -/
def split (G : SimpleGraph V) [DecidableRel G.Adj] (t : V × V × V) : ℕ :=
  if (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧ ¬(G.Adj t.1 t.2.1 ↔ G.Adj t.1 t.2.2) then 1
  else 0

lemma pointwise (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    2 * tri G (x, y, z) + 2 * tri Gᶜ (x, y, z) + split G (x, y, z) + split G (y, x, z) +
      split G (z, x, y) = 2 * dist (x, y, z) := by
  simp only [tri, split, dist, SimpleGraph.compl_adj]
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hxz : x = z
  · subst hxz; simp
  by_cases hyz : y = z
  · subst hyz; simp
  have e1 : G.Adj y x ↔ G.Adj x y := G.adj_comm _ _
  have e2 : G.Adj z x ↔ G.Adj x z := G.adj_comm _ _
  have e3 : G.Adj z y ↔ G.Adj y z := G.adj_comm _ _
  simp only [e1, e2, e3, ne_eq, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz,
    not_false_eq_true, true_and]
  by_cases a : G.Adj x y <;> by_cases b : G.Adj x z <;> by_cases c : G.Adj y z <;> simp [a, b, c]

lemma card_distinct (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, dist (x, y, z) = #S * (#S - 1) * (#S - 2) := by
  have inner : ∀ x ∈ S, ∀ y ∈ S, ∑ z ∈ S, dist (x, y, z) = if x ≠ y then #S - 2 else 0 := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp [dist]
    · have : S.filter (fun z => x ≠ y ∧ x ≠ z ∧ y ≠ z) = (S.erase x).erase y := by
        ext z; simp only [mem_filter, mem_erase]; constructor
        · rintro ⟨hz, -, h1, h2⟩; exact ⟨Ne.symm h2, Ne.symm h1, hz⟩
        · rintro ⟨h2, h1, hz⟩; exact ⟨hz, hxy, Ne.symm h1, Ne.symm h2⟩
      simp only [dist]
      rw [← card_filter, this, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hy⟩),
        card_erase_of_mem hx]
      simp [hxy]; omega
  have outer : ∀ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, dist (x, y, z) = (#S - 1) * (#S - 2) := by
    intro x hx
    rw [sum_congr rfl (inner x hx), ← sum_filter, sum_const, smul_eq_mul]
    congr 1
    rw [show S.filter (fun y => x ≠ y) = S.erase x by ext; simp [and_comm, eq_comm],
      card_erase_of_mem hx]
  rw [sum_congr rfl outer, sum_const, smul_eq_mul, mul_assoc]

lemma sum_split (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ y, ∑ z, split G (x, y, z) = 2 * (G.degree x * (Fintype.card V - 1 - G.degree x)) := by
  have hpt : ∀ y z, split G (x, y, z) =
      (if G.Adj x y then 1 else 0) * (if Gᶜ.Adj x z then 1 else 0) +
      (if Gᶜ.Adj x y then 1 else 0) * (if G.Adj x z then 1 else 0) := by
    intro y z
    simp only [split, SimpleGraph.compl_adj]
    by_cases a : G.Adj x y <;> by_cases b : G.Adj x z
    · simp [a, b]
    · have := G.ne_of_adj a
      by_cases hxz : x = z
      · subst hxz; simp [a]
      by_cases hyz : y = z
      · subst hyz; exact absurd a b
      simp [a, b, this, hxz, hyz]
    · have := G.ne_of_adj b
      by_cases hxy : x = y
      · subst hxy; simp [b]
      by_cases hyz : y = z
      · subst hyz; exact absurd b a
      simp [a, b, this, hxy, hyz]
    · simp [a, b]
  simp_rw [hpt, sum_add_distrib, ← mul_sum, ← sum_mul, ← card_filter]
  have h1 : #(univ.filter (G.Adj x)) = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]; congr 1; ext; simp
  have h2 : #(univ.filter (Gᶜ.Adj x)) = Fintype.card V - 1 - G.degree x := by
    rw [← G.degree_compl, ← Gᶜ.card_neighborFinset_eq_degree]; congr 1; ext; simp
  rw [h1, h2]; ring

/-- Ordered triangles are six times triangles. -/
lemma sum_tri (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ t, tri H t = 6 * #(H.cliqueFinset 3) := by
  set OT := (univ : Finset (V × V × V)).filter
    (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.1 t.2.2 ∧ H.Adj t.2.1 t.2.2)
  have hOT : ∑ t, tri H t = #OT := by simp only [tri, OT, card_filter]
  rw [hOT, card_eq_sum_card_fiberwise (f := fun t => ({t.1, t.2.1, t.2.2} : Finset V))
    (t := H.cliqueFinset 3)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun s hs => ?_
    have hs3 := (SimpleGraph.mem_cliqueFinset_iff.1 hs)
    have hc := hs3.card_eq
    have : OT.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset V) = s) =
        (s ×ˢ s ×ˢ s).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) := by
      ext ⟨x, y, z⟩
      simp only [OT, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨⟨a, b, c⟩, rfl⟩
        refine ⟨⟨by simp, by simp, by simp⟩, H.ne_of_adj a, H.ne_of_adj b, H.ne_of_adj c⟩
      · rintro ⟨⟨hx, hy, hz⟩, hxy, hxz, hyz⟩
        have hsub : ({x, y, z} : Finset V) ⊆ s := by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        have hcard : #({x, y, z} : Finset V) = 3 := by
          rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
        have heq := eq_of_subset_of_card_le hsub (by rw [hc, hcard])
        refine ⟨?_, heq⟩
        rw [← heq] at hs3
        exact SimpleGraph.is3Clique_triple_iff.1 hs3
    rw [this, card_filter, sum_product, show 6 = #s * (#s - 1) * (#s - 2) by rw [hc]]
    rw [← card_distinct s]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_product]; rfl
  · intro t ht
    exact SimpleGraph.mem_cliqueFinset_iff.2
      (SimpleGraph.is3Clique_triple_iff.2 (mem_filter.1 (mem_coe.1 ht)).2)

end GraphClassics.Goodman

open GraphClassics.Goodman in
/-- **Goodman's formula** (1959): for a graph on `n` vertices,
`6 (t(G) + t(Gᶜ)) + 3 ∑_v d_v (n - 1 - d_v) = n (n - 1) (n - 2)`, where `t` counts triangles. -/
theorem SimpleGraph.goodman {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    6 * (#(G.cliqueFinset 3) + #(Gᶜ.cliqueFinset 3)) +
        3 * ∑ v, G.degree v * (Fintype.card V - 1 - G.degree v) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  have hsum := congrArg (fun f : V × V × V → ℕ => ∑ t, f t)
    (funext fun t : V × V × V => pointwise G t.1 t.2.1 t.2.2)
  simp only [sum_add_distrib, ← mul_sum, Prod.mk.eta] at hsum
  have e1 : ∑ t : V × V × V, split G (t.2.1, t.1, t.2.2) = ∑ t, split G t :=
    Fintype.sum_equiv ⟨fun t => (t.2.1, t.1, t.2.2), fun t => (t.2.1, t.1, t.2.2),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  have e2 : ∑ t : V × V × V, split G (t.2.2, t.1, t.2.1) = ∑ t, split G t :=
    Fintype.sum_equiv ⟨fun t => (t.2.2, t.1, t.2.1), fun t => (t.2.1, t.2.2, t.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  have e3 : ∑ t : V × V × V, split G t = ∑ x, 2 * (G.degree x * (Fintype.card V - 1 - G.degree x)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]; exact sum_split G x
  have e4 : ∑ t : V × V × V, dist t = Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
    rw [← card_univ, ← card_distinct univ, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
  rw [e1, e2, e3, e4, sum_tri, sum_tri, ← mul_sum] at hsum
  omega

/-- **Goodman's bound** (1959): a graph and its complement have together at least
`n (n - 1) (n - 5) / 24` triangles. -/
theorem SimpleGraph.goodman_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 5) ≤
      24 * (#(G.cliqueFinset 3) + #(Gᶜ.cliqueFinset 3)) := by
  have hg := G.goodman
  generalize hn : Fintype.card V = n at hg
  -- each term d (n - 1 - d) is at most (n - 1)² / 4
  have hd : ∀ v, 4 * (G.degree v * (n - 1 - G.degree v)) ≤ (n - 1) * (n - 1) := by
    intro v
    set d := G.degree v
    have hdn : d ≤ n - 1 := by
      have := G.degree_lt_card_verts v; rw [hn] at this; omega
    obtain ⟨e, he⟩ : ∃ e, n - 1 = d + e := ⟨n - 1 - d, by omega⟩
    rw [he, show d + e - d = e by omega]
    nlinarith [sq_nonneg ((d : ℤ) - e)]
  have hS : 4 * ∑ v, G.degree v * (n - 1 - G.degree v) ≤ n * ((n - 1) * (n - 1)) := by
    rw [mul_sum]
    calc ∑ v, 4 * (G.degree v * (n - 1 - G.degree v)) ≤ ∑ _v : V, (n - 1) * (n - 1) :=
          sum_le_sum fun v _ => hd v
      _ = n * ((n - 1) * (n - 1)) := by rw [sum_const, card_univ, hn, smul_eq_mul]
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · rw [Nat.sub_eq_zero_of_le h5.le, mul_zero]; exact Nat.zero_le _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 5 = m by omega] at hg hS ⊢
  nlinarith
