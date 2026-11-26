import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Ramsey numbers of two stars

For `n, m ≥ 1`, `R(K₁,ₙ, K₁,ₘ) = n + m - ε`, where `ε = 1` if `n` and `m` are both even and `ε = 0`
otherwise: in every red/blue colouring of the edges of `K_N` with `N = n + m - ε` some vertex has
`n` red or `m` blue edges, and `K_(N-1)` has a colouring with neither. The value was first
determined by Harary and extended to more colours by S. Burr and J. Roberts, "On Ramsey numbers for
stars", Utilitas Math. 4 (1973), 217–220 (both as stated in arXiv:2308.07194, read 2026-10-14;
Harary's paper itself was not checked).

Red edges are a graph `G` and blue edges its complement `Gᶜ`.

* `GraphClassics.StarRamsey.star_or_costar`: the upper bound.
* `GraphClassics.StarRamsey.exists_no_star_no_costar`: the lower bound, by the circulant graph
  `circ (n + m - 1 - ε) (n - 1)`, which is `(n - 1)`-regular (`degree_circ`).

## Proof

If every degree is at most `n - 1` and every co-degree at most `m - 1`, every degree is at least
`N - m`. When `ε = 0` this is at least `n`. When `ε = 1` all degrees equal the odd number `n - 1` on
an odd number `N = n + m - 1` of vertices, against the handshake lemma. For the lower bound, the
circulant graph joining `i` and `j` when their cyclic distance is at most `(n - 1) / 2`, or exactly
half the number of vertices when `n - 1` is odd, is `(n - 1)`-regular; the parity condition makes
that antipode exist.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.StarRamsey

open Finset SimpleGraph

/-- The offsets used by the circulant graph below: cyclic distance at most `d / 2`, plus the
antipode when `d` is odd. -/
def P (N d k : ℕ) : Prop := k ≤ d / 2 ∨ N ≤ k + d / 2 ∨ (d % 2 = 1 ∧ 2 * k = N)

instance (N d k : ℕ) : Decidable (P N d k) := by unfold P; infer_instance

/-- A circulant graph on `Fin N`: `i` and `j ≠ i` are adjacent when `j - i` is an offset. -/
def circ (N d : ℕ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ P N d ((j - i : Fin N) : ℕ)
  symm := ⟨fun i j ⟨hij, h⟩ => by
    refine ⟨hij.symm, ?_⟩
    have hi := i.isLt
    have hj := j.isLt
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    unfold P at h ⊢
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have e1 : ((j - i : Fin N) : ℕ) = j - i := Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hlt.le)
      have e2 : ((i - j : Fin N) : ℕ) = N + i - j := Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)
      rw [e1] at h; rw [e2]; omega
    · have e1 : ((j - i : Fin N) : ℕ) = N + j - i := Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)
      have e2 : ((i - j : Fin N) : ℕ) = i - j := Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hlt.le)
      rw [e1] at h; rw [e2]; omega⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (N d : ℕ) : DecidableRel (circ N d).Adj := fun i j => by
  unfold circ; infer_instance

/-- The offsets `1 ≤ k < N` satisfying `P` number exactly `d`. -/
lemma card_offsets {N d : ℕ} (hd : d < N) (hpar : d % 2 = 1 → N % 2 = 0) :
    #((range N).filter fun k => k ≠ 0 ∧ P N d k) = d := by
  have : (range N).filter (fun k => k ≠ 0 ∧ P N d k) =
      (Icc 1 (d / 2) ∪ Icc (N - d / 2) (N - 1)) ∪
        (if d % 2 = 1 then {N / 2} else ∅) := by
    ext k
    rw [mem_filter, mem_range]
    simp only [mem_union, mem_Icc, P]
    split_ifs with h
    · simp only [mem_singleton]
      have := hpar h
      omega
    · simp only [notMem_empty, or_false]
      omega
  rw [this]
  split_ifs with h
  · have := hpar h
    rw [card_union_of_disjoint, card_union_of_disjoint, Nat.card_Icc, Nat.card_Icc,
      card_singleton]
    · omega
    · rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    · rw [Finset.disjoint_left]; intro k h1 h2
      simp only [mem_union, mem_Icc, mem_singleton] at h1 h2; omega
  · rw [union_empty, card_union_of_disjoint, Nat.card_Icc, Nat.card_Icc]
    · omega
    · rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega

/-- The circulant graph is `d`-regular when `d < N` and `d N` is even. -/
lemma degree_circ {M d : ℕ} (hd : d < M + 1) (hpar : d % 2 = 1 → (M + 1) % 2 = 0)
    (i : Fin (M + 1)) : (circ (M + 1) d).degree i = d := by
  rw [← card_neighborFinset_eq_degree]
  have h1 : (circ (M + 1) d).neighborFinset i =
      (univ.filter fun x : Fin (M + 1) => x ≠ 0 ∧ P (M + 1) d x).map
        (Equiv.addRight i).toEmbedding := by
    ext j
    simp only [mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
      Equiv.coe_toEmbedding, Equiv.coe_addRight]
    constructor
    · rintro ⟨hij, h⟩
      exact ⟨j - i, ⟨sub_ne_zero.mpr (Ne.symm hij), h⟩, sub_add_cancel j i⟩
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      refine ⟨fun h => hx0 ?_, by simpa using hx⟩
      simpa using h.symm
  rw [h1, card_map]
  conv_rhs => rw [← card_offsets hd hpar]
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext k
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
    exact ⟨x.isLt, fun h => hx0 (Fin.ext h), hx⟩
  · rintro ⟨hk, hk0, hP⟩
    exact ⟨⟨k, hk⟩, ⟨fun h => hk0 (congrArg Fin.val h), hP⟩, rfl⟩

/-- `1` when `n` and `m` are both even, else `0`. -/
def ε (n m : ℕ) : ℕ := if Even n ∧ Even m then 1 else 0

/-- **Upper bound for the Ramsey number of two stars**: in any graph on at least `n + m - ε`
vertices (`n, m ≥ 1`) some vertex has `n` neighbours or `m` non-neighbours. -/
theorem star_or_costar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hN : n + m - ε n m ≤ Fintype.card V) :
    (∃ v, n ≤ G.degree v) ∨ ∃ v, m ≤ Gᶜ.degree v := by
  by_contra h
  simp only [not_or, not_exists, not_le] at h
  obtain ⟨h1, h2⟩ := h
  have hlow : ∀ v, Fintype.card V - m ≤ G.degree v := by
    intro v
    have := h2 v
    rw [degree_compl] at this
    omega
  have hV : 0 < Fintype.card V := by unfold ε at hN; split_ifs at hN <;> omega
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hV
  unfold ε at hN
  split_ifs at hN with he
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := he
    have hall : ∀ v, G.degree v = n - 1 := fun v => by
      have := hlow v; have := h1 v; omega
    by_cases hcard : n + m ≤ Fintype.card V
    · have := hlow v₀; have := h1 v₀; omega
    have hc : Fintype.card V = n + m - 1 := by omega
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun v _ => hall v, sum_const, card_univ, smul_eq_mul, hc] at hsum
    -- `(n + m - 1)(n - 1)` is odd
    have hodd : Odd ((n + m - 1) * (n - 1)) :=
      Nat.odd_mul.mpr ⟨⟨a + b - 1, by omega⟩, ⟨a - 1, by omega⟩⟩
    rw [hsum] at hodd
    exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) hodd
  · have := hlow v₀; have := h1 v₀; omega

/-- **Lower bound for the Ramsey number of two stars**: on `n + m - 1 - ε` vertices there is a graph
with every degree below `n` and every co-degree below `m`. -/
theorem exists_no_star_no_costar {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ G : SimpleGraph (Fin (n + m - 1 - ε n m)), ∃ _ : DecidableRel G.Adj,
      (∀ v, G.degree v < n) ∧ ∀ v, Gᶜ.degree v < m := by
  obtain ⟨M, hM⟩ : ∃ M, n + m - 1 - ε n m = M + 1 := by
    refine ⟨n + m - 2 - ε n m, ?_⟩
    unfold ε; split_ifs with h
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h; omega
    · omega
  rw [hM]
  have hd : n - 1 < M + 1 := by
    unfold ε at hM; split_ifs at hM with h
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h; omega
    · omega
  have hpar : (n - 1) % 2 = 1 → (M + 1) % 2 = 0 := by
    intro hodd
    unfold ε at hM; split_ifs at hM with h
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h; omega
    · rw [not_and_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at h
      rcases h with ⟨a, ha⟩ | ⟨b, hb⟩ <;> omega
  refine ⟨circ (M + 1) (n - 1), inferInstance, fun v => ?_, fun v => ?_⟩
  · rw [degree_circ hd hpar]; omega
  · rw [degree_compl, degree_circ hd hpar, Fintype.card_fin]
    unfold ε at hM; split_ifs at hM <;> omega

end GraphClassics.StarRamsey
