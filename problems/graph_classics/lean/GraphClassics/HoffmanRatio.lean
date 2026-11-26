import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# Hoffman's ratio bound

For a `d`-regular graph on `n` vertices with smallest adjacency eigenvalue `λ_min`, every
independent set has at most `n (-λ_min) / (d - λ_min)` vertices (Hoffman, about 1970;
published by Haemers). Eigenvalues are avoided here: the hypothesis `λ_min ≥ -τ` is stated as
positive semidefiniteness of `A + τ I` over an ordered field, i.e.
`0 ≤ xᵀ (A + τ I) x` for every vector `x`.

* `GraphClassics.HoffmanRatio.card_mul_le`: if `G` is `d`-regular and `A + τ I ⪰ 0`, every
  independent finset `S` satisfies `|S| (d + τ) ≤ n τ`.
* `GraphClassics.HoffmanRatio.indepNum_mul_le`: the same for Mathlib's `indepNum`.
* `GraphClassics.HoffmanRatio.complete_psd`, `complete_example`: for the complete graph,
  `τ = 1` works (`A + I = J`), and the bound gives `α ≤ 1`.
* `GraphClassics.HoffmanRatio.psd_control`: for `K₂` the form with `τ = 1/2` is not
  semidefinite, and the bound's conclusion fails for `τ = 1/2`.

## Proof

Test the form on `x = n 1_S - |S| 1`. Independence kills `1_Sᵀ A 1_S`, regularity gives
`1ᵀ A 1_S = d |S|` and `1ᵀ A 1 = n d`, so `xᵀ A x = -n d |S|²` and `xᵀ x = n |S| (n - |S|)`.
Semidefiniteness then reads `0 ≤ n |S| (τ (n - |S|) - d |S|)`.
-/

open Finset Matrix

namespace GraphClassics.HoffmanRatio

set_option linter.unusedSectionVars false

variable {V K : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The quadratic form of `A + τ I`, written out. -/
theorem form_eq (τ : K) (x : V → K) :
    x ⬝ᵥ ((G.adjMatrix K + τ • (1 : Matrix V V K)) *ᵥ x)
      = ∑ u, ∑ v, (if G.Adj u v then (1 : K) else 0) * x u * x v + τ * ∑ u, x u * x u := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- In a `d`-regular graph the row sums of `A` are `d`. -/
theorem sum_adj (d : ℕ) (hreg : ∀ v, G.degree v = d) (u : V) :
    ∑ v, (if G.Adj u v then (1 : K) else 0) = d := by
  rw [sum_boole, ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree,
    hreg]

/-- `∑_u 1_S(u) = |S|`. -/
theorem sum_ind (S : Finset V) : ∑ u, (if u ∈ S then (1 : K) else 0) = #S := by
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

/-- An independent set contributes nothing to the adjacency form. -/
theorem form_ind (S : Finset V) (hS : G.IsIndepSet (S : Set V)) :
    ∑ u, ∑ v, (if G.Adj u v then (1 : K) else 0) * (if u ∈ S then (1 : K) else 0)
      * (if v ∈ S then (1 : K) else 0) = 0 := by
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ite_true, ite_false,
    mul_zero, mul_one]
  by_cases huv : u = v
  · subst huv; simp
  · simp [hS (mem_coe.mpr hu) (mem_coe.mpr hv) huv]

/-- `τ ≥ 0` whenever `A + τ I ⪰ 0` and the graph has a vertex. -/
theorem tau_nonneg (τ : K)
    (hpsd : ∀ x : V → K, 0 ≤ x ⬝ᵥ ((G.adjMatrix K + τ • (1 : Matrix V V K)) *ᵥ x)) (v : V) :
    0 ≤ τ := by
  have h := hpsd (fun u => if u ∈ ({v} : Finset V) then 1 else 0)
  rw [form_eq, form_ind {v} (by simp)] at h
  have : ∑ u, (if u ∈ ({v} : Finset V) then (1 : K) else 0) *
      (if u ∈ ({v} : Finset V) then (1 : K) else 0) = 1 := by
    simp
  rw [this] at h
  linarith

/-- **Hoffman's ratio bound.** If `G` is `d`-regular on `n` vertices and `A + τ I` is positive
semidefinite (so `-τ ≤ λ_min`), then every independent set `S` has `|S| (d + τ) ≤ n τ`. -/
theorem card_mul_le (d : ℕ) (hreg : ∀ v, G.degree v = d) (τ : K)
    (hpsd : ∀ x : V → K, 0 ≤ x ⬝ᵥ ((G.adjMatrix K + τ • (1 : Matrix V V K)) *ᵥ x))
    (S : Finset V) (hS : G.IsIndepSet (S : Set V)) :
    (#S : K) * (d + τ) ≤ Fintype.card V * τ := by
  set n : K := (Fintype.card V : K)
  set s : K := (#S : K)
  set A : V → V → K := fun u v => if G.Adj u v then 1 else 0
  set a : V → K := fun u => if u ∈ S then 1 else 0
  have hA : ∀ u v, A u v = A v u := fun u v => by simp only [A, G.adj_comm]
  have f1 : ∑ u, ∑ v, A u v * a u * a v = 0 := form_ind S hS
  have f2 : ∑ u, ∑ v, A u v * a u = d * s := by
    calc ∑ u, ∑ v, A u v * a u = ∑ u, a u * d := by
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_mul, sum_adj d hreg u, mul_comm]
      _ = d * s := by rw [← sum_mul, sum_ind, mul_comm]
  have f2' : ∑ u, ∑ v, A u v * a v = d * s := by
    rw [sum_comm, ← f2]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hA]
  have f3 : ∑ u, ∑ v, A u v = n * d := by
    rw [sum_congr rfl fun u _ => sum_adj d hreg u, sum_const, card_univ, nsmul_eq_mul]
  have fa : ∑ u, a u = s := sum_ind S
  have faa : ∑ u, a u * a u = s := by
    rw [← fa]; exact sum_congr rfl fun u _ => by simp only [a]; split_ifs <;> simp
  have h := hpsd (fun u => n * a u - s)
  rw [form_eq] at h
  have hq : ∑ u, ∑ v, A u v * (n * a u - s) * (n * a v - s)
      = n ^ 2 * ∑ u, ∑ v, A u v * a u * a v - n * s * ∑ u, ∑ v, A u v * a u
        - n * s * ∑ u, ∑ v, A u v * a v + s ^ 2 * ∑ u, ∑ v, A u v := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hn : ∑ u, (n * a u - s) * (n * a u - s)
      = n ^ 2 * ∑ u, a u * a u - 2 * n * s * ∑ u, a u + n * s ^ 2 := by
    have : ∑ u : V, s ^ 2 = n * s ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    rw [← this]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  change 0 ≤ ∑ u, ∑ v, A u v * (n * a u - s) * (n * a v - s)
    + τ * ∑ u, (n * a u - s) * (n * a u - s) at h
  rw [hq, hn, f1, f2, f2', f3, fa, faa] at h
  -- `h : 0 ≤ n s (τ (n - s) - d s)` after simplification
  have key : 0 ≤ n * s * (n * τ - s * (d + τ)) := by nlinarith [h]
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  rcases hs0.lt_or_eq with hs | hs
  · have hle : s ≤ n := by simp only [s, n]; exact_mod_cast card_le_univ S
    have hn' : 0 < n := lt_of_lt_of_le hs hle
    have := nonneg_of_mul_nonneg_right key (mul_pos hn' hs)
    linarith
  · rw [← hs, zero_mul]
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · simp [n]
    · exact mul_nonneg hn0 (tau_nonneg τ hpsd v)

/-- **Hoffman's ratio bound** for Mathlib's independence number. -/
theorem indepNum_mul_le (d : ℕ) (hreg : ∀ v, G.degree v = d) (τ : K)
    (hpsd : ∀ x : V → K, 0 ≤ x ⬝ᵥ ((G.adjMatrix K + τ • (1 : Matrix V V K)) *ᵥ x)) :
    (G.indepNum : K) * (d + τ) ≤ Fintype.card V * τ := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact card_mul_le d hreg τ hpsd S hS.isIndepSet

/-- For the complete graph `A + I = J`, which is positive semidefinite. -/
theorem complete_psd (x : V → K) :
    0 ≤ x ⬝ᵥ (((⊤ : SimpleGraph V).adjMatrix K + (1 : K) • (1 : Matrix V V K)) *ᵥ x) := by
  rw [form_eq]
  have : ∑ u, ∑ v, (if (⊤ : SimpleGraph V).Adj u v then (1 : K) else 0) * x u * x v
      + 1 * ∑ u, x u * x u = (∑ u, x u) ^ 2 := by
    rw [sq, sum_mul_sum, one_mul, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ (mem_univ u)]
    simp only [SimpleGraph.top_adj, ne_eq, not_true_eq_false, ite_false, zero_mul, zero_add]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    simp [Ne.symm (ne_of_mem_erase hv)]
  rw [this]; positivity

/-- Non-vacuity: in the complete graph on `n ≥ 1` vertices the bound gives `α ≤ 1`. -/
theorem complete_example [Nonempty V] : (⊤ : SimpleGraph V).indepNum ≤ 1 := by
  have h := indepNum_mul_le (G := (⊤ : SimpleGraph V)) (K := ℚ) (Fintype.card V - 1)
    (fun v => by rw [SimpleGraph.complete_graph_degree]) 1 complete_psd
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have : ((Fintype.card V - 1 : ℕ) : ℚ) + 1 = Fintype.card V := by
    rw [Nat.cast_sub hpos, Nat.cast_one]; ring
  rw [this, mul_one] at h
  have hc : (0 : ℚ) < Fintype.card V := by exact_mod_cast hpos
  have := le_of_mul_le_mul_right (by linarith : ((⊤ : SimpleGraph V).indepNum : ℚ) *
    Fintype.card V ≤ 1 * Fintype.card V) hc
  exact_mod_cast this

/-- Control: for `K₂` the form with `τ = 1/2` is not semidefinite (test vector `(1, -1)`), and
the conclusion of the bound fails there for `S = {0}`: `1 · (1 + 1/2) > 2 · 1/2`. -/
theorem psd_control :
    ¬ (∀ x : Fin 2 → ℚ,
      0 ≤ x ⬝ᵥ (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℚ + (1 / 2 : ℚ) • (1 : Matrix _ _ ℚ)) *ᵥ x))
    ∧ ¬ ((#({0} : Finset (Fin 2)) : ℚ) * (1 + 1 / 2) ≤ Fintype.card (Fin 2) * (1 / 2)) := by
  refine ⟨fun h => ?_, by norm_num⟩
  have := h ![1, -1]
  rw [form_eq] at this
  simp [Fin.sum_univ_two] at this
  norm_num at this

end GraphClassics.HoffmanRatio
