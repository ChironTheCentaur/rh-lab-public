import GraphClassics.LocalCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Lovász's degree-splitting theorem

If every vertex of `G` has degree at most `s + t + 1`, the vertices split into `A` and `B` with
every vertex of `A` having at most `s` neighbours in `A` and every vertex of `B` at most `t`
neighbours in `B` (Lovász 1966): `SimpleGraph.exists_finset_degree_split`.

## Proof

Take `A` minimizing `Φ(A) = (t + 1) · P(A) + (s + 1) · P(B)`, where `P` counts ordered adjacent
pairs inside a part. Moving `v` from its part changes `Φ` by `2 (w' · a - w · s_v)`, where `s_v`
and `a` count the neighbours of `v` in its own part and in the other, and `w`, `w'` are the
weights of the two parts. If `v ∈ A` had `s_v ≥ s + 1`, then `a ≤ t` and the change is at most
`2 ((s + 1) t - (t + 1)(s + 1)) < 0`; symmetrically for `B`.
-/

open Finset

namespace GraphClassics.LovaszSplit

open GraphClassics.LocalCut

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The weight of the part containing `x`. -/
def wt (s t : ℕ) (A : Finset V) (x : V) : ℕ := if x ∈ A then t + 1 else s + 1

variable (G) in
/-- The potential. -/
def Φ (s t : ℕ) (A : Finset V) : ℕ := ∑ x, wt s t A x * same G A x

omit [Fintype V] in
lemma wt_flip_of_ne (s t : ℕ) (A : Finset V) {v x : V} (hxv : x ≠ v) :
    wt s t (flip A v) x = wt s t A x := by
  unfold wt
  simp only [mem_flip, hxv, ne_eq, not_false_eq_true, iff_true]

omit [Fintype V] in
lemma wt_flip_self (s t : ℕ) (A : Finset V) (v : V) :
    wt s t (flip A v) v = if v ∈ A then s + 1 else t + 1 := by
  unfold wt
  by_cases hv : v ∈ A <;> simp [mem_flip, hv]

lemma sum_wt_ind_same (s t : ℕ) (A : Finset V) (v : V) :
    ∑ x ∈ univ.erase v, wt s t A x * (if G.Adj x v ∧ (v ∈ A ↔ x ∈ A) then 1 else 0) =
      wt s t A v * same G A v := by
  rw [← sum_ind_same, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · unfold wt; simp only [h.2]
  · simp

lemma sum_wt_ind_cross (s t : ℕ) (A : Finset V) (v : V) :
    ∑ x ∈ univ.erase v, wt s t A x * (if G.Adj x v ∧ (v ∈ A ↔ x ∉ A) then 1 else 0) =
      (if v ∈ A then s + 1 else t + 1) * cross G A v := by
  rw [← sum_ind_cross, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x v ∧ (v ∈ A ↔ x ∉ A)
  · unfold wt
    by_cases hv : v ∈ A
    · have hx : x ∉ A := h.2.1 hv
      simp [hv, hx, h]
    · have hx : x ∈ A := by
        by_contra hx
        exact hv (h.2.2 hx)
      simp [hv, hx, h]
  · simp [h]

lemma Φ_flip (s t : ℕ) (A : Finset V) (v : V) :
    Φ G s t (flip A v) + 2 * (wt s t A v * same G A v) =
      Φ G s t A + 2 * ((if v ∈ A then s + 1 else t + 1) * cross G A v) := by
  unfold Φ
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), same_flip_self,
    wt_flip_self]
  have h := sum_congr (s₁ := univ.erase v) rfl fun x hx =>
    congrArg (wt s t A x * ·) (same_flip_of_ne (G := G) A (ne_of_mem_erase hx))
  simp only [mul_add, sum_add_distrib, sum_wt_ind_same, sum_wt_ind_cross] at h
  have h' : ∑ x ∈ univ.erase v, wt s t (flip A v) x * same G (flip A v) x =
      ∑ x ∈ univ.erase v, wt s t A x * same G (flip A v) x :=
    sum_congr rfl fun x hx => by rw [wt_flip_of_ne s t A (ne_of_mem_erase hx)]
  rw [h']
  linarith

end GraphClassics.LovaszSplit

open GraphClassics.LocalCut GraphClassics.LovaszSplit in
/-- **Lovász's splitting theorem.** If `Δ(G) ≤ s + t + 1`, the vertices split into `A` and its
complement with every vertex of `A` having at most `s` neighbours in `A` and every vertex
outside `A` at most `t` neighbours outside `A`. -/
theorem SimpleGraph.exists_finset_degree_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (hΔ : ∀ v, G.degree v ≤ s + t + 1) :
    ∃ A : Finset V, (∀ v ∈ A, #(univ.filter fun u => G.Adj v u ∧ u ∈ A) ≤ s) ∧
      ∀ v, v ∉ A → #(univ.filter fun u => G.Adj v u ∧ u ∉ A) ≤ t := by
  obtain ⟨A, -, hA⟩ := exists_min_image (univ : Finset (Finset V)) (Φ G s t) univ_nonempty
  have key : ∀ v, wt s t A v * same G A v ≤ (if v ∈ A then s + 1 else t + 1) * cross G A v := by
    intro v
    have h1 := Φ_flip (G := G) s t A v
    have h2 := hA (flip A v) (mem_univ _)
    omega
  refine ⟨A, fun v hv => ?_, fun v hv => ?_⟩
  · have hk := key v
    have hd := same_add_cross (G := G) A v
    have hΔv := hΔ v
    simp only [wt, hv, ↓reduceIte] at hk
    have hs : same G A v = #(univ.filter fun u => G.Adj v u ∧ u ∈ A) := by
      unfold same
      congr 1
      exact filter_congr fun u _ => by simp [hv]
    rw [← hs]
    by_contra hlt
    push Not at hlt
    have : cross G A v ≤ t := by omega
    nlinarith
  · have hk := key v
    have hd := same_add_cross (G := G) A v
    have hΔv := hΔ v
    simp only [wt, hv, ↓reduceIte] at hk
    have hs : same G A v = #(univ.filter fun u => G.Adj v u ∧ u ∉ A) := by
      unfold same
      congr 1
      exact filter_congr fun u _ => by simp [hv]
    rw [← hs]
    by_contra hlt
    push Not at hlt
    have : cross G A v ≤ s := by omega
    nlinarith
