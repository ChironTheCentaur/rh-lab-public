import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Kőnig's infinity lemma and rays in infinite graphs

* `GraphClassics.InfinityLemma.exists_seq_of_layers` (Kőnig's infinity lemma, 1927; Diestel
  Lemma 8.1.2): if `L 0, L 1, …` are nonempty finite sets and every element of `L (n + 1)` is
  related to some element of `L n`, there is a sequence `v₀ R v₁ R v₂ R ⋯` with `vₙ ∈ Lₙ`.
* `GraphClassics.InfinityLemma.exists_ray`: an infinite, connected, locally finite graph contains a
  ray (an injective sequence of consecutively adjacent vertices).
* `GraphClassics.InfinityLemma.exists_infinite_degree_or_ray` (Diestel Proposition 8.2.1): every
  infinite connected graph has a vertex of infinite degree or contains a ray.

## Proof

Call `u ∈ L n` good if chains from `u` upward reach infinitely many levels. Every element of a level
is reached from `L 0`, so by pigeonhole over the finite `L 0` some vertex of `L 0` is good, and for
the same reason a good vertex has a good successor in the next level; choose successively. For the
graph statements the levels are the distance classes from a fixed vertex: finite by local
finiteness, nonempty because the graph is infinite and connected, pairwise disjoint, so the
sequence is a ray.
-/

open Finset

namespace GraphClassics.InfinityLemma

variable {V : Type*}

section Layers

variable (L : ℕ → Finset V) (R : V → V → Prop)

/-- `Up n u m w`: a chain `u = x_n R x_{n+1} R ⋯ R x_m = w` with each `x_i ∈ L i`. -/
inductive Up (n : ℕ) (u : V) : ℕ → V → Prop
  | refl : u ∈ L n → Up n u n u
  | step {m : ℕ} {w w' : V} : Up n u m w → w' ∈ L (m + 1) → R w w' → Up n u (m + 1) w'

variable {L R}

lemma Up.le_and {n m : ℕ} {u w : V} (h : Up L R n u m w) : n ≤ m ∧ (m = n → w = u) ∧ u ∈ L n := by
  induction h with
  | refl hu => exact ⟨le_rfl, fun _ => rfl, hu⟩
  | step _ _ _ ih => exact ⟨by omega, fun h => by omega, ih.2.2⟩

/-- A chain from level `n` to a higher level starts with a step to level `n + 1`. -/
lemma Up.split {n m : ℕ} {u w : V} (h : Up L R n u m w) (hnm : n < m) :
    ∃ c ∈ L (n + 1), R u c ∧ Up L R (n + 1) c m w := by
  induction h with
  | refl _ => omega
  | @step m w w' h hw' hR ih =>
    rcases Nat.lt_or_ge n m with hlt | hge
    · obtain ⟨c, hc, huc, hup⟩ := ih hlt
      exact ⟨c, hc, huc, Up.step hup hw' hR⟩
    · have hmn : m = n := le_antisymm hge h.le_and.1
      have hwu : w = u := h.le_and.2.1 hmn
      rw [hmn] at hw' ⊢
      rw [hwu] at hR
      exact ⟨w', hw', hR, Up.refl hw'⟩

/-- Pigeonhole: if chains from a finite set reach arbitrarily high levels, chains from one of its
elements do. -/
lemma exists_good {n : ℕ} (S : Finset V)
    (h : ∀ M, ∃ m ≥ M, ∃ s ∈ S, ∃ w, Up L R n s m w) :
    ∃ s ∈ S, ∀ M, ∃ m ≥ M, ∃ w, Up L R n s m w := by
  classical
  by_contra hno
  push Not at hno
  choose! B hB using hno
  obtain ⟨m, hm, s, hs, w, hw⟩ := h (S.sup B)
  exact hB s hs m (le_trans (le_sup hs) hm) w hw

variable (hne : ∀ n, (L n).Nonempty) (hpar : ∀ n, ∀ w ∈ L (n + 1), ∃ u ∈ L n, R u w)
include hne hpar

omit hne in
lemma exists_up_from_zero (m : ℕ) : ∀ w ∈ L m, ∃ u, Up L R 0 u m w := by
  induction m with
  | zero => exact fun w hw => ⟨w, Up.refl hw⟩
  | succ m ih =>
    intro w hw
    obtain ⟨u, hu, huw⟩ := hpar m w hw
    obtain ⟨u₀, hu₀⟩ := ih u hu
    exact ⟨u₀, Up.step hu₀ hw huw⟩

/-- **Kőnig's infinity lemma**: nonempty finite levels, each element related to one in the level
below, carry an infinite chain. -/
theorem exists_seq_of_layers : ∃ f : ℕ → V, ∀ n, f n ∈ L n ∧ R (f n) (f (n + 1)) := by
  classical
  let Good : ℕ → V → Prop := fun n u => u ∈ L n ∧ ∀ M, ∃ m ≥ M, ∃ w, Up L R n u m w
  have h0 : ∃ u, Good 0 u := by
    obtain ⟨s, hs, hgood⟩ := exists_good (L := L) (R := R) (n := 0) (L 0) fun M => by
      obtain ⟨w, hw⟩ := hne M
      obtain ⟨u, hu⟩ := exists_up_from_zero hpar M w hw
      exact ⟨M, le_rfl, u, hu.le_and.2.2, w, hu⟩
    exact ⟨s, hs, hgood⟩
  have hnext : ∀ n u, Good n u → ∃ c, R u c ∧ Good (n + 1) c := by
    intro n u ⟨hu, hg⟩
    let S := (L (n + 1)).filter (R u)
    obtain ⟨c, hc, hgood⟩ := exists_good (L := L) (R := R) (n := n + 1) S fun M => by
      obtain ⟨m, hm, w, hw⟩ := hg (max M (n + 1))
      obtain ⟨c, hc, huc, hup⟩ := hw.split (by omega)
      exact ⟨m, le_trans (le_max_left _ _) hm, c, mem_filter.2 ⟨hc, huc⟩, w, hup⟩
    exact ⟨c, (mem_filter.1 hc).2, (mem_filter.1 hc).1, hgood⟩
  let F : (n : ℕ) → { u // Good n u } := fun n =>
    Nat.rec ⟨h0.choose, h0.choose_spec⟩
      (fun n p => ⟨(hnext n p.1 p.2).choose, (hnext n p.1 p.2).choose_spec.2⟩) n
  refine ⟨fun n => (F n).1, fun n => ⟨(F n).2.1, ?_⟩⟩
  exact (hnext n (F n).1 (F n).2).choose_spec.1

end Layers

section Graph

variable (G : SimpleGraph V)

/-- **Rays in locally finite graphs**: an infinite, connected, locally finite graph contains a
ray, i.e. an injective sequence of vertices with consecutive ones adjacent. -/
theorem exists_ray [Infinite V] [G.LocallyFinite] (hG : G.Connected) :
    ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)) := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  -- the distance layers and the balls they fill
  let step : Finset V × Finset V → Finset V × Finset V := fun p =>
    (((p.1.biUnion (fun v => G.neighborFinset v)) \ p.2), p.2 ∪ ((p.1.biUnion (fun v => G.neighborFinset v)) \ p.2))
  let P : ℕ → Finset V × Finset V := fun n => step^[n] ({v₀}, {v₀})
  let L : ℕ → Finset V := fun n => (P n).1
  let B : ℕ → Finset V := fun n => (P n).2
  have hP : ∀ n, P (n + 1) = step (P n) := fun n => Function.iterate_succ_apply' _ _ _
  have hL : ∀ n, L (n + 1) = ((L n).biUnion (fun v => G.neighborFinset v)) \ B n := fun n => by
    simp only [L, B, hP, step]
  have hB : ∀ n, B (n + 1) = B n ∪ L (n + 1) := fun n => by
    simp only [L, B, hP, step]
  have hL0 : L 0 = {v₀} := rfl
  have hB0 : B 0 = {v₀} := rfl
  have hLB : ∀ n, L n ⊆ B n := by
    intro n
    cases n with
    | zero => exact subset_refl _
    | succ n => rw [hB]; exact subset_union_right
  have hBmono : ∀ n k, n ≤ k → B n ⊆ B k := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact subset_refl _
    | succ k _ ih => exact ih.trans (by rw [hB]; exact subset_union_left)
  -- every neighbour of a vertex of `B n` lies in `B (n + 1)`
  have hBadj : ∀ n, ∀ u ∈ B n, ∀ w, G.Adj u w → w ∈ B (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro u hu w huw
      rw [hB0, mem_singleton] at hu
      rw [hB, hL, mem_union]
      by_cases hw : w ∈ B 0
      · exact Or.inl hw
      · refine Or.inr (mem_sdiff.2 ⟨mem_biUnion.2 ⟨u, by rw [hL0, hu]; simp, ?_⟩, hw⟩)
        rw [SimpleGraph.mem_neighborFinset]
        exact hu ▸ huw
    | succ n ih =>
      intro u hu w huw
      rw [hB, mem_union] at hu
      rcases hu with hu | hu
      · exact hBmono _ _ (by omega) (ih u hu w huw)
      · rw [hB (n + 1), hL (n + 1), mem_union]
        by_cases hw : w ∈ B (n + 1)
        · exact Or.inl hw
        · exact Or.inr (mem_sdiff.2 ⟨mem_biUnion.2 ⟨u, hu, by
            rw [SimpleGraph.mem_neighborFinset]; exact huw⟩, hw⟩)
  have hall : ∀ v, ∃ n, v ∈ B n := by
    intro v
    obtain ⟨p⟩ := hG.preconnected v₀ v
    suffices ∀ (a b : V) (q : G.Walk a b), ∀ n, a ∈ B n → b ∈ B (n + q.length) by
      exact ⟨_, this v₀ v p 0 (by rw [hB0]; simp)⟩
    intro a b q
    induction q with
    | nil => intro n h; simpa using h
    | cons h _ ih =>
      intro n hn
      rw [SimpleGraph.Walk.length_cons, ← add_assoc, add_right_comm]
      exact ih (n + 1) (hBadj n _ hn _ h)
  have hne : ∀ n, (L n).Nonempty := by
    intro n
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hempty : ∀ k, n ≤ k → L k = ∅ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hemp
      | succ k _ ih => rw [hL, ih, biUnion_empty, empty_sdiff]
    have hstuck : ∀ k, n ≤ k → B k = B n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => rw [hB, hempty (k + 1) (by omega), union_empty, ih]
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (B n)
    obtain ⟨k, hk⟩ := hall w
    exact hw (by
      rcases le_total k n with hkn | hnk
      · exact hBmono k n hkn hk
      · rwa [hstuck k hnk] at hk)
  have hpar : ∀ n, ∀ w ∈ L (n + 1), ∃ u ∈ L n, G.Adj u w := by
    intro n w hw
    rw [hL] at hw
    obtain ⟨u, hu, huw⟩ := mem_biUnion.1 (mem_sdiff.1 hw).1
    exact ⟨u, hu, (SimpleGraph.mem_neighborFinset _ _ _).1 huw⟩
  obtain ⟨f, hf⟩ := exists_seq_of_layers hne hpar
  refine ⟨f, ?_, fun n => (hf n).2⟩
  -- the layers are pairwise disjoint
  have hdisj : ∀ m n, m < n → ∀ v, v ∈ L m → v ∉ L n := by
    intro m n hmn v hm hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hL] at hn
    exact (mem_sdiff.1 hn).2 (hBmono m k (by omega) (hLB m hm))
  intro m n hmn
  by_contra hne'
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact hdisj m n h (f m) (hf m).1 (hmn ▸ (hf n).1)
  · exact hdisj n m h (f n) (hf n).1 (hmn ▸ (hf m).1)

/-- **Diestel, Proposition 8.2.1**: every infinite connected graph has a vertex of infinite degree
or contains a ray. -/
theorem exists_infinite_degree_or_ray [Infinite V] (hG : G.Connected) :
    (∃ v, (G.neighborSet v).Infinite) ∨
      ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)) := by
  by_cases h : ∃ v, (G.neighborSet v).Infinite
  · exact Or.inl h
  · push Not at h
    have : G.LocallyFinite := fun v => (h v).fintype
    exact Or.inr (exists_ray G hG)

end Graph

end GraphClassics.InfinityLemma
