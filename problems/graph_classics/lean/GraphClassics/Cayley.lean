import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Cayley's formula

There are `n ^ (n - 2)` labelled trees on `n` vertices (Borchardt 1860, Cayley 1889):
`SimpleGraph.card_isTree`. More generally, the maps `f` sending a set `N` of vertices into
`R ∪ N` so that every vertex of `N` reaches `R` under iteration (rooted forests with root set `R`,
`f` sending each vertex to its parent) number `|R| (|R| + |N|) ^ (|N| - 1)` for nonempty `N`:
`GraphClassics.Cayley.card_S`.

## Proof

Fix a root `r ∈ R`. Recording the set `C` of vertices whose parent is `r`, and then making them
roots, is a bijection onto the pairs (`C ⊆ N`, a rooted forest on `R \ {r} ∪ C` and `N \ C`).
Counting by `|C| = i` and induction give
`1 + ∑_{i < |N|} C(|N|, i) (|R| - 1 + i) (|R| + |N| - 1) ^ (|N| - 1 - i)`, which the binomial
theorem evaluates to `|R| (|R| + |N|) ^ (|N| - 1)` (`ident`). With one root `ρ`, a tree
corresponds to the map sending each vertex `x ≠ ρ` to the next vertex on the path from `x` to
`ρ`; conversely the edges `x f(x)` of such a map form a tree, whose paths to `ρ` follow `f`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Cayley

/-- The binomial identity behind the forest count:
`1 + ∑_{i ≤ b} C(b+1, i) (a + i) (a + b + 1)^(b - i) = (a + 1)(a + b + 2)^b`. -/
lemma ident (a b : ℕ) : ∑ i ∈ range (b + 2), (b + 1).choose i *
    (if i = b + 1 then 1 else (a + i) * (a + b + 1) ^ (b - i)) = (a + 1) * (a + b + 2) ^ b := by
  rw [sum_range_succ]
  simp only [↓reduceIte, Nat.choose_self, mul_one]
  have hX : ∑ i ∈ range (b + 1), (b + 1).choose i *
      (if i = b + 1 then 1 else (a + i) * (a + b + 1) ^ (b - i)) =
      ∑ t ∈ range (b + 1), (b + 1).choose (t + 1) * (a + b - t) * (a + b + 1) ^ t := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.1 ht
    rw [show b + 1 - 1 - t = b - t by omega]
    split_ifs with h
    · omega
    rw [show b - (b - t) = t by omega,
      show a + (b - t) = a + b - t by omega, ← mul_assoc]
    congr 2
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [hX]
  set M := a + b + 1
  -- the binomial sums
  have h1 : ∑ t ∈ range (b + 1), b.choose t * M ^ t = (M + 1) ^ b := by
    rw [add_pow]
    simp only [one_pow, mul_one, Nat.cast_id]
    exact sum_congr rfl fun t _ => mul_comm _ _
  have h2 : (M + 1) ^ (b + 1) = ∑ t ∈ range (b + 1), (b + 1).choose (t + 1) * M ^ (t + 1) + 1 := by
    rw [add_pow, sum_range_succ']
    simp only [one_pow, mul_one, Nat.cast_id, pow_zero, Nat.choose_zero_right]
    exact congrArg (· + 1) (sum_congr rfl fun t _ => mul_comm _ _)
  have h3 : ∀ t ∈ range (b + 1), (b + 1).choose (t + 1) * (a + b - t) * M ^ t +
      (b + 1) * (b.choose t * M ^ t) = (b + 1).choose (t + 1) * M ^ (t + 1) := by
    intro t ht
    have ht' := mem_range.1 ht
    have hc := Nat.add_one_mul_choose_eq b t
    have hM : M = (a + b - t) + (t + 1) := by omega
    calc (b + 1).choose (t + 1) * (a + b - t) * M ^ t + (b + 1) * (b.choose t * M ^ t)
        = (b + 1).choose (t + 1) * (a + b - t) * M ^ t + ((b + 1) * b.choose t) * M ^ t := by
          ring
      _ = (b + 1).choose (t + 1) * ((a + b - t) + (t + 1)) * M ^ t := by
          rw [hc]
          ring
      _ = (b + 1).choose (t + 1) * M ^ (t + 1) := by rw [← hM]; ring
  have h4 := sum_congr rfl h3
  rw [sum_add_distrib, ← mul_sum, h1] at h4
  have h5 : (M + 1) ^ (b + 1) = (M + 1) ^ b * (a + 1) + (M + 1) ^ b * (b + 1) := by
    rw [pow_succ, ← mul_add]
    congr 1
    omega
  have : M + 1 = a + b + 2 := rfl
  rw [← this]
  nlinarith [h2, h4, h5]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f` is a rooted forest on roots `R` and non-roots `N`: it maps `N` into `R ∪ N`, fixes
everything outside `N`, and every vertex of `N` reaches `R` under iteration. -/
def Acyc (R N : Finset V) (f : V → V) : Prop :=
  (∀ x ∈ N, f x ∈ R ∪ N) ∧ (∀ x, x ∉ N → f x = x) ∧ ∀ x ∈ N, ∃ k, f^[k] x ∈ R

open Classical in
/-- The rooted forests on `R` and `N`, as maps. -/
noncomputable def S (R N : Finset V) : Finset (V → V) := univ.filter (Acyc R N)

lemma mem_S {R N : Finset V} {f : V → V} : f ∈ S R N ↔ Acyc R N f := by
  classical
  simp [S]

lemma iterate_eq {A : Finset V} {f g : V → V} (hfg : ∀ y ∈ A, f y = g y) (x : V) :
    ∀ k, (∀ i < k, f^[i] x ∈ A) → f^[k] x = g^[k] x
  | 0, _ => rfl
  | k + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← iterate_eq hfg x k (fun i hi => h i (by omega)), hfg _ (h k (by omega))]

lemma exists_exit {A : Finset V} {f : V → V} {x : V} (h : ∃ k, f^[k] x ∉ A) :
    ∃ k, f^[k] x ∉ A ∧ ∀ i < k, f^[i] x ∈ A := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun i hi => not_not.1 (Nat.find_min h hi)⟩

/-- Removing a root `r` and promoting its children. -/
lemma card_S_eq_sum {R N : Finset V} (hRN : Disjoint R N) {r : V} (hr : r ∈ R) :
    #(S R N) = ∑ C ∈ N.powerset, #(S (R.erase r ∪ C) (N \ C)) := by
  rw [← card_sigma]
  have hrN : r ∉ N := disjoint_left.1 hRN hr
  refine card_bij' (fun f _ => ⟨N.filter (f · = r), fun x => if f x = r ∧ x ∈ N then x else f x⟩)
    (fun p _ => fun x => if x ∈ p.1 then r else p.2 x) ?_ ?_ ?_ ?_
  · -- the image is a forest on the new roots
    intro f hf
    obtain ⟨h1, h2, h3⟩ := mem_S.1 hf
    refine mem_sigma.2 ⟨mem_powerset.2 (filter_subset _ _), mem_S.2 ⟨?_, ?_, ?_⟩⟩
    · intro x hx
      obtain ⟨hxN, hxC⟩ := mem_sdiff.1 hx
      have hfx : f x ≠ r := fun h => hxC (mem_filter.2 ⟨hxN, h⟩)
      simp only [hfx, false_and, ite_false]
      rcases mem_union.1 (h1 x hxN) with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_erase.2 ⟨hfx, h⟩))
      · by_cases hC : f x ∈ N.filter (f · = r)
        · exact mem_union_left _ (mem_union_right _ hC)
        · exact mem_union_right _ (mem_sdiff.2 ⟨h, hC⟩)
    · intro x hx
      dsimp only at hx ⊢
      split_ifs with h
      · rfl
      · by_cases hxN : x ∈ N
        · exact absurd ⟨(mem_filter.1 (by_contra fun h' => hx (mem_sdiff.2 ⟨hxN, h'⟩))).2, hxN⟩ h
        · exact h2 x hxN
    · intro x hx
      obtain ⟨hxN, hxC⟩ := mem_sdiff.1 hx
      have hagree : ∀ y ∈ N \ N.filter (f · = r), f y =
          (fun x => if f x = r ∧ x ∈ N then x else f x) y := by
        intro y hy
        obtain ⟨hyN, hyC⟩ := mem_sdiff.1 hy
        have : f y ≠ r := fun h => hyC (mem_filter.2 ⟨hyN, h⟩)
        simp [this]
      obtain ⟨k, hk⟩ := h3 x hxN
      obtain ⟨k₀, hk₀, hbefore⟩ := exists_exit (A := N \ N.filter (f · = r)) (f := f) (x := x)
        ⟨k, fun h => disjoint_left.1 hRN hk (mem_sdiff.1 h).1⟩
      refine ⟨k₀, ?_⟩
      rw [← iterate_eq hagree x k₀ hbefore]
      have hk₀0 : k₀ ≠ 0 := by
        rintro rfl
        exact hk₀ hx
      obtain ⟨j, rfl⟩ : ∃ j, k₀ = j + 1 := ⟨k₀ - 1, by omega⟩
      have hz := hbefore j (by omega)
      obtain ⟨hzN, hzC⟩ := mem_sdiff.1 hz
      have hfz : f (f^[j] x) ≠ r := fun h => hzC (mem_filter.2 ⟨hzN, h⟩)
      rw [Function.iterate_succ_apply'] at hk₀ ⊢
      rcases mem_union.1 (h1 _ hzN) with h | h
      · exact mem_union_left _ (mem_erase.2 ⟨hfz, h⟩)
      · exact mem_union_right _ (by_contra fun h' => hk₀ (mem_sdiff.2 ⟨h, h'⟩))
  · -- the inverse image is a forest on `R`
    rintro ⟨C, g⟩ hp
    obtain ⟨hC, hg⟩ := mem_sigma.1 hp
    have hCN : C ⊆ N := mem_powerset.1 hC
    obtain ⟨g1, g2, g3⟩ := mem_S.1 hg
    dsimp only at g1 g2 g3
    have hsub : ∀ y ∈ (R.erase r ∪ C) ∪ (N \ C), y ∈ R ∪ N := by
      intro y hy
      simp only [mem_union, mem_erase, mem_sdiff] at hy
      rcases hy with (⟨-, h⟩ | h) | ⟨h, -⟩
      · exact mem_union_left _ h
      · exact mem_union_right _ (hCN h)
      · exact mem_union_right _ h
    refine mem_S.2 ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · dsimp only
      split_ifs with h
      · exact mem_union_left _ hr
      · exact hsub _ (g1 x (mem_sdiff.2 ⟨hx, h⟩))
    · dsimp only
      rw [ite_eq_right (fun h => hx (hCN h))]
      exact g2 x fun h => hx (mem_sdiff.1 h).1
    · dsimp only
      by_cases hxC : x ∈ C
      · exact ⟨1, by simp [hxC, hr]⟩
      have hagree : ∀ y ∈ N \ C, (fun x => if x ∈ C then r else g x) y = g y := by
        intro y hy
        simp [(mem_sdiff.1 hy).2]
      have hx' : x ∈ N \ C := mem_sdiff.2 ⟨hx, hxC⟩
      obtain ⟨k, hk⟩ := g3 x hx'
      have hout : ∀ y ∈ R.erase r ∪ C, y ∉ N \ C := by
        intro y hy h
        rcases mem_union.1 hy with h' | h'
        · exact disjoint_left.1 hRN (mem_of_mem_erase h') (mem_sdiff.1 h).1
        · exact (mem_sdiff.1 h).2 h'
      obtain ⟨k₀, hk₀, hbefore⟩ := exists_exit (A := N \ C) (f := g) (x := x) ⟨k, hout _ hk⟩
      have heq := (iterate_eq (fun y hy => (hagree y hy).symm) x k₀ hbefore).symm
      have hk₀0 : k₀ ≠ 0 := by
        rintro rfl
        exact hk₀ hx'
      obtain ⟨j, rfl⟩ : ∃ j, k₀ = j + 1 := ⟨k₀ - 1, by omega⟩
      have hy : g^[j + 1] x ∈ R.erase r ∪ C := by
        rw [Function.iterate_succ_apply'] at hk₀ ⊢
        rcases mem_union.1 (g1 _ (hbefore j (by omega))) with h | h
        · exact h
        · exact absurd h hk₀
      rcases mem_union.1 hy with h | h
      · exact ⟨j + 1, by rw [heq]; exact mem_of_mem_erase h⟩
      · refine ⟨j + 2, ?_⟩
        rw [Function.iterate_succ_apply', heq]
        rw [ite_eq_left h]
        exact hr
  · -- left inverse
    intro f hf
    funext x
    simp only [mem_filter]
    by_cases h : x ∈ N ∧ f x = r
    · rw [ite_eq_left h, h.2]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩)]
  · -- right inverse
    rintro ⟨C, g⟩ hp
    obtain ⟨hC, hg⟩ := mem_sigma.1 hp
    have hCN : C ⊆ N := mem_powerset.1 hC
    obtain ⟨g1, g2, -⟩ := mem_S.1 hg
    dsimp only at g1 g2
    have hgr : ∀ x ∈ N, x ∉ C → g x ≠ r := by
      intro x hxN hxC h
      have := g1 x (mem_sdiff.2 ⟨hxN, hxC⟩)
      rw [h] at this
      simp only [mem_union, mem_erase, mem_sdiff, ne_eq, not_true_eq_false, false_and,
        false_or] at this
      rcases this with h' | ⟨h', -⟩
      · exact hrN (hCN h')
      · exact hrN h'
    have hfilt : N.filter (fun x => (if x ∈ C then r else g x) = r) = C := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hxN, h⟩
        by_contra hxC
        rw [ite_eq_right hxC] at h
        exact hgr x hxN hxC h
      · intro hxC
        exact ⟨hCN hxC, by rw [ite_eq_left hxC]⟩
    refine Sigma.ext hfilt (heq_of_eq (funext fun x => ?_))
    by_cases hxC : x ∈ C
    · simp only [hxC, ite_true, true_and, hCN hxC]
      exact (g2 x fun h => (mem_sdiff.1 h).2 hxC).symm
    · simp only [hxC, ite_false]
      by_cases hxN : x ∈ N
      · rw [ite_eq_right (fun h => hgr x hxN hxC h.1)]
      · rw [ite_eq_right (fun h => hxN h.2)]

lemma S_empty_N (R : Finset V) : S R ∅ = {id} := by
  ext f
  rw [mem_S, mem_singleton]
  constructor
  · rintro ⟨-, h2, -⟩
    funext x
    exact h2 x (notMem_empty x)
  · rintro rfl
    exact ⟨by simp, fun x _ => rfl, by simp⟩

lemma S_empty_R {N : Finset V} (hN : N.Nonempty) : S ∅ N = ∅ := by
  ext f
  simp only [mem_S, notMem_empty, iff_false]
  rintro ⟨-, -, h3⟩
  obtain ⟨x, hx⟩ := hN
  obtain ⟨k, hk⟩ := h3 x hx
  exact notMem_empty _ hk

/-- **The rooted forest count**: `|R| (|R| + |N|) ^ (|N| - 1)` for nonempty `N`. -/
lemma card_S : ∀ (m : ℕ) (R N : Finset V), Disjoint R N → #R + #N = m →
    #(S R N) = if N = ∅ then 1 else #R * (#R + #N) ^ (#N - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro R N hRN hm
  rcases N.eq_empty_or_nonempty with rfl | hN
  · simp [S_empty_N]
  rw [ite_eq_right hN.ne_empty]
  rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp [S_empty_R hN]
  rw [card_S_eq_sum hRN hr]
  have hRpos := card_pos.2 ⟨r, hr⟩
  have hterm : ∀ C ∈ N.powerset, #(S (R.erase r ∪ C) (N \ C)) =
      (fun i => if i = #N then 1 else (#R - 1 + i) * (#R + #N - 1) ^ (#N - i - 1)) #C := by
    intro C hC
    have hCN := mem_powerset.1 hC
    have hRC : Disjoint (R.erase r) C :=
      disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right hCN hRN)
    have hdisj : Disjoint (R.erase r ∪ C) (N \ C) := by
      rw [disjoint_union_left]
      exact ⟨disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right sdiff_subset hRN),
        disjoint_sdiff⟩
    have hc1 : #(R.erase r ∪ C) = #R - 1 + #C := by
      rw [card_union_of_disjoint hRC, card_erase_of_mem hr]
    have hc2 : #(N \ C) = #N - #C := card_sdiff_of_subset hCN
    have hCle := card_le_card hCN
    rw [ih (m - 1) (by omega) _ _ hdisj (by omega)]
    dsimp only
    by_cases hCeq : #C = #N
    · have hCN' : C = N := eq_of_subset_of_card_le hCN hCeq.ge
      have hE : N \ C = ∅ := sdiff_eq_empty_iff_subset.2 hCN'.ge
      rw [ite_eq_left hE, ite_eq_left hCeq]
    · have hne : N \ C ≠ ∅ := by
        intro h
        rw [sdiff_eq_empty_iff_subset] at h
        exact hCeq (le_antisymm hCle (card_le_card h))
      rw [ite_eq_right hne, ite_eq_right hCeq, hc1, hc2,
        show #R - 1 + #C + (#N - #C) = #R + #N - 1 by omega]
  rw [sum_congr rfl hterm,
    sum_powerset_apply_card (fun i => if i = #N then 1 else
      (#R - 1 + i) * (#R + #N - 1) ^ (#N - i - 1))]
  obtain ⟨a, ha⟩ : ∃ a, #R = a + 1 := ⟨#R - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, #N = b + 1 := ⟨#N - 1, by have := card_pos.2 hN; omega⟩
  rw [ha, hb, show a + 1 + (b + 1) = a + b + 2 by omega, show b + 1 - 1 = b by omega, ← ident a b]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 1
  split_ifs
  · rfl
  · rw [show a + b + 2 - 1 = a + b + 1 by omega, show b + 1 - i - 1 = b - i by omega,
      Nat.add_sub_cancel]

/-- **Cayley's formula for parent maps**: maps with a single root `ρ`. -/
lemma card_S_root (ρ : V) : #(S {ρ} (univ.erase ρ)) = Fintype.card V ^ (Fintype.card V - 2) := by
  have hc : #(univ.erase ρ) = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨ρ⟩
  rw [card_S _ _ _ (disjoint_singleton_left.2 (notMem_erase _ _)) rfl, card_singleton, hc]
  split_ifs with h
  · have : Fintype.card V - 1 = 0 := by rw [← hc, h, card_empty]
    rw [show Fintype.card V = 1 by omega]
    rfl
  · rw [one_mul, show 1 + (Fintype.card V - 1) = Fintype.card V by omega,
      show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega]

/-- `f` is a parent map with root `ρ`: `ρ` is fixed and every vertex reaches `ρ`. -/
def Par (ρ : V) (f : V → V) : Prop := f ρ = ρ ∧ ∀ x, ∃ k, f^[k] x = ρ

lemma acyc_iff_par (ρ : V) (f : V → V) : Acyc {ρ} (univ.erase ρ) f ↔ Par ρ f := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨h2 ρ (notMem_erase _ _), fun x => ?_⟩
    by_cases hx : x = ρ
    · exact ⟨0, hx⟩
    · obtain ⟨k, hk⟩ := h3 x (mem_erase.2 ⟨hx, mem_univ _⟩)
      exact ⟨k, mem_singleton.1 hk⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x _ => by simp, fun x hx => ?_, fun x _ => ?_⟩
    · have : x = ρ := by simpa using hx
      rw [this, h1]
    · obtain ⟨k, hk⟩ := h2 x
      exact ⟨k, mem_singleton.2 hk⟩

/-- The graph of a map: `x` is joined to `f x` whenever they differ. -/
def toGraph (f : V → V) : SimpleGraph V := SimpleGraph.fromRel fun x y => f x = y

lemma reachable_iterate (f : V → V) (x : V) : ∀ k, (toGraph f).Reachable x (f^[k] x)
  | 0 => .refl _
  | k + 1 => by
    refine (reachable_iterate f x k).trans ?_
    rw [Function.iterate_succ_apply']
    by_cases h : f^[k] x = f (f^[k] x)
    · rw [← h]
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl rfl⟩

lemma connected_toGraph {ρ : V} {f : V → V} (hf : Par ρ f) : (toGraph f).Connected := by
  have : Nonempty V := ⟨ρ⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  obtain ⟨k, hk⟩ := hf.2 x
  obtain ⟨l, hl⟩ := hf.2 y
  have h1 := reachable_iterate f x k
  have h2 := reachable_iterate f y l
  rw [hk] at h1
  rw [hl] at h2
  exact h1.trans h2.symm

/-- The depth of a vertex: the number of steps it takes to reach the root. -/
noncomputable def depth {ρ : V} {f : V → V} (hf : Par ρ f) (x : V) : ℕ :=
  by classical exact Nat.find (hf.2 x)

lemma iterate_depth {ρ : V} {f : V → V} (hf : Par ρ f) (x : V) : f^[depth hf x] x = ρ := by
  classical
  exact Nat.find_spec (hf.2 x)

lemma depth_le {ρ : V} {f : V → V} (hf : Par ρ f) {x : V} {k : ℕ} (hk : f^[k] x = ρ) :
    depth hf x ≤ k := by
  classical
  exact Nat.find_min' (hf.2 x) hk

lemma depth_eq {ρ : V} {f : V → V} (hf : Par ρ f) {x : V} (hx : x ≠ ρ) :
    depth hf x = depth hf (f x) + 1 := by
  have h0 : depth hf x ≠ 0 := by
    intro h
    have := iterate_depth hf x
    rw [h] at this
    exact hx this
  have h1 : depth hf (f x) ≤ depth hf x - 1 := by
    apply depth_le
    rw [← Function.iterate_succ_apply, show (depth hf x - 1).succ = depth hf x by omega]
    exact iterate_depth hf x
  have h2 : depth hf x ≤ depth hf (f x) + 1 := by
    apply depth_le
    rw [Function.iterate_succ_apply]
    exact iterate_depth hf (f x)
  omega

lemma exists_path {ρ : V} {f : V → V} (hf : Par ρ f) : ∀ n x, depth hf x = n →
    ∃ q : (toGraph f).Walk x ρ, q.IsPath ∧ (∀ v ∈ q.support, depth hf v ≤ n) ∧
      (x ≠ ρ → q.snd = f x)
  | 0, x, hx => by
    have : x = ρ := by simpa [hx] using iterate_depth hf x
    subst this
    exact ⟨.nil, by simp, by simp [hx], fun h => (h rfl).elim⟩
  | n + 1, x, hx => by
    have hxρ : x ≠ ρ := by
      rintro rfl
      have := depth_le hf (k := 0) rfl
      omega
    have hd := depth_eq hf hxρ
    obtain ⟨q, hq, hsupp, -⟩ := exists_path hf n (f x) (by omega)
    have hne : x ≠ f x := by
      intro h
      rw [← h] at hd
      omega
    have hadj : (toGraph f).Adj x (f x) := ⟨hne, Or.inl rfl⟩
    refine ⟨.cons hadj q, hq.cons fun hmem => ?_, fun v hv => ?_, fun _ => by simp⟩
    · have := hsupp x hmem
      omega
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · omega
      · have := hsupp v hv
        omega

/-- The graph of a parent map is a tree. -/
lemma isTree_toGraph {ρ : V} {f : V → V} (hf : Par ρ f) : (toGraph f).IsTree := by
  have hne : ∀ x, x ≠ ρ → x ≠ f x := fun x hx h => by
    have := depth_eq hf hx
    rw [← h] at this
    omega
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨connected_toGraph hf, ?_⟩
  let e : {x // x ≠ ρ} → (toGraph f).edgeSet := fun x => ⟨s(x.1, f x.1), hne x.1 x.2, Or.inl rfl⟩
  have hbij : Function.Bijective e := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rcases Sym2.eq_iff.1 (congrArg Subtype.val hxy) with ⟨h, -⟩ | ⟨h1, h2⟩
      all_goals simp only at *
      · exact Subtype.ext h
      · -- `x` and `y` would swap forever
        exfalso
        have hxy' : ∀ k, f^[2 * k] x = x := fun k => by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
              Function.iterate_succ_apply', ih, h2, ← h1]
        obtain ⟨k, hk⟩ := hf.2 x
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [← two_mul, hxy'] at hk
          exact hx hk
        · rw [show f^[2 * j + 1] x = f (f^[2 * j] x) from Function.iterate_succ_apply' f _ x,
            hxy', h2] at hk
          exact hy hk
    · rintro ⟨e', he'⟩
      induction e' using Sym2.ind with
      | h a b =>
        obtain ⟨hab, h | h⟩ := he'
        · have ha : a ≠ ρ := by
            rintro rfl
            exact hab (hf.1.symm.trans h)
          exact ⟨⟨a, ha⟩, by simp [e, h]⟩
        · have hb : b ≠ ρ := by
            rintro rfl
            exact hab (h.symm.trans hf.1)
          exact ⟨⟨b, hb⟩, by simp [e, h, Sym2.eq_swap]⟩
  rw [← Nat.card_congr (Equiv.ofBijective e hbij)]
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Nat.card_eq_fintype_card]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨ρ⟩
  omega

/-- The path of a tree from `x` to the root. -/
noncomputable def treePath {T : SimpleGraph V} (hT : T.IsTree) (ρ x : V) : T.Walk x ρ :=
  (hT.existsUnique_path x ρ).exists.choose

lemma treePath_isPath {T : SimpleGraph V} (hT : T.IsTree) (ρ x : V) :
    (treePath hT ρ x).IsPath :=
  (hT.existsUnique_path x ρ).exists.choose_spec

/-- The parent map of a tree with root `ρ`: the next vertex on the path to `ρ`. -/
noncomputable def parent {T : SimpleGraph V} (hT : T.IsTree) (ρ x : V) : V :=
  (treePath hT ρ x).snd

lemma parent_root {T : SimpleGraph V} (hT : T.IsTree) (ρ : V) : parent hT ρ ρ = ρ := by
  have h := SimpleGraph.Walk.isPath_iff_nil.1 (treePath_isPath hT ρ ρ)
  exact SimpleGraph.Walk.getVert_of_length_le _
    (by rw [SimpleGraph.Walk.length_eq_zero_iff.2 h]; omega)

lemma adj_parent {T : SimpleGraph V} (hT : T.IsTree) {ρ x : V} (hx : x ≠ ρ) :
    T.Adj x (parent hT ρ x) :=
  SimpleGraph.Walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne hx)

lemma length_treePath_parent {T : SimpleGraph V} (hT : T.IsTree) {ρ x : V} (hx : x ≠ ρ) :
    (treePath hT ρ (parent hT ρ x)).length + 1 = (treePath hT ρ x).length := by
  have hnil := SimpleGraph.Walk.not_nil_of_ne (p := treePath hT ρ x) hx
  have : treePath hT ρ (parent hT ρ x) = (treePath hT ρ x).tail :=
    (hT.existsUnique_path _ ρ).unique (treePath_isPath hT ρ _) (treePath_isPath hT ρ x).tail
  rw [this]
  exact SimpleGraph.Walk.length_tail_add_one hnil

lemma par_parent {T : SimpleGraph V} (hT : T.IsTree) (ρ : V) : Par ρ (parent hT ρ) := by
  refine ⟨parent_root hT ρ, fun x => ⟨(treePath hT ρ x).length, ?_⟩⟩
  suffices ∀ n x, (treePath hT ρ x).length = n → (parent hT ρ)^[n] x = ρ from this _ x rfl
  intro n
  induction n with
  | zero => exact fun x hx => SimpleGraph.Walk.eq_of_length_eq_zero hx
  | succ n ih =>
    intro x hx
    have hxρ : x ≠ ρ := by
      intro h0
      rw [h0] at hx
      have h := SimpleGraph.Walk.isPath_iff_nil.1 (treePath_isPath hT ρ ρ)
      rw [SimpleGraph.Walk.length_eq_zero_iff.2 h] at hx
      omega
    rw [Function.iterate_succ_apply]
    exact ih _ (by have := length_treePath_parent hT hxρ; omega)

lemma toGraph_parent {T : SimpleGraph V} (hT : T.IsTree) (ρ : V) : toGraph (parent hT ρ) = T := by
  have hle : toGraph (parent hT ρ) ≤ T := by
    rintro a b ⟨hab, h | h⟩
    · have ha : a ≠ ρ := by
        rintro rfl
        exact hab ((parent_root hT a).symm.trans h)
      exact h ▸ adj_parent hT ha
    · have hb : b ≠ ρ := by
        rintro rfl
        exact hab (h.symm.trans (parent_root hT b))
      exact (h ▸ adj_parent hT hb).symm
  exact le_antisymm hle
    ((SimpleGraph.isTree_iff_minimal_connected.1 hT).2 (connected_toGraph (par_parent hT ρ)) hle)

lemma parent_toGraph {ρ : V} {f : V → V} (hf : Par ρ f) :
    parent (isTree_toGraph hf) ρ = f := by
  funext x
  by_cases hx : x = ρ
  · subst hx
    rw [parent_root, hf.1]
  · obtain ⟨q, hq, -, hsnd⟩ := exists_path hf _ x rfl
    have : treePath (isTree_toGraph hf) ρ x = q :=
      ((isTree_toGraph hf).existsUnique_path x ρ).unique (treePath_isPath _ ρ x) hq
    rw [parent, this, hsnd hx]

/-- Trees on `V` correspond to parent maps with root `ρ`. -/
noncomputable def treeEquiv (ρ : V) : {T : SimpleGraph V // T.IsTree} ≃ {f : V → V // Par ρ f} where
  toFun T := ⟨parent T.2 ρ, par_parent T.2 ρ⟩
  invFun f := ⟨toGraph f.1, isTree_toGraph f.2⟩
  left_inv T := Subtype.ext (toGraph_parent T.2 ρ)
  right_inv f := Subtype.ext (parent_toGraph f.2)

end GraphClassics.Cayley

open GraphClassics.Cayley in
/-- **Cayley's formula** (Borchardt 1860, Cayley 1889). There are `n ^ (n - 2)` trees on a set of
`n ≥ 1` labelled vertices. -/
theorem SimpleGraph.card_isTree (V : Type*) [Fintype V] [Nonempty V] :
    Nat.card {G : SimpleGraph V // G.IsTree} = Fintype.card V ^ (Fintype.card V - 2) := by
  classical
  obtain ⟨ρ⟩ := ‹Nonempty V›
  rw [Nat.card_congr (treeEquiv ρ), ← card_S_root ρ, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by rw [mem_S, acyc_iff_par])

open GraphClassics.Cayley in
/-- **The rooted forest count.** The maps `f : V → V` that fix every vertex outside `N`, send `N`
into `R ∪ N`, and under iteration bring every vertex of `N` into `R` (forests on `R ∪ N` rooted at
the vertices of `R`, `f` sending a vertex to its parent) number `|R| (|R| + |N|) ^ (|N| - 1)`. -/
theorem GraphClassics.Cayley.card_rootedForest {V : Type*} [Fintype V] [DecidableEq V]
    (R N : Finset V) (hRN : Disjoint R N) (hN : N.Nonempty) :
    #(S R N) = #R * (#R + #N) ^ (#N - 1) := by
  rw [card_S _ R N hRN rfl, ite_eq_right hN.ne_empty]
