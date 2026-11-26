import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Moon–Moser bound on maximal independent sets

A graph on `n` vertices has at most `3 ^ (n / 3)` maximal independent sets (Moon and Moser 1965;
Miller and Muller 1960), stated without real exponents as `(#MIS)³ ≤ 3ⁿ`:
`card_maximal_indep_pow_three_le`. Disjoint triangles show it is sharp when `3 ∣ n`.

A maximal independent set is a `T` with no edge inside and every vertex outside `T` adjacent to
some vertex of `T`.

## Proof

Work inside a vertex set `S` by strong induction on `|S|`. Take `v ∈ S` of least degree `d` in `S`.
Every maximal independent set meets the closed neighbourhood `N[v]`, and those containing `u`
correspond (by deleting `u`) to maximal independent sets of `S \ N[u]`, which has at most
`|S| - d - 1` vertices. So `#MIS(S) ≤ (d + 1) · max`, and `(d + 1)³ ≤ 3^(d + 1)` closes the
induction.
-/

open Finset

namespace GraphClassics.MoonMoser

lemma pow_three_le_three_pow : ∀ m : ℕ, m ^ 3 ≤ 3 ^ m
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | m + 4 => by
    have ih := pow_three_le_three_pow (m + 3)
    have : (m + 4) ^ 3 ≤ 3 * (m + 3) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2), Nat.zero_le m]
    calc (m + 4) ^ 3 ≤ 3 * (m + 3) ^ 3 := this
      _ ≤ 3 * 3 ^ (m + 3) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 4) := by ring

lemma sum_pow_three_le {ι : Type*} (A : Finset ι) (a : ι → ℕ) (B : ℕ)
    (h : ∀ u ∈ A, a u ^ 3 ≤ B) : (∑ u ∈ A, a u) ^ 3 ≤ #A ^ 3 * B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨u0, hu0, hmax⟩ := exists_max_image A a hA
  have hsum : ∑ u ∈ A, a u ≤ #A * a u0 := by
    simpa using Finset.sum_le_card_nsmul A a (a u0) hmax
  calc (∑ u ∈ A, a u) ^ 3 ≤ (#A * a u0) ^ 3 := Nat.pow_le_pow_left hsum 3
    _ = #A ^ 3 * a u0 ^ 3 := by ring
    _ ≤ #A ^ 3 * B := Nat.mul_le_mul_left _ (h u0 hu0)

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Maximal independent sets of the subgraph induced on `S`. -/
def mis (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun T => (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
    ∀ x ∈ S, x ∉ T → ∃ y ∈ T, G.Adj x y

lemma card_mis_pow_three_le : ∀ n (S : Finset V), #S = n → #(mis G S) ^ 3 ≤ 3 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have : mis G ∅ = {∅} := by
      ext T
      simp only [mis, powerset_empty, mem_filter, mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl
        simp
    rw [this, card_singleton]
    simpa using Nat.one_le_pow n 3 (by norm_num)
  let deg : V → ℕ := fun w => #(S.filter (G.Adj w))
  obtain ⟨v, hv, hvmin⟩ := exists_min_image S deg hne
  let N : V → Finset V := fun u => insert u (S.filter (G.Adj u))
  have hNcard : ∀ u, #(N u) = deg u + 1 := fun u =>
    card_insert_of_notMem (by simp)
  have hNS : ∀ u ∈ S, N u ⊆ S := fun u hu => insert_subset hu (filter_subset _ _)
  -- each maximal independent set meets `N v`
  have hcover : mis G S ⊆ (N v).biUnion fun u => (mis G S).filter (u ∈ ·) := by
    intro T hT
    simp only [mis, mem_filter, mem_powerset] at hT
    rw [mem_biUnion]
    by_cases hvT : v ∈ T
    · exact ⟨v, mem_insert_self _ _, mem_filter.2 ⟨by simpa [mis] using hT, hvT⟩⟩
    · obtain ⟨y, hyT, hvy⟩ := hT.2.2 v hv hvT
      refine ⟨y, mem_insert_of_mem (mem_filter.2 ⟨hT.1 hyT, hvy⟩), mem_filter.2 ⟨?_, hyT⟩⟩
      simpa [mis] using hT
  -- those containing `u` inject into `mis (S \ N u)`
  have hpart : ∀ u ∈ N v, #((mis G S).filter (u ∈ ·)) ≤ #(mis G (S \ N u)) := by
    intro u _
    refine card_le_card_of_injOn (fun T => T.erase u) ?_ ?_
    · intro T hT
      simp only [coe_filter, mis, mem_filter, mem_powerset, Set.mem_ofPred_eq] at hT
      obtain ⟨⟨hTS, hind, hmax⟩, huT⟩ := hT
      simp only [mis, coe_filter, mem_powerset, Set.mem_ofPred_eq]
      refine ⟨fun x hx => ?_, fun x hx y hy => hind x (mem_of_mem_erase hx) y
        (mem_of_mem_erase hy), fun x hx hxT => ?_⟩
      · obtain ⟨hxu, hxT⟩ := mem_erase.1 hx
        refine mem_sdiff.2 ⟨hTS hxT, fun hxN => ?_⟩
        rcases mem_insert.1 hxN with h | h
        · exact hxu h
        · exact hind u huT x hxT (mem_filter.1 h).2
      · obtain ⟨hxS, hxN⟩ := mem_sdiff.1 hx
        have hxu : x ≠ u := fun h => hxN (h ▸ mem_insert_self _ _)
        have hxT' : x ∉ T := fun h => hxT (mem_erase.2 ⟨hxu, h⟩)
        obtain ⟨y, hyT, hxy⟩ := hmax x hxS hxT'
        refine ⟨y, mem_erase.2 ⟨fun hyu => hxN ?_, hyT⟩, hxy⟩
        subst hyu
        exact mem_insert_of_mem (mem_filter.2 ⟨hxS, hxy.symm⟩)
    · intro T hT T' hT' hTT'
      simp only [coe_filter, Set.mem_ofPred_eq] at hT hT'
      simp only at hTT'
      rw [← insert_erase hT.2, ← insert_erase hT'.2, hTT']
  -- the induction hypothesis on each `S \ N u`
  have hsmall : ∀ u ∈ N v, #(mis G (S \ N u)) ^ 3 ≤ 3 ^ (n - (deg v + 1)) := by
    intro u hu
    have huS : u ∈ S := hNS v hv hu
    have hcard : #(S \ N u) = n - (deg u + 1) := by
      rw [card_sdiff_of_subset (hNS u huS), hNcard, hS]
    have hle : deg u + 1 ≤ n := hS ▸ hNcard u ▸ card_le_card (hNS u huS)
    refine (ih _ (by omega) _ hcard).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have := hvmin u huS
    omega
  have hdn : deg v + 1 ≤ n := hS ▸ hNcard v ▸ card_le_card (hNS v hv)
  calc #(mis G S) ^ 3
      ≤ (∑ u ∈ N v, #((mis G S).filter (u ∈ ·))) ^ 3 :=
        Nat.pow_le_pow_left ((card_le_card hcover).trans card_biUnion_le) 3
    _ ≤ (∑ u ∈ N v, #(mis G (S \ N u))) ^ 3 := Nat.pow_le_pow_left (sum_le_sum hpart) 3
    _ ≤ #(N v) ^ 3 * 3 ^ (n - (deg v + 1)) := sum_pow_three_le _ _ _ hsmall
    _ ≤ 3 ^ (deg v + 1) * 3 ^ (n - (deg v + 1)) :=
        Nat.mul_le_mul_right _ (hNcard v ▸ pow_three_le_three_pow _)
    _ = 3 ^ n := by rw [← pow_add]; congr 1; omega

end GraphClassics.MoonMoser

/-- **Moon–Moser**: a graph on `n` vertices has at most `3 ^ (n / 3)` maximal independent sets,
in the form `(#MIS)³ ≤ 3ⁿ`. -/
theorem card_maximal_indep_pow_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(univ.filter fun T : Finset V => (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
      ∀ x, x ∉ T → ∃ y ∈ T, G.Adj x y) ^ 3 ≤ 3 ^ Fintype.card V := by
  have h := GraphClassics.MoonMoser.card_mis_pow_three_le G _ univ rfl
  rw [card_univ] at h
  convert h using 3
  ext T
  simp [GraphClassics.MoonMoser.mis]
