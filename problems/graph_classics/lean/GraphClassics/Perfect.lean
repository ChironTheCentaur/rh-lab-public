import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Lovász's perfect graph theorem

A graph is *perfect* when every vertex set `S` can be coloured properly with `ω(S)` colours,
`ω(S)` the largest clique inside `S`. Lovász (1972): `G` is perfect iff `|S| ≤ α(S) ω(S)` for every
vertex set `S` (`GraphClassics.Perfect.isPerfect_iff`), so `G` is perfect iff its complement is
(`GraphClassics.Perfect.isPerfect_compl_iff`, the weak perfect graph theorem).

## Proof

Necessity: `ω(S)` colour classes, each independent, cover `S`.

Sufficiency is Gasparian's rank argument (1996). Take a smallest `S` that cannot be coloured with
`w = ω(S)` colours, a largest independent `A₀ ⊆ S` (`a` vertices) and, for each `v ∈ A₀`, a
`w`-colouring of `S - v`. These give `a w + 1` independent sets `A_j`. For every independent
`A ⊆ S`, `S - A` holds a `w`-clique (else colour `S - A` with `w - 1` colours and `A` with one
more), so each `A_j` is missed by some `w`-clique `K_j`. Every `w`-clique `K` meets the sets
`A_j` in `a w` vertices in total (`|K ∩ A₀|` plus `w - [v ∈ K]` for each `v ∈ A₀`), at most one
each, so `K_j` meets every `A_i` with `i ≠ j` exactly once. The indicator vectors of the `A_j`
then have Gram matrix `J - I` against those of the `K_j`, so they are linearly independent in
`ℚ^S` and `a w + 1 ≤ |S|`.
-/

open Finset

namespace GraphClassics.Perfect

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- `S` can be coloured properly with colours `0, …, k - 1`. -/
def ColorableOn (S : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ S, c x < k) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

open Classical in
/-- The largest clique inside `S`. -/
noncomputable def cliqueNumOn (S : Finset V) : ℕ :=
  (S.powerset.filter fun t : Finset V => G.IsClique (t : Set V)).sup card

open Classical in
/-- The largest independent set inside `S`. -/
noncomputable def indepNumOn (S : Finset V) : ℕ :=
  (S.powerset.filter fun t : Finset V => G.IsIndepSet (t : Set V)).sup card

/-- `G` is perfect: every vertex set can be coloured with as many colours as its largest clique. -/
def IsPerfect : Prop := ∀ S : Finset V, ColorableOn G S (cliqueNumOn G S)

variable {G}

lemma card_le_cliqueNumOn {S t : Finset V} (ht : t ⊆ S) (hc : G.IsClique (t : Set V)) :
    #t ≤ cliqueNumOn G S := by
  classical
  unfold cliqueNumOn
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 ht, hc⟩)

lemma card_le_indepNumOn {S t : Finset V} (ht : t ⊆ S) (hc : G.IsIndepSet (t : Set V)) :
    #t ≤ indepNumOn G S := by
  classical
  unfold indepNumOn
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 ht, hc⟩)

lemma exists_clique (S : Finset V) :
    ∃ t ⊆ S, G.IsClique (t : Set V) ∧ #t = cliqueNumOn G S := by
  classical
  have hne : (S.powerset.filter fun t : Finset V => G.IsClique (t : Set V)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨t, ht, heq⟩ := exists_mem_eq_sup _ hne card
  rw [mem_filter, mem_powerset] at ht
  refine ⟨t, ht.1, ht.2, ?_⟩
  unfold cliqueNumOn
  convert heq.symm

lemma exists_indep (S : Finset V) :
    ∃ t ⊆ S, G.IsIndepSet (t : Set V) ∧ #t = indepNumOn G S := by
  classical
  have hne : (S.powerset.filter fun t : Finset V => G.IsIndepSet (t : Set V)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨t, ht, heq⟩ := exists_mem_eq_sup _ hne card
  rw [mem_filter, mem_powerset] at ht
  refine ⟨t, ht.1, ht.2, ?_⟩
  unfold indepNumOn
  convert heq.symm

/-- A clique and an independent set share at most one vertex. -/
lemma card_inter_le_one {K A : Finset V} (hK : G.IsClique (K : Set V))
    (hA : G.IsIndepSet (A : Set V)) : #(K ∩ A) ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  rw [mem_inter] at hx hy
  by_contra hxy
  exact hA hx.2 hy.2 hxy (hK hx.1 hy.1 hxy)

/-- **Necessity.** In a perfect graph `|S| ≤ α(S) ω(S)`. -/
theorem card_le_of_isPerfect (hG : IsPerfect G) (S : Finset V) :
    #S ≤ indepNumOn G S * cliqueNumOn G S := by
  obtain ⟨c, hlt, hc⟩ := hG S
  rw [card_eq_sum_card_fiberwise (f := c) (t := range (cliqueNumOn G S))
    (fun x hx => mem_range.2 (hlt x hx))]
  calc ∑ i ∈ range (cliqueNumOn G S), #(S.filter fun x => c x = i)
      ≤ ∑ _i ∈ range (cliqueNumOn G S), indepNumOn G S := by
        refine sum_le_sum fun i _ => card_le_indepNumOn (filter_subset _ _) ?_
        intro x hx y hy hxy hadj
        rw [coe_filter] at hx hy
        exact hc x hx.1 y hy.1 hadj (hx.2.trans hy.2.symm)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

/-- If every vertex set of size below `#S` is perfectly colourable but `S` is not, then
`α(S) ω(S) < |S|` (Gasparian). -/
theorem lt_card_of_minimal {S : Finset V} (hS : ¬ ColorableOn G S (cliqueNumOn G S))
    (hmin : ∀ T : Finset V, #T < #S → ColorableOn G T (cliqueNumOn G T)) :
    indepNumOn G S * cliqueNumOn G S < #S := by
  classical
  set w := cliqueNumOn G S with hw
  -- `S` is nonempty, so `w ≥ 1` and `α ≥ 1`
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hS ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨x0, hx0⟩ := hSne
  have hw1 : 1 ≤ w := by
    have := card_le_cliqueNumOn (G := G) (singleton_subset_iff.2 hx0) (by simp)
    simpa using this
  obtain ⟨A0, hA0S, hA0i, hA0c⟩ := exists_indep (G := G) S
  have ha1 : 1 ≤ #A0 := by
    rw [hA0c]
    have := card_le_indepNumOn (G := G) (singleton_subset_iff.2 hx0) (by simp)
    simpa using this
  -- a `w`-clique avoiding any independent `A ⊆ S`
  have hclique : ∀ A ⊆ S, G.IsIndepSet (A : Set V) →
      ∃ K ⊆ S \ A, G.IsClique (K : Set V) ∧ #K = w := by
    intro A hAS hAi
    by_cases hA : A = ∅
    · obtain ⟨K, hKS, hKc, hKw⟩ := exists_clique (G := G) S
      exact ⟨K, by rw [hA, sdiff_empty]; exact hKS, hKc, hKw⟩
    obtain ⟨K, hKS, hKc, hKw⟩ := exists_clique (G := G) (S \ A)
    refine ⟨K, hKS, hKc, le_antisymm ?_ ?_⟩
    · exact card_le_cliqueNumOn (hKS.trans sdiff_subset) hKc
    · by_contra hlt
      push Not at hlt
      have hsmall : #(S \ A) < #S := by
        refine card_lt_card ⟨sdiff_subset, fun h => ?_⟩
        obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hA
        have := h (hAS ha)
        rw [mem_sdiff] at this
        exact this.2 ha
      obtain ⟨c, hlt', hc⟩ := hmin _ hsmall
      apply hS
      refine ⟨fun x => if x ∈ A then w - 1 else c x, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]; omega
        · simp only [hxA, ↓reduceIte]
          have := hlt' x (mem_sdiff.2 ⟨hx, hxA⟩)
          omega
      · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
        · exact absurd hxy (hAi hxA hyA (G.ne_of_adj hxy))
        · simp only [hxA, hyA, ↓reduceIte]
          have := hlt' y (mem_sdiff.2 ⟨hy, hyA⟩)
          omega
        · simp only [hxA, hyA, ↓reduceIte]
          have := hlt' x (mem_sdiff.2 ⟨hx, hxA⟩)
          omega
        · simp only [hxA, hyA, ↓reduceIte]
          exact hc x (mem_sdiff.2 ⟨hx, hxA⟩) y (mem_sdiff.2 ⟨hy, hyA⟩) hxy
  -- `w`-colourings of `S - v` for `v ∈ A₀`
  have hcol : ∀ v : A0, ∃ c : V → ℕ, (∀ x ∈ S.erase v.1, c x < w) ∧
      ∀ x ∈ S.erase v.1, ∀ y ∈ S.erase v.1, G.Adj x y → c x ≠ c y := by
    intro v
    have hsmall : #(S.erase v.1) < #S := card_erase_lt_of_mem (hA0S v.2)
    obtain ⟨c, hlt, hc⟩ := hmin _ hsmall
    refine ⟨c, fun x hx => (hlt x hx).trans_le ?_, hc⟩
    obtain ⟨K, hKS, hKc, hKw⟩ := exists_clique (G := G) (S.erase v.1)
    rw [← hKw]
    exact card_le_cliqueNumOn (hKS.trans (erase_subset _ _)) hKc
  choose cv hcvlt hcv using hcol
  -- the `a w + 1` independent sets
  let Aset : Option (A0 × Fin w) → Finset V := fun j =>
    match j with
    | none => A0
    | some (v, i) => (S.erase v.1).filter fun x => cv v x = i.val
  have hAsetS : ∀ j, Aset j ⊆ S := by
    rintro (_ | ⟨v, i⟩)
    · exact hA0S
    · exact (filter_subset _ _).trans (erase_subset _ _)
  have hAseti : ∀ j, G.IsIndepSet (Aset j : Set V) := by
    rintro (_ | ⟨v, i⟩)
    · exact hA0i
    · intro x hx y hy hxy hadj
      simp only [Aset, coe_filter, Set.mem_ofPred_eq] at hx hy
      exact hcv v x hx.1 y hy.1 hadj (hx.2.trans hy.2.symm)
  -- every `w`-clique meets the sets `A_j` in `a w` vertices in total
  have htotal : ∀ K ⊆ S, G.IsClique (K : Set V) → #K = w →
      ∑ j, #(K ∩ Aset j) = #A0 * w := by
    intro K hKS hKc hKw
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hv : ∀ v : A0, ∑ i : Fin w, #(K ∩ Aset (some (v, i))) + (if v.1 ∈ K then 1 else 0) = w := by
      intro v
      have h1 : ∑ i : Fin w, #(K ∩ Aset (some (v, i))) = #(K.erase v.1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => #(K ∩ (S.erase v.1).filter fun x => cv v x = i))]
        rw [card_eq_sum_card_fiberwise (s := K.erase v.1) (f := cv v) (t := range w)
          (fun x hx => mem_range.2 (hcvlt v x (erase_subset_erase _ hKS hx)))]
        refine sum_congr rfl fun i _ => congrArg card ?_
        ext x
        simp only [mem_inter, mem_filter, mem_erase]
        constructor
        · rintro ⟨hxK, ⟨hxv, -⟩, hc⟩; exact ⟨⟨hxv, hxK⟩, hc⟩
        · rintro ⟨⟨hxv, hxK⟩, hc⟩; exact ⟨hxK, ⟨hxv, hKS hxK⟩, hc⟩
      rw [h1]
      by_cases hvK : v.1 ∈ K
      · rw [card_erase_of_mem hvK]; simp only [hvK, ↓reduceIte]; omega
      · rw [erase_eq_of_notMem hvK]; simp only [hvK, ↓reduceIte]; omega
    have h2 : ∑ v : A0, (∑ i : Fin w, #(K ∩ Aset (some (v, i))) + (if v.1 ∈ K then 1 else 0)) =
        #A0 * w := by
      rw [sum_congr rfl fun v _ => hv v, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
    rw [sum_add_distrib] at h2
    have h3 : ∑ v : A0, (if v.1 ∈ K then 1 else 0) = #(K ∩ A0) := by
      rw [sum_coe_sort A0 (fun v => if v ∈ K then 1 else 0), ← card_filter]
      congr 1
      ext x
      simp [and_comm]
    show #(K ∩ A0) + _ = _
    omega
  -- the cliques `K_j`
  have hK : ∀ j, ∃ K ⊆ S \ Aset j, G.IsClique (K : Set V) ∧ #K = w :=
    fun j => hclique _ (hAsetS j) (hAseti j)
  choose Kc hKcS hKcc hKcw using hK
  have hdot : ∀ j l, #(Kc l ∩ Aset j) = if j = l then 0 else 1 := by
    intro j l
    have hKS : Kc l ⊆ S := (hKcS l).trans sdiff_subset
    have hmiss : #(Kc l ∩ Aset l) = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_inter] at hx
      exact (mem_sdiff.1 (hKcS l hx.1)).2 hx.2
    have hle : ∀ i, #(Kc l ∩ Aset i) ≤ 1 := fun i => card_inter_le_one (hKcc l) (hAseti i)
    have htot := htotal _ hKS (hKcc l) (hKcw l)
    rw [← add_sum_erase _ _ (mem_univ l), hmiss, zero_add] at htot
    have hcardι : #((univ : Finset (Option (A0 × Fin w))).erase l) = #A0 * w := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_fin]
      omega
    by_cases hjl : j = l
    · subst hjl; simp only [↓reduceIte]; exact hmiss
    · simp only [hjl, ↓reduceIte]
      by_contra hne
      have h0 : #(Kc l ∩ Aset j) < 1 := by have := hle j; omega
      have := sum_lt_sum (s := (univ : Finset (Option (A0 × Fin w))).erase l)
        (f := fun i => #(Kc l ∩ Aset i)) (g := fun _ => 1) (fun i _ => hle i)
        ⟨j, mem_erase.2 ⟨hjl, mem_univ _⟩, h0⟩
      rw [sum_const, smul_eq_mul, mul_one, hcardι] at this
      omega
  -- linear independence of the indicator vectors in `ℚ^S`
  let χ : Option (A0 × Fin w) → (S → ℚ) := fun j x => if x.1 ∈ Aset j then 1 else 0
  have hli : LinearIndependent ℚ χ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hall : ∀ l, ∑ j, g j - g l = 0 := by
      intro l
      have h0 : ∑ x : S, (∑ j, g j • χ j) x * (if x.1 ∈ Kc l then 1 else 0) = 0 := by
        rw [hg]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at h0
      rw [Finset.sum_comm] at h0
      have h1 : ∀ j, ∑ x : S, g j * χ j x * (if x.1 ∈ Kc l then 1 else 0) =
          g j * (if j = l then 0 else 1) := by
        intro j
        rw [show (if j = l then (0 : ℚ) else 1) = ((#(Kc l ∩ Aset j) : ℕ) : ℚ) by
          rw [hdot j l]; split_ifs <;> simp]
        simp only [χ, mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [sum_coe_sort S (fun x => (if x ∈ Aset j then (1 : ℚ) else 0) *
          (if x ∈ Kc l then 1 else 0))]
        simp only [mul_ite, mul_one, mul_zero, ← ite_and]
        rw [sum_boole]
        congr 2
        ext x
        simp only [mem_filter, mem_inter]
        constructor
        · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨hAsetS j h2, h1, h2⟩
      rw [sum_congr rfl fun j _ => h1 j] at h0
      rw [← add_sum_erase _ _ (mem_univ l)] at h0 ⊢
      simp only [↓reduceIte, mul_zero, zero_add] at h0
      rw [sum_congr rfl fun j hj => by rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_mem_erase hj)), mul_one]] at h0
      linarith
    have hconst : ∀ l, g l = ∑ j, g j := fun l => by linarith [hall l]
    have hN : (∑ j, g j) = (#A0 * w + 1 : ℕ) * ∑ j, g j := by
      conv_lhs => rw [sum_congr rfl fun l _ => hconst l]
      rw [sum_const, card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, nsmul_eq_mul]
    have hpos : (1 : ℚ) ≤ (#A0 * w : ℕ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hS0 : ∑ j, g j = 0 := by
      push_cast at hN hpos
      nlinarith
    intro l
    rw [hconst l, hS0]
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  rw [← hA0c]
  omega

/-- **Lovász's perfect graph theorem.** `G` is perfect iff `|S| ≤ α(S) ω(S)` for every vertex set
`S`. -/
theorem isPerfect_iff : IsPerfect G ↔ ∀ S : Finset V, #S ≤ indepNumOn G S * cliqueNumOn G S := by
  classical
  refine ⟨card_le_of_isPerfect, fun h => ?_⟩
  by_contra hG
  have hne : (univ.filter fun S : Finset V => ¬ ColorableOn G S (cliqueNumOn G S)).Nonempty := by
    unfold IsPerfect at hG
    push Not at hG
    obtain ⟨S, hS⟩ := hG
    exact ⟨S, mem_filter.2 ⟨mem_univ _, hS⟩⟩
  obtain ⟨S, hS, hSmin⟩ := exists_min_image _ card hne
  rw [mem_filter] at hS
  have hmin : ∀ T : Finset V, #T < #S → ColorableOn G T (cliqueNumOn G T) := by
    intro T hT
    by_contra hc
    have := hSmin T (mem_filter.2 ⟨mem_univ _, hc⟩)
    omega
  have := lt_card_of_minimal hS.2 hmin
  have := h S
  omega

lemma indepNumOn_compl (S : Finset V) : indepNumOn Gᶜ S = cliqueNumOn G S := by
  classical
  unfold indepNumOn cliqueNumOn
  congr 1
  ext t
  simp [SimpleGraph.isIndepSet_compl]

lemma cliqueNumOn_compl (S : Finset V) : cliqueNumOn Gᶜ S = indepNumOn G S := by
  classical
  unfold indepNumOn cliqueNumOn
  congr 1
  ext t
  simp [SimpleGraph.isClique_compl]

/-- **The weak perfect graph theorem** (Lovász 1972). A graph is perfect iff its complement is. -/
theorem isPerfect_compl_iff : IsPerfect Gᶜ ↔ IsPerfect G := by
  rw [isPerfect_iff, isPerfect_iff]
  refine forall_congr' fun S => ?_
  rw [indepNumOn_compl, cliqueNumOn_compl, mul_comm]

end GraphClassics.Perfect
