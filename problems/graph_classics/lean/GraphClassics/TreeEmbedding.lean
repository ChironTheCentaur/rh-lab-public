import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Greedy embedding of trees and forests

If every vertex of `G` has degree at least `k`, then every forest (in particular every tree) on
at most `k + 1` vertices is a subgraph of `G`: there is an injective homomorphism into `G`
(`SimpleGraph.exists_injective_hom_of_isAcyclic_of_le_degree`). This is the standard greedy
lemma behind the Erdős–Sós conjecture.

## Proof

Embed the forest one vertex at a time, in an order in which each new vertex has at most one
neighbour among the earlier ones. A finite set in a forest has such a vertex: an end of a
longest path inside the set. The new vertex is sent to an unused neighbour of the image of its
earlier neighbour, which exists because that image has at least `k` neighbours and at most
`k - 1` other vertices are used; with no earlier neighbour, any unused vertex will do.
-/

open Finset

namespace GraphClassics.TreeEmbedding

variable {W : Type*} {T : SimpleGraph W}

/-- In a forest every nonempty finite vertex set has a vertex with at most one neighbour in
it. -/
lemma exists_leaf (hT : T.IsAcyclic) (S : Finset W) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, T.Adj a b → T.Adj a c → b = c := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ (u v : W) (p : T.Walk u v), p.IsPath ∧ (∀ x ∈ p.support, x ∈ S) ∧ p.length = n
  have hbound : ∀ n, P n → n ≤ #S := by
    rintro n ⟨u, v, p, hp, hpS, rfl⟩
    have h1 : #p.support.toFinset = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
    rw [SimpleGraph.Walk.length_support] at h1
    have h2 : p.support.toFinset ⊆ S := fun x hx => hpS x (List.mem_toFinset.1 hx)
    have := card_le_card h2
    omega
  obtain ⟨a₀, ha₀⟩ := hS
  have hP0 : P 0 := ⟨a₀, a₀, .nil, SimpleGraph.Walk.IsPath.nil, by simpa using ha₀, rfl⟩
  set N := Nat.findGreatest P #S
  obtain ⟨u, v, p, hp, hpS, hpl⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨u, hpS u p.start_mem_support, ?_⟩
  -- every neighbour of `u` in `S` is the second vertex of `p`
  have key : ∀ b ∈ S, T.Adj u b → b = p.snd := by
    intro b hb hub
    by_cases hbp : b ∈ p.support
    · exact hT.eq_snd_of_adj_start hp hub hbp
    · exfalso
      have hq : (SimpleGraph.Walk.cons hub.symm p).IsPath :=
        SimpleGraph.Walk.IsPath.cons hp hbp
      have hqS : ∀ x ∈ (SimpleGraph.Walk.cons hub.symm p).support, x ∈ S := by
        intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact hpS x hx
      have hPN : P (N + 1) := ⟨b, v, _, hq, hqS, by simp [hpl]⟩
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self N) (hbound _ hPN) hPN
  intro b hb c hc hub huc
  rw [key b hb hub, key c hc huc]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- The inductive step: every set of at most `k + 1` vertices of the forest maps into `G`. -/
lemma exists_map [DecidableEq W] [DecidableEq V] [Nonempty V] (hT : T.IsAcyclic)
    (hδ : ∀ v, k ≤ G.degree v) :
    ∀ n (S : Finset W), #S = n → n ≤ k + 1 →
      ∃ f : W → V, Set.InjOn f S ∧ ∀ a ∈ S, ∀ b ∈ S, T.Adj a b → G.Adj (f a) (f b) := by
  have hcard : k + 1 ≤ Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have := G.degree_lt_card_verts v
    have := hδ v
    omega
  intro n
  induction n with
  | zero =>
    intro S hS _
    obtain rfl := card_eq_zero.1 hS
    exact ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
  | succ n ih =>
    intro S hS hn
    obtain ⟨a, haS, hleaf⟩ := exists_leaf hT S (card_pos.1 (by omega))
    set S' := S.erase a with hS'
    obtain ⟨f, hinj, hadj⟩ := ih S' (by rw [card_erase_of_mem haS]; omega) (by omega)
    have himg : #(S'.image f) ≤ n := by
      have := card_image_le (s := S') (f := f)
      rw [card_erase_of_mem haS] at this
      omega
    -- a target `x` for `a`, unused, and adjacent to the image of `a`'s earlier neighbour
    obtain ⟨x, hxS, hxadj⟩ : ∃ x, x ∉ S'.image f ∧ ∀ b ∈ S', T.Adj a b → G.Adj (f b) x := by
      by_cases hnb : ∃ p ∈ S', T.Adj a p
      · obtain ⟨p, hpS, hap⟩ := hnb
        have hsub : G.neighborFinset (f p) ∩ S'.image f ⊆ (S'.image f).erase (f p) := by
          intro y hy
          rw [mem_inter, SimpleGraph.mem_neighborFinset] at hy
          exact mem_erase.2 ⟨hy.1.ne.symm, hy.2⟩
        have hlt : #(G.neighborFinset (f p) ∩ S'.image f) < #(G.neighborFinset (f p)) := by
          have h1 := card_le_card hsub
          rw [card_erase_of_mem (mem_image_of_mem f hpS)] at h1
          have h2 := hδ (f p)
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
          have : 0 < #(S'.image f) := card_pos.2 ⟨_, mem_image_of_mem f hpS⟩
          omega
        obtain ⟨x, hx, hxS⟩ := exists_mem_notMem_of_card_lt_card hlt
        rw [mem_inter, not_and] at hxS
        refine ⟨x, hxS hx, fun b hb hab => ?_⟩
        rw [hleaf b (mem_of_mem_erase hb) p (mem_of_mem_erase hpS) hab hap]
        exact (SimpleGraph.mem_neighborFinset _ _ _).1 hx
      · push Not at hnb
        have : #(S'.image f) < #(univ : Finset V) := by rw [card_univ]; omega
        obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card this
        exact ⟨x, hx, fun b hb hab => absurd hab (hnb b hb)⟩
    have hfa : ∀ b ∈ S', b ≠ a := fun b hb => ne_of_mem_erase hb
    refine ⟨Function.update f a x, fun b hb c hc hbc => ?_, fun b hb c hc hbc => ?_⟩
    · simp only [mem_coe] at hb hc
      by_cases hba : b = a <;> by_cases hca : c = a
      · rw [hba, hca]
      · subst hba
        have hcS : c ∈ S' := mem_erase.2 ⟨hca, hc⟩
        simp only [Function.update_self, Function.update_of_ne hca] at hbc
        exact absurd (hbc ▸ mem_image_of_mem f hcS) hxS
      · subst hca
        have hbS : b ∈ S' := mem_erase.2 ⟨hba, hb⟩
        simp only [Function.update_self, Function.update_of_ne hba] at hbc
        exact absurd (hbc.symm ▸ mem_image_of_mem f hbS) hxS
      · simp only [Function.update_of_ne hba, Function.update_of_ne hca] at hbc
        exact hinj (mem_erase.2 ⟨hba, hb⟩) (mem_erase.2 ⟨hca, hc⟩) hbc
    · by_cases hba : b = a <;> by_cases hca : c = a
      · subst hba; subst hca; exact absurd hbc (T.loopless.irrefl _)
      · subst hba
        have hcS : c ∈ S' := mem_erase.2 ⟨hca, hc⟩
        simp only [Function.update_self, Function.update_of_ne hca]
        exact (hxadj c hcS hbc).symm
      · subst hca
        have hbS : b ∈ S' := mem_erase.2 ⟨hba, hb⟩
        simp only [Function.update_self, Function.update_of_ne hba]
        exact hxadj b hbS hbc.symm
      · simp only [Function.update_of_ne hba, Function.update_of_ne hca]
        exact hadj b (mem_erase.2 ⟨hba, hb⟩) c (mem_erase.2 ⟨hca, hc⟩) hbc

end GraphClassics.TreeEmbedding

open GraphClassics.TreeEmbedding in
/-- **Greedy tree embedding.** If every vertex of `G` has degree at least `k`, every forest on
at most `k + 1` vertices is a subgraph of `G`. -/
theorem SimpleGraph.exists_injective_hom_of_isAcyclic_of_le_degree {W V : Type*} [Fintype W]
    [Fintype V] [Nonempty V] {T : SimpleGraph W} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hT : T.IsAcyclic) (hW : Fintype.card W ≤ k + 1) (hδ : ∀ v, k ≤ G.degree v) :
    ∃ f : T →g G, Function.Injective f := by
  classical
  obtain ⟨f, hinj, hadj⟩ := exists_map hT hδ _ univ rfl (by rwa [card_univ])
  exact ⟨⟨f, fun {a b} h => hadj a (mem_univ _) b (mem_univ _) h⟩,
    fun a b h => hinj (by simp) (by simp) h⟩
