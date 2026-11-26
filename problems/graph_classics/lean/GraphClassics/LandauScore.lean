import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Landau's score theorem

A function `s : V → ℕ` on a finite set is the out-degree (score) function of a tournament on `V`
iff `∑_v s v = C(n, 2)` and every set `S` of vertices has `∑_{v ∈ S} s v ≥ C(|S|, 2)`
(Landau 1953): `landau_score`. A tournament is an irreflexive relation `T` with exactly one of
`T u v`, `T v u` for `u ≠ v`.

## Proof

Necessity: the scores of `S` count every arc inside `S`, and there are `C(|S|, 2)` of them.
Sufficiency: give every pair `{u, v}` a winner by Hall's theorem, matching pairs into `s v` copies
of each vertex `v` of the pair. A family `A` of pairs lies inside the set `U` of their ends, so
`|A| ≤ C(|U|, 2) ≤ ∑_{v ∈ U} s v`, which is Hall's condition. Every vertex wins at most `s v` pairs,
and in total `C(n, 2) = ∑ s v`, so exactly `s v`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Landau

variable {V : Type*} [DecidableEq V]

lemma choose_two_mul_two (m : ℕ) : m.choose 2 * 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]

/-- A tournament on `S` has `C(|S|, 2)` arcs inside `S`, counted here as `2 · #arcs = |S|(|S|-1)`. -/
lemma two_mul_card_arcs (S : Finset V) (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (ht : ∀ u v, u ≠ v → (T u v ↔ ¬ T v u)) :
    2 * #((S ×ˢ S).filter (fun p => T p.1 p.2)) = #S * (#S - 1) := by
  set F := (S ×ˢ S).filter (fun p => T p.1 p.2)
  have hsplit : S.offDiag = F ∪ F.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [mem_offDiag, F, mem_union, mem_filter, mem_product, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, hab⟩
      by_cases h : T a b
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, by rw [ht b a (Ne.symm hab)]; exact h⟩, rfl, rfl⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨x, y, ⟨⟨hx, hy⟩, h⟩, rfl, rfl⟩)
      · exact ⟨ha, hb, fun e => hirr a (e ▸ h)⟩
      · exact ⟨hy, hx, fun e => hirr x (e ▸ h)⟩
  have hdisj : Disjoint F (F.image Prod.swap) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨⟨x, y⟩, h3, he⟩ := mem_image.1 h2
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h1' := (mem_filter.1 h1).2
    have h3' := (mem_filter.1 h3).2
    have hab : y ≠ x := fun e => hirr y (by rw [e] at h1' ⊢; exact h1')
    exact (ht y x hab).1 h1' h3'
  have := congrArg card hsplit
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective, offDiag_card]
    at this
  rw [Nat.mul_sub_one]; omega

/-- The arcs of `T` leaving `v` inside `S`, summed over `v ∈ S`, are the arcs inside `S`. -/
lemma sum_card_filter (S : Finset V) (T : V → V → Prop) [DecidableRel T] :
    ∑ v ∈ S, #(S.filter (T v)) = #((S ×ˢ S).filter (fun p => T p.1 p.2)) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun v _ => card_filter _ _

end GraphClassics.Landau

open GraphClassics.Landau in
/-- **Landau's score theorem** (1953): `s` is the score sequence of a tournament on `V` iff the
scores sum to `C(n, 2)` and every set `S` of vertices has scores summing to at least `C(|S|, 2)`. -/
theorem landau_score {V : Type*} [Fintype V] [DecidableEq V] (s : V → ℕ) :
    (∃ T : V → V → Prop, (∀ v, ¬ T v v) ∧ (∀ u v, u ≠ v → (T u v ↔ ¬ T v u)) ∧
        ∀ v, {u | T v u}.ncard = s v) ↔
      ∑ v, s v = (Fintype.card V).choose 2 ∧ ∀ S : Finset V, (#S).choose 2 ≤ ∑ v ∈ S, s v := by
  classical
  constructor
  · rintro ⟨T, hirr, ht, hs⟩
    have hsv : ∀ v, s v = #(univ.filter (T v)) := fun v => by
      rw [← hs v, ← Set.ncard_coe_finset]; congr 1; ext; simp
    have hmain : ∀ S : Finset V, (#S).choose 2 ≤ ∑ v ∈ S, s v := by
      intro S
      have h2 := two_mul_card_arcs S T hirr ht
      have hc := choose_two_mul_two #S
      have hle : ∑ v ∈ S, #(S.filter (T v)) ≤ ∑ v ∈ S, s v :=
        sum_le_sum fun v _ => by rw [hsv v]; exact card_le_card (filter_subset_filter _ (subset_univ S))
      rw [sum_card_filter] at hle
      omega
    refine ⟨?_, hmain⟩
    have h2 := two_mul_card_arcs univ T hirr ht
    have hc := choose_two_mul_two (Fintype.card V)
    have he : ∑ v, s v = #((univ ×ˢ univ).filter (fun p : V × V => T p.1 p.2)) := by
      exact (sum_congr rfl fun v _ => hsv v).trans (sum_card_filter univ T)
    rw [card_univ] at h2
    omega
  · rintro ⟨hsum, hS⟩
    let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Equiv.injective _)
    let α := {p : V × V // p.1 < p.2}
    let β := Σ v : V, Fin (s v)
    let r : α → β → Prop := fun a b => b.1 = a.1.1 ∨ b.1 = a.1.2
    have hirrlt : ∀ v : V, ¬ v < v := fun v => lt_irrefl v
    have htlt : ∀ u v : V, u ≠ v → (u < v ↔ ¬ v < u) := fun u v huv =>
      ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (le_of_not_gt h) huv⟩
    -- Hall's condition
    have hall : ∀ A : Finset α, #A ≤ #(univ.filter fun b : β => ∃ a ∈ A, r a b) := by
      intro A
      set U := A.biUnion (fun a => ({a.1.1, a.1.2} : Finset V))
      have hB : (univ.filter fun b : β => ∃ a ∈ A, r a b) = U.sigma (fun _ => univ) := by
        ext ⟨v, i⟩
        simp only [U, r, mem_filter, mem_univ, true_and]
        rw [Finset.mem_sigma]
        simp
      have hBc : #(U.sigma (fun v => (univ : Finset (Fin (s v))))) = ∑ v ∈ U, s v := by
        rw [card_sigma]; exact sum_congr rfl fun v _ => by rw [card_univ, Fintype.card_fin]
      have hAsub : A.map (Function.Embedding.subtype _) ⊆ (U ×ˢ U).filter (fun p => p.1 < p.2) := by
        intro p hp
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hp
        simp only [Function.Embedding.subtype_apply, mem_filter, mem_product, U, mem_biUnion,
          mem_insert, mem_singleton]
        exact ⟨⟨⟨a, ha, Or.inl rfl⟩, ⟨a, ha, Or.inr rfl⟩⟩, a.2⟩
      have h1 := card_le_card hAsub
      rw [card_map] at h1
      have h2 := two_mul_card_arcs U (· < ·) hirrlt htlt
      have hc := choose_two_mul_two #U
      have h3 := hS U
      rw [hB, hBc]
      omega
    obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).1 hall
    -- the unique pair with ends `u`, `v`
    have hpair : ∀ u v : V, u ≠ v → ∃ a0 : α, (a0.1 = (u, v) ∨ a0.1 = (v, u)) ∧
        ∀ a : α, (a.1 = (u, v) ∨ a.1 = (v, u)) → a = a0 := by
      intro u v huv
      have key : ∀ a b : α, (a.1 = (u, v) ∨ a.1 = (v, u)) → (b.1 = (u, v) ∨ b.1 = (v, u)) →
          a = b := by
        rintro ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩ h1 h2
        simp only [Prod.mk.injEq] at h1 h2 ha hb
        apply Subtype.ext
        simp only [Prod.mk.injEq]
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact absurd (lt_trans ha hb) (lt_irrefl _)
        · exact absurd (lt_trans ha hb) (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨⟨(u, v), h⟩, Or.inl rfl, fun a ha => key a _ ha (Or.inl rfl)⟩
      · exact ⟨⟨(v, u), h⟩, Or.inr rfl, fun a ha => key a _ ha (Or.inr rfl)⟩
    let T : V → V → Prop := fun u v => ∃ a : α, (a.1 = (u, v) ∨ a.1 = (v, u)) ∧ (f a).1 = u
    have hTirr : ∀ v, ¬ T v v := by
      rintro v ⟨a, ha, -⟩
      have := a.2
      rcases ha with ha | ha <;> rw [ha] at this <;> exact lt_irrefl _ this
    have hTiff : ∀ u v, u ≠ v → ∀ a0 : α, (a0.1 = (u, v) ∨ a0.1 = (v, u)) →
        (∀ a : α, (a.1 = (u, v) ∨ a.1 = (v, u)) → a = a0) → (T u v ↔ (f a0).1 = u) := by
      intro u v _ a0 ha0 huniq
      constructor
      · rintro ⟨a, ha, hfa⟩; rwa [← huniq a ha]
      · intro h; exact ⟨a0, ha0, h⟩
    have hTt : ∀ u v, u ≠ v → (T u v ↔ ¬ T v u) := by
      intro u v huv
      obtain ⟨a0, ha0, huniq⟩ := hpair u v huv
      have ha0' : a0.1 = (v, u) ∨ a0.1 = (u, v) := ha0.symm
      rw [hTiff u v huv a0 ha0 huniq, hTiff v u (Ne.symm huv) a0 ha0'
        fun a ha => huniq a ha.symm]
      have hr := hfr a0
      simp only [r] at hr
      rcases ha0 with h | h <;> rw [h] at hr <;> simp only at hr <;>
        rcases hr with hr | hr <;> rw [hr] <;> simp [huv, Ne.symm huv]
    refine ⟨T, hTirr, hTt, ?_⟩
    -- every vertex wins exactly `s v` pairs
    have hfib : ∀ v, #(univ.filter fun a : α => (f a).1 = v) ≤ s v := by
      intro v
      have hsub : (univ.filter fun a : α => (f a).1 = v).map ⟨f, hf⟩ ⊆
          ({v} : Finset V).sigma (fun v => (univ : Finset (Fin (s v)))) := by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
        simp only [mem_filter, mem_univ, true_and] at ha
        rw [Finset.mem_sigma, mem_singleton]; exact ⟨ha, mem_univ _⟩
      have := card_le_card hsub
      rw [card_map, card_sigma, sum_singleton, card_univ, Fintype.card_fin] at this
      exact this
    have htot : ∑ v, #(univ.filter fun a : α => (f a).1 = v) = ∑ v, s v := by
      rw [← card_eq_sum_card_fiberwise (fun a _ => mem_univ ((f a).1)), card_univ, hsum]
      have h2 := two_mul_card_arcs (univ : Finset V) (· < ·) hirrlt htlt
      have hc := choose_two_mul_two (Fintype.card V)
      have hα : Fintype.card α = #((univ ×ˢ univ).filter (fun p : V × V => p.1 < p.2)) := by
        rw [Fintype.card_subtype]; congr 1
      rw [card_univ] at h2
      omega
    have heq := (sum_eq_sum_iff_of_le fun v _ => hfib v).1 htot
    intro v
    rw [← heq v (mem_univ v)]
    have hset : {u | T v u} = ↑(univ.filter (T v)) := by ext; simp
    rw [hset, Set.ncard_coe_finset]
    symm
    let oth : α → V := fun a => if a.1.1 = v then a.1.2 else a.1.1
    have hends : ∀ a : α, (f a).1 = v → (a.1 = (v, oth a) ∨ a.1 = (oth a, v)) ∧ v ≠ oth a := by
      intro a ha
      have hr := hfr a
      simp only [r, ha] at hr
      have hlt := a.2
      simp only [oth]
      split_ifs with hc
      · refine ⟨Or.inl (by rw [← hc]), fun e => ?_⟩
        rw [hc, e] at hlt; exact lt_irrefl _ hlt
      · rcases hr with hr | hr
        · exact absurd hr.symm hc
        · refine ⟨Or.inr (by rw [hr]), fun e => ?_⟩
          rw [← hr, ← e] at hlt; exact lt_irrefl _ hlt
    refine card_bij (fun a _ => oth a) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact ⟨a, (hends a ha).1, ha⟩
    · intro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      obtain ⟨ha1, hav⟩ := hends a ha
      obtain ⟨hb1, -⟩ := hends b hb
      rw [← hab] at hb1
      obtain ⟨a0, -, huniq⟩ := hpair v (oth a) hav
      rw [huniq a ha1, huniq b hb1]
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      obtain ⟨a, hau, hfa⟩ := hu
      have huv : u ≠ v := by
        rintro rfl
        exact hTirr u ⟨a, hau, hfa⟩
      refine ⟨a, by simp [hfa], ?_⟩
      simp only [oth]
      rcases hau with h | h <;> rw [h]
      · simp
      · simp [huv]
