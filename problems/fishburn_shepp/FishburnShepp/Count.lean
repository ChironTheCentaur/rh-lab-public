import FishburnShepp.Lattice

/-!
# Fishburn–Shepp, rung 2: counting order-preserving maps into `Fin m`

An injective order-preserving map `α → Fin m` is the same as an injective order-preserving map `α → Fin n`
(`n = card α`, a linear extension) together with its image, an `n`-subset of `Fin m`. Any event that only depends on
the relative order of the values is preserved. Non-injective maps number at most `n² m^(n-1)`.
-/

open Finset

namespace FishburnShepp

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

lemma orderIsoOfFin_symm_orderEmbOfFin {β : Type*} [LinearOrder β] {n : ℕ} {S T : Finset β}
    (hS : #S = n) (hT : #T = n) (hTS : T = S) (k : Fin n) (hx : S.orderEmbOfFin hS k ∈ T) :
    (T.orderIsoOfFin hT).symm ⟨S.orderEmbOfFin hS k, hx⟩ = k := by
  subst hTS
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ _).symm

open scoped Classical in
/-- Injective order-preserving maps into `Fin m` satisfying an order-invariant event `Q` are counted by linear
extensions (injective order-preserving maps into `Fin (card α)`) satisfying `Q`, times `m.choose (card α)`. -/
theorem card_inj_strictMaps (m : ℕ) (Q : (α → α → Prop) → Prop) :
    #{ω ∈ strictMaps α m | Function.Injective ω ∧ Q (fun a b ↦ ω a < ω b)} =
      #{f ∈ strictMaps α (Fintype.card α) | Function.Injective f ∧ Q (fun a b ↦ f a < f b)} *
        m.choose (Fintype.card α) := by
  set n := Fintype.card α with hn
  have hchoose : m.choose n = #(powersetCard n (univ : Finset (Fin m))) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hchoose, ← card_product]
  symm
  refine card_bij' (fun p hp ↦ fun a ↦ p.2.orderEmbOfFin (mem_powersetCard.1 (mem_product.1 hp).2).2 (p.1 a))
    (fun ω hω ↦ (fun a ↦ ((univ.image ω).orderIsoOfFin (by
        rw [card_image_of_injective _ (mem_filter.1 hω).2.1, card_univ])).symm
          ⟨ω a, mem_image_of_mem _ (mem_univ _)⟩, univ.image ω)) ?_ ?_ ?_ ?_
  · rintro ⟨f, S⟩ hp
    obtain ⟨hf, hS⟩ := mem_product.1 hp
    obtain ⟨hf, hfi, hfQ⟩ := mem_filter.1 hf
    rw [mem_strictMaps] at hf
    refine mem_filter.2 ⟨mem_strictMaps.2 fun a b hab ↦ ?_, ?_, ?_⟩
    · exact (S.orderEmbOfFin _).strictMono (hf a b hab)
    · exact (S.orderEmbOfFin _).injective.comp hfi
    · simpa only [OrderEmbedding.lt_iff_lt] using hfQ
  · intro ω hω
    obtain ⟨hω, hωi, hωQ⟩ := mem_filter.1 hω
    rw [mem_strictMaps] at hω
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_strictMaps.2 fun a b hab ↦ ?_, ?_, ?_⟩, ?_⟩
    · simp only [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
      exact hω a b hab
    · intro a b hab
      exact hωi (by simpa using hab)
    · simpa only [OrderIso.lt_iff_lt, Subtype.mk_lt_mk] using hωQ
    · rw [mem_powersetCard]
      exact ⟨subset_univ _, by rw [card_image_of_injective _ hωi, card_univ]⟩
  · rintro ⟨f, S⟩ hp
    obtain ⟨hf, hS⟩ := mem_product.1 hp
    obtain ⟨-, hfi, -⟩ := mem_filter.1 hf
    have hfs : Function.Surjective f := by
      refine (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, ?_⟩ |>.2
      simp [hn]
    have himg : univ.image (fun a ↦ S.orderEmbOfFin (mem_powersetCard.1 hS).2 (f a)) = S := by
      change image ((S.orderEmbOfFin _) ∘ f) univ = S
      rw [← image_image, image_univ_of_surjective hfs, image_orderEmbOfFin_univ]
    ext1
    · funext a
      exact orderIsoOfFin_symm_orderEmbOfFin _ _ himg _ _
    · exact himg
  · intro ω hω
    funext a
    simp only
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- Maps that identify two given points: at most `m ^ (card α - 1)` of them. -/
lemma card_eq_le (m : ℕ) {a b : α} (hab : a ≠ b) :
    #{ω : α → Fin m | ω a = ω b} ≤ m ^ (Fintype.card α - 1) := by
  classical
  have : #{ω : α → Fin m | ω a = ω b} ≤ Fintype.card ({c : α // c ≠ b} → Fin m) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun ω c ↦ ω c) (fun _ _ ↦ mem_univ _) ?_
    intro ω₁ h₁ ω₂ h₂ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
    funext c
    by_cases hc : c = b
    · subst hc
      rw [← h₁, ← h₂]
      exact congrFun h ⟨a, hab⟩
    · exact congrFun h ⟨c, hc⟩
  refine this.trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Non-injective maps `α → Fin m`: at most `card α ^ 2 * m ^ (card α - 1)` of them. -/
theorem card_not_injective_le (m : ℕ) :
    #{ω : α → Fin m | ¬ Function.Injective ω} ≤ Fintype.card α ^ 2 * m ^ (Fintype.card α - 1) := by
  classical
  have hsub : ({ω : α → Fin m | ¬ Function.Injective ω} : Finset _) ⊆
      (univ.filter fun p : α × α ↦ p.1 ≠ p.2).biUnion fun p ↦ {ω : α → Fin m | ω p.1 = ω p.2} := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hω
    obtain ⟨a, b, h, hab⟩ := hω
    exact mem_biUnion.2 ⟨(a, b), by simpa using hab, by simpa using h⟩
  refine (card_le_card hsub).trans <| card_biUnion_le.trans ?_
  calc ∑ p ∈ univ.filter (fun p : α × α ↦ p.1 ≠ p.2), #{ω : α → Fin m | ω p.1 = ω p.2}
      ≤ ∑ _p ∈ univ.filter (fun p : α × α ↦ p.1 ≠ p.2), m ^ (Fintype.card α - 1) :=
        sum_le_sum fun p hp ↦ card_eq_le m (mem_filter.1 hp).2
    _ ≤ ∑ _p : α × α, m ^ (Fintype.card α - 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
    _ = Fintype.card α ^ 2 * m ^ (Fintype.card α - 1) := by
        rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul, sq]

open scoped Classical in
/-- Two-sided estimate: `e · C(m, n) ≤ #{ω ∈ strictMaps α m | Q} ≤ e · C(m, n) + n² m^(n-1)`. -/
theorem card_strictMaps_bounds (m : ℕ) (Q : (α → α → Prop) → Prop) :
    #{f ∈ strictMaps α (Fintype.card α) | Function.Injective f ∧ Q (fun a b ↦ f a < f b)} *
        m.choose (Fintype.card α) ≤ #{ω ∈ strictMaps α m | Q (fun a b ↦ ω a < ω b)} ∧
      #{ω ∈ strictMaps α m | Q (fun a b ↦ ω a < ω b)} ≤
        #{f ∈ strictMaps α (Fintype.card α) | Function.Injective f ∧ Q (fun a b ↦ f a < f b)} *
          m.choose (Fintype.card α) + Fintype.card α ^ 2 * m ^ (Fintype.card α - 1) := by
  rw [← card_inj_strictMaps]
  constructor
  · refine card_le_card fun ω hω ↦ ?_
    simp only [mem_filter] at hω ⊢
    exact ⟨hω.1, hω.2.2⟩
  · have hsplit : ({ω ∈ strictMaps α m | Q (fun a b ↦ ω a < ω b)} : Finset _) ⊆
        {ω ∈ strictMaps α m | Function.Injective ω ∧ Q (fun a b ↦ ω a < ω b)} ∪
          ({ω : α → Fin m | ¬ Function.Injective ω} : Finset (α → Fin m)) := by
      intro ω hω
      simp only [mem_filter, mem_union, mem_univ, true_and] at hω ⊢
      by_cases h : Function.Injective ω
      · exact Or.inl ⟨hω.1, h, hω.2⟩
      · exact Or.inr h
    exact (card_le_card hsplit).trans <| (card_union_le _ _).trans <|
      Nat.add_le_add_left (card_not_injective_le m) _

end FishburnShepp
