import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Strong shattering (Bollobás–Radcliffe)

A family `𝒜` of finite sets *strongly shatters* `s` when it contains a whole cube
`{t ∪ u : u ⊆ s}` for some `t` disjoint from `s`. Strongly shattered sets are shattered (in
Mathlib's sense `Finset.Shatters`), and Pajor's theorem (Mathlib's `Finset.card_le_card_shatterer`)
says `𝒜` shatters at least `|𝒜|` sets. Strong shattering is listed as a TODO in Mathlib's
`Combinatorics/SetFamily/Shatter.lean`.

* `GraphClassics.StrongShatter.card_strongShatterer_le` (Bollobás–Radcliffe 1995, "reverse Pajor"):
  `𝒜` strongly shatters at most `|𝒜|` sets;
* `GraphClassics.StrongShatter.card_sandwich`: `#(strongly shattered) ≤ |𝒜| ≤ #(shattered)`.

## Proof

Induction on a ground set `X ⊇ ⋃ 𝒜`. For `x ∉ X`, split `𝒜` on `insert x X` into
`𝒜₀ = {A : x ∉ A}` and `𝒜₁ = {A − x : x ∈ A}`, so `|𝒜| = |𝒜₀| + |𝒜₁|`. A cube `[t, t ∪ s]` in `𝒜`
with `x ∉ s` lies in `𝒜₀` (if `x ∉ t`) or, after removing `x`, in `𝒜₁`; with `x ∈ s` both of its
halves give cubes `[t, t ∪ (s − x)]` in `𝒜₀` and in `𝒜₁`. So the strongly shattered sets of `𝒜`
inject into `(S₀ ∪ S₁) ⊔ (S₀ ∩ S₁)`, of size `|S₀| + |S₁| ≤ |𝒜₀| + |𝒜₁|`.
-/

namespace GraphClassics.StrongShatter

open Finset

variable {α : Type*} [DecidableEq α]

/-- `𝒜` strongly shatters `s`: some `t ∈ 𝒜` disjoint from `s` has `t ∪ u ∈ 𝒜` for every `u ⊆ s`. -/
def StronglyShatters (𝒜 : Finset (Finset α)) (s : Finset α) : Prop :=
  ∃ t ∈ 𝒜, Disjoint t s ∧ ∀ u ∈ s.powerset, t ∪ u ∈ 𝒜

instance (𝒜 : Finset (Finset α)) : DecidablePred (StronglyShatters 𝒜) :=
  fun s => inferInstanceAs (Decidable (∃ t ∈ 𝒜, Disjoint t s ∧ ∀ u ∈ s.powerset, t ∪ u ∈ 𝒜))

/-- The strongly shattered sets inside a ground set `X`. -/
def strongIn (X : Finset α) (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  X.powerset.filter (StronglyShatters 𝒜)

/-- All strongly shattered sets (they lie inside `⋃ 𝒜`). -/
def strongShatterer (𝒜 : Finset (Finset α)) : Finset (Finset α) := strongIn (𝒜.sup id) 𝒜

theorem StronglyShatters.subset_sup {𝒜 : Finset (Finset α)} {s : Finset α}
    (h : StronglyShatters 𝒜 s) : s ⊆ 𝒜.sup id := by
  obtain ⟨t, _, _, ht⟩ := h
  exact subset_union_right.trans (le_sup (f := id) (ht s (mem_powerset_self s)))

theorem mem_strongShatterer {𝒜 : Finset (Finset α)} {s : Finset α} :
    s ∈ strongShatterer 𝒜 ↔ StronglyShatters 𝒜 s := by
  simp only [strongShatterer, strongIn, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.subset_sup, h⟩⟩

/-- Strongly shattered sets are shattered. -/
theorem StronglyShatters.shatters {𝒜 : Finset (Finset α)} {s : Finset α}
    (h : StronglyShatters 𝒜 s) : 𝒜.Shatters s := by
  obtain ⟨t, _, hts, ht⟩ := h
  intro u hu
  refine ⟨t ∪ u, ht u (mem_powerset.mpr hu), ?_⟩
  rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hts.symm, empty_union,
    inter_eq_right.mpr hu]

/-- The induction on the ground set. -/
theorem card_strongIn_le : ∀ (X : Finset α) (𝒜 : Finset (Finset α)), (∀ A ∈ 𝒜, A ⊆ X) →
    #(strongIn X 𝒜) ≤ #𝒜 := by
  intro X
  induction X using Finset.induction_on with
  | empty =>
    intro 𝒜 _
    rcases 𝒜.eq_empty_or_nonempty with rfl | hne
    · have : strongIn (∅ : Finset α) (∅ : Finset (Finset α)) = ∅ := by
        ext s
        simp [strongIn, StronglyShatters]
      rw [this]
    · calc #(strongIn ∅ 𝒜) ≤ #((∅ : Finset α).powerset) := card_le_card (filter_subset _ _)
        _ = 1 := by simp
        _ ≤ #𝒜 := hne.card_pos
  | insert x X hx ih =>
    intro 𝒜 h𝒜
    set 𝒜₀ := 𝒜.filter fun A => x ∉ A with h𝒜₀
    set 𝒜₁ := (𝒜.filter fun A => x ∈ A).image fun A => A.erase x with h𝒜₁
    have h0X : ∀ A ∈ 𝒜₀, A ⊆ X := by
      intro A hA
      rw [h𝒜₀, mem_filter] at hA
      intro y hy
      rcases mem_insert.mp (h𝒜 A hA.1 hy) with rfl | h
      · exact absurd hy hA.2
      · exact h
    have h1X : ∀ A ∈ 𝒜₁, A ⊆ X := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      rw [mem_filter] at hB
      intro y hy
      rcases mem_insert.mp (h𝒜 B hB.1 (mem_of_mem_erase hy)) with rfl | h
      · exact absurd rfl (ne_of_mem_erase hy)
      · exact h
    have hcard : #𝒜 = #𝒜₀ + #𝒜₁ := by
      rw [h𝒜₁, card_image_of_injOn, h𝒜₀, add_comm]
      · exact (card_filter_add_card_filter_not (fun A => x ∈ A)).symm
      · intro A hA B hB hAB
        simp only [coe_filter, Set.mem_ofPred_eq] at hA hB
        rw [← insert_erase hA.2, ← insert_erase hB.2]
        exact congrArg (insert x) hAB
    have mem1 : ∀ A ∈ 𝒜, x ∈ A → A.erase x ∈ 𝒜₁ := fun A hA hxA =>
      mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, hxA⟩, rfl⟩
    have mem0 : ∀ A ∈ 𝒜, x ∉ A → A ∈ 𝒜₀ := fun A hA hxA => mem_filter.mpr ⟨hA, hxA⟩
    -- the injection of the strongly shattered sets
    have hsub : strongIn (insert x X) 𝒜 ⊆
        (strongIn X 𝒜₀ ∪ strongIn X 𝒜₁) ∪ (strongIn X 𝒜₀ ∩ strongIn X 𝒜₁).image (insert x) := by
      intro s hs
      simp only [strongIn, mem_filter, mem_powerset] at hs
      obtain ⟨hsX, t, ht, hts, hcube⟩ := hs
      by_cases hxs : x ∈ s
      · -- both halves of the cube
        have hxt : x ∉ t := fun h => disjoint_left.mp hts h hxs
        set s' := s.erase x
        have hs'X : s' ⊆ X := by
          intro y hy
          rcases mem_insert.mp (hsX (mem_of_mem_erase hy)) with rfl | h
          · exact absurd rfl (ne_of_mem_erase hy)
          · exact h
        have hdisj' : Disjoint t s' := disjoint_of_subset_right (erase_subset x s) hts
        have hxu : ∀ u ∈ s'.powerset, x ∉ u := fun u hu hxu =>
          (notMem_erase x s) (mem_powerset.mp hu hxu)
        have h0 : s' ∈ strongIn X 𝒜₀ := by
          simp only [strongIn, mem_filter, mem_powerset]
          refine ⟨hs'X, t, mem0 t (by simpa using hcube ∅ (empty_mem_powerset _)) hxt, hdisj',
            fun u hu => mem0 _ (hcube u (mem_powerset.mpr ((mem_powerset.mp hu).trans
              (erase_subset x s)))) ?_⟩
          rw [mem_union]
          rintro (h | h)
          · exact hxt h
          · exact hxu u hu h
        have h1 : s' ∈ strongIn X 𝒜₁ := by
          simp only [strongIn, mem_filter, mem_powerset]
          have key : ∀ u ∈ s'.powerset, t ∪ u ∈ 𝒜₁ := by
            intro u hu
            have hu' : insert x u ∈ s.powerset := by
              rw [mem_powerset]
              exact insert_subset hxs ((mem_powerset.mp hu).trans (erase_subset x s))
            have := mem1 _ (hcube _ hu') (mem_union_right _ (mem_insert_self x u))
            rwa [union_insert, erase_insert] at this
            rw [mem_union]
            rintro (h | h)
            · exact hxt h
            · exact hxu u hu h
          refine ⟨hs'X, t, by simpa using key ∅ (empty_mem_powerset _), hdisj', key⟩
        refine mem_union_right _ (mem_image.mpr ⟨s', mem_inter.mpr ⟨h0, h1⟩, ?_⟩)
        exact insert_erase hxs
      · have hsX' : s ⊆ X := by
          intro y hy
          rcases mem_insert.mp (hsX hy) with rfl | h
          · exact absurd hy hxs
          · exact h
        have hxu : ∀ u ∈ s.powerset, x ∉ u := fun u hu hxu => hxs (mem_powerset.mp hu hxu)
        by_cases hxt : x ∈ t
        · -- the cube lies in `𝒜₁` after removing `x`
          refine mem_union_left _ (mem_union_right _ ?_)
          simp only [strongIn, mem_filter, mem_powerset]
          have key : ∀ u ∈ s.powerset, t.erase x ∪ u ∈ 𝒜₁ := by
            intro u hu
            have := mem1 _ (hcube u hu) (mem_union_left _ hxt)
            rwa [erase_union_distrib, erase_eq_of_notMem (hxu u hu)] at this
          exact ⟨hsX', t.erase x, by simpa using key ∅ (empty_mem_powerset _),
            disjoint_of_subset_left (erase_subset x t) hts, key⟩
        · refine mem_union_left _ (mem_union_left _ ?_)
          simp only [strongIn, mem_filter, mem_powerset]
          refine ⟨hsX', t, mem0 t ht hxt, hts, fun u hu => mem0 _ (hcube u hu) ?_⟩
          rw [mem_union]
          rintro (h | h)
          · exact hxt h
          · exact hxu u hu h
    calc #(strongIn (insert x X) 𝒜)
        ≤ #((strongIn X 𝒜₀ ∪ strongIn X 𝒜₁) ∪
            (strongIn X 𝒜₀ ∩ strongIn X 𝒜₁).image (insert x)) := card_le_card hsub
      _ ≤ #(strongIn X 𝒜₀ ∪ strongIn X 𝒜₁) + #(strongIn X 𝒜₀ ∩ strongIn X 𝒜₁) :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      _ = #(strongIn X 𝒜₀) + #(strongIn X 𝒜₁) := card_union_add_card_inter _ _
      _ ≤ #𝒜₀ + #𝒜₁ := Nat.add_le_add (ih 𝒜₀ h0X) (ih 𝒜₁ h1X)
      _ = #𝒜 := hcard.symm

/-- **Bollobás–Radcliffe**: a family strongly shatters at most as many sets as it has members. -/
theorem card_strongShatterer_le (𝒜 : Finset (Finset α)) : #(strongShatterer 𝒜) ≤ #𝒜 :=
  card_strongIn_le _ 𝒜 fun _ hA => le_sup (f := id) hA

theorem strongShatterer_subset_shatterer (𝒜 : Finset (Finset α)) :
    strongShatterer 𝒜 ⊆ 𝒜.shatterer := fun _ hs =>
  mem_shatterer.mpr (mem_strongShatterer.mp hs).shatters

/-- The sandwich: `#(strongly shattered) ≤ |𝒜| ≤ #(shattered)` (the right half is Pajor's theorem,
Mathlib's `Finset.card_le_card_shatterer`). -/
theorem card_sandwich (𝒜 : Finset (Finset α)) :
    #(strongShatterer 𝒜) ≤ #𝒜 ∧ #𝒜 ≤ #𝒜.shatterer :=
  ⟨card_strongShatterer_le 𝒜, card_le_card_shatterer 𝒜⟩

/-- Example: the four subsets of `{0, 1}` strongly shatter all four of them (equality). -/
theorem cube_example :
    #(strongShatterer ({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ))) = 4 := by
  decide

/-- Control: `{{0}, {1}}` shatters three sets but strongly shatters only `∅`, so the two notions
differ. -/
theorem pair_control :
    #(strongShatterer ({{0}, {1}} : Finset (Finset ℕ))) = 1 ∧
      #(({{0}, {1}} : Finset (Finset ℕ)).shatterer) = 3 := by
  decide

end GraphClassics.StrongShatter
