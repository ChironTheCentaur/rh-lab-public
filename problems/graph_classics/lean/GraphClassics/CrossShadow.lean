import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Data.Nat.Choose.Basic

/-!
# Cross-intersecting families with a shadow condition

The key step of Bulavka and Woodroofe's short proof of the Hilton–Milner theorem (*A short proof of
the Hilton–Milner theorem*, arXiv:2411.02513, Theorem 2): on `m ≥ 2k - 1` points, if `𝓐` is
`(k-1)`-uniform, `𝓑` is a nonempty shifted `k`-uniform family, every member of `𝓐` meets every
member of `𝓑`, and the shadow of `𝓑` lies in `𝓐`, then
`|𝓐| + |𝓑| ≤ C(m, k - 1) - C(m - k, k - 1) + 1`.

* `GraphClassics.CrossShadow.Shifted`: replacing an element by a smaller absent one (at least `a`)
  stays in the family.
* `GraphClassics.CrossShadow.init_mem`: a shifted family contains the initial segment obtained by
  pushing a member down.
* `GraphClassics.CrossShadow.card_add_card_le`: the bound, on the points `[a, a + m)`.

## Proof

Induction on `m`. For `m = 2k - 1` the complements of the members of `𝓑` are `(k-1)`-sets missing
from `𝓐`. Otherwise split both families by the top point `t`: the parts avoiding `t` satisfy the
hypotheses on `m - 1` points, and the links of `t` (members through `t`, with `t` removed) do too for
`k - 1`, using the shift to make them cross-intersecting; when the link of `t` in `𝓑` is empty, the
link in `𝓐` consists of `(k-2)`-sets meeting `[a, a + k)`. Pascal's rule adds the two bounds.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.CrossShadow

open Finset

/-- A family is shifted from `a` when replacing an element `j` of a member by a smaller absent
element `i ≥ a` stays in the family. -/
def Shifted (a : ℕ) (𝓑 : Finset (Finset ℕ)) : Prop :=
  ∀ B ∈ 𝓑, ∀ i j, a ≤ i → i < j → j ∈ B → i ∉ B → insert i (B.erase j) ∈ 𝓑

lemma sum_insert_erase {B : Finset ℕ} {i j : ℕ} (hj : j ∈ B) (hi : i ∉ B) :
    ∑ x ∈ insert i (B.erase j), x + j = ∑ x ∈ B, x + i := by
  rw [sum_insert (fun h => hi (mem_of_mem_erase h))]
  have := sum_erase_add B (fun x => x) hj
  omega

/-- In a family shifted from `a`, the part of a member at or above `a` can be pushed down to the
initial segment `[a, a + m)`. -/
lemma init_mem {a : ℕ} {𝓑 : Finset (Finset ℕ)} (h𝓑 : Shifted a 𝓑) :
    ∀ B ∈ 𝓑, B.filter (· < a) ∪ Ico a (a + #(B.filter (a ≤ ·))) ∈ 𝓑 := by
  suffices h : ∀ s, ∀ B ∈ 𝓑, ∑ x ∈ B, x = s →
      B.filter (· < a) ∪ Ico a (a + #(B.filter (a ≤ ·))) ∈ 𝓑 from
    fun B hB => h _ B hB rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro B hB hs
  set U := B.filter (a ≤ ·) with hU
  by_cases hseg : Ico a (a + #U) ⊆ U
  · have heq : Ico a (a + #U) = U := eq_of_subset_of_card_le hseg (by simp)
    have : B.filter (· < a) ∪ U = B := by
      ext x; simp only [hU, mem_union, mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : x < a
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [heq, this]; exact hB
  · obtain ⟨i, hiI, hiU⟩ := not_subset.mp hseg
    have hiI' := mem_Ico.mp hiI
    have hiB : i ∉ B := fun h => hiU (mem_filter.mpr ⟨h, hiI'.1⟩)
    -- some element of `U` lies at or above `a + #U`
    have hj : ∃ j ∈ U, a + #U ≤ j := by
      by_contra hno
      push Not at hno
      have hsub : U ⊆ (Ico a (a + #U)).erase i := by
        intro x hx
        have hx' := mem_filter.mp hx
        refine mem_erase.mpr ⟨fun h => hiU (h ▸ hx), mem_Ico.mpr ⟨hx'.2, hno x hx⟩⟩
      have := card_le_card hsub
      rw [card_erase_of_mem hiI, Nat.card_Ico] at this
      omega
    obtain ⟨j, hjU, hjge⟩ := hj
    have hjB := (mem_filter.mp hjU).1
    have hij : i < j := by omega
    have hB' := h𝓑 B hB i j hiI'.1 hij hjB hiB
    have hsum := sum_insert_erase hjB hiB
    have := ih _ (by omega) _ hB' rfl
    have hL : (insert i (B.erase j)).filter (· < a) = B.filter (· < a) := by
      ext x; simp only [mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨h | ⟨_, h⟩, hx⟩
        · omega
        · exact ⟨h, hx⟩
      · rintro ⟨h, hx⟩; exact ⟨Or.inr ⟨by omega, h⟩, hx⟩
    have hU' : #((insert i (B.erase j)).filter (a ≤ ·)) = #U := by
      rw [filter_insert]
      simp only [hiI'.1, ↓reduceIte]
      rw [card_insert_of_notMem, filter_erase, card_erase_of_mem hjU]
      · have : 0 < #U := card_pos.mpr ⟨j, hjU⟩
        omega
      · simp [hiB]
    rwa [hL, hU'] at this

/-- The members containing `t`, with `t` removed. -/
lemma mem_link {𝓐 : Finset (Finset ℕ)} {t : ℕ} {A : Finset ℕ} :
    A ∈ (𝓐.filter (t ∈ ·)).image (·.erase t) ↔ t ∉ A ∧ insert t A ∈ 𝓐 := by
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨B, ⟨hB, htB⟩, rfl⟩
    exact ⟨notMem_erase _ _, by rwa [insert_erase htB]⟩
  · rintro ⟨htA, hA⟩
    exact ⟨insert t A, ⟨hA, mem_insert_self _ _⟩, erase_insert htA⟩

lemma card_split (𝓐 : Finset (Finset ℕ)) (t : ℕ) :
    #𝓐 = #(𝓐.filter (t ∉ ·)) + #((𝓐.filter (t ∈ ·)).image (·.erase t)) := by
  rw [card_image_of_injOn, add_comm, card_filter_add_card_filter_not]
  intro A hA B hB h
  have hA' := (mem_filter.mp (Finset.mem_coe.mp hA)).2
  have hB' := (mem_filter.mp (Finset.mem_coe.mp hB)).2
  simp only at h
  rw [← insert_erase hA', ← insert_erase hB', h]

/-- Base case: on `2k - 1` points, a `(k-1)`-uniform family and a cross-intersecting `k`-uniform
family have at most `C(2k - 1, k - 1)` members together. -/
lemma base_bound {X : Finset ℕ} {k : ℕ} (hX : #X + 1 = 2 * k) {𝓐 𝓑 : Finset (Finset ℕ)}
    (h𝓐 : ∀ A ∈ 𝓐, A ⊆ X ∧ #A = k - 1) (h𝓑 : ∀ B ∈ 𝓑, B ⊆ X ∧ #B = k)
    (hcross : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty) :
    #𝓐 + #𝓑 ≤ (#X).choose (k - 1) := by
  have hinj : Set.InjOn (X \ ·) (𝓑 : Set (Finset ℕ)) := by
    intro B hB C hC h
    simp only at h
    rw [← Finset.sdiff_sdiff_eq_self (h𝓑 B hB).1, ← Finset.sdiff_sdiff_eq_self (h𝓑 C hC).1, h]
  have hdisj : Disjoint 𝓐 (𝓑.image (X \ ·)) := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    obtain ⟨x, hx⟩ := hcross _ hA B hB
    rw [mem_inter, mem_sdiff] at hx
    exact hx.1.2 hx.2
  have hsub : 𝓐 ∪ 𝓑.image (X \ ·) ⊆ powersetCard (k - 1) X := by
    intro A hA
    rcases mem_union.mp hA with hA | hA
    · exact mem_powersetCard.mpr (h𝓐 A hA)
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset (h𝓑 B hB).1, (h𝓑 B hB).2]
      omega
  have := card_le_card hsub
  rwa [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_powersetCard] at this

/-- **Cross-intersecting families with a shadow condition** (Bulavka–Woodroofe 2024, Theorem 2).
On the `m` points `[a, a + m)` with `2k - 1 ≤ m`, let `𝓐` be `(k-1)`-uniform and `𝓑` nonempty,
`k`-uniform and shifted, cross-intersecting, with the shadow of `𝓑` inside `𝓐`. Then
`|𝓐| + |𝓑| ≤ C(m, k - 1) - C(m - k, k - 1) + 1`. -/
theorem card_add_card_le (a : ℕ) : ∀ (m k : ℕ) (𝓐 𝓑 : Finset (Finset ℕ)), 2 ≤ k → 2 * k ≤ m + 1 →
    (∀ A ∈ 𝓐, A ⊆ Ico a (a + m) ∧ #A = k - 1) → (∀ B ∈ 𝓑, B ⊆ Ico a (a + m) ∧ #B = k) →
    𝓑.Nonempty → (∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty) → (∀ B ∈ 𝓑, ∀ y ∈ B, B.erase y ∈ 𝓐) →
    Shifted a 𝓑 → #𝓐 + #𝓑 ≤ m.choose (k - 1) - (m - k).choose (k - 1) + 1 := by
  intro m
  induction m with
  | zero => intro k _ _ hk hkm; omega
  | succ m ih =>
  intro k 𝓐 𝓑 hk hkm h𝓐 h𝓑 hne hcross hsh hshift
  by_cases hbase : 2 * k = m + 2
  · -- base case: `m + 1 = 2k - 1` points
    have h := base_bound (X := Ico a (a + (m + 1))) (k := k) (by simp; omega) h𝓐 h𝓑 hcross
    rw [Nat.card_Ico, show a + (m + 1) - a = m + 1 by omega] at h
    have h1 : (m + 1 - k).choose (k - 1) = 1 := by
      rw [show m + 1 - k = k - 1 by omega, Nat.choose_self]
    omega
  have hmk : 2 * k ≤ m + 1 := by omega
  set t := a + m with ht
  have hground : Ico a (a + (m + 1)) = insert t (Ico a t) := by
    ext x; simp only [mem_Ico, mem_insert]; omega
  have hsub : ∀ {X : Finset ℕ}, X ⊆ Ico a (a + (m + 1)) → t ∉ X → X ⊆ Ico a t := by
    intro X hX htX x hx
    have := hX hx
    rw [hground, mem_insert] at this
    rcases this with h | h
    · exact absurd (h ▸ hx) htX
    · exact h
  -- the initial segment `[a, a + k)` is a member of `𝓑`
  obtain ⟨B₀, hB₀⟩ := hne
  have hinit : Ico a (a + k) ∈ 𝓑 := by
    have := init_mem hshift B₀ hB₀
    have hlow : B₀.filter (· < a) = ∅ := by
      ext x; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
      intro hx; exact (mem_Ico.mp ((h𝓑 B₀ hB₀).1 hx)).1
    have hup : B₀.filter (a ≤ ·) = B₀ := by
      ext x; simp only [mem_filter, and_iff_left_iff_imp]
      intro hx; exact (mem_Ico.mp ((h𝓑 B₀ hB₀).1 hx)).1
    rwa [hlow, hup, (h𝓑 B₀ hB₀).2, empty_union] at this
  have htinit : t ∉ Ico a (a + k) := by simp only [mem_Ico]; omega
  -- the part avoiding `t`
  set 𝓐₀ := 𝓐.filter (t ∉ ·)
  set 𝓑₀ := 𝓑.filter (t ∉ ·)
  have h0 : #𝓐₀ + #𝓑₀ ≤ m.choose (k - 1) - (m - k).choose (k - 1) + 1 := by
    refine ih k 𝓐₀ 𝓑₀ hk hmk (fun A hA => ?_) (fun B hB => ?_) ⟨_, mem_filter.mpr ⟨hinit, htinit⟩⟩
      (fun A hA B hB => hcross A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
      (fun B hB y hy => ?_) (fun B hB i j hi hij hj hiB => ?_)
    · have := mem_filter.mp hA
      exact ⟨hsub (h𝓐 A this.1).1 this.2, (h𝓐 A this.1).2⟩
    · have := mem_filter.mp hB
      exact ⟨hsub (h𝓑 B this.1).1 this.2, (h𝓑 B this.1).2⟩
    · have := mem_filter.mp hB
      exact mem_filter.mpr ⟨hsh B this.1 y hy, fun h => this.2 (mem_of_mem_erase h)⟩
    · have := mem_filter.mp hB
      refine mem_filter.mpr ⟨hshift B this.1 i j hi hij hj hiB, ?_⟩
      have hj' := mem_Ico.mp (hsub (h𝓑 B this.1).1 this.2 hj)
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨by omega, fun h => this.2 h.2⟩
  -- the link of `t`
  set 𝓐₁ := (𝓐.filter (t ∈ ·)).image (·.erase t)
  set 𝓑₁ := (𝓑.filter (t ∈ ·)).image (·.erase t)
  have h𝓐₁ : ∀ A ∈ 𝓐₁, A ⊆ Ico a t ∧ #A = k - 2 := by
    intro A hA
    obtain ⟨htA, hA⟩ := mem_link.mp hA
    have := h𝓐 _ hA
    refine ⟨hsub ((subset_insert _ _).trans this.1) htA, ?_⟩
    have := this.2; rw [card_insert_of_notMem htA] at this; omega
  have h𝓑₁ : ∀ B ∈ 𝓑₁, B ⊆ Ico a t ∧ #B = k - 1 := by
    intro B hB
    obtain ⟨htB, hB⟩ := mem_link.mp hB
    have := h𝓑 _ hB
    refine ⟨hsub ((subset_insert _ _).trans this.1) htB, ?_⟩
    have := this.2; rw [card_insert_of_notMem htB] at this; omega
  have hcross₁ : ∀ A ∈ 𝓐₁, ∀ B ∈ 𝓑₁, (A ∩ B).Nonempty := by
    intro A hA B hB
    obtain ⟨hA₁, hA₂⟩ := h𝓐₁ A hA
    obtain ⟨hB₁, hB₂⟩ := h𝓑₁ B hB
    obtain ⟨htA, hAm⟩ := mem_link.mp hA
    obtain ⟨htB, hBm⟩ := mem_link.mp hB
    -- a point of `[a, t)` outside `A ∪ B`
    have : ¬ Ico a t ⊆ A ∪ B := by
      intro h
      have := (card_le_card h).trans (card_union_le _ _)
      rw [Nat.card_Ico] at this
      omega
    obtain ⟨x, hx, hxAB⟩ := not_subset.mp this
    rw [mem_union, not_or] at hxAB
    have hx' := mem_Ico.mp hx
    have hxB : insert x B ∈ 𝓑 := by
      have := hshift _ hBm x t hx'.1 hx'.2 (mem_insert_self _ _)
        (by simp only [mem_insert, not_or]; exact ⟨by omega, hxAB.2⟩)
      rwa [erase_insert htB] at this
    obtain ⟨z, hz⟩ := hcross _ hAm _ hxB
    rw [mem_inter, mem_insert, mem_insert] at hz
    rcases hz with ⟨hz1 | hz1, hz2 | hz2⟩
    · subst hz1; omega
    · subst hz1; exact absurd hz2 htB
    · subst hz2; exact absurd hz1 hxAB.1
    · exact ⟨z, mem_inter.mpr ⟨hz1, hz2⟩⟩
  have hm_t : t - a = m := by omega
  have h1 : #𝓐₁ + #𝓑₁ ≤ m.choose (k - 2) - (m - k).choose (k - 2) := by
    rcases 𝓑₁.eq_empty_or_nonempty with hB1 | hB1
    · -- every member of `𝓐₁` meets `[a, a + k)`
      rw [hB1, card_empty, add_zero]
      have hss : 𝓐₁ ⊆ powersetCard (k - 2) (Ico a t) \ powersetCard (k - 2) (Ico (a + k) t) := by
        intro A hA
        refine mem_sdiff.mpr ⟨mem_powersetCard.mpr (h𝓐₁ A hA), fun hA' => ?_⟩
        obtain ⟨htA, hAm⟩ := mem_link.mp hA
        obtain ⟨z, hz⟩ := hcross _ hAm _ hinit
        rw [mem_inter, mem_insert] at hz
        rcases hz with ⟨rfl | hz1, hz2⟩
        · exact htinit hz2
        · have := mem_Ico.mp ((mem_powersetCard.mp hA').1 hz1)
          have := mem_Ico.mp hz2
          omega
      have := card_le_card hss
      rwa [card_sdiff_of_subset (powersetCard_mono (Ico_subset_Ico_left (by omega))),
        card_powersetCard, card_powersetCard, Nat.card_Ico, Nat.card_Ico, hm_t,
        show t - (a + k) = m - k by omega] at this
    · rcases Nat.lt_or_ge k 3 with hk3 | hk3
      · -- `k = 2`: the empty set would lie in `𝓐₁`
        exfalso
        obtain ⟨B, hB⟩ := hB1
        obtain ⟨y, hy⟩ : B.Nonempty := card_pos.mp (by rw [(h𝓑₁ B hB).2]; omega)
        obtain ⟨htB, hBm⟩ := mem_link.mp hB
        have hBy : B.erase y = ∅ := by
          rw [← card_eq_zero, card_erase_of_mem hy, (h𝓑₁ B hB).2]; omega
        have hA : B.erase y ∈ 𝓐₁ := by
          refine mem_link.mpr ⟨fun h => htB (mem_of_mem_erase h), ?_⟩
          have := hsh _ hBm y (mem_insert_of_mem hy)
          rwa [erase_insert_of_ne (by rintro rfl; exact htB hy)] at this
        obtain ⟨z, hz⟩ := hcross₁ _ hA B hB
        rw [hBy, empty_inter] at hz
        exact notMem_empty z hz
      · have := ih (k - 1) 𝓐₁ 𝓑₁ (by omega) (by omega)
          (fun A hA => by rw [show k - 1 - 1 = k - 2 by omega]; exact h𝓐₁ A hA)
          h𝓑₁ hB1 hcross₁ (fun B hB y hy => ?_) (fun B hB i j hi hij hj hiB => ?_)
        · have hp : (m - k).choose (k - 3) + (m - k).choose (k - 2) =
              (m - (k - 1)).choose (k - 2) := by
            rw [show m - (k - 1) = (m - k) + 1 by omega, show k - 2 = (k - 3) + 1 by omega,
              Nat.choose_succ_succ']
          have hpos : 0 < (m - k).choose (k - 3) := Nat.choose_pos (by omega)
          have hle : (m - (k - 1)).choose (k - 2) ≤ m.choose (k - 2) :=
            Nat.choose_le_choose _ (by omega)
          rw [show k - 1 - 1 = k - 2 by omega] at this
          omega
        · obtain ⟨htB, hBm⟩ := mem_link.mp hB
          refine mem_link.mpr ⟨fun h => htB (mem_of_mem_erase h), ?_⟩
          have := hsh _ hBm y (mem_insert_of_mem hy)
          rwa [erase_insert_of_ne (by rintro rfl; exact htB hy)] at this
        · obtain ⟨htB, hBm⟩ := mem_link.mp hB
          have hj' := mem_Ico.mp ((h𝓑₁ B hB).1 hj)
          have hit : i ≠ t := by omega
          refine mem_link.mpr ⟨?_, ?_⟩
          · simp only [mem_insert, mem_erase, not_or]
            exact ⟨fun h => hit h.symm, fun h => htB h.2⟩
          · have := hshift _ hBm i j hi hij (mem_insert_of_mem hj)
              (by simp only [mem_insert, not_or]; exact ⟨hit, hiB⟩)
            rwa [erase_insert_of_ne (by omega), Finset.insert_comm] at this
  -- combine
  have hc : #𝓐 = #𝓐₀ + #𝓐₁ := card_split 𝓐 t
  have hd : #𝓑 = #𝓑₀ + #𝓑₁ := card_split 𝓑 t
  have p1 : (m + 1).choose (k - 1) = m.choose (k - 2) + m.choose (k - 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, Nat.choose_succ_succ']
  have p2 : (m + 1 - k).choose (k - 1) = (m - k).choose (k - 2) + (m - k).choose (k - 1) := by
    rw [show m + 1 - k = (m - k) + 1 by omega, show k - 1 = (k - 2) + 1 by omega,
      Nat.choose_succ_succ']
  have q1 : (m - k).choose (k - 1) ≤ m.choose (k - 1) := Nat.choose_le_choose _ (by omega)
  have q2 : (m - k).choose (k - 2) ≤ m.choose (k - 2) := Nat.choose_le_choose _ (by omega)
  rw [p1, p2]
  omega

end GraphClassics.CrossShadow
