import Mathlib.Combinatorics.SetFamily.LYM

/-!
# The equality cases of local LYM and of Sperner's theorem

Mathlib's `Combinatorics/SetFamily/LYM.lean` proves local LYM and Sperner's theorem and lists under
TODO: "Provide equality cases. Local LYM gives that the equality case of LYM and Sperner is precisely
when `𝒜` is a middle layer." This file proves both.

* `eq_empty_or_eq_layer_of_local_lym_eq`: if `ℬ` consists of `(r + 1)`-sets and
  `#ℬ (r + 1) = #(∂ ℬ) (n - r)` (equality in local LYM), then `ℬ` is empty or the whole layer.
* `sperner_eq`: an antichain of `C(n, ⌊n/2⌋)` subsets of an `n`-set is the layer of `⌊n/2⌋`-sets or
  the layer of `⌈n/2⌉`-sets.

## Proof

Equality in local LYM: double count pairs `A ⊂ B`, `A ∈ ∂ℬ`, `B ∈ ℬ`. Each `B` has `r + 1` such `A`;
each `A` has at most `n - r` such `B`, with fewer if some `A ∪ {x}` is missing from `ℬ`. So equality
makes `ℬ` closed under swapping one element, and swaps connect any two `(r + 1)`-sets.

Sperner: by LYM, `∑ 1 / C(n, |A|) ≤ 1`, so a maximum antichain uses only the sizes `k` with
`C(n, k) = C(n, ⌊n/2⌋)`, i.e. `⌊n/2⌋` and `⌈n/2⌉`. For odd `n = 2k + 1`, the shadow of the
`(k + 1)`-sets misses the `k`-sets of `𝒜`, which forces equality in local LYM.
-/

open Finset
open scoped FinsetFamily

namespace GraphClassics.SpernerEquality

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Binomial coefficients away from the middle are strictly smaller than the middle one. -/
theorem choose_lt_middle {n k : ℕ} (hk : k ≤ n) (h1 : k ≠ n / 2) (h2 : k ≠ n - n / 2) :
    n.choose k < n.choose (n / 2) := by
  have key : ∀ j, j < n / 2 → n.choose j < n.choose (n / 2) := by
    intro j hj
    have hpos : 0 < n.choose j := Nat.choose_pos (by omega)
    have h3 : n.choose j * (j + 1) < n.choose j * (n - j) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    rw [← Nat.choose_succ_right_eq] at h3
    exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right h3) (Nat.choose_le_middle _ _)
  rcases lt_or_gt_of_ne h1 with h | h
  · exact key k h
  · rw [← Nat.choose_symm hk]
    exact key _ (by omega)

omit [Fintype α] in
/-- In a family closed under swaps, swaps reach every set of the same size. -/
theorem swap_closed_eq {ℬ : Finset (Finset α)}
    (hswap : ∀ B ∈ ℬ, ∀ a ∈ B, ∀ x ∉ B, insert x (B.erase a) ∈ ℬ) :
    ∀ (d : ℕ) (B C : Finset α), B ∈ ℬ → #B = #C → #(C \ B) = d → C ∈ ℬ := by
  intro d
  induction d with
  | zero =>
    intro B C hB hBC hd
    have hCB : C ⊆ B := by
      intro y hy
      by_contra hyB
      have : y ∈ C \ B := mem_sdiff.mpr ⟨hy, hyB⟩
      rw [card_eq_zero.mp hd] at this
      exact notMem_empty y this
    rwa [eq_of_subset_of_card_le hCB hBC.le]
  | succ d ih =>
    intro B C hB hBC hd
    obtain ⟨x, hx⟩ : (C \ B).Nonempty := card_pos.mp (by omega)
    have hBC' : #(B \ C) = #(C \ B) := by
      have h1 := card_sdiff_add_card_inter B C
      have h2 := card_sdiff_add_card_inter C B
      rw [inter_comm] at h2
      omega
    obtain ⟨a, ha⟩ : (B \ C).Nonempty := card_pos.mp (by omega)
    rw [mem_sdiff] at hx ha
    have hB' := hswap B hB a ha.1 x hx.2
    refine ih (insert x (B.erase a)) C hB' ?_ ?_
    · rw [card_insert_of_notMem (fun h => hx.2 (mem_of_mem_erase h)), card_erase_of_mem ha.1]
      have : 0 < #B := card_pos.mpr ⟨a, ha.1⟩
      omega
    · have : C \ insert x (B.erase a) = (C \ B).erase x := by
        ext y
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨hyC, hy⟩
          push Not at hy
          refine ⟨hy.1, hyC, fun hyB => hy.2 ?_ hyB⟩
          rintro rfl
          exact ha.2 hyC
        · rintro ⟨hyx, hyC, hyB⟩
          exact ⟨hyC, by tauto⟩
      rw [this, card_erase_of_mem (mem_sdiff.mpr hx)]
      omega

/-- **Equality in local LYM.** If `ℬ` consists of `(r + 1)`-sets and
`#ℬ (r + 1) = #(∂ ℬ) (n - r)`, then `ℬ` is empty or the whole layer of `(r + 1)`-sets. -/
theorem eq_empty_or_eq_layer_of_local_lym_eq {ℬ : Finset (Finset α)} {r : ℕ}
    (hℬ : (ℬ : Set (Finset α)).Sized (r + 1))
    (heq : #ℬ * (r + 1) = #(∂ ℬ) * (Fintype.card α - r)) :
    ℬ = ∅ ∨ ℬ = powersetCard (r + 1) univ := by
  classical
  -- every set just below ℬ has all its supersets in ℬ
  have hup : ∀ A ∈ ∂ ℬ, ∀ x ∉ A, insert x A ∈ ℬ := by
    by_contra hbad
    push Not at hbad
    obtain ⟨A₀, hA₀, x₀, hx₀, hins⟩ := hbad
    have hsized : ((∂ ℬ : Finset (Finset α)) : Set (Finset α)).Sized r := hℬ.shadow
    -- each B has exactly r + 1 sets below it in the shadow
    have hbelow : ∀ B ∈ ℬ, r + 1 ≤ #((∂ ℬ).bipartiteBelow (· ⊆ ·) B) := by
      intro B hB
      rw [← hℬ hB, ← card_image_of_injOn B.erase_injOn]
      refine card_le_card ?_
      intro A hA
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      exact mem_filter.mpr ⟨erase_mem_shadow hB ha, erase_subset _ _⟩
    -- each A has at most n - r sets above it in ℬ
    have habove : ∀ A ∈ ∂ ℬ, #(ℬ.bipartiteAbove (· ⊆ ·) A) ≤ Fintype.card α - r := by
      intro A hA
      rw [← hsized hA, ← card_compl]
      calc #(ℬ.bipartiteAbove (· ⊆ ·) A) ≤ #(Aᶜ.image (insert · A)) := by
            refine card_le_card fun B hB => ?_
            rw [bipartiteAbove, mem_filter] at hB
            have hcard : #B = #A + 1 := by rw [hℬ hB.1, hsized hA]
            obtain ⟨a, ha, rfl⟩ := exists_eq_insert_iff.mpr ⟨hB.2, hcard.symm⟩
            exact mem_image_of_mem _ (mem_compl.mpr ha)
        _ ≤ #Aᶜ := card_image_le
    have habove' : #(ℬ.bipartiteAbove (· ⊆ ·) A₀) < Fintype.card α - r := by
      rw [← hsized hA₀, ← card_compl]
      calc #(ℬ.bipartiteAbove (· ⊆ ·) A₀) ≤ #((A₀ᶜ.erase x₀).image (insert · A₀)) := by
            refine card_le_card fun B hB => ?_
            rw [bipartiteAbove, mem_filter] at hB
            have hcard : #B = #A₀ + 1 := by rw [hℬ hB.1, hsized hA₀]
            obtain ⟨a, ha, rfl⟩ := exists_eq_insert_iff.mpr ⟨hB.2, hcard.symm⟩
            refine mem_image_of_mem _ (mem_erase.mpr ⟨?_, mem_compl.mpr ha⟩)
            rintro rfl
            exact hins hB.1
        _ ≤ #(A₀ᶜ.erase x₀) := card_image_le
        _ < #A₀ᶜ := card_erase_lt_of_mem (mem_compl.mpr hx₀)
    have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (∂ ℬ)) (t := ℬ)
      (r := (· ⊆ ·))
    have hlow : #ℬ * (r + 1) ≤ ∑ B ∈ ℬ, #((∂ ℬ).bipartiteBelow (· ⊆ ·) B) := by
      rw [← sum_const_nat fun _ _ => rfl]
      exact sum_le_sum hbelow
    have hhigh : ∑ A ∈ ∂ ℬ, #(ℬ.bipartiteAbove (· ⊆ ·) A) < #(∂ ℬ) * (Fintype.card α - r) := by
      rw [← sum_const_nat fun _ _ => rfl]
      exact sum_lt_sum habove ⟨A₀, hA₀, habove'⟩
    omega
  rcases ℬ.eq_empty_or_nonempty with h | ⟨B₀, hB₀⟩
  · exact Or.inl h
  right
  have hswap : ∀ B ∈ ℬ, ∀ a ∈ B, ∀ x ∉ B, insert x (B.erase a) ∈ ℬ := fun B hB a ha x hx =>
    hup _ (erase_mem_shadow hB ha) x (fun h => hx (mem_of_mem_erase h))
  ext C
  rw [mem_powersetCard_univ]
  constructor
  · exact fun hC => hℬ hC
  · intro hC
    exact swap_closed_eq hswap _ B₀ C hB₀ (by rw [hℬ hB₀, hC]) rfl

/-- **Sperner's theorem, equality case.** An antichain of `C(n, ⌊n/2⌋)` subsets of an `n`-set is
the layer of `⌊n/2⌋`-sets or the layer of `⌈n/2⌉`-sets. -/
theorem sperner_eq {𝒜 : Finset (Finset α)} (h𝒜 : IsAntichain (· ⊆ ·) (SetLike.coe 𝒜))
    (hcard : #𝒜 = (Fintype.card α).choose (Fintype.card α / 2)) :
    𝒜 = powersetCard (Fintype.card α / 2) univ ∨
      𝒜 = powersetCard (Fintype.card α - Fintype.card α / 2) univ := by
  set n := Fintype.card α with hn
  set M := n.choose (n / 2)
  have hMpos : 0 < M := Nat.choose_pos (Nat.div_le_self _ _)
  -- step 1: only the two middle sizes occur
  have hsize : ∀ A ∈ 𝒜, #A = n / 2 ∨ #A = n - n / 2 := by
    by_contra hbad
    push Not at hbad
    obtain ⟨A, hA, h1, h2⟩ := hbad
    have hlt : n.choose #A < M := choose_lt_middle (card_le_univ A) h1 h2
    have hlym := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ≥0) h𝒜
    have hgt : ∑ _s ∈ 𝒜, (M : ℚ≥0)⁻¹ < ∑ s ∈ 𝒜, ((n.choose #s : ℕ) : ℚ≥0)⁻¹ := by
      refine sum_lt_sum (fun s _ => ?_) ⟨A, hA, ?_⟩
      · exact inv_anti₀ (by exact_mod_cast Nat.choose_pos (card_le_univ s))
          (by exact_mod_cast Nat.choose_le_middle _ _)
      · exact inv_strictAnti₀ (by exact_mod_cast Nat.choose_pos (card_le_univ A))
          (by exact_mod_cast hlt)
    rw [sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hMpos.ne')] at hgt
    exact absurd hlym (not_le.mpr hgt)
  -- step 2: the two layers
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨k, hk⟩
  · -- even: one middle layer
    left
    have hsub : 𝒜 ⊆ powersetCard (n / 2) univ := fun A hA => by
      rw [mem_powersetCard_univ]
      rcases hsize A hA with h | h <;> omega
    refine (eq_of_subset_of_card_le hsub ?_)
    rw [card_powersetCard, card_univ, ← hn, hcard]
  · -- odd: n = 2k + 1, layers k and k + 1
    have hk2 : n / 2 = k := by omega
    have hk3 : n - n / 2 = k + 1 := by omega
    rw [hk3, hk2] at hsize ⊢
    set ℬ := 𝒜.filter (fun A => #A = k + 1)
    set 𝒞 := 𝒜.filter (fun A => #A = k)
    have hsplit : #𝒞 + #ℬ = #𝒜 := by
      have := card_filter_add_card_filter_not (s := 𝒜) (fun A => #A = k)
      rw [← this]
      congr 2
      ext A
      simp only [mem_filter, ℬ]
      constructor
      · rintro ⟨hA, h⟩
        exact ⟨hA, by omega⟩
      · rintro ⟨hA, h⟩
        exact ⟨hA, by rcases hsize A hA with h' | h' <;> omega⟩
    have hℬ : (ℬ : Set (Finset α)).Sized (k + 1) := fun A hA => (mem_filter.mp hA).2
    -- the shadow of ℬ avoids 𝒞
    have hdisj : Disjoint (∂ ℬ) 𝒞 := by
      rw [disjoint_left]
      intro C hC hC'
      obtain ⟨B, hB, a, ha, rfl⟩ := mem_shadow_iff.mp hC
      have hB' := (mem_filter.mp hB).1
      have hC'' := (mem_filter.mp hC').1
      have hne : B.erase a ≠ B := fun h => by
        have : a ∈ B.erase a := by rw [h]; exact ha
        exact notMem_erase a B this
      exact h𝒜 hC'' hB' hne (erase_subset a B)
    have hlayer : ∂ ℬ ∪ 𝒞 ⊆ powersetCard k univ := by
      intro A hA
      rw [mem_powersetCard_univ]
      rcases mem_union.mp hA with h | h
      · exact hℬ.shadow h
      · exact (mem_filter.mp h).2
    have hcardk : #(∂ ℬ) + #𝒞 ≤ M := by
      rw [← card_union_of_disjoint hdisj]
      have := card_le_card hlayer
      rwa [card_powersetCard, card_univ, ← hn, ← hk2] at this
    have hloc := local_lubell_yamamoto_meshalkin_inequality_mul hℬ
    rw [← hn, show n - (k + 1) + 1 = k + 1 by omega] at hloc
    have hle : #ℬ ≤ #(∂ ℬ) := Nat.le_of_mul_le_mul_right hloc (Nat.succ_pos k)
    have heq : #ℬ * (k + 1) = #(∂ ℬ) * (n - k) := by
      rw [show n - k = k + 1 by omega]
      congr 1
      omega
    rcases eq_empty_or_eq_layer_of_local_lym_eq hℬ heq with h | h
    · -- ℬ empty: 𝒜 is the layer of k-sets
      left
      have hsub : 𝒜 ⊆ powersetCard k univ := fun A hA => by
        rw [mem_powersetCard_univ]
        rcases hsize A hA with h' | h'
        · exact h'
        · have : A ∈ ℬ := mem_filter.mpr ⟨hA, h'⟩
          rw [h] at this
          exact absurd this (notMem_empty A)
      refine eq_of_subset_of_card_le hsub ?_
      rw [card_powersetCard, card_univ, ← hn, hcard]
      simp only [M, hk2, le_refl]
    · -- ℬ the full layer: 𝒞 is empty and 𝒜 = ℬ
      right
      have hBcard : #ℬ = M := by
        rw [h, card_powersetCard, card_univ, ← hn, ← hk3]
        exact Nat.choose_symm (Nat.div_le_self n 2)
      have hsub : powersetCard (k + 1) univ ⊆ 𝒜 := h ▸ filter_subset _ _
      refine (eq_of_subset_of_card_le hsub ?_).symm
      rw [← h, hBcard, hcard]

/-- Example: in a 3-set, the three singletons form a maximum antichain, the layer of `1`-sets. -/
theorem three_singletons :
    #(powersetCard 1 (univ : Finset (Fin 3))) = (Fintype.card (Fin 3)).choose
      (Fintype.card (Fin 3) / 2) := by
  decide

/-- Control: in a 3-set, `{{0}, {1, 2}}` is an antichain that mixes the two middle layers, and it has
only 2 < C(3, 1) = 3 members, so maximality is needed. -/
theorem mixed_control :
    IsAntichain (· ⊆ ·) (SetLike.coe ({{0}, {1, 2}} : Finset (Finset (Fin 3)))) ∧
      #({{0}, {1, 2}} : Finset (Finset (Fin 3))) = 2 := by
  refine ⟨?_, by decide⟩
  intro a ha b hb hab
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
    | exact absurd rfl hab
    | (intro h; simp only [Finset.subset_iff, mem_insert, mem_singleton] at h; revert h; decide)

end GraphClassics.SpernerEquality
