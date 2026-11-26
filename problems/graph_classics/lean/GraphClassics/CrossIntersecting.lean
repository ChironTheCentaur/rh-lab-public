import GraphClassics.HiltonMilner

/-!
# Hilton–Milner for two cross-intersecting families

Two nonempty families of `k`-subsets of an `n`-set (`1 ≤ k`, `2k ≤ n`) such that every member of
one meets every member of the other have at most `C(n, k) - C(n - k, k) + 1` members together
(Hilton and Milner, 1967). The bound is attained by one `k`-set and all `k`-sets meeting it.

* `GraphClassics.CrossIntersecting.hilton_milner_cross`: the theorem on `Fin n`.
* `GraphClassics.CrossIntersecting.card_add_card_le_of_shifted`: the shifted case on `[a, a + m)`.
* `GraphClassics.CrossIntersecting.star_attains`: the bound is attained (`n = 4`, `k = 2`).

## Proof

Shift both families along the same pairs (Mathlib's UV-compressions `𝓒 {i} {j}`); this keeps them
cross-intersecting and lowers the total element sum until both are shifted. For shifted families,
induct on the number of points as in `CrossShadow`: at `m = 2k` complements of members of `𝓑` are
missing from `𝓐`; otherwise split on the top point `t`. The parts avoiding `t` contain `[a, a + k)`
and satisfy the hypotheses on `m - 1` points; the links of `t` cross-intersect by shifting `t` to a
free point, and either one link is empty, when the other consists of `(k - 1)`-sets meeting
`[a, a + k)`, or both are nonempty and the induction applies at `k - 1`. Pascal's rule combines the
bounds.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.CrossIntersecting

open Finset UV GraphClassics.CrossShadow GraphClassics.HiltonMilner
open scoped FinsetFamily

/-- Base case: on `2k` points, two cross-intersecting `k`-uniform families have at most `C(2k, k)`
members together. -/
lemma base_bound_uniform {X : Finset ℕ} {k : ℕ} (hX : #X = 2 * k) {𝓐 𝓑 : Finset (Finset ℕ)}
    (h𝓐 : ∀ A ∈ 𝓐, A ⊆ X ∧ #A = k) (h𝓑 : ∀ B ∈ 𝓑, B ⊆ X ∧ #B = k)
    (hcross : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty) :
    #𝓐 + #𝓑 ≤ (#X).choose k := by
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
  have hsub : 𝓐 ∪ 𝓑.image (X \ ·) ⊆ powersetCard k X := by
    intro A hA
    rcases mem_union.mp hA with hA | hA
    · exact mem_powersetCard.mpr (h𝓐 A hA)
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset (h𝓑 B hB).1, (h𝓑 B hB).2]
      omega
  have := card_le_card hsub
  rwa [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_powersetCard] at this

section Parts

variable {a t k : ℕ} {𝓑 : Finset (Finset ℕ)}

lemma ground_succ (a m : ℕ) : Ico a (a + (m + 1)) = insert (a + m) (Ico a (a + m)) := by
  ext x; simp only [mem_Ico, mem_insert]; omega

lemma subset_of_notMem {a m : ℕ} {X : Finset ℕ} (hX : X ⊆ Ico a (a + (m + 1)))
    (ht : a + m ∉ X) : X ⊆ Ico a (a + m) := by
  intro x hx
  have := hX hx
  rw [ground_succ, mem_insert] at this
  rcases this with h | h
  · exact absurd (h ▸ hx) ht
  · exact h

/-- A nonempty shifted `k`-uniform family on `[a, …)` contains `[a, a + k)`. -/
lemma init_seg_mem (h : Shifted a 𝓑) {B : Finset ℕ} (hB : B ∈ 𝓑) (hBa : ∀ x ∈ B, a ≤ x) :
    Ico a (a + #B) ∈ 𝓑 := by
  have := init_mem h B hB
  have hlow : B.filter (· < a) = ∅ := by
    ext x; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
    exact hBa x
  have hup : B.filter (a ≤ ·) = B := by
    ext x; simp only [mem_filter, and_iff_left_iff_imp]
    exact hBa x
  rwa [hlow, hup, empty_union] at this

/-- The members avoiding the top point stay shifted. -/
lemma shifted_avoid {m : ℕ} (h : Shifted a 𝓑) (hsub : ∀ B ∈ 𝓑, B ⊆ Ico a (a + (m + 1))) :
    Shifted a (𝓑.filter (a + m ∉ ·)) := by
  intro B hB i j hi hij hj hiB
  have := mem_filter.mp hB
  refine mem_filter.mpr ⟨h B this.1 i j hi hij hj hiB, ?_⟩
  have hj' := mem_Ico.mp (subset_of_notMem (hsub B this.1) this.2 hj)
  simp only [mem_insert, mem_erase, not_or]
  exact ⟨by omega, fun h => this.2 h.2⟩

/-- The link of the top point stays shifted. -/
lemma shifted_link {m : ℕ} (h : Shifted a 𝓑) (hsub : ∀ B ∈ 𝓑, B ⊆ Ico a (a + (m + 1))) :
    Shifted a ((𝓑.filter (a + m ∈ ·)).image (·.erase (a + m))) := by
  intro B hB i j hi hij hj hiB
  obtain ⟨htB, hBm⟩ := mem_link.mp hB
  have hBsub := subset_of_notMem ((subset_insert _ _).trans (hsub _ hBm)) htB
  have hj' := mem_Ico.mp (hBsub hj)
  have hit : i ≠ a + m := by omega
  refine mem_link.mpr ⟨?_, ?_⟩
  · simp only [mem_insert, mem_erase, not_or]
    exact ⟨fun h => hit h.symm, fun h => htB h.2⟩
  · have := h _ hBm i j hi hij (mem_insert_of_mem hj)
      (by simp only [mem_insert, not_or]; exact ⟨hit, hiB⟩)
    rwa [erase_insert_of_ne (by omega), Finset.insert_comm] at this

/-- Links of the top point cross-intersect when the second family is shifted and the sizes leave a
free point. -/
lemma cross_link {m : ℕ} {𝓐 : Finset (Finset ℕ)} (h : Shifted a 𝓑)
    (hcross : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty)
    (hsize : ∀ A ∈ (𝓐.filter (a + m ∈ ·)).image (·.erase (a + m)),
      ∀ B ∈ (𝓑.filter (a + m ∈ ·)).image (·.erase (a + m)), #A + #B < m) :
    ∀ A ∈ (𝓐.filter (a + m ∈ ·)).image (·.erase (a + m)),
      ∀ B ∈ (𝓑.filter (a + m ∈ ·)).image (·.erase (a + m)), (A ∩ B).Nonempty := by
  intro A hA' B hB'
  obtain ⟨htA, hAm⟩ := mem_link.mp hA'
  obtain ⟨htB, hBm⟩ := mem_link.mp hB'
  have : ¬ Ico a (a + m) ⊆ A ∪ B := by
    intro hs
    have := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Ico] at this
    have := hsize A hA' B hB'
    omega
  obtain ⟨x, hx, hxAB⟩ := not_subset.mp this
  rw [mem_union, not_or] at hxAB
  have hx' := mem_Ico.mp hx
  have hxB : insert x B ∈ 𝓑 := by
    have := h _ hBm x (a + m) hx'.1 hx'.2 (mem_insert_self _ _)
      (by simp only [mem_insert, not_or]; exact ⟨by omega, hxAB.2⟩)
    rwa [erase_insert htB] at this
  obtain ⟨z, hz⟩ := hcross _ hAm _ hxB
  rw [mem_inter, mem_insert, mem_insert] at hz
  rcases hz with ⟨hz1 | hz1, hz2 | hz2⟩
  · subst hz1; omega
  · subst hz1; exact absurd hz2 htB
  · subst hz2; exact absurd hz1 hxAB.1
  · exact ⟨z, mem_inter.mpr ⟨hz1, hz2⟩⟩

/-- `p`-subsets of `[a, a + m)` that meet `[a, a + k)` number `C(m, p) - C(m - k, p)`. -/
lemma card_le_of_meets {m p : ℕ} (hkm : k ≤ m) {𝓓 : Finset (Finset ℕ)}
    (h𝓓 : ∀ C ∈ 𝓓, C ⊆ Ico a (a + m) ∧ #C = p) (hmeet : ∀ C ∈ 𝓓, (C ∩ Ico a (a + k)).Nonempty) :
    #𝓓 ≤ m.choose p - (m - k).choose p := by
  have hss : 𝓓 ⊆ powersetCard p (Ico a (a + m)) \ powersetCard p (Ico (a + k) (a + m)) := by
    intro C hC
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr (h𝓓 C hC), fun hC' => ?_⟩
    obtain ⟨z, hz⟩ := hmeet C hC
    rw [mem_inter] at hz
    have := mem_Ico.mp ((mem_powersetCard.mp hC').1 hz.1)
    have := mem_Ico.mp hz.2
    omega
  have := card_le_card hss
  rwa [card_sdiff_of_subset (powersetCard_mono (Ico_subset_Ico_left (by omega))),
    card_powersetCard, card_powersetCard, Nat.card_Ico, Nat.card_Ico,
    show a + m - a = m by omega, show a + m - (a + k) = m - k by omega] at this

end Parts

/-- **Shifted case.** On the `m` points `[a, a + m)` with `2k ≤ m` and `k ≥ 1`, two nonempty
shifted `k`-uniform cross-intersecting families have at most `C(m, k) - C(m - k, k) + 1` members
together. -/
theorem card_add_card_le_of_shifted (a : ℕ) : ∀ (m k : ℕ) (𝓐 𝓑 : Finset (Finset ℕ)), 1 ≤ k →
    2 * k ≤ m → (∀ A ∈ 𝓐, A ⊆ Ico a (a + m) ∧ #A = k) → (∀ B ∈ 𝓑, B ⊆ Ico a (a + m) ∧ #B = k) →
    𝓐.Nonempty → 𝓑.Nonempty → (∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty) → Shifted a 𝓐 →
    Shifted a 𝓑 → #𝓐 + #𝓑 ≤ m.choose k - (m - k).choose k + 1 := by
  intro m
  induction m with
  | zero => intro k _ _ hk hkm; omega
  | succ m ih =>
  intro k 𝓐 𝓑 hk hkm h𝓐 h𝓑 hA hB hcross hsA hsB
  by_cases hbase : 2 * k = m + 1
  · have h := base_bound_uniform (X := Ico a (a + (m + 1))) (k := k) (by simp; omega) h𝓐 h𝓑 hcross
    rw [Nat.card_Ico, show a + (m + 1) - a = m + 1 by omega] at h
    have h1 : (m + 1 - k).choose k = 1 := by
      rw [show m + 1 - k = k by omega, Nat.choose_self]
    omega
  have hmk : 2 * k ≤ m := by omega
  set t := a + m with ht
  -- both families contain `[a, a + k)`
  have hinit : ∀ {𝓧 : Finset (Finset ℕ)}, Shifted a 𝓧 →
      (∀ X ∈ 𝓧, X ⊆ Ico a (a + (m + 1)) ∧ #X = k) → 𝓧.Nonempty → Ico a (a + k) ∈ 𝓧 := by
    intro 𝓧 hs hX ⟨X, hX'⟩
    have := init_seg_mem hs hX' (fun x hx => (mem_Ico.mp ((hX X hX').1 hx)).1)
    rwa [(hX X hX').2] at this
  have hiA := hinit hsA h𝓐 hA
  have hiB := hinit hsB h𝓑 hB
  have htinit : t ∉ Ico a (a + k) := by simp only [mem_Ico]; omega
  -- the parts avoiding `t`
  have h0 : #(𝓐.filter (t ∉ ·)) + #(𝓑.filter (t ∉ ·)) ≤ m.choose k - (m - k).choose k + 1 := by
    refine ih k _ _ hk hmk (fun A hA => ?_) (fun B hB => ?_) ⟨_, mem_filter.mpr ⟨hiA, htinit⟩⟩
      ⟨_, mem_filter.mpr ⟨hiB, htinit⟩⟩
      (fun A hA B hB => hcross A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
      (shifted_avoid hsA fun A hA => (h𝓐 A hA).1) (shifted_avoid hsB fun B hB => (h𝓑 B hB).1)
    · have := mem_filter.mp hA
      exact ⟨subset_of_notMem (h𝓐 A this.1).1 this.2, (h𝓐 A this.1).2⟩
    · have := mem_filter.mp hB
      exact ⟨subset_of_notMem (h𝓑 B this.1).1 this.2, (h𝓑 B this.1).2⟩
  -- the links of `t`
  set 𝓐₁ := (𝓐.filter (t ∈ ·)).image (·.erase t)
  set 𝓑₁ := (𝓑.filter (t ∈ ·)).image (·.erase t)
  have hlink : ∀ {𝓧 : Finset (Finset ℕ)}, (∀ X ∈ 𝓧, X ⊆ Ico a (a + (m + 1)) ∧ #X = k) →
      ∀ X ∈ (𝓧.filter (t ∈ ·)).image (·.erase t), X ⊆ Ico a t ∧ #X = k - 1 := by
    intro 𝓧 hX X hX'
    obtain ⟨htX, hXm⟩ := mem_link.mp hX'
    have := hX _ hXm
    refine ⟨subset_of_notMem ((subset_insert _ _).trans this.1) htX, ?_⟩
    have := this.2; rw [card_insert_of_notMem htX] at this; omega
  have h𝓐₁ := hlink h𝓐
  have h𝓑₁ := hlink h𝓑
  have hcross₁ := cross_link hsB hcross (m := m) (fun A hA B hB => by
    rw [(h𝓐₁ A hA).2, (h𝓑₁ B hB).2]; omega)
  -- a link member of one family meets `[a, a + k)` (it meets that member of the other family)
  have hmeet : ∀ {𝓧 : Finset (Finset ℕ)}, (∀ X ∈ 𝓧, (X ∩ Ico a (a + k)).Nonempty) →
      ∀ X ∈ (𝓧.filter (t ∈ ·)).image (·.erase t), (X ∩ Ico a (a + k)).Nonempty := by
    intro 𝓧 hX X hX'
    obtain ⟨htX, hXm⟩ := mem_link.mp hX'
    obtain ⟨z, hz⟩ := hX _ hXm
    rw [mem_inter, mem_insert] at hz
    rcases hz with ⟨rfl | hz1, hz2⟩
    · exact absurd hz2 htinit
    · exact ⟨z, mem_inter.mpr ⟨hz1, hz2⟩⟩
  have h1 : #𝓐₁ + #𝓑₁ ≤ m.choose (k - 1) - (m - k).choose (k - 1) := by
    rcases 𝓐₁.eq_empty_or_nonempty with hA1 | hA1
    · rw [hA1, card_empty, zero_add]
      exact card_le_of_meets (by omega) h𝓑₁
        (hmeet fun B hB => by rw [inter_comm]; exact hcross _ hiA B hB)
    rcases 𝓑₁.eq_empty_or_nonempty with hB1 | hB1
    · rw [hB1, card_empty, add_zero]
      exact card_le_of_meets (by omega) h𝓐₁ (hmeet fun A hA => hcross A hA _ hiB)
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · -- `k = 1`: the links consist of the empty set
      exfalso
      obtain ⟨A, hA⟩ := hA1
      obtain ⟨B, hB⟩ := hB1
      obtain ⟨z, hz⟩ := hcross₁ A hA B hB
      have : A = ∅ := card_eq_zero.mp (by rw [(h𝓐₁ A hA).2]; omega)
      rw [this, empty_inter] at hz
      exact notMem_empty z hz
    · have := ih (k - 1) 𝓐₁ 𝓑₁ (by omega) (by omega) h𝓐₁ h𝓑₁ hA1 hB1 hcross₁
        (shifted_link hsA fun A hA => (h𝓐 A hA).1) (shifted_link hsB fun B hB => (h𝓑 B hB).1)
      have hp : (m - k).choose (k - 2) + (m - k).choose (k - 1) = (m - (k - 1)).choose (k - 1) := by
        rw [show m - (k - 1) = (m - k) + 1 by omega, show k - 1 = (k - 2) + 1 by omega,
          Nat.choose_succ_succ']
      have hpos : 0 < (m - k).choose (k - 2) := Nat.choose_pos (by omega)
      have hle : (m - (k - 1)).choose (k - 1) ≤ m.choose (k - 1) :=
        Nat.choose_le_choose _ (by omega)
      omega
  have hc : #𝓐 = #(𝓐.filter (t ∉ ·)) + #𝓐₁ := card_split 𝓐 t
  have hd : #𝓑 = #(𝓑.filter (t ∉ ·)) + #𝓑₁ := card_split 𝓑 t
  have p1 : (m + 1).choose k = m.choose (k - 1) + m.choose k := by
    rw [show k = (k - 1) + 1 by omega, Nat.choose_succ_succ', show k - 1 + 1 - 1 = k - 1 by omega]
  have p2 : (m + 1 - k).choose k = (m - k).choose (k - 1) + (m - k).choose k := by
    rw [show m + 1 - k = (m - k) + 1 by omega]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Nat.choose_succ_succ', show k - 1 + 1 = k by omega]
  have q1 : (m - k).choose k ≤ m.choose k := Nat.choose_le_choose _ (by omega)
  have q2 : (m - k).choose (k - 1) ≤ m.choose (k - 1) := Nat.choose_le_choose _ (by omega)
  rw [p1, p2]
  omega

/-- Shifting both families along the same pair keeps them cross-intersecting. -/
lemma cross_compression {i j : ℕ} (hij : i ≠ j) {𝓐 𝓑 : Finset (Finset ℕ)}
    (h : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty) :
    ∀ A ∈ 𝓒 {i} {j} 𝓐, ∀ B ∈ 𝓒 {i} {j} 𝓑, (A ∩ B).Nonempty := by
  -- a moved member of `𝓧` against a member of `𝓨` that stays
  have key : ∀ 𝓧 𝓨 : Finset (Finset ℕ), (∀ X ∈ 𝓧, ∀ Y ∈ 𝓨, (X ∩ Y).Nonempty) →
      ∀ X ∈ 𝓧, j ∈ X → i ∉ X → ∀ Y ∈ 𝓒 {i} {j} 𝓨, Y ∈ 𝓨 →
      (insert i (X.erase j) ∩ Y).Nonempty := by
    intro 𝓧 𝓨 hXY X hX hjX hiX Y hY hY𝓨
    obtain ⟨z, hz⟩ := hXY X hX Y hY𝓨
    rw [mem_inter] at hz
    by_cases hzj : z = j
    · subst hzj
      by_cases hiY : i ∈ Y
      · exact ⟨i, mem_inter.mpr ⟨mem_insert_self _ _, hiY⟩⟩
      · have hY' : insert i (Y.erase z) ∈ 𝓨 := by
          rcases mem_compression.mp hY with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [compress_single hij] at h2
            simp only [hz.2, hiY, not_false_eq_true, and_self, ↓reduceIte] at h2
            exact h2
          · exact absurd hY𝓨 h1
        obtain ⟨w, hw⟩ := hXY X hX _ hY'
        rw [mem_inter, mem_insert, mem_erase] at hw
        rcases hw with ⟨hwX, rfl | ⟨hwz, hwY⟩⟩
        · exact absurd hwX hiX
        · exact ⟨w, mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hwz, hwX⟩), hwY⟩⟩
    · exact ⟨z, mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzj, hz.1⟩), hz.2⟩⟩
  have h' : ∀ B ∈ 𝓑, ∀ A ∈ 𝓐, (B ∩ A).Nonempty := fun B hB A hA => by
    rw [inter_comm]; exact h A hA B hB
  intro A hA B hB
  rcases mem_compression_cases hij hA with hA𝓐 | ⟨A₀, hA₀, hjA, hiA, _, rfl⟩ <;>
    rcases mem_compression_cases hij hB with hB𝓑 | ⟨B₀, hB₀, hjB, hiB, _, rfl⟩
  · exact h A hA𝓐 B hB𝓑
  · rw [inter_comm]; exact key 𝓑 𝓐 h' B₀ hB₀ hjB hiB A hA hA𝓐
  · exact key 𝓐 𝓑 h A₀ hA₀ hjA hiA B hB hB𝓑
  · exact ⟨i, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩

lemma weight_compression_le {i j : ℕ} (hij : i < j) (G : Finset (Finset ℕ)) :
    weight (𝓒 {i} {j} G) ≤ weight G := by
  by_cases h : 𝓒 {i} {j} G = G
  · rw [h]
  · exact (weight_compression_lt hij h).le

/-- **Shift both families.** Two nonempty cross-intersecting `k`-uniform families on `range N` can be
replaced, at the same sizes, by two shifted ones. -/
lemma exists_shifted_cross {N k : ℕ} :
    ∀ 𝓐 𝓑 : Finset (Finset ℕ), Unif N k 𝓐 → Unif N k 𝓑 →
      (∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty) →
      ∃ 𝓐' 𝓑' : Finset (Finset ℕ), Unif N k 𝓐' ∧ Unif N k 𝓑' ∧ #𝓐' = #𝓐 ∧ #𝓑' = #𝓑 ∧
        (∀ A ∈ 𝓐', ∀ B ∈ 𝓑', (A ∩ B).Nonempty) ∧ Shifted 0 𝓐' ∧ Shifted 0 𝓑' := by
  suffices h : ∀ w, ∀ 𝓐 𝓑 : Finset (Finset ℕ), weight 𝓐 + weight 𝓑 = w → Unif N k 𝓐 →
      Unif N k 𝓑 → (∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty) →
      ∃ 𝓐' 𝓑' : Finset (Finset ℕ), Unif N k 𝓐' ∧ Unif N k 𝓑' ∧ #𝓐' = #𝓐 ∧ #𝓑' = #𝓑 ∧
        (∀ A ∈ 𝓐', ∀ B ∈ 𝓑', (A ∩ B).Nonempty) ∧ Shifted 0 𝓐' ∧ Shifted 0 𝓑' from
    fun 𝓐 𝓑 => h _ 𝓐 𝓑 rfl
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro 𝓐 𝓑 hw hUA hUB hcross
  -- a shift that changes one of the two families
  have step : ∀ i j, i < j → j < N → (𝓒 {i} {j} 𝓐 ≠ 𝓐 ∨ 𝓒 {i} {j} 𝓑 ≠ 𝓑) →
      ∃ 𝓐' 𝓑' : Finset (Finset ℕ), Unif N k 𝓐' ∧ Unif N k 𝓑' ∧ #𝓐' = #𝓐 ∧ #𝓑' = #𝓑 ∧
        (∀ A ∈ 𝓐', ∀ B ∈ 𝓑', (A ∩ B).Nonempty) ∧ Shifted 0 𝓐' ∧ Shifted 0 𝓑' := by
    intro i j hij hjN hne
    have hlt : weight (𝓒 {i} {j} 𝓐) + weight (𝓒 {i} {j} 𝓑) < w := by
      have h1 := weight_compression_le hij 𝓐
      have h2 := weight_compression_le hij 𝓑
      rcases hne with h | h
      · have := weight_compression_lt hij h; omega
      · have := weight_compression_lt hij h; omega
    obtain ⟨𝓐', 𝓑', h1, h2, h3, h4, h5, h6, h7⟩ := ih _ hlt _ _ rfl
      (uniform_compression hij (by omega) hUA) (uniform_compression hij (by omega) hUB)
      (cross_compression hij.ne hcross)
    exact ⟨𝓐', 𝓑', h1, h2, h3.trans (card_compression _ _ _),
      h4.trans (card_compression _ _ _), h5, h6, h7⟩
  by_cases hSA : Shifted 0 𝓐
  · by_cases hSB : Shifted 0 𝓑
    · exact ⟨𝓐, 𝓑, hUA, hUB, rfl, rfl, hcross, hSA, hSB⟩
    simp only [Shifted, not_forall] at hSB
    obtain ⟨B, hB, i, j, -, hij, hjB, hiB, hnew⟩ := hSB
    refine step i j hij (mem_range.mp ((hUB B hB).1 hjB)) (Or.inr fun h => ?_)
    exact notMem_compression hij.ne hB hjB hiB hnew (by rw [h]; exact hB)
  simp only [Shifted, not_forall] at hSA
  obtain ⟨A, hA, i, j, -, hij, hjA, hiA, hnew⟩ := hSA
  refine step i j hij (mem_range.mp ((hUA A hA).1 hjA)) (Or.inl fun h => ?_)
  exact notMem_compression hij.ne hA hjA hiA hnew (by rw [h]; exact hA)

/-- **Hilton–Milner for two families on `range N`.** -/
theorem card_add_card_le_range {N k : ℕ} (hk : 1 ≤ k) (hkN : 2 * k ≤ N) {𝓐 𝓑 : Finset (Finset ℕ)}
    (hUA : Unif N k 𝓐) (hUB : Unif N k 𝓑) (hA : 𝓐.Nonempty) (hB : 𝓑.Nonempty)
    (hcross : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, (A ∩ B).Nonempty) :
    #𝓐 + #𝓑 ≤ N.choose k - (N - k).choose k + 1 := by
  obtain ⟨𝓐', 𝓑', h1, h2, h3, h4, h5, h6, h7⟩ := exists_shifted_cross 𝓐 𝓑 hUA hUB hcross
  have hground : Ico 0 (0 + N) = range N := by rw [zero_add, range_eq_Ico]
  rw [← h3, ← h4]
  refine card_add_card_le_of_shifted 0 N k 𝓐' 𝓑' hk hkN (fun A hA => ?_) (fun B hB => ?_)
    (card_pos.mp (h3 ▸ card_pos.mpr hA)) (card_pos.mp (h4 ▸ card_pos.mpr hB)) h5 h6 h7
  · rw [hground]; exact h1 A hA
  · rw [hground]; exact h2 B hB

/-- **Hilton–Milner for cross-intersecting families** (1967). Two nonempty families of `k`-subsets of
`Fin n` (`1 ≤ k`, `2k ≤ n`) such that every member of one meets every member of the other have at
most `C(n, k) - C(n - k, k) + 1` members together. -/
theorem hilton_milner_cross {n k : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized k) (hℬ : (ℬ : Set (Finset (Fin n))).Sized k)
    (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (hA : 𝒜.Nonempty) (hB : ℬ.Nonempty)
    (hcross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B) :
    #𝒜 + #ℬ ≤ n.choose k - (n - k).choose k + 1 := by
  let f : Finset (Fin n) → Finset ℕ := fun A => A.map Fin.valEmbedding
  have hf : Function.Injective f := fun A B h => map_injective Fin.valEmbedding h
  have hmem : ∀ (A : Finset (Fin n)) (x : Fin n), (x : ℕ) ∈ f A ↔ x ∈ A :=
    fun A x => mem_map' Fin.valEmbedding
  have hU : ∀ {𝒳 : Finset (Finset (Fin n))}, (𝒳 : Set (Finset (Fin n))).Sized k →
      Unif n k (𝒳.image f) := by
    intro 𝒳 h𝒳 B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    refine ⟨fun y hy => ?_, by rw [card_map]; exact h𝒳 hA⟩
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    exact mem_range.mpr x.isLt
  rw [← card_image_of_injective 𝒜 hf, ← card_image_of_injective ℬ hf]
  refine card_add_card_le_range hk hkn (hU h𝒜) (hU hℬ) (hA.image f) (hB.image f) (fun A hA B hB => ?_)
  obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hA
  obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB
  obtain ⟨z, hz⟩ := not_disjoint_iff.mp (hcross A₀ hA₀ B₀ hB₀)
  exact ⟨z, mem_inter.mpr ⟨(hmem A₀ z).mpr hz.1, (hmem B₀ z).mpr hz.2⟩⟩

/-- The bound is attained: in `Fin 4` with `k = 2`, `{01}` and the five pairs meeting `{0, 1}` have
`6 = C(4, 2) - C(2, 2) + 1` members together. -/
theorem star_attains :
    let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}}
    let ℬ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}}
    (𝒜 : Set (Finset (Fin 4))).Sized 2 ∧ (ℬ : Set (Finset (Fin 4))).Sized 2 ∧
      (∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B) ∧
      #𝒜 + #ℬ = (4 : ℕ).choose 2 - (4 - 2).choose 2 + 1 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro A hA
    simp only [coe_singleton, Set.mem_singleton_iff] at hA
    subst hA; decide
  · intro A hA
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl <;> decide

end GraphClassics.CrossIntersecting
