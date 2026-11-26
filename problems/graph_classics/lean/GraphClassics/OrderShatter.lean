import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Max

/-!
# Order-shattering: a family order-shatters exactly as many sets as it has members

Mathlib's `Combinatorics/SetFamily/Shatter.lean` lists "Order-shattering" under TODO. On the ordered
ground set `ℕ`, a family `𝒜` *order-shatters* `∅` when it is nonempty, and a nonempty `S` with
largest element `s` when for some set `T` of elements above `s` the two families

  `{A ∩ [0, s) : A ∈ 𝒜, s ∉ A, A ∩ (s, ∞) = T}`,  `{A ∩ [0, s) : A ∈ 𝒜, s ∈ A, A ∩ (s, ∞) = T}`

both order-shatter `S \ {s}` (Anstee, Rónyai and Sali, *Shattering news*, 2002; the definition is
taken as recalled, not checked against the paper).

* `card_orderShattered`: if every member of `𝒜` lies in `{0, …, n − 1}`, exactly `#𝒜` subsets of
  `{0, …, n − 1}` are order-shattered by `𝒜`;
* `OrderShatters.shatters`: order-shattered sets are shattered (in Mathlib's sense), so this sharpens
  Pajor's theorem `Finset.card_le_card_shatterer`.

## Proof

Split `𝒜` by the top element `n`: `𝒜₀` the members without `n`, `𝒜₁` those with `n` removed. A set
without `n` is order-shattered by `𝒜` iff by `𝒜₀` or by `𝒜₁` (the trace `T` contains `n` or not),
and `S ∪ {n}` iff `S` is order-shattered by both; so the count is `|O₀ ∪ O₁| + |O₀ ∩ O₁| = |O₀| + |O₁|`.
-/

open Finset

namespace GraphClassics.OrderShatter

/-- The two families of the definition: the members `A` of `𝒜` with `s ∈ A ↔ b` and trace `T`
above `s`, cut down to `[0, s)`. -/
def fam (𝒜 : Finset (Finset ℕ)) (s : ℕ) (T : Finset ℕ) (b : Bool) : Finset (Finset ℕ) :=
  (𝒜.filter fun A => (s ∈ A ↔ b = true) ∧ A.filter (s < ·) = T).image fun A => A.filter (· < s)

/-- Order-shattering, by recursion on a size bound. -/
def OSAux : ℕ → Finset (Finset ℕ) → Finset ℕ → Prop
  | 0, 𝒜, _ => 𝒜.Nonempty
  | k + 1, 𝒜, S =>
    if h : S.Nonempty then
      ∃ T : Finset ℕ, (∀ x ∈ T, S.max' h < x) ∧ OSAux k (fam 𝒜 (S.max' h) T false) (S.erase (S.max' h)) ∧
        OSAux k (fam 𝒜 (S.max' h) T true) (S.erase (S.max' h))
    else 𝒜.Nonempty

/-- `𝒜` order-shatters `S`. -/
def OrderShatters (𝒜 : Finset (Finset ℕ)) (S : Finset ℕ) : Prop := OSAux #S 𝒜 S

theorem orderShatters_empty {𝒜 : Finset (Finset ℕ)} : OrderShatters 𝒜 ∅ ↔ 𝒜.Nonempty := by
  simp [OrderShatters, OSAux]

theorem orderShatters_of_nonempty {𝒜 : Finset (Finset ℕ)} {S : Finset ℕ} (h : S.Nonempty) :
    OrderShatters 𝒜 S ↔ ∃ T : Finset ℕ, (∀ x ∈ T, S.max' h < x) ∧
      OrderShatters (fam 𝒜 (S.max' h) T false) (S.erase (S.max' h)) ∧
      OrderShatters (fam 𝒜 (S.max' h) T true) (S.erase (S.max' h)) := by
  obtain ⟨k, hk⟩ : ∃ k, #S = k + 1 := ⟨#S - 1, by have := h.card_pos; omega⟩
  have hk' : #(S.erase (S.max' h)) = k := by rw [card_erase_of_mem (max'_mem S h), hk]; rfl
  unfold OrderShatters
  rw [hk, hk']
  simp only [OSAux, h, dite_true]

/-- The empty family order-shatters nothing. -/
theorem not_orderShatters_empty_family : ∀ S : Finset ℕ, ¬ OrderShatters ∅ S := by
  intro S
  induction h : #S generalizing S with
  | zero =>
    rw [card_eq_zero.mp h, orderShatters_empty]
    exact not_nonempty_empty
  | succ k ih =>
    have hS : S.Nonempty := card_pos.mp (by omega)
    rw [orderShatters_of_nonempty hS]
    rintro ⟨T, -, h0, -⟩
    have : fam ∅ (S.max' hS) T false = ∅ := by simp [fam]
    rw [this] at h0
    exact ih _ (by rw [card_erase_of_mem (max'_mem S hS), h]; rfl) h0

/-- **Order-shattered sets are shattered.** -/
theorem OrderShatters.shatters : ∀ {𝒜 : Finset (Finset ℕ)} {S : Finset ℕ},
    OrderShatters 𝒜 S → 𝒜.Shatters S := by
  intro 𝒜 S
  induction h : #S generalizing 𝒜 S with
  | zero =>
    rw [card_eq_zero.mp h, orderShatters_empty]
    rintro ⟨A, hA⟩ t ht
    exact ⟨A, hA, by rw [subset_empty.mp ht, empty_inter]⟩
  | succ k ih =>
    have hS : S.Nonempty := card_pos.mp (by omega)
    set s := S.max' hS with hs
    rw [orderShatters_of_nonempty hS]
    rintro ⟨T, -, h0, h1⟩
    have hcard : #(S.erase s) = k := by rw [card_erase_of_mem (max'_mem S hS), h]; rfl
    intro t ht
    have ht' : t.erase s ⊆ S.erase s := erase_subset_erase s ht
    have key : ∀ A : Finset ℕ, (s ∈ A ↔ s ∈ t) → S.erase s ∩ A.filter (· < s) = t.erase s →
        S ∩ A = t := by
      intro A hsA hA
      ext x
      simp only [mem_inter]
      constructor
      · rintro ⟨hxS, hxA⟩
        by_cases hxs : x = s
        · subst hxs
          exact hsA.mp hxA
        · have hlt : x < s := lt_of_le_of_ne (le_max' S x hxS) hxs
          have : x ∈ S.erase s ∩ A.filter (· < s) :=
            mem_inter.mpr ⟨mem_erase.mpr ⟨hxs, hxS⟩, mem_filter.mpr ⟨hxA, hlt⟩⟩
          rw [hA] at this
          exact mem_of_mem_erase this
      · intro hxt
        refine ⟨ht hxt, ?_⟩
        by_cases hxs : x = s
        · subst hxs
          exact hsA.mpr hxt
        · have : x ∈ t.erase s := mem_erase.mpr ⟨hxs, hxt⟩
          rw [← hA] at this
          exact (mem_filter.mp (mem_inter.mp this).2).1
    by_cases hst : s ∈ t
    · obtain ⟨u, hu, hut⟩ := ih hcard h1 ht'
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hu
      rw [mem_filter] at hA
      exact ⟨A, hA.1, key A (iff_of_true (hA.2.1.mpr rfl) hst) hut⟩
    · obtain ⟨u, hu, hut⟩ := ih hcard h0 ht'
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hu
      rw [mem_filter] at hA
      exact ⟨A, hA.1, key A (iff_of_false (fun h => Bool.false_ne_true (hA.2.1.mp h)) hst) hut⟩

/-- The members without `n`. -/
def lo (𝒜 : Finset (Finset ℕ)) (n : ℕ) : Finset (Finset ℕ) := 𝒜.filter fun A => n ∉ A

/-- The members with `n`, with `n` removed. -/
def hi (𝒜 : Finset (Finset ℕ)) (n : ℕ) : Finset (Finset ℕ) :=
  (𝒜.filter fun A => n ∈ A).image fun A => A.erase n

theorem fam_lo {𝒜 : Finset (Finset ℕ)} {n s : ℕ} (hsn : s < n) {T : Finset ℕ} (hT : n ∉ T)
    (b : Bool) : fam 𝒜 s T b = fam (lo 𝒜 n) s T b := by
  unfold fam lo
  congr 1
  ext A
  simp only [mem_filter]
  constructor
  · rintro ⟨hA, hb, hAT⟩
    refine ⟨⟨hA, fun hn => hT ?_⟩, hb, hAT⟩
    rw [← hAT]
    exact mem_filter.mpr ⟨hn, hsn⟩
  · rintro ⟨⟨hA, -⟩, hb, hAT⟩
    exact ⟨hA, hb, hAT⟩

theorem fam_hi {𝒜 : Finset (Finset ℕ)} {n s : ℕ} (hsn : s < n) {T : Finset ℕ} (hT : n ∉ T)
    (b : Bool) : fam 𝒜 s (insert n T) b = fam (hi 𝒜 n) s T b := by
  have hsn' : s ≠ n := hsn.ne
  ext u
  simp only [fam, hi, mem_image, mem_filter]
  constructor
  · rintro ⟨A, ⟨hA, hb, hAT⟩, rfl⟩
    have hnA : n ∈ A := by
      have : n ∈ A.filter (s < ·) := by rw [hAT]; exact mem_insert_self n T
      exact (mem_filter.mp this).1
    refine ⟨A.erase n, ⟨⟨A, ⟨hA, hnA⟩, rfl⟩, ?_, ?_⟩, ?_⟩
    · rw [mem_erase]
      simp only [hsn', ne_eq, not_false_eq_true, true_and]
      exact hb
    · rw [filter_erase, hAT, erase_insert hT]
    · rw [filter_erase]
      exact erase_eq_of_notMem fun h => (lt_asymm hsn) (mem_filter.mp h).2
  · rintro ⟨B, ⟨⟨A, ⟨hA, hnA⟩, rfl⟩, hb, hBT⟩, rfl⟩
    refine ⟨A, ⟨hA, ?_, ?_⟩, ?_⟩
    · rw [mem_erase] at hb
      simp only [hsn', ne_eq, not_false_eq_true, true_and] at hb
      exact hb
    · rw [filter_erase] at hBT
      rw [← hBT, insert_erase (mem_filter.mpr ⟨hnA, hsn⟩)]
    · rw [filter_erase]
      exact (erase_eq_of_notMem (s := A.filter (· < s)) (a := n)
        fun h => (lt_asymm hsn) (mem_filter.mp h).2).symm

theorem fam_lo_eq_empty {𝒜 : Finset (Finset ℕ)} {n s : ℕ} {T : Finset ℕ} (hT : n ∈ T) (b : Bool) :
    fam (lo 𝒜 n) s T b = ∅ := by
  rw [fam, image_eq_empty, filter_eq_empty_iff]
  rintro A hA ⟨-, hAT⟩
  rw [lo, mem_filter] at hA
  rw [← hAT] at hT
  exact hA.2 (mem_filter.mp hT).1

theorem fam_hi_eq_empty {𝒜 : Finset (Finset ℕ)} {n s : ℕ} {T : Finset ℕ} (hT : n ∈ T) (b : Bool) :
    fam (hi 𝒜 n) s T b = ∅ := by
  rw [fam, image_eq_empty, filter_eq_empty_iff]
  rintro B hB ⟨-, hBT⟩
  obtain ⟨A, -, rfl⟩ := mem_image.mp hB
  rw [← hBT] at hT
  exact notMem_erase n A (mem_filter.mp hT).1

/-- Sets without the top element `n`. -/
theorem orderShatters_split {𝒜 : Finset (Finset ℕ)} {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) :
    OrderShatters 𝒜 S ↔ OrderShatters (lo 𝒜 n) S ∨ OrderShatters (hi 𝒜 n) S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [orderShatters_empty]
    constructor
    · rintro ⟨A, hA⟩
      by_cases hn : n ∈ A
      · exact Or.inr ⟨A.erase n, mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, hn⟩, rfl⟩⟩
      · exact Or.inl ⟨A, mem_filter.mpr ⟨hA, hn⟩⟩
    · rintro (⟨A, hA⟩ | ⟨B, hB⟩)
      · exact ⟨A, (mem_filter.mp hA).1⟩
      · obtain ⟨A, hA, -⟩ := mem_image.mp hB
        exact ⟨A, (mem_filter.mp hA).1⟩
  · have hsn : S.max' hne < n := mem_range.mp (hS (max'_mem S hne))
    simp only [orderShatters_of_nonempty hne]
    constructor
    · rintro ⟨T, hT, h0, h1⟩
      by_cases hnT : n ∈ T
      · right
        have hT' : n ∉ T.erase n := notMem_erase n T
        refine ⟨T.erase n, fun x hx => hT x (mem_of_mem_erase hx), ?_, ?_⟩
        · rwa [← fam_hi hsn hT', insert_erase hnT]
        · rwa [← fam_hi hsn hT', insert_erase hnT]
      · left
        exact ⟨T, hT, by rwa [← fam_lo hsn hnT], by rwa [← fam_lo hsn hnT]⟩
    · rintro (⟨T, hT, h0, h1⟩ | ⟨T, hT, h0, h1⟩)
      · by_cases hnT : n ∈ T
        · rw [fam_lo_eq_empty hnT] at h0
          exact absurd h0 (not_orderShatters_empty_family _)
        · exact ⟨T, hT, by rwa [fam_lo hsn hnT], by rwa [fam_lo hsn hnT]⟩
      · by_cases hnT : n ∈ T
        · rw [fam_hi_eq_empty hnT] at h0
          exact absurd h0 (not_orderShatters_empty_family _)
        · refine ⟨insert n T, fun x hx => ?_, by rwa [fam_hi hsn hnT], by rwa [fam_hi hsn hnT]⟩
          rcases mem_insert.mp hx with rfl | hx
          · exact hsn
          · exact hT x hx

/-- Sets with the top element `n`. -/
theorem orderShatters_insert_top {𝒜 : Finset (Finset ℕ)} {n : ℕ}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ range (n + 1)) {S : Finset ℕ} (hS : S ⊆ range n) :
    OrderShatters 𝒜 (insert n S) ↔ OrderShatters (lo 𝒜 n) S ∧ OrderShatters (hi 𝒜 n) S := by
  have hne : (insert n S).Nonempty := insert_nonempty n S
  have hnS : n ∉ S := fun h => (lt_irrefl n) (mem_range.mp (hS h))
  have hmax : (insert n S).max' hne = n := by
    refine le_antisymm (max'_le _ _ _ fun y hy => ?_) (le_max' _ _ (mem_insert_self n S))
    rcases mem_insert.mp hy with rfl | hy
    · exact le_rfl
    · exact (mem_range.mp (hS hy)).le
  have htop : ∀ A ∈ 𝒜, A.filter (n < ·) = ∅ := fun A hA => filter_eq_empty_iff.mpr fun x hx =>
    not_lt.mpr (Nat.lt_succ_iff.mp (mem_range.mp (h𝒜 A hA hx)))
  have h0 : fam 𝒜 n ∅ false = lo 𝒜 n := by
    ext u
    simp only [fam, lo, mem_image, mem_filter]
    constructor
    · rintro ⟨A, ⟨hA, hb, -⟩, rfl⟩
      have hnA : n ∉ A := fun h => Bool.false_ne_true (hb.mp h)
      have : A.filter (· < n) = A := filter_true_of_mem fun x hx =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp (h𝒜 A hA hx))) (fun h => hnA (h ▸ hx))
      rw [this]
      exact ⟨hA, hnA⟩
    · rintro ⟨hu, hnu⟩
      refine ⟨u, ⟨hu, ⟨fun h => absurd h hnu, fun h => absurd h Bool.false_ne_true⟩, htop u hu⟩, ?_⟩
      exact filter_true_of_mem fun x hx =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp (h𝒜 u hu hx))) (fun h => hnu (h ▸ hx))
  have h1 : fam 𝒜 n ∅ true = hi 𝒜 n := by
    have hcut : ∀ A ∈ 𝒜, A.filter (· < n) = A.erase n := fun A hA => by
      ext x
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hx, hxn⟩
        exact ⟨hxn.ne, hx⟩
      · rintro ⟨hxn, hx⟩
        exact ⟨hx, lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp (h𝒜 A hA hx))) hxn⟩
    ext u
    simp only [fam, hi, mem_image, mem_filter]
    constructor
    · rintro ⟨A, ⟨hA, hb, -⟩, rfl⟩
      exact ⟨A, ⟨hA, hb.mpr trivial⟩, (hcut A hA).symm⟩
    · rintro ⟨A, ⟨hA, hnA⟩, rfl⟩
      exact ⟨A, ⟨hA, iff_of_true hnA trivial, htop A hA⟩, hcut A hA⟩
  have hempty : ∀ T : Finset ℕ, T.Nonempty → ∀ b, fam 𝒜 n T b = ∅ := by
    rintro T ⟨x, hx⟩ b
    rw [fam, image_eq_empty, filter_eq_empty_iff]
    rintro A hA ⟨-, hAT⟩
    rw [htop A hA] at hAT
    rw [← hAT] at hx
    exact notMem_empty x hx
  rw [orderShatters_of_nonempty hne, hmax, erase_insert hnS]
  constructor
  · rintro ⟨T, -, hT0, hT1⟩
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [h0] at hT0
      rw [h1] at hT1
      exact ⟨hT0, hT1⟩
    · rw [hempty T hT] at hT0
      exact absurd hT0 (not_orderShatters_empty_family _)
  · rintro ⟨hA0, hA1⟩
    exact ⟨∅, fun x hx => absurd hx (notMem_empty x), by rwa [h0], by rwa [h1]⟩

open Classical in
/-- The subsets of `{0, …, n − 1}` order-shattered by `𝒜`. -/
noncomputable def orderShattered (n : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (range n).powerset.filter (OrderShatters 𝒜)

theorem mem_orderShattered {n : ℕ} {𝒜 : Finset (Finset ℕ)} {S : Finset ℕ} :
    S ∈ orderShattered n 𝒜 ↔ S ⊆ range n ∧ OrderShatters 𝒜 S := by
  classical
  simp [orderShattered]

/-- **Anstee–Rónyai–Sali**: a family of subsets of `{0, …, n − 1}` order-shatters exactly as many
subsets of `{0, …, n − 1}` as it has members. -/
theorem card_orderShattered : ∀ (n : ℕ) (𝒜 : Finset (Finset ℕ)), (∀ A ∈ 𝒜, A ⊆ range n) →
    #(orderShattered n 𝒜) = #𝒜 := by
  intro n
  induction n with
  | zero =>
    intro 𝒜 h𝒜
    have hsub : 𝒜 ⊆ {∅} := fun A hA => by
      rw [mem_singleton]
      exact subset_empty.mp (range_zero ▸ h𝒜 A hA)
    have hO : orderShattered 0 𝒜 = if 𝒜.Nonempty then {∅} else ∅ := by
      ext S
      rw [mem_orderShattered, range_zero, subset_empty]
      split_ifs with h
      · rw [mem_singleton]
        constructor
        · exact fun h' => h'.1
        · rintro rfl
          exact ⟨rfl, orderShatters_empty.mpr h⟩
      · rw [eq_false (notMem_empty S), iff_false]
        rintro ⟨rfl, h'⟩
        exact h (orderShatters_empty.mp h')
    rw [hO]
    split_ifs with h
    · rw [card_singleton, (subset_singleton_iff.mp hsub).resolve_left h.ne_empty, card_singleton]
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
  | succ n ih =>
    intro 𝒜 h𝒜
    have h0 : ∀ A ∈ lo 𝒜 n, A ⊆ range n := fun A hA x hx => by
      rw [lo, mem_filter] at hA
      have := mem_range.mp (h𝒜 A hA.1 hx)
      exact mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp this) fun h => hA.2 (h ▸ hx))
    have h1 : ∀ A ∈ hi 𝒜 n, A ⊆ range n := fun A hA x hx => by
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      have := mem_range.mp (h𝒜 B (mem_filter.mp hB).1 (mem_of_mem_erase hx))
      exact mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp this) (ne_of_mem_erase hx))
    have hcard : #𝒜 = #(lo 𝒜 n) + #(hi 𝒜 n) := by
      rw [hi, card_image_of_injOn, lo, add_comm]
      · exact (card_filter_add_card_filter_not (fun A => n ∈ A)).symm
      · intro A hA B hB hAB
        simp only [coe_filter, Set.mem_ofPred_eq] at hA hB
        rw [← insert_erase hA.2, ← insert_erase hB.2]
        exact congrArg (insert n) hAB
    set O0 := orderShattered n (lo 𝒜 n)
    set O1 := orderShattered n (hi 𝒜 n)
    have hsplit : ∀ S, S ⊆ range (n + 1) → n ∉ S → S ⊆ range n := fun S hS hnS x hx =>
      mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp (hS hx)))
        fun h => hnS (h ▸ hx))
    have hlow : (orderShattered (n + 1) 𝒜).filter (fun S => n ∉ S) = O0 ∪ O1 := by
      ext S
      simp only [mem_filter, mem_union, mem_orderShattered, O0, O1]
      constructor
      · rintro ⟨⟨hS, hOS⟩, hnS⟩
        rcases (orderShatters_split (hsplit S hS hnS)).mp hOS with h | h
        · exact Or.inl ⟨hsplit S hS hnS, h⟩
        · exact Or.inr ⟨hsplit S hS hnS, h⟩
      · rintro (⟨hS, h⟩ | ⟨hS, h⟩)
        · refine ⟨⟨hS.trans (range_subset_range.mpr n.le_succ), (orderShatters_split hS).mpr
            (Or.inl h)⟩, fun hn => lt_irrefl n (mem_range.mp (hS hn))⟩
        · refine ⟨⟨hS.trans (range_subset_range.mpr n.le_succ), (orderShatters_split hS).mpr
            (Or.inr h)⟩, fun hn => lt_irrefl n (mem_range.mp (hS hn))⟩
    have hhigh : (orderShattered (n + 1) 𝒜).filter (fun S => n ∈ S) = (O0 ∩ O1).image (insert n) := by
      ext S
      simp only [mem_filter, mem_image, mem_inter, mem_orderShattered, O0, O1]
      constructor
      · rintro ⟨⟨hS, hOS⟩, hnS⟩
        have hS' : S.erase n ⊆ range n := hsplit _ ((erase_subset n S).trans hS) (notMem_erase n S)
        rw [← insert_erase hnS, orderShatters_insert_top h𝒜 hS'] at hOS
        exact ⟨S.erase n, ⟨⟨hS', hOS.1⟩, hS', hOS.2⟩, insert_erase hnS⟩
      · rintro ⟨T, ⟨⟨hT, h0T⟩, -, h1T⟩, rfl⟩
        refine ⟨⟨fun x hx => ?_, (orderShatters_insert_top h𝒜 hT).mpr ⟨h0T, h1T⟩⟩,
          mem_insert_self n T⟩
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_range.mpr (Nat.lt_succ_self _)
        · exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (hT hx)))
    have hinj : Set.InjOn (insert n) ((O0 ∩ O1 : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
      intro A hA B hB hAB
      have hnA : n ∉ A := fun h => lt_irrefl n (mem_range.mp
        ((mem_orderShattered.mp (mem_inter.mp hA).1).1 h))
      have hnB : n ∉ B := fun h => lt_irrefl n (mem_range.mp
        ((mem_orderShattered.mp (mem_inter.mp hB).1).1 h))
      rw [← erase_insert hnA, ← erase_insert hnB]
      exact congrArg (fun X => X.erase n) hAB
    rw [← card_filter_add_card_filter_not (s := orderShattered (n + 1) 𝒜) (fun S => n ∈ S),
      hhigh, hlow, card_image_of_injOn hinj, add_comm, card_union_add_card_inter,
      ih _ h0, ih _ h1, hcard]

/-- Order-shattered sets are shattered, so `card_orderShattered` sharpens Pajor's theorem. -/
theorem orderShattered_subset_shatterer (n : ℕ) (𝒜 : Finset (Finset ℕ)) :
    orderShattered n 𝒜 ⊆ 𝒜.shatterer := fun _ hS =>
  mem_shatterer.mpr (mem_orderShattered.mp hS).2.shatters

/-- Example: the four subsets of `{0, 1}` order-shatter all four of them. -/
theorem cube_example :
    orderShattered 2 (range 2).powerset = (range 2).powerset := by
  refine (eq_of_subset_of_card_le (fun S hS => mem_powerset.mpr (mem_orderShattered.mp hS).1) ?_)
  rw [card_orderShattered 2 _ fun A hA => mem_powerset.mp hA]

/-- Control: `{{0}, {1}}` shatters three sets (`∅`, `{0}`, `{1}`) but order-shatters only two, so
order-shattering is strictly stronger than shattering here. -/
theorem pair_control :
    #(orderShattered 2 {{0}, {1}}) = 2 ∧ #(({{0}, {1}} : Finset (Finset ℕ)).shatterer) = 3 := by
  refine ⟨?_, by decide⟩
  rw [card_orderShattered 2 _ (by decide)]
  decide

end GraphClassics.OrderShatter
