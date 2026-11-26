import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin

/-!
# Dilworth's theorem

In a finite partial order in which every antichain has at most `w` elements, the elements can be
split into `w` chains (Dilworth 1950): `Order.exists_chain_partition_of_antichain_card_le`.

## Proof (Galvin 1994)

Strong induction on a finite set `S`. Let `a` be maximal in `S`, `S' = S \ {a}` and `k` the width
of `S'`. By induction `S'` is covered by `k` chains `C_i`, and every `k`-antichain of `S'` meets
every `C_i`. Let `x_i` be the largest element of `C_i` lying in some `k`-antichain of `S'`; the
`x_i` form an antichain.

* If no `x_i ≤ a`, then `{x_i} ∪ {a}` is an antichain of size `k + 1`: add the chain `{a}`.
* If `x_i ≤ a`, then `K = {a} ∪ {z ∈ C_i : z ≤ x_i}` is a chain and `S \ K` has no `k`-antichain
  (it would meet `C_i` below `x_i`). Cover `S \ K` by fewer than `k` chains and add `K`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Dilworth

open Finset

variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- The width of a finite set: the largest size of an antichain inside it. -/
noncomputable def width (S : Finset α) : ℕ := by
  classical
  exact (S.powerset.filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α)).sup card

lemma le_width {S A : Finset α} (hA : A ⊆ S) (hanti : IsAntichain (· ≤ ·) (A : Set α)) :
    #A ≤ width S := by
  classical
  unfold width
  convert le_sup (f := card)
    (s := S.powerset.filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α))
    (mem_filter.mpr ⟨mem_powerset.mpr hA, hanti⟩)

lemma exists_width (S : Finset α) :
    ∃ A ⊆ S, IsAntichain (· ≤ ·) (A : Set α) ∧ #A = width S := by
  classical
  obtain ⟨A, hA, heq⟩ := exists_mem_eq_sup
    (S.powerset.filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α))
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩ card
  obtain ⟨hAS, hanti⟩ := mem_filter.mp hA
  refine ⟨A, mem_powerset.mp hAS, hanti, ?_⟩
  unfold width
  convert heq.symm

lemma width_mono {S T : Finset α} (h : S ⊆ T) : width S ≤ width T := by
  obtain ⟨A, hAS, hanti, hcard⟩ := exists_width S
  exact hcard ▸ le_width (hAS.trans h) hanti

/-- `f` covers `S` by the chains `{x ∈ S | f x = i}`, `i < k`. -/
def Cover (S : Finset α) (k : ℕ) (f : α → ℕ) : Prop :=
  (∀ x ∈ S, f x < k) ∧ ∀ x ∈ S, ∀ y ∈ S, f x = f y → x ≤ y ∨ y ≤ x

/-- An antichain of size `k` meets each of `k` covering chains. -/
lemma meets {S : Finset α} {k : ℕ} {f : α → ℕ} (hf : Cover S k f) {A : Finset α} (hA : A ⊆ S)
    (hanti : IsAntichain (· ≤ ·) (A : Set α)) (hcard : #A = k) {i : ℕ} (hi : i < k) :
    ∃ y ∈ A, f y = i := by
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    by_contra hne
    rcases hf.2 x (hA hx) y (hA hy) hxy with h | h
    · exact hanti hx hy hne h
    · exact hanti hy hx (Ne.symm hne) h
  have himg : A.image f = range k := by
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (hf.1 y (hA hy))
    · rw [card_range, card_image_of_injOn hinj, hcard]
  have : i ∈ A.image f := himg ▸ mem_range.mpr hi
  obtain ⟨y, hy, hyi⟩ := mem_image.mp this
  exact ⟨y, hy, hyi⟩

theorem exists_cover (S : Finset α) : ∃ f : α → ℕ, Cover S (width S) f := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨a, haS, hamax⟩ := S.exists_maximal hS
  set S' := S.erase a with hS'
  obtain ⟨f', hf'⟩ := ih S' (erase_ssubset haS)
  set k := width S' with hk
  have hkS : k ≤ width S := width_mono (erase_subset _ _)
  let Good : α → Prop := fun y => ∃ A ⊆ S', IsAntichain (· ≤ ·) (A : Set α) ∧ #A = k ∧ y ∈ A
  have hx : ∀ i, i < k → ∃ x ∈ S', f' x = i ∧ Good x ∧
      ∀ y ∈ S', f' y = i → Good y → y ≤ x := by
    intro i hi
    obtain ⟨A0, hA0S, hA0, hA0card⟩ := exists_width S'
    let T := S'.filter fun y => f' y = i ∧ Good y
    have hT : T.Nonempty := by
      obtain ⟨y, hyA, hyi⟩ := meets hf' hA0S hA0 hA0card hi
      exact ⟨y, mem_filter.mpr ⟨hA0S hyA, hyi, A0, hA0S, hA0, hA0card, hyA⟩⟩
    obtain ⟨x, hxT, hxmax⟩ := T.exists_maximal hT
    obtain ⟨hxS, hxi, hxg⟩ := mem_filter.mp hxT
    refine ⟨x, hxS, hxi, hxg, fun y hyS hyi hyg => ?_⟩
    have hyT : y ∈ T := mem_filter.mpr ⟨hyS, hyi, hyg⟩
    rcases hf'.2 x hxS y hyS (hxi.trans hyi.symm) with h | h
    · exact hxmax hyT h
    · exact h
  have : Nonempty α := ⟨a⟩
  choose! x hxS hxi hxg hxmax using hx
  -- the `x i` are pairwise incomparable
  have hxanti : ∀ i j, i < k → j < k → i ≠ j → ¬ x i ≤ x j := by
    intro i j hi hj hij hle
    obtain ⟨A, hAS, hA, hAcard, hxjA⟩ := hxg j hj
    obtain ⟨y, hyA, hyi⟩ := meets hf' hAS hA hAcard hi
    have hyx : y ≤ x i := hxmax i hi y (hAS hyA) hyi ⟨A, hAS, hA, hAcard, hyA⟩
    have hne : y ≠ x j := fun h => hij (hyi.symm.trans (h ▸ hxi j hj))
    exact hA hyA hxjA hne (hyx.trans hle)
  by_cases hB : ∃ i, i < k ∧ x i ≤ a
  · obtain ⟨i, hi, hxa⟩ := hB
    set K := insert a (S'.filter fun z => f' z = i ∧ z ≤ x i) with hK
    have hKS : K ⊆ S := insert_subset haS ((filter_subset _ _).trans (erase_subset _ _))
    have hsub : S \ K ⊂ S := sdiff_ssubset hKS (insert_nonempty _ _)
    have hS''S' : S \ K ⊆ S' := fun z hz =>
      mem_erase.mpr ⟨fun h => (mem_sdiff.mp hz).2 (h ▸ mem_insert_self _ _), (mem_sdiff.mp hz).1⟩
    -- `S \ K` has no antichain of size `k`
    have hw : width (S \ K) < k := by
      by_contra! hge
      obtain ⟨B, hBS, hB, hBcard⟩ := exists_width (S \ K)
      obtain ⟨B', hB'B, hB'card⟩ := exists_subset_card_eq (hBcard ▸ hge : k ≤ #B)
      have hB'anti : IsAntichain (· ≤ ·) (B' : Set α) := hB.subset (coe_subset.mpr hB'B)
      have hB'S : B' ⊆ S' := (hB'B.trans hBS).trans hS''S'
      obtain ⟨y, hyB, hyi⟩ := meets hf' hB'S hB'anti hB'card hi
      have hyx : y ≤ x i := hxmax i hi y (hB'S hyB) hyi ⟨B', hB'S, hB'anti, hB'card, hyB⟩
      have hyK : y ∈ K := mem_insert_of_mem (mem_filter.mpr ⟨hB'S hyB, hyi, hyx⟩)
      exact (mem_sdiff.mp (hBS (hB'B hyB))).2 hyK
    obtain ⟨g, hg⟩ := ih (S \ K) hsub
    refine ⟨fun z => if z ∈ K then k - 1 else g z, fun z hz => ?_, fun z hz w hw' hzw => ?_⟩
    · by_cases hzK : z ∈ K
      · simp only [hzK, ite_true]; omega
      · simp only [hzK, ite_false]
        have := hg.1 z (mem_sdiff.mpr ⟨hz, hzK⟩)
        omega
    · -- elements of `K` are `a` or lie in `C_i` below `x i ≤ a`
      have hKchain : ∀ z ∈ K, ∀ w ∈ K, z ≤ w ∨ w ≤ z := by
        intro z hz w hw
        rcases mem_insert.mp hz with rfl | hz <;> rcases mem_insert.mp hw with rfl | hw
        · exact Or.inl le_rfl
        · exact Or.inr ((mem_filter.mp hw).2.2.trans hxa)
        · exact Or.inl ((mem_filter.mp hz).2.2.trans hxa)
        · obtain ⟨hzS, hzi, -⟩ := mem_filter.mp hz
          obtain ⟨hwS, hwi, -⟩ := mem_filter.mp hw
          exact hf'.2 z hzS w hwS (hzi.trans hwi.symm)
      by_cases hzK : z ∈ K <;> by_cases hwK : w ∈ K
      · exact hKchain z hzK w hwK
      · simp only [hzK, hwK, ite_true, ite_false] at hzw
        have := hg.1 w (mem_sdiff.mpr ⟨hw', hwK⟩)
        omega
      · simp only [hzK, hwK, ite_true, ite_false] at hzw
        have := hg.1 z (mem_sdiff.mpr ⟨hz, hzK⟩)
        omega
      · simp only [hzK, hwK, ite_false] at hzw
        exact hg.2 z (mem_sdiff.mpr ⟨hz, hzK⟩) w (mem_sdiff.mpr ⟨hw', hwK⟩) hzw
  · push Not at hB
    -- `{x i} ∪ {a}` is an antichain of size `k + 1`
    have hxinj : Set.InjOn x (range k : Set ℕ) := by
      intro i hi j hj hij
      rw [coe_range, Set.mem_Iio] at hi hj
      rw [← hxi i hi, ← hxi j hj, hij]
    have hanotin : a ∉ (range k).image x := by
      intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact hB i (mem_range.mp hi) le_rfl
    set X := insert a ((range k).image x)
    have hXS : X ⊆ S := by
      refine insert_subset haS fun z hz => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      exact erase_subset _ _ (hxS i (mem_range.mp hi))
    have hXanti : IsAntichain (· ≤ ·) (X : Set α) := by
      intro z hz w hw hne hle
      simp only [X, coe_insert, coe_image, coe_range, Set.mem_insert_iff, Set.mem_image,
        Set.mem_Iio] at hz hw
      rcases hz with rfl | ⟨i, hi, rfl⟩ <;> rcases hw with rfl | ⟨j, hj, rfl⟩
      · exact hne rfl
      · -- `a ≤ x j` with `a` maximal in `S`
        have := hamax (erase_subset _ _ (hxS j hj)) hle
        exact hne (le_antisymm hle this)
      · exact hB i hi hle
      · exact hxanti i j hi hj (fun h => hne (h ▸ rfl)) hle
    have hXcard : #X = k + 1 := by
      rw [card_insert_of_notMem hanotin, card_image_of_injOn hxinj, card_range]
    have hwS : k + 1 ≤ width S := hXcard ▸ le_width hXS hXanti
    refine ⟨fun z => if z = a then k else f' z, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
    · by_cases hza : z = a
      · simp only [hza, ite_true]; omega
      · simp only [hza, ite_false]
        have := hf'.1 z (mem_erase.mpr ⟨hza, hz⟩)
        omega
    · by_cases hza : z = a <;> by_cases hwa : w = a
      · exact Or.inl (hza ▸ hwa ▸ le_rfl)
      · simp only [hza, hwa, ite_true, ite_false] at hzw
        have := hf'.1 w (mem_erase.mpr ⟨hwa, hw⟩)
        omega
      · simp only [hza, hwa, ite_true, ite_false] at hzw
        have := hf'.1 z (mem_erase.mpr ⟨hza, hz⟩)
        omega
      · simp only [hza, hwa, ite_false] at hzw
        exact hf'.2 z (mem_erase.mpr ⟨hza, hz⟩) w (mem_erase.mpr ⟨hwa, hw⟩) hzw

end GraphClassics.Dilworth

open GraphClassics.Dilworth Finset in
/-- **Dilworth's theorem**: a finite partial order whose antichains have at most `w` elements is
the union of `w` chains (the level sets of `f`). -/
theorem Order.exists_chain_partition_of_antichain_card_le {α : Type*} [Fintype α]
    [PartialOrder α] {w : ℕ}
    (ha : ∀ s : Finset α, IsAntichain (· ≤ ·) (s : Set α) → s.card ≤ w) :
    ∃ f : α → Fin w, ∀ i, IsChain (· ≤ ·) {x | f x = i} := by
  classical
  obtain ⟨f, hf⟩ := exists_cover (univ : Finset α)
  have hw : width (univ : Finset α) ≤ w := by
    obtain ⟨A, -, hA, hcard⟩ := exists_width (univ : Finset α)
    exact hcard ▸ ha A hA
  refine ⟨fun x => ⟨f x, (hf.1 x (mem_univ _)).trans_le hw⟩, fun i x hx y hy _ => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  exact hf.2 x (mem_univ _) y (mem_univ _) (congrArg Fin.val (hx.trans hy.symm))
