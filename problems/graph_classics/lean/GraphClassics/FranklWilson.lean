import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# The non-uniform Ray-Chaudhuri–Wilson (Frankl–Wilson) theorem

If every two distinct members of a family `F` of subsets of an `n`-set meet in a number of points
lying in a set `L` of `s` integers, then `|F| ≤ C(n, 0) + C(n, 1) + ⋯ + C(n, s)` (Frankl and Wilson
1981; the uniform version is Ray-Chaudhuri and Wilson 1975): `card_le_sum_choose_of_card_inter_mem`.

## Proof

The polynomial method. For `A ∈ F` let `f_A(X) = ∏_{l ∈ L, l < |A|} (|A ∩ X| - l)`, a function on
subsets `X`. Then `f_A(A) ≠ 0` and `f_A(B) = 0` whenever `B ≠ A`, `|B| ≤ |A|`, so the `f_A` are
linearly independent (look at a nonzero coefficient on a smallest set). Since `|A ∩ X|` is a sum of
the indicators `[i ∈ X]` and `[S ⊆ X] [i ∈ X] = [S ∪ {i} ⊆ X]`, each `f_A` lies in the span of the
functions `X ↦ [S ⊆ X]` with `|S| ≤ s`, of which there are `∑_{i ≤ s} C(n, i)`.
-/

open Finset

namespace GraphClassics.FranklWilson

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The function `X ↦ [S ⊆ X]`. -/
def χ (S : Finset α) : Finset α → ℚ := fun X => if S ⊆ X then 1 else 0

/-- The span of the `χ S` with `|S| ≤ k`. -/
def W (k : ℕ) : Submodule ℚ (Finset α → ℚ) :=
  Submodule.span ℚ (χ '' {S | #S ≤ k})

omit [Fintype α] in
lemma W_mono {k k' : ℕ} (h : k ≤ k') : (W k : Submodule ℚ (Finset α → ℚ)) ≤ W k' :=
  Submodule.span_mono (Set.image_mono fun _ (hS : #_ ≤ k) => hS.trans h)

omit [Fintype α] in
lemma χ_mem_W {S : Finset α} {k : ℕ} (h : #S ≤ k) : χ S ∈ W k :=
  Submodule.subset_span ⟨S, h, rfl⟩

omit [Fintype α] in
/-- Multiplying by `|A ∩ X| - l` raises the degree by one. -/
lemma mul_mem_W (A : Finset α) (l : ℚ) {k : ℕ} {f : Finset α → ℚ} (hf : f ∈ W k) :
    (fun X => f X * ((#(A ∩ X) : ℚ) - l)) ∈ W (k + 1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hS : #S ≤ k := hS
    have : (fun X => χ S X * ((#(A ∩ X) : ℚ) - l)) =
        (∑ i ∈ A, χ (insert i S)) - l • χ S := by
      funext X
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, χ]
      have hcard : (#(A ∩ X) : ℚ) = ∑ i ∈ A, if i ∈ X then 1 else 0 := by
        rw [sum_boole, filter_mem_eq_inter]
      rw [hcard, mul_sub, mul_sum]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        by_cases hSX : S ⊆ X <;> by_cases hiX : i ∈ X <;> simp [hSX, hiX, insert_subset_iff]
      · ring
    rw [this]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => χ_mem_W ?_)
      (Submodule.smul_mem _ _ (W_mono (Nat.le_succ k) (χ_mem_W hS)))
    exact (card_insert_le _ _).trans (by omega)
  | zero =>
    convert Submodule.zero_mem (W (k + 1) : Submodule ℚ (Finset α → ℚ)) using 1
    funext X
    simp
  | add f g _ _ hf hg =>
    have := Submodule.add_mem _ hf hg
    convert this using 1
    funext X
    simp only [Pi.add_apply]
    ring
  | smul a f _ hf =>
    have := Submodule.smul_mem _ a hf
    convert this using 1
    funext X
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

omit [Fintype α] in
/-- The product over any `T` of factors `|A ∩ X| - l` has degree at most `|T|`. -/
lemma prod_mem_W (A : Finset α) (T : Finset ℕ) :
    (fun X => ∏ l ∈ T, ((#(A ∩ X) : ℚ) - l)) ∈ W #T := by
  induction T using Finset.induction_on with
  | empty =>
    have : (fun X : Finset α => ∏ l ∈ (∅ : Finset ℕ), ((#(A ∩ X) : ℚ) - l)) = χ ∅ := by
      funext X; simp [χ]
    rw [this]
    exact χ_mem_W (by simp)
  | insert l T hl ih =>
    rw [card_insert_of_notMem hl]
    have := mul_mem_W A (l : ℚ) ih
    convert this using 1
    funext X
    rw [prod_insert hl, mul_comm]

omit [DecidableEq α] in
lemma card_filter_card_le (s : ℕ) :
    #((univ : Finset (Finset α)).filter fun S => #S ≤ s) =
      ∑ i ∈ range (s + 1), (Fintype.card α).choose i := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (s + 1)) fun S hS =>
    mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hS).2)]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h ▸ Nat.lt_succ_iff.1 (mem_range.1 hi), h⟩

end GraphClassics.FranklWilson

open GraphClassics.FranklWilson in
/-- **Frankl–Wilson (non-uniform Ray-Chaudhuri–Wilson)**: if distinct members of `F` meet in a number
of points from `L`, then `|F| ≤ ∑_{i ≤ |L|} C(n, i)`. -/
theorem card_le_sum_choose_of_card_inter_mem {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (L : Finset ℕ)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    #F ≤ ∑ i ∈ range (#L + 1), (Fintype.card α).choose i := by
  let f : Finset α → Finset α → ℚ := fun A X =>
    ∏ l ∈ L.filter (· < #A), ((#(A ∩ X) : ℚ) - l)
  -- `f A A ≠ 0`
  have hdiag : ∀ A, f A A ≠ 0 := by
    intro A
    refine prod_ne_zero_iff.2 fun l hl => ?_
    have hl' := (mem_filter.1 hl).2
    rw [inter_self]
    exact sub_ne_zero.2 fun h => by
      have : #A = l := by exact_mod_cast h
      omega
  -- `f B A = 0` for `A ≠ B`, `|A| ≤ |B|`
  have hoff : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #A ≤ #B → f B A = 0 := by
    intro A hA B hB hAB hle
    have hm := hF B hB A hA (Ne.symm hAB)
    have hlt : #(B ∩ A) < #B := by
      refine lt_of_le_of_ne (card_le_card inter_subset_left) fun h => hAB ?_
      have hBA : B ⊆ A := fun x hx =>
        (mem_inter.1 ((eq_of_subset_of_card_le inter_subset_left h.ge) ▸ hx)).2
      exact (eq_of_subset_of_card_le hBA hle).symm
    exact prod_eq_zero (mem_filter.2 ⟨hm, hlt⟩) (sub_self _)
  -- linear independence
  have hli : LinearIndependent ℚ (fun A : F => f A.1) := by
    rw [linearIndependent_iff']
    intro s g hg
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0s, hgi0⟩ := hne
    obtain ⟨A, hAmem, hAmin⟩ := exists_min_image (s.filter fun i => g i ≠ 0) (fun i => #i.1)
      ⟨i0, mem_filter.2 ⟨hi0s, hgi0⟩⟩
    obtain ⟨hAs, hgA⟩ := mem_filter.1 hAmem
    have hev := congrFun hg A.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [← add_sum_erase s _ hAs, sum_eq_zero fun B hB => ?_, add_zero] at hev
    · exact mul_ne_zero hgA (hdiag A.1) hev
    · by_cases hgB : g B = 0
      · rw [hgB, zero_mul]
      · have hBA : B ≠ A := ne_of_mem_erase hB
        have hle := hAmin B (mem_filter.2 ⟨mem_of_mem_erase hB, hgB⟩)
        rw [hoff A.1 A.2 B.1 B.2 (fun h => hBA (Subtype.ext h).symm) hle, mul_zero]
  -- the span
  let w : Finset (Finset α → ℚ) := ((univ : Finset (Finset α)).filter fun S => #S ≤ #L).image χ
  have hspan : Set.range (fun A : F => f A.1) ≤ Submodule.span ℚ (w : Set (Finset α → ℚ)) := by
    rintro _ ⟨A, rfl⟩
    have h1 := W_mono (card_filter_le L (· < #A.1)) (prod_mem_W A.1 (L.filter (· < #A.1)))
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨S, hS, rfl⟩
    exact mem_coe.2 (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hS⟩))
  have hle := linearIndependent_le_span_aux' _ hli (w : Set (Finset α → ℚ)) hspan
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
  exact hle.trans (card_image_le.trans (card_filter_card_le #L).le)
