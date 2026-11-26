import GraphClassics.FranklWilson
import Mathlib.Algebra.Field.ZMod

/-!
# The modular Frankl–Wilson theorem (Deza–Frankl–Wilson)

Let `p` be a prime and `L` a set of `s` residues mod `p`. If no member of a family `F` of subsets
of an `n`-set has size in `L` mod `p`, but every two distinct members meet in a number of points
that is in `L` mod `p`, then `|F| ≤ C(n, 0) + C(n, 1) + ⋯ + C(n, s)` (Deza, Frankl and Singhi 1983;
the uniform version is Frankl and Wilson 1981): `card_le_sum_choose_of_card_inter_mem_zmod`. The
oddtown theorem is the case `p = 2`, `L = {0}`.

## Proof

Over the field `ZMod p` let `f_A(X) = ∏_{l ∈ L} (|A ∩ X| - l)`. Then `f_A(A) ≠ 0` and `f_A(B) = 0`
for `B ≠ A`, so the `f_A` are linearly independent, and as in `GraphClassics.FranklWilson` each
lies in the span of the `∑_{i ≤ s} C(n, i)` functions `X ↦ [S ⊆ X]` with `|S| ≤ s`.
-/

open Finset

namespace GraphClassics.ModularFranklWilson

variable {α : Type*} [DecidableEq α] {K : Type*} [Field K]

/-- The function `X ↦ [S ⊆ X]`. -/
def χ (K : Type*) [Field K] (S : Finset α) : Finset α → K := fun X => if S ⊆ X then 1 else 0

/-- The span of the `χ K S` with `|S| ≤ k`. -/
def W (K : Type*) [Field K] (k : ℕ) : Submodule K (Finset α → K) :=
  Submodule.span K (χ K '' {S | #S ≤ k})

lemma W_mono {k k' : ℕ} (h : k ≤ k') : (W K k : Submodule K (Finset α → K)) ≤ W K k' :=
  Submodule.span_mono (Set.image_mono fun _ (hS : #_ ≤ k) => hS.trans h)

lemma χ_mem_W {S : Finset α} {k : ℕ} (h : #S ≤ k) : χ K S ∈ W K k :=
  Submodule.subset_span ⟨S, h, rfl⟩

/-- Multiplying by `|A ∩ X| - l` raises the degree by one. -/
lemma mul_mem_W (A : Finset α) (l : K) {k : ℕ} {f : Finset α → K} (hf : f ∈ W K k) :
    (fun X => f X * ((#(A ∩ X) : K) - l)) ∈ W K (k + 1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hS : #S ≤ k := hS
    have : (fun X => χ K S X * ((#(A ∩ X) : K) - l)) =
        (∑ i ∈ A, χ K (insert i S)) - l • χ K S := by
      funext X
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, χ]
      have hcard : (#(A ∩ X) : K) = ∑ i ∈ A, if i ∈ X then 1 else 0 := by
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
    convert Submodule.zero_mem (W K (k + 1) : Submodule K (Finset α → K)) using 1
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

/-- The product over any `T` of factors `|A ∩ X| - l` has degree at most `|T|`. -/
lemma prod_mem_W (A : Finset α) (T : Finset K) :
    (fun X => ∏ l ∈ T, ((#(A ∩ X) : K) - l)) ∈ W K #T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : (fun X : Finset α => ∏ l ∈ (∅ : Finset K), ((#(A ∩ X) : K) - l)) = χ K ∅ := by
      funext X; simp [χ]
    rw [this]
    exact χ_mem_W (by simp)
  | insert l T hl ih =>
    rw [card_insert_of_notMem hl]
    have := mul_mem_W A l ih
    convert this using 1
    funext X
    rw [prod_insert hl, mul_comm]

end GraphClassics.ModularFranklWilson

open GraphClassics.ModularFranklWilson in
/-- **Modular Frankl–Wilson (Deza–Frankl–Singhi)**: if no member of `F` has size in `L` mod `p` and
distinct members meet in a number of points in `L` mod `p`, then `|F| ≤ ∑_{i ≤ |L|} C(n, i)`. -/
theorem card_le_sum_choose_of_card_inter_mem_zmod {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (F : Finset (Finset α)) (L : Finset (ZMod p))
    (hsize : ∀ A ∈ F, ((#A : ℕ) : ZMod p) ∉ L)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ((#(A ∩ B) : ℕ) : ZMod p) ∈ L) :
    #F ≤ ∑ i ∈ range (#L + 1), (Fintype.card α).choose i := by
  let f : Finset α → Finset α → ZMod p := fun A X => ∏ l ∈ L, ((#(A ∩ X) : ZMod p) - l)
  have hdiag : ∀ A ∈ F, f A A ≠ 0 := by
    intro A hA
    refine prod_ne_zero_iff.2 fun l hl => ?_
    rw [inter_self]
    exact sub_ne_zero.2 fun h => hsize A hA (h ▸ hl)
  have hoff : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → f B A = 0 := fun A hA B hB hAB =>
    prod_eq_zero (hF B hB A hA (Ne.symm hAB)) (sub_self _)
  have hli : LinearIndependent (ZMod p) (fun A : F => f A.1) := by
    rw [linearIndependent_iff']
    intro s g hg A hAs
    have hev := congrFun hg A.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [← add_sum_erase s _ hAs, sum_eq_zero fun B hB => ?_, add_zero] at hev
    · exact (mul_eq_zero.1 hev).resolve_right (hdiag A.1 A.2)
    · rw [hoff A.1 A.2 B.1 B.2 (fun h => (ne_of_mem_erase hB) (Subtype.ext h).symm), mul_zero]
  let w : Finset (Finset α → ZMod p) :=
    ((univ : Finset (Finset α)).filter fun S => #S ≤ #L).image (χ (ZMod p))
  have hspan : Set.range (fun A : F => f A.1) ≤
      Submodule.span (ZMod p) (w : Set (Finset α → ZMod p)) := by
    rintro _ ⟨A, rfl⟩
    refine Submodule.span_mono ?_ (prod_mem_W A.1 L)
    rintro _ ⟨S, hS, rfl⟩
    exact mem_coe.2 (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hS⟩))
  have hle := linearIndependent_le_span_aux' _ hli (w : Set (Finset α → ZMod p)) hspan
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
  exact hle.trans (card_image_le.trans (GraphClassics.FranklWilson.card_filter_card_le #L).le)
