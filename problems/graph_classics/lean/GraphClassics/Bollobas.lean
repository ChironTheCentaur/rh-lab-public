import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bollobás's set-pairs theorem

Let `(A_i, B_i)` be pairs of finite sets with `A_i ∩ B_i = ∅` and `A_i ∩ B_j ≠ ∅` for `i ≠ j`.
Then `∑_i 1 / C(|A_i| + |B_i|, |A_i|) ≤ 1` (Bollobás 1965): `sum_inv_choose_le_one_of_disjoint`. In
particular if all `|A_i| = a` and `|B_i| = b` there are at most `C(a + b, a)` pairs:
`card_le_choose_of_disjoint`.

## Proof

Induction on the size of a ground set `X` containing all the sets. If some `B_i` is empty, no other
pair can exist. Otherwise, for each `x ∈ X`, the pairs `(A_i, B_i \ {x})` with `x ∉ A_i` satisfy the
hypotheses on `X \ {x}`; summing the induction hypothesis over `x ∈ X`, pair `i` contributes
`b_i / C(a_i + b_i - 1, a_i) + (|X| - a_i - b_i) / C(a_i + b_i, a_i) = |X| / C(a_i + b_i, a_i)`.
-/

open Finset

/-- The weight `1 / C(a + b, a)`. -/
private abbrev bw (a b : ℕ) : ℚ := 1 / ((a + b).choose a : ℚ)

private lemma bw_pos (a b : ℕ) : 0 < bw a b := by
  have : 0 < (a + b).choose a := Nat.choose_pos (by omega)
  unfold bw
  positivity

/-- `b / C(a + b - 1, a) = (a + b) / C(a + b, a)`. -/
private lemma mul_bw_pred (a b : ℕ) :
    ((b + 1 : ℕ) : ℚ) * bw a b = ((a + (b + 1) : ℕ) : ℚ) * bw a (b + 1) := by
  have h := Nat.choose_mul_succ_eq (a + b) a
  have h1 : (0 : ℚ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℚ) < (a + (b + 1)).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h' : ((a + b).choose a : ℚ) * ((a + (b + 1) : ℕ) : ℚ) =
      ((a + (b + 1)).choose a : ℚ) * ((b + 1 : ℕ) : ℚ) := by
    rw [show a + (b + 1) = a + b + 1 by omega, show a + b + 1 - a = b + 1 by omega] at *
    exact_mod_cast h
  unfold bw
  rw [mul_one_div, mul_one_div, div_eq_div_iff h1.ne' h2.ne']
  linarith

private lemma bollobas_aux {α ι : Type*} [DecidableEq α] (A : ι → Finset α) :
    ∀ n (X : Finset α), #X = n → ∀ (I : Finset ι) (B : ι → Finset α),
      (∀ i ∈ I, A i ⊆ X ∧ B i ⊆ X) → (∀ i ∈ I, Disjoint (A i) (B i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) →
      ∑ i ∈ I, bw #(A i) #(B i) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro X hX I B hsub hdisj hcross
    rw [card_eq_zero] at hX
    subst hX
    -- all sets are empty, so at most one pair
    have hI : #I ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => ?_
      by_contra hij
      apply hcross i hi j hj hij
      rw [subset_empty.1 (hsub j hj).2]
      exact disjoint_empty_right _
    calc ∑ i ∈ I, bw #(A i) #(B i) ≤ ∑ _i ∈ I, (1 : ℚ) := sum_le_sum fun i hi => by
          rw [subset_empty.1 (hsub i hi).1, subset_empty.1 (hsub i hi).2]
          simp [bw]
      _ ≤ 1 := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hI
  | succ n ih =>
    intro X hX I B hsub hdisj hcross
    by_cases hempty : ∃ i ∈ I, B i = ∅
    · -- no other pair can exist
      obtain ⟨i, hi, hBi⟩ := hempty
      have hI : I = {i} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩
        by_contra hji
        apply hcross j hj i hi hji
        rw [hBi]
        exact disjoint_empty_right _
      rw [hI, sum_singleton, hBi, card_empty]
      simp [bw]
    push Not at hempty
    -- the induction hypothesis for each `x ∈ X`
    have hx : ∀ x ∈ X, ∑ i ∈ I.filter (fun i => x ∉ A i), bw #(A i) #((B i).erase x) ≤ 1 := by
      intro x hxX
      refine ih (X.erase x) (by rw [card_erase_of_mem hxX, hX]; rfl) _ _ (fun i hi => ?_)
        (fun i hi => ?_) (fun i hi j hj hij => ?_)
      · obtain ⟨hiI, hxA⟩ := mem_filter.1 hi
        exact ⟨fun y hy => mem_erase.2 ⟨fun h => hxA (h ▸ hy), (hsub i hiI).1 hy⟩,
          erase_subset_erase _ (hsub i hiI).2⟩
      · exact (hdisj i (mem_filter.1 hi).1).mono_right (erase_subset _ _)
      · obtain ⟨hiI, hxA⟩ := mem_filter.1 hi
        intro hd
        apply hcross i hiI j (mem_filter.1 hj).1 hij
        refine disjoint_left.2 fun y hyA hyB => ?_
        exact disjoint_left.1 hd hyA (mem_erase.2 ⟨fun h => hxA (h ▸ hyA), hyB⟩)
    have hsum := sum_le_sum hx
    rw [sum_const, nsmul_eq_mul, mul_one] at hsum
    -- swap the order of summation
    have hswap : ∑ x ∈ X, ∑ i ∈ I.filter (fun i => x ∉ A i), bw #(A i) #((B i).erase x) =
        ∑ i ∈ I, ∑ x ∈ X.filter (fun x => x ∉ A i), bw #(A i) #((B i).erase x) := by
      simp only [sum_filter]
      exact sum_comm
    -- each pair contributes `|X| / C(a + b, a)`
    have hpair : ∀ i ∈ I, ∑ x ∈ X.filter (fun x => x ∉ A i), bw #(A i) #((B i).erase x) =
        (#X : ℚ) * bw #(A i) #(B i) := by
      intro i hi
      obtain ⟨b, hb⟩ : ∃ b, #(B i) = b + 1 :=
        ⟨#(B i) - 1, by have := card_pos.2 (hempty i hi); omega⟩
      have hsplit : X.filter (fun x => x ∉ A i) =
          B i ∪ X.filter (fun x => x ∉ A i ∧ x ∉ B i) := by
        ext x
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hxX, hxA⟩
          by_cases hxB : x ∈ B i
          · exact Or.inl hxB
          · exact Or.inr ⟨hxX, hxA, hxB⟩
        · rintro (hxB | ⟨hxX, hxA, -⟩)
          · exact ⟨(hsub i hi).2 hxB, disjoint_right.1 (hdisj i hi) hxB⟩
          · exact ⟨hxX, hxA⟩
      have hdj : Disjoint (B i) (X.filter (fun x => x ∉ A i ∧ x ∉ B i)) :=
        disjoint_left.2 fun x hxB hx => (mem_filter.1 hx).2.2 hxB
      have hrest : #(X.filter (fun x => x ∉ A i ∧ x ∉ B i)) + #(A i) + #(B i) = #X := by
        have h1 : X = (A i ∪ B i) ∪ X.filter (fun x => x ∉ A i ∧ x ∉ B i) := by
          ext x
          simp only [mem_union, mem_filter]
          constructor
          · intro hxX
            by_cases hxA : x ∈ A i
            · exact Or.inl (Or.inl hxA)
            by_cases hxB : x ∈ B i
            · exact Or.inl (Or.inr hxB)
            · exact Or.inr ⟨hxX, hxA, hxB⟩
          · rintro ((hxA | hxB) | ⟨hxX, -⟩)
            · exact (hsub i hi).1 hxA
            · exact (hsub i hi).2 hxB
            · exact hxX
        have h2 : #X = #(A i ∪ B i) + #(X.filter (fun x => x ∉ A i ∧ x ∉ B i)) := by
          conv_lhs => rw [h1]
          refine card_union_of_disjoint (disjoint_left.2 fun x hx hx' => ?_)
          rcases mem_union.1 hx with h | h
          · exact (mem_filter.1 hx').2.1 h
          · exact (mem_filter.1 hx').2.2 h
        rw [card_union_of_disjoint (hdisj i hi)] at h2
        omega
      rw [hsplit, sum_union hdj]
      have e1 : ∑ x ∈ B i, bw #(A i) #((B i).erase x) = ∑ _x ∈ B i, bw #(A i) b :=
        sum_congr rfl fun x hx => by rw [card_erase_of_mem hx, hb, Nat.add_sub_cancel]
      have e2 : ∑ x ∈ X.filter (fun x => x ∉ A i ∧ x ∉ B i), bw #(A i) #((B i).erase x) =
          ∑ _x ∈ X.filter (fun x => x ∉ A i ∧ x ∉ B i), bw #(A i) #(B i) :=
        sum_congr rfl fun x hx => by rw [erase_eq_of_notMem (mem_filter.1 hx).2.2]
      rw [e1, e2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hrest]
      have := mul_bw_pred #(A i) b
      rw [← hb] at this
      push_cast at this ⊢
      rw [this]
      ring
    rw [hswap, sum_congr rfl hpair, ← mul_sum] at hsum
    have hXpos : (0 : ℚ) < #X := by rw [hX]; positivity
    by_contra hgt
    push Not at hgt
    have : (#X : ℚ) * 1 < #X * ∑ i ∈ I, bw #(A i) #(B i) :=
      mul_lt_mul_of_pos_left hgt hXpos
    linarith

/-- **Bollobás's set-pairs theorem**: if `A_i ∩ B_i = ∅` and `A_i ∩ B_j ≠ ∅` for `i ≠ j`, then
`∑_i 1 / C(|A_i| + |B_i|, |A_i|) ≤ 1`. -/
theorem sum_inv_choose_le_one_of_disjoint {α ι : Type*} [DecidableEq α] (A B : ι → Finset α)
    (I : Finset ι) (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    ∑ i ∈ I, 1 / ((#(A i) + #(B i)).choose #(A i) : ℚ) ≤ 1 :=
  bollobas_aux A _ (I.biUnion fun i => A i ∪ B i) rfl I B
    (fun i hi => ⟨fun _ hx => mem_biUnion.2 ⟨i, hi, mem_union_left _ hx⟩,
      fun _ hx => mem_biUnion.2 ⟨i, hi, mem_union_right _ hx⟩⟩) hdisj hcross

/-- **Bollobás, uniform form**: at most `C(a + b, a)` pairs with `|A_i| = a`, `|B_i| = b`. -/
theorem card_le_choose_of_disjoint {α ι : Type*} [DecidableEq α] (A B : ι → Finset α)
    (I : Finset ι) (a b : ℕ) (hA : ∀ i ∈ I, #(A i) = a) (hB : ∀ i ∈ I, #(B i) = b)
    (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    #I ≤ (a + b).choose a := by
  have h := sum_inv_choose_le_one_of_disjoint A B I hdisj hcross
  rw [sum_congr rfl fun i hi => by rw [hA i hi, hB i hi], sum_const, nsmul_eq_mul] at h
  have hpos : (0 : ℚ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  rw [mul_one_div, div_le_one hpos] at h
  exact_mod_cast h
