import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bonferroni inequalities

Truncating the inclusion–exclusion sum after the sets of size at most `k` overcounts when `k` is
even and undercounts when `k` is odd (Bonferroni 1936). For a finite family `S i`, `i ∈ s`, of
finite sets in a finite type:

* `Finset.card_inf_compl_le_sum_of_even`, `Finset.sum_le_card_inf_compl_of_odd`: the number of
  elements in none of the sets, against `∑_{t ⊆ s, |t| ≤ k} (-1)^|t| |⋂_{i ∈ t} S i|`;
* `Finset.card_biUnion_le_sum_of_odd`, `Finset.sum_le_card_biUnion_of_even`: the size of the
  union, against `∑_{t ⊆ s, 0 < |t| ≤ k} (-1)^(|t| + 1) |⋂_{i ∈ t} S i|` (for `k = 1`, Boole's
  inequality).

Mathlib proves the full inclusion–exclusion formulas (`Finset.inclusion_exclusion_card_biUnion`,
`Finset.inclusion_exclusion_card_inf_compl`) and lists these bounds as a TODO.

## Proof

Count each element `a` separately. If `a` lies in `m ≥ 1` of the sets, it contributes
`∑_{j ≤ k} (-1)^j C(m, j) = (-1)^k C(m - 1, k)` to the truncated sum (Mathlib's
`Int.alternating_sum_range_choose_eq_choose`), and nothing to the number of elements in none of
the sets; an element in no set contributes `1` to both. So the difference is `(-1)^k` times a
sum of binomial coefficients.
-/

open Finset

namespace GraphClassics.Bonferroni

variable {ι α : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]

/-- The number of sets of the family containing `a`. -/
def mult (s : Finset ι) (S : ι → Finset α) (a : α) : ℕ := #(s.filter fun i => a ∈ S i)

omit [DecidableEq ι] in
/-- Truncated alternating sum of binomial coefficients, as a sum over all subsets. -/
lemma sum_powerset_le (X : Finset ι) (k : ℕ) :
    ∑ t ∈ X.powerset, (if #t ≤ k then (-1 : ℤ) ^ #t else 0) =
      ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (#X).choose j := by
  rw [sum_powerset_apply_card (fun j => if j ≤ k then (-1 : ℤ) ^ j else 0)]
  set n := #X
  let F : ℕ → ℤ := fun j => (n.choose j : ℤ) * (if j ≤ k then (-1 : ℤ) ^ j else 0)
  have h1 : ∑ j ∈ range (n + 1), n.choose j • (if j ≤ k then (-1 : ℤ) ^ j else 0) =
      ∑ j ∈ range (n + k + 1), F j := by
    rw [show ∑ j ∈ range (n + 1), n.choose j • (if j ≤ k then (-1 : ℤ) ^ j else 0) =
      ∑ j ∈ range (n + 1), F j from sum_congr rfl fun j _ => nsmul_eq_mul _ _]
    refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj' => ?_
    simp only [mem_range, not_lt] at hj'
    simp [F, Nat.choose_eq_zero_of_lt (show n < j by omega)]
  have h2 : ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) =
      ∑ j ∈ range (n + k + 1), F j := by
    rw [show ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) =
      ∑ j ∈ range (k + 1), F j from sum_congr rfl fun j hj => by
        simp only [mem_range] at hj
        simp only [F, ite_eq_left (show j ≤ k by omega), mul_comm]]
    refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj' => ?_
    simp only [mem_range, not_lt] at hj'
    simp [F, show ¬ j ≤ k by omega]
  rw [h1, h2]

/-- The truncated sum, counted element by element. -/
lemma sum_trunc (s : Finset ι) (S : ι → Finset α) (k : ℕ) :
    ∑ t ∈ s.powerset with #t ≤ k, (-1 : ℤ) ^ #t * #(t.inf S) =
      ∑ a, ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (mult s S a).choose j := by
  set T : α → Finset ι := fun a => s.filter fun i => a ∈ S i
  have hmem : ∀ t ∈ s.powerset, ∀ a, a ∈ t.inf S ↔ t ⊆ T a := by
    intro t ht a
    rw [mem_powerset] at ht
    rw [mem_inf]
    constructor
    · intro h i hi
      exact mem_filter.2 ⟨ht hi, h i hi⟩
    · intro h i hi
      exact (mem_filter.1 (h hi)).2
  calc ∑ t ∈ s.powerset with #t ≤ k, (-1 : ℤ) ^ #t * #(t.inf S)
      = ∑ t ∈ s.powerset with #t ≤ k, ∑ a, if t ⊆ T a then (-1 : ℤ) ^ #t else 0 := by
        refine sum_congr rfl fun t ht => ?_
        have ht' := (mem_filter.1 ht).1
        have : (#(t.inf S) : ℤ) = ∑ a, if t ⊆ T a then 1 else 0 := by
          rw [sum_boole]
          congr 2
          ext a
          simp [hmem t ht' a]
        rw [this, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = ∑ a, ∑ t ∈ s.powerset with #t ≤ k, if t ⊆ T a then (-1 : ℤ) ^ #t else 0 := sum_comm
    _ = ∑ a, ∑ t ∈ (T a).powerset, if #t ≤ k then (-1 : ℤ) ^ #t else 0 := by
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter, ← sum_filter, filter_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext t
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨-, h1, h2⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩
          exact ⟨h2.trans (filter_subset _ _), h1, h2⟩
    _ = ∑ a, ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (mult s S a).choose j :=
        sum_congr rfl fun a _ => sum_powerset_le _ k

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
/-- One element's contribution, minus its contribution to the count of elements in no set. -/
lemma term_sub (m k : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * m.choose j - (if m = 0 then 1 else 0) =
      (-1) ^ k * (if m = 0 then 0 else ((m - 1).choose k : ℤ)) := by
  cases m with
  | zero =>
    rw [sum_range_succ']
    simp
  | succ n =>
    simp only [Nat.add_one_ne_zero, ite_false, sub_zero, Nat.add_sub_cancel]
    exact Int.alternating_sum_range_choose_eq_choose

/-- The truncated sum minus the number of elements in no set is `(-1)^k` times a count. -/
lemma sum_sub_card (s : Finset ι) (S : ι → Finset α) (k : ℕ) :
    ∑ t ∈ s.powerset with #t ≤ k, (-1 : ℤ) ^ #t * #(t.inf S) - #(s.inf fun i => (S i)ᶜ) =
      (-1) ^ k * ∑ a, (if mult s S a = 0 then 0 else ((mult s S a - 1).choose k : ℤ)) := by
  have hN : (#(s.inf fun i => (S i)ᶜ) : ℤ) = ∑ a, if mult s S a = 0 then 1 else 0 := by
    rw [sum_boole]
    congr 2
    ext a
    simp only [mem_inf, mem_compl, mem_filter, mem_univ, true_and, mult, card_eq_zero,
      filter_eq_empty_iff]
  rw [sum_trunc, hN, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun a _ => term_sub _ _

omit [DecidableEq ι] in
lemma nonneg (s : Finset ι) (S : ι → Finset α) (k : ℕ) :
    0 ≤ ∑ a, (if mult s S a = 0 then 0 else ((mult s S a - 1).choose k : ℤ)) :=
  sum_nonneg fun a _ => by split_ifs <;> positivity

omit [DecidableEq ι] in
/-- The size of the union, from the elements in no set. -/
lemma card_biUnion_add (s : Finset ι) (S : ι → Finset α) :
    (#(s.biUnion S) : ℤ) + #(s.inf fun i => (S i)ᶜ) = Fintype.card α := by
  have : s.biUnion S = (s.inf fun i => (S i)ᶜ)ᶜ := by
    ext a
    simp
  rw [this]
  exact_mod_cast card_compl_add_card _

/-- The truncated union sum, from the truncated complement sum. -/
lemma sum_union_add (s : Finset ι) (S : ι → Finset α) (k : ℕ) :
    ∑ t ∈ s.powerset with t.Nonempty ∧ #t ≤ k, (-1 : ℤ) ^ (#t + 1) * #(t.inf S) +
      ∑ t ∈ s.powerset with #t ≤ k, (-1 : ℤ) ^ #t * #(t.inf S) = Fintype.card α := by
  rw [← sum_filter_add_sum_filter_not (s.powerset.filter fun t => #t ≤ k) (fun t => t.Nonempty)]
  have h1 : (s.powerset.filter fun t => #t ≤ k).filter (fun t => t.Nonempty) =
      s.powerset.filter fun t => t.Nonempty ∧ #t ≤ k := by
    rw [filter_filter]
    exact filter_congr fun t _ => and_comm
  have h2 : (s.powerset.filter fun t => #t ≤ k).filter (fun t => ¬ t.Nonempty) = {∅} := by
    ext t
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨⟨empty_subset _, by simp⟩, rfl⟩
  rw [h1, h2, sum_singleton, ← add_assoc, ← sum_add_distrib]
  simp [pow_succ]

end GraphClassics.Bonferroni

open GraphClassics.Bonferroni

/-- **Bonferroni inequality, even truncation.** The number of elements in none of the sets is at
most the inclusion–exclusion sum truncated after the sets of size `k`, when `k` is even. -/
theorem Finset.card_inf_compl_le_sum_of_even {ι α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (s : Finset ι) (S : ι → Finset α) {k : ℕ} (hk : Even k) :
    (#(s.inf fun i => (S i)ᶜ) : ℤ) ≤ ∑ t ∈ s.powerset with #t ≤ k, (-1 : ℤ) ^ #t * #(t.inf S) := by
  have h := sum_sub_card s S k
  rw [hk.neg_one_pow, one_mul] at h
  linarith [nonneg s S k]

/-- **Bonferroni inequality, odd truncation.** The inclusion–exclusion sum truncated after the
sets of size `k` is at most the number of elements in none of the sets, when `k` is odd. -/
theorem Finset.sum_le_card_inf_compl_of_odd {ι α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (s : Finset ι) (S : ι → Finset α) {k : ℕ} (hk : Odd k) :
    ∑ t ∈ s.powerset with #t ≤ k, (-1 : ℤ) ^ #t * #(t.inf S) ≤ #(s.inf fun i => (S i)ᶜ) := by
  have h := sum_sub_card s S k
  rw [hk.neg_one_pow, neg_one_mul] at h
  linarith [nonneg s S k]

/-- **Bonferroni inequality for unions, odd truncation.** The size of a union is at most the
inclusion–exclusion sum over the nonempty subfamilies of size at most `k`, when `k` is odd (for
`k = 1`, Boole's inequality). -/
theorem Finset.card_biUnion_le_sum_of_odd {ι α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (s : Finset ι) (S : ι → Finset α) {k : ℕ} (hk : Odd k) :
    (#(s.biUnion S) : ℤ) ≤
      ∑ t ∈ s.powerset with t.Nonempty ∧ #t ≤ k, (-1 : ℤ) ^ (#t + 1) * #(t.inf S) := by
  linarith [Finset.sum_le_card_inf_compl_of_odd s S hk, card_biUnion_add s S, sum_union_add s S k]

/-- **Bonferroni inequality for unions, even truncation.** The inclusion–exclusion sum over the
nonempty subfamilies of size at most `k` is at most the size of the union, when `k` is even. -/
theorem Finset.sum_le_card_biUnion_of_even {ι α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (s : Finset ι) (S : ι → Finset α) {k : ℕ} (hk : Even k) :
    ∑ t ∈ s.powerset with t.Nonempty ∧ #t ≤ k, (-1 : ℤ) ^ (#t + 1) * #(t.inf S) ≤
      #(s.biUnion S) := by
  linarith [Finset.card_inf_compl_le_sum_of_even s S hk, card_biUnion_add s S, sum_union_add s S k]
