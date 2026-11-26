import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# The Gale–Ryser theorem

Let `r : α → ℕ` be any row sums and `c : Fin n → ℕ` nonincreasing column sums. A `0-1` matrix
(equivalently, a bipartite graph between rows and columns) with these row and column sums
exists iff `∑ r = ∑ c` and, for every `k`, the `k` largest column sums total at most
`∑_i min (r i, k)` (Gale 1957, Ryser 1957): `GraphClassics.GaleRyser.gale_ryser`.

## Proof

Necessity: the first `k` columns meet row `i` in at most `min (r i, k)` ones.

Sufficiency is Ryser's greedy step, by induction on the number of columns: put the ones of the
first (largest) column `c₀` in `c₀` rows of largest `r`, lower those rows by one and recurse on the
other columns. The inequality for `k` columns of the rest follows from the one for `k + 1`
columns when no unchosen row has `r ≥ k + 1`, since then each row loses exactly one from
`min (r, k + 1)`; otherwise every chosen row keeps at least `k`, and those `c₀` rows alone give
`c₀ k`, which bounds the `k` remaining column sums, each at most `c₀`.
-/

open Finset

namespace GraphClassics.GaleRyser

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set of `k` elements with largest `r`-values. -/
lemma exists_top (r : α → ℕ) : ∀ k ≤ Fintype.card α,
    ∃ T : Finset α, #T = k ∧ ∀ x ∈ T, ∀ y ∉ T, r y ≤ r x := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hT, hmax⟩ := ih (by omega)
    have hne : (Tᶜ).Nonempty := by
      rw [← card_pos, card_compl]
      omega
    obtain ⟨y0, hy0, hy0max⟩ := exists_max_image Tᶜ r hne
    rw [mem_compl] at hy0
    refine ⟨insert y0 T, by rw [card_insert_of_notMem hy0, hT], fun x hx y hy => ?_⟩
    rw [mem_insert, not_or] at hy
    rcases mem_insert.1 hx with rfl | hx
    · exact hy0max y (mem_compl.2 hy.2)
    · exact hmax x hx y hy.2

/-- **Sufficiency**, by induction on the number of columns. -/
theorem exists_of_cond : ∀ (n : ℕ) (r : α → ℕ) (c : Fin n → ℕ), Antitone c →
    ∑ i, r i = ∑ j, c j →
    (∀ k : ℕ, ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), c j ≤ ∑ i, min (r i) k) →
    ∃ M : α → Fin n → Bool, (∀ i, #(univ.filter fun j => M i j) = r i) ∧
      ∀ j, #(univ.filter fun i => M i j) = c j := by
  intro n
  induction n with
  | zero =>
    intro r c _ hsum _
    refine ⟨fun _ j => j.elim0, fun i => ?_, fun j => j.elim0⟩
    simp only [univ_eq_empty, sum_empty] at hsum
    have := (sum_eq_zero_iff.1 hsum) i (mem_univ _)
    simp [this]
  | succ n ih =>
    intro r c hc hsum hcond
    -- `c 0 ≤ #{i | r i ≥ 1}`, from `k = 1`
    have hc0 : c 0 ≤ #(univ.filter fun i => 1 ≤ r i) := by
      have h1 := hcond 1
      have hl : ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val < 1), c j = c 0 := by
        rw [show univ.filter (fun j : Fin (n + 1) => j.val < 1) = {0} by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          rw [Fin.ext_iff, Fin.val_zero]
          omega]
        simp
      have hr : ∑ i, min (r i) 1 = #(univ.filter fun i => 1 ≤ r i) := by
        rw [card_filter]
        exact sum_congr rfl fun i _ => by split_ifs <;> omega
      omega
    obtain ⟨T, hT, hmax⟩ := exists_top r (c 0) (hc0.trans (card_le_univ _))
    have hTpos : ∀ x ∈ T, 1 ≤ r x := by
      intro x hx
      by_contra h
      push Not at h
      have hsub : univ.filter (fun i => 1 ≤ r i) ⊆ T.erase x := by
        intro y hy
        rw [mem_filter] at hy
        rw [mem_erase]
        refine ⟨fun h' => by rw [h'] at hy; omega, ?_⟩
        by_contra hyT
        have := hmax x hx y hyT
        omega
      have h3 := card_le_card hsub
      rw [card_erase_of_mem hx, hT] at h3
      have h4 : 1 ≤ #T := card_pos.2 ⟨x, hx⟩
      rw [hT] at h4
      omega
    -- the lowered rows and the remaining columns
    set r' : α → ℕ := fun i => if i ∈ T then r i - 1 else r i with hr'
    set c' : Fin n → ℕ := fun j => c j.succ with hc'
    have hrr : ∀ i, r i = r' i + if i ∈ T then 1 else 0 := by
      intro i
      by_cases hi : i ∈ T
      · have := hTpos i hi
        simp only [r', hi, ↓reduceIte]
        omega
      · simp [r', hi]
    have hcsum : ∑ j, c j = c 0 + ∑ j, c' j := Fin.sum_univ_succ c
    have hsum' : ∑ i, r' i = ∑ j, c' j := by
      have h1 : ∑ i, r i = ∑ i, r' i + #T := by
        rw [sum_congr rfl fun i _ => hrr i, sum_add_distrib, ← sum_filter, sum_const,
          smul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]
      omega
    have hcond' : ∀ k : ℕ, ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), c' j ≤
        ∑ i, min (r' i) k := by
      intro k
      have hshift : ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val < k + 1), c j =
          c 0 + ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), c' j := by
        rw [sum_filter, sum_filter, Fin.sum_univ_succ]
        simp [c', Fin.val_succ]
      by_cases hbig : ∃ y ∉ T, k + 1 ≤ r y
      · obtain ⟨y, hyT, hy⟩ := hbig
        have hT' : ∀ x ∈ T, k ≤ r' x := by
          intro x hx
          have := hmax x hx y hyT
          simp only [r', hx, ↓reduceIte]
          omega
        calc ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), c' j
            ≤ ∑ _j ∈ univ.filter (fun j : Fin n => j.val < k), c 0 :=
              sum_le_sum fun j _ => hc (Fin.zero_le _)
          _ = #(univ.filter (fun j : Fin n => j.val < k)) * c 0 := by
              rw [sum_const, smul_eq_mul]
          _ ≤ k * #T := by
              have hcard : #(univ.filter (fun j : Fin n => j.val < k)) ≤ k :=
                calc #(univ.filter (fun j : Fin n => j.val < k)) ≤ #(range k) :=
                      card_le_card_of_injOn Fin.val (fun j hj => by
                        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
                        simpa using hj) Fin.val_injective.injOn
                  _ = k := card_range k
              rw [hT]
              exact Nat.mul_le_mul_right _ hcard
          _ = ∑ _x ∈ T, k := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ T, min (r' x) k := sum_le_sum fun x hx => le_min (hT' x hx) le_rfl
          _ ≤ ∑ i, min (r' i) k := sum_le_sum_of_subset (subset_univ _)
      · push Not at hbig
        have hterm : ∀ i, min (r i) (k + 1) ≤ min (r' i) k + if i ∈ T then 1 else 0 := by
          intro i
          by_cases hi : i ∈ T
          · have := hTpos i hi
            simp only [r', hi, ↓reduceIte]
            omega
          · have := hbig i hi
            simp only [r', hi, ↓reduceIte]
            omega
        have h1 : ∑ i, min (r i) (k + 1) ≤ ∑ i, min (r' i) k + #T := by
          refine (sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
          rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one,
            filter_mem_eq_inter, univ_inter]
        have h2 := hcond (k + 1)
        rw [hshift] at h2
        omega
    have hc'anti : Antitone c' := fun a b hab => hc (Fin.succ_le_succ_iff.2 hab)
    obtain ⟨M, hrow, hcol⟩ := ih r' c' hc'anti hsum' hcond'
    refine ⟨fun i j => Fin.cases (decide (i ∈ T)) (fun j => M i j) j, fun i => ?_, fun j => ?_⟩
    · rw [card_filter, Fin.sum_univ_succ, hrr i, ← hrow i, card_filter]
      simp only [Fin.cases_zero, Fin.cases_succ, decide_eq_true_eq]
      rw [add_comm]
      rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cases_zero, decide_eq_true_eq]
        rw [filter_mem_eq_inter, univ_inter, hT]
      · simp only [Fin.cases_succ]
        exact hcol j

/-- **The Gale–Ryser theorem.** For nonincreasing column sums `c`, a `0-1` matrix with row sums
`r` and column sums `c` exists iff `∑ r = ∑ c` and `∑_{j < k} c j ≤ ∑_i min (r i, k)` for every
`k`. -/
theorem gale_ryser {n : ℕ} (r : α → ℕ) (c : Fin n → ℕ) (hc : Antitone c) :
    (∃ M : α → Fin n → Bool, (∀ i, #(univ.filter fun j => M i j) = r i) ∧
      ∀ j, #(univ.filter fun i => M i j) = c j) ↔
    ∑ i, r i = ∑ j, c j ∧
      ∀ k : ℕ, ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), c j ≤ ∑ i, min (r i) k := by
  constructor
  · rintro ⟨M, hrow, hcol⟩
    refine ⟨?_, fun k => ?_⟩
    · simp_rw [← hrow, ← hcol, card_filter]
      exact sum_comm
    · calc ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), c j
          = ∑ i, #((univ.filter (fun j : Fin n => j.val < k)).filter fun j => M i j) := by
            simp_rw [← hcol, card_filter]
            exact sum_comm
        _ ≤ ∑ i, min (r i) k := sum_le_sum fun i _ => le_min
            (by rw [← hrow i]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
            ((card_filter_le _ _).trans (by
              calc #(univ.filter (fun j : Fin n => j.val < k)) ≤ #(range k) :=
                    card_le_card_of_injOn Fin.val (fun j hj => by
                      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
                      simpa using hj) Fin.val_injective.injOn
                _ = k := card_range k))
  · rintro ⟨hsum, hcond⟩
    exact exists_of_cond n r c hc hsum hcond

end GraphClassics.GaleRyser
