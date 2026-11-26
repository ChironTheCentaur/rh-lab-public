import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Action.Defs

/-!
# The Johnson bound for constant-weight codes (packings)

Let `F` be a family of `w`-element subsets of an `n`-element set in which any two distinct
members share fewer than `t` points (a constant-weight code of weight `w` and distance at
least `2 (w - t + 1)`, or a packing of `t`-sets by blocks of size `w`). Johnson (1962) showed

  `|F| ≤ ⌊n / w ⌊(n - 1) / (w - 1) ⌊ ⋯ ⌊(n - t + 1) / (w - t + 1)⌋ ⋯ ⌋⌋⌋`.

* `GraphClassics.JohnsonBound.J`: the nested floor expression, `J n w 0 = 1` and
  `J n w (t + 1) = ⌊n · J (n - 1) (w - 1) t / w⌋`.
* `GraphClassics.JohnsonBound.card_le_J`: the bound, for `t ≤ w`.
* `GraphClassics.JohnsonBound.card_le_div`: the case `t = 1`, pairwise disjoint `w`-sets
  number at most `⌊n / w⌋`.
* `GraphClassics.JohnsonBound.fano_attains`: the Fano plane's 7 lines are 3-subsets of a
  7-set meeting pairwise in at most one point, and `J 7 3 2 = 7`, so the bound is attained.
* `GraphClassics.JohnsonBound.intersection_control`: without the intersection condition the
  family of all 35 triples exceeds `J 7 3 2`.

## Proof

Induction on `t`. For `t = 0` no two distinct members exist. Otherwise, for each point `x`
the members through `x`, with `x` removed, form a family of `(w - 1)`-sets on `n - 1` points
meeting pairwise in fewer than `t - 1` points, so there are at most `J (n - 1) (w - 1) (t - 1)`
of them. Counting incidences, `w |F| = ∑_x |F_x| ≤ n J (n - 1) (w - 1) (t - 1)`.
-/

open Finset

namespace GraphClassics.JohnsonBound

/-- Johnson's nested floor bound. -/
def J : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | n, w, t + 1 => n * J (n - 1) (w - 1) t / w

variable {α : Type*} [DecidableEq α]

/-- Counting incidences: `∑_{x ∈ U} |{A ∈ F : x ∈ A}| = ∑_{A ∈ F} |A|` when every member
lies in `U`. -/
theorem sum_card_filter_mem (U : Finset α) (F : Finset (Finset α)) (hF : ∀ A ∈ F, A ⊆ U) :
    ∑ x ∈ U, #(F.filter (x ∈ ·)) = ∑ A ∈ F, #A := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hF A hA)]

/-- **Johnson bound.** A family of `w`-subsets of an `n`-set `U` whose distinct members meet in
fewer than `t ≤ w` points has at most `J n w t` members. -/
theorem card_le_J : ∀ (t n w : ℕ) (U : Finset α) (F : Finset (Finset α)), t ≤ w → #U = n →
    F ⊆ U.powersetCard w → (∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) < t) → #F ≤ J n w t
  | 0, n, w, U, F, _, _, _, hF => by
    simp only [J]
    rw [card_le_one]
    intro A hA B hB
    by_contra h
    exact Nat.not_lt_zero _ (hF A hA B hB h)
  | t + 1, n, w, U, F, htw, hU, hsub, hF => by
    simp only [J]
    have hw : 0 < w := by omega
    have hmem : ∀ A ∈ F, A ⊆ U ∧ #A = w := fun A hA => mem_powersetCard.mp (hsub hA)
    -- Each point lies in at most `M` members.
    have hx : ∀ x ∈ U, #(F.filter (x ∈ ·)) ≤ J (n - 1) (w - 1) t := by
      intro x hxU
      have hinj : Set.InjOn (fun A : Finset α => A.erase x) (F.filter (x ∈ ·) : Set _) := by
        intro A hA B hB h
        simp only [coe_filter, Set.mem_ofPred_eq] at hA hB
        have h' : A.erase x = B.erase x := h
        rw [← insert_erase hA.2, ← insert_erase hB.2, h']
      rw [← card_image_of_injOn hinj]
      refine card_le_J t (n - 1) (w - 1) (U.erase x) _ (by omega)
        (by rw [card_erase_of_mem hxU, hU]) ?_ ?_
      · intro A' hA'
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
        rw [mem_filter] at hA
        obtain ⟨hAU, hAw⟩ := hmem A hA.1
        rw [mem_powersetCard]
        exact ⟨erase_subset_erase x hAU, by rw [card_erase_of_mem hA.2, hAw]⟩
      · intro A' hA' B' hB' hne
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
        rw [mem_filter] at hA hB
        have hAB : A ≠ B := fun h => hne (by rw [h])
        have hlt := hF A hA.1 B hB.1 hAB
        rw [erase_inter, ← inter_erase, erase_idem, inter_erase,
          card_erase_of_mem (mem_inter.mpr ⟨hA.2, hB.2⟩)]
        have hpos : 0 < #(A ∩ B) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hA.2, hB.2⟩⟩
        omega
    have hcount := sum_card_filter_mem U F (fun A hA => (hmem A hA).1)
    rw [sum_congr rfl (fun A hA => (hmem A hA).2), sum_const, smul_eq_mul] at hcount
    have hle : #F * w ≤ n * J (n - 1) (w - 1) t := by
      calc #F * w = ∑ x ∈ U, #(F.filter (x ∈ ·)) := hcount.symm
        _ ≤ ∑ _x ∈ U, J (n - 1) (w - 1) t := sum_le_sum hx
        _ = n * J (n - 1) (w - 1) t := by rw [sum_const, hU, smul_eq_mul]
    exact (Nat.le_div_iff_mul_le hw).mpr hle

/-- `t = 1`: pairwise disjoint `w`-subsets of an `n`-set number at most `⌊n / w⌋`. -/
theorem card_le_div {n w : ℕ} (hw : 1 ≤ w) (U : Finset α) (F : Finset (Finset α)) (hU : #U = n)
    (hsub : F ⊆ U.powersetCard w) (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) :
    #F ≤ n / w := by
  have := card_le_J 1 n w U F hw hU hsub fun A hA B hB h => by
    rw [Nat.lt_one_iff, card_eq_zero, ← disjoint_iff_inter_eq_empty]; exact hF A hA B hB h
  simpa [J] using this

/-- The lines of the Fano plane on `{0, …, 6}`. -/
def fano : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- Non-vacuity and sharpness: the Fano plane is a family of seven 3-subsets of a 7-set meeting
pairwise in at most one point, and the Johnson bound for these parameters is exactly 7. -/
theorem fano_attains :
    fano ⊆ (univ : Finset (Fin 7)).powersetCard 3 ∧
    (∀ A ∈ fano, ∀ B ∈ fano, A ≠ B → #(A ∩ B) < 2) ∧ #fano = 7 ∧ J 7 3 2 = 7 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Control: the intersection condition is needed; all 35 triples of a 7-set exceed
`J 7 3 2 = 7`, and two of them meet in two points. -/
theorem intersection_control :
    J 7 3 2 < #((univ : Finset (Fin 7)).powersetCard 3) ∧
    ¬ (∀ A ∈ (univ : Finset (Fin 7)).powersetCard 3, ∀ B ∈ (univ : Finset (Fin 7)).powersetCard 3,
      A ≠ B → #(A ∩ B) < 2) := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have := h {0, 1, 2} (by decide +kernel) {0, 1, 3} (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel

end GraphClassics.JohnsonBound
