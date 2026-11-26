import Mathlib.Combinatorics.Hindman
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Folkman's theorem

For every finite colouring of `ℕ` and every `k` there are positive integers
`b₀ < b₁ < ⋯ < b_{k-1}` whose nonempty subset sums all have one colour (Folkman; published by
Graham, Rothschild and Spencer, and found independently by Rado and Sanders). The case `k = 2`
contains Schur's theorem.

* `GraphClassics.Folkman.exists_FS`: a nonempty finite subsum of a stream is a finite sum in the
  sense of Mathlib's `Hindman.FS`.
* `GraphClassics.Folkman.bsum_strictMono`, `block_disjoint`: summing a stream of positive integers
  over consecutive blocks, each longer than the previous block's sum, gives a strictly increasing
  sequence.
* `GraphClassics.Folkman.folkman`: the theorem.
* `GraphClassics.Folkman.parity_example`: `2, 4` under parity.
* `GraphClassics.Folkman.id_control`: with infinitely many colours it fails for `k = 2`.

## Proof

Mathlib's Hindman theorem (`Hindman.exists_FS_of_finite_cover`, on `ℕ+`) gives a stream `a`
whose finite sums all have one colour. Its entries may repeat, so the `bᵢ` are sums of `a` over
consecutive disjoint blocks, the block for `bᵢ₊₁` having length `bᵢ + 1`, which makes
`bᵢ₊₁ > bᵢ`. A subset sum of the `bᵢ` is a sum of `a` over a union of blocks, hence a finite sum.
-/

open Finset Hindman

namespace GraphClassics.Folkman

/-- Every nonempty finite subsum of a stream of positive integers is a finite sum in Hindman's
sense (`Hindman.FS`). -/
theorem exists_FS : ∀ (N : ℕ) (a : Stream' ℕ+) (S : Finset ℕ), S.Nonempty → S ⊆ range N →
    ∃ m, FS a m ∧ (m : ℕ) = ∑ i ∈ S, (a.get i : ℕ)
  | 0, a, S, hS, hN => by
    obtain ⟨x, hx⟩ := hS
    exact absurd (hN hx) (by simp)
  | N + 1, a, S, hS, hN => by
    set T := (S.erase 0).image (· - 1)
    have hST : S.erase 0 = T.map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [T, mem_map, mem_image, mem_erase, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hx0, hx⟩
        exact ⟨x - 1, ⟨x, ⟨hx0, hx⟩, rfl⟩, by omega⟩
      · rintro ⟨y, ⟨z, ⟨hz0, hz⟩, rfl⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        rwa [show (z - 1).succ = z by omega]
    have hTN : T ⊆ range N := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      have h1 := hN (mem_of_mem_erase hz)
      have h2 := ne_of_mem_erase hz
      rw [mem_range] at h1 ⊢
      omega
    have hsumT : ∑ i ∈ S.erase 0, (a.get i : ℕ) = ∑ i ∈ T, (a.tail.get i : ℕ) := by
      rw [hST, sum_map]
      rfl
    by_cases h0 : 0 ∈ S
    · rw [← add_sum_erase S _ h0, hsumT]
      rcases T.eq_empty_or_nonempty with hT | hT
      · refine ⟨a.head, FS.head a, ?_⟩
        rw [hT, sum_empty, add_zero]
      · obtain ⟨m, hm, hmv⟩ := exists_FS N a.tail T hT hTN
        exact ⟨a.head + m, FS.cons a m hm, by rw [PNat.add_coe, hmv]⟩
    · have hSe : S.erase 0 = S := erase_eq_of_notMem h0
      rw [← hSe, hsumT]
      have hT : T.Nonempty := (hSe ▸ hS).image _
      obtain ⟨m, hm, hmv⟩ := exists_FS N a.tail T hT hTN
      exact ⟨m, FS.of_tail a m hm, hmv⟩

/-- Blocks of a stream: block `i` starts at `(blocks f i).1` and has length `(blocks f i).2`;
each block is one longer than the sum over the block before it. -/
def blocks (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 => ((blocks f i).1 + (blocks f i).2,
      (∑ j ∈ Ico (blocks f i).1 ((blocks f i).1 + (blocks f i).2), f j) + 1)

/-- The `i`th block. -/
def block (f : ℕ → ℕ) (i : ℕ) : Finset ℕ := Ico (blocks f i).1 ((blocks f i).1 + (blocks f i).2)

/-- The sum of `f` over the `i`th block. -/
def bsum (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ block f i, f j

theorem one_le_len (f : ℕ → ℕ) : ∀ i, 1 ≤ (blocks f i).2
  | 0 => le_rfl
  | i + 1 => by simp only [blocks]; omega

theorem len_le_bsum {f : ℕ → ℕ} (hf : ∀ j, 1 ≤ f j) (i : ℕ) : (blocks f i).2 ≤ bsum f i := by
  calc (blocks f i).2 = ∑ _j ∈ block f i, 1 := by simp [block]
    _ ≤ bsum f i := sum_le_sum fun j _ => hf j

theorem bsum_strictMono {f : ℕ → ℕ} (hf : ∀ j, 1 ≤ f j) : StrictMono (bsum f) :=
  strictMono_nat_of_lt_succ fun i => by
    have h := len_le_bsum hf (i + 1)
    simp only [blocks] at h
    exact lt_of_lt_of_le (Nat.lt_succ_self _) h

theorem end_le_start (f : ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    (blocks f i).1 + (blocks f i).2 ≤ (blocks f j).1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · have := ih h; simp only [blocks]; omega
    · subst h; simp only [blocks]; rfl

theorem block_disjoint (f : ℕ → ℕ) {i j : ℕ} (hij : i ≠ j) : Disjoint (block f i) (block f j) := by
  rw [disjoint_left]
  intro x hxi hxj
  simp only [block, mem_Ico] at hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have := end_le_start f h; omega
  · have := end_le_start f h; omega

/-- **Folkman's theorem** (Folkman–Rado–Sanders): for every finite colouring of `ℕ` and every
`k` there are positive integers `b₀ < b₁ < ⋯ < b_{k-1}` all of whose nonempty subset sums have
one colour. -/
theorem folkman {r : ℕ} (χ : ℕ → Fin r) (k : ℕ) :
    ∃ b : Fin k → ℕ, StrictMono b ∧ (∀ i, 0 < b i) ∧
      ∃ c, ∀ S : Finset (Fin k), S.Nonempty → χ (∑ i ∈ S, b i) = c := by
  classical
  have hcov : (⊤ : Set ℕ+) ⊆ ⋃₀ Set.range fun c : Fin r => {m : ℕ+ | χ m = c} :=
    fun m _ => Set.mem_sUnion.mpr ⟨_, ⟨χ m, rfl⟩, rfl⟩
  obtain ⟨_, ⟨c, rfl⟩, a, ha⟩ := exists_FS_of_finite_cover _ (Set.finite_range _) hcov
  set f : ℕ → ℕ := fun j => (a.get j : ℕ)
  have hf : ∀ j, 1 ≤ f j := fun j => (a.get j).pos
  refine ⟨fun i => bsum f i, (bsum_strictMono hf).comp Fin.val_strictMono,
    fun i => lt_of_lt_of_le (one_le_len f i) (len_le_bsum hf i), c, fun S hS => ?_⟩
  set U := (S.image Fin.val).biUnion (block f)
  have hsum : ∑ i ∈ S, bsum f i = ∑ j ∈ U, f j := by
    rw [sum_biUnion fun i _ j _ hij => block_disjoint f hij, sum_image Fin.val_injective.injOn]
    rfl
  have hU : U.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    refine ⟨(blocks f i).1, mem_biUnion.mpr ⟨i, mem_image_of_mem _ hi, ?_⟩⟩
    simp only [block, mem_Ico]
    have := one_le_len f i
    omega
  have hUN : U ⊆ range (U.sup id + 1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  obtain ⟨m, hm, hmv⟩ := exists_FS _ a U hU hUN
  have hc : χ m = c := ha m hm
  rw [hsum, ← hmv]
  exact hc

/-- Example: under the parity colouring, `2 < 4` have all subset sums `2, 4, 6` even. -/
theorem parity_example :
    ∀ S : Finset (Fin 2), S.Nonempty → (∑ i ∈ S, ![2, 4] i) % 2 = 0 := by
  decide

/-- Control: with infinitely many colours the theorem fails for `k = 2`. Under the identity
colouring `b₀` and `b₀ + b₁` cannot share a colour when `b₁ > 0`. -/
theorem id_control : ¬ ∃ b : Fin 2 → ℕ, (∀ i, 0 < b i) ∧
    ∃ c, ∀ S : Finset (Fin 2), S.Nonempty → id (∑ i ∈ S, b i) = c := by
  rintro ⟨b, hb, c, h⟩
  have h1 := h {0} (singleton_nonempty _)
  have h2 := h univ univ_nonempty
  simp only [id, sum_singleton, Fin.sum_univ_two] at h1 h2
  have := hb 1
  omega

end GraphClassics.Folkman
