import GraphClassics.Schnirelmann
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Schnirelmann's basis theorem

A set `A ⊆ ℕ` with `0 ∈ A` and positive Schnirelmann density is an additive basis of finite order:
some `k`-fold sumset `k • A` (Mathlib's pointwise `nsmul`) is all of `ℕ`
(`GraphClassics.SchnirelmannBasis.exists_nsmul_eq_univ`). Positive density is stated in counting
form, `n ≤ q · |A ∩ [1, n]|` for every `n` and some `q`, because Mathlib's
`schnirelmannDensity` takes values in `ℝ`, which is not built here.

`GraphClassics.SchnirelmannBasis.mem_add_of_le` is the counting form of Mathlib's
`add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity`, for a single `n`.

## Proof

With `α = 1/q`, Schnirelmann's inequality (`GraphClassics.Schnirelmann.schnirelmann`) applied to
`(k + 1) • A = k • A + A` gives density at least `1 - (1 - α)^(k + 1)` for `(k + 1) • A`. The
Bernoulli-type bound `(1 - α)^k (1 + k α) ≤ 1` at `k = q` makes this at least `1/2`, and two sets
containing `0` whose counts on `[1, n]` add up to `n` sum to a set containing `n`: otherwise
`A ∩ [1, n)` and `n - (B ∩ [1, n))` would be disjoint subsets of `[1, n)` with `n` elements.
-/

open Finset Pointwise Classical

namespace GraphClassics.SchnirelmannBasis

/-- If `0 ∈ A ∩ B` and `A`, `B` together contain at least `n` of the numbers `1, …, n` (counted
with multiplicity), then `n ∈ A + B`. -/
lemma mem_add_of_le (A B : Set ℕ) (hA : 0 ∈ A) (hB : 0 ∈ B) (n : ℕ)
    (h : n ≤ #((Icc 1 n).filter (· ∈ A)) + #((Icc 1 n).filter (· ∈ B))) : n ∈ A + B := by
  by_cases hnA : n ∈ A
  · exact ⟨n, hnA, 0, hB, add_zero n⟩
  by_cases hnB : n ∈ B
  · exact ⟨0, hA, n, hnB, zero_add n⟩
  set sA := (Icc 1 n).filter (· ∈ A)
  set sB := ((Icc 1 n).filter (· ∈ B)).image (n - ·)
  have hsB : #sB = #((Icc 1 n).filter (· ∈ B)) := by
    refine card_image_of_injOn fun x hx y hy hxy => ?_
    simp only [mem_coe, mem_filter, mem_Icc] at hx hy
    have hxy' : n - x = n - y := hxy
    omega
  have hA' : sA ⊆ Ico 1 n := fun x hx => by
    simp only [sA, mem_filter, mem_Icc] at hx
    have : x ≠ n := fun h => hnA (h ▸ hx.2)
    simp only [mem_Ico]
    omega
  have hB' : sB ⊆ Ico 1 n := fun x hx => by
    simp only [sB, mem_image, mem_filter, mem_Icc] at hx
    obtain ⟨b, ⟨⟨hb1, hbn⟩, hbB⟩, rfl⟩ := hx
    have : b ≠ n := fun h => hnB (h ▸ hbB)
    simp only [mem_Ico]
    omega
  have hnd : ¬ Disjoint sA sB := by
    intro hd
    have h1 := card_le_card (union_subset hA' hB')
    rw [card_union_of_disjoint hd, hsB, Nat.card_Ico] at h1
    have : 1 ≤ n := by
      by_contra h0
      exact hnA (by rw [show n = 0 by omega]; exact hA)
    omega
  rw [not_disjoint_iff] at hnd
  obtain ⟨x, hxA, hxB⟩ := hnd
  simp only [sA, sB, mem_image, mem_filter, mem_Icc] at hxA hxB
  obtain ⟨b, ⟨⟨hb1, hbn⟩, hbB⟩, rfl⟩ := hxB
  exact ⟨n - b, hxA.2, b, hbB, show n - b + b = n by omega⟩

lemma zero_mem_nsmul {A : Set ℕ} (hA0 : 0 ∈ A) : ∀ k : ℕ, (0 : ℕ) ∈ k • A
  | 0 => by simp
  | k + 1 => by rw [succ_nsmul]; exact ⟨0, zero_mem_nsmul hA0 k, 0, hA0, rfl⟩

/-- The Bernoulli-type bound `(1 - α)^k (1 + k α) ≤ 1` for `0 ≤ α ≤ 1`. -/
lemma pow_mul_le_one {α : ℚ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∀ k : ℕ, (1 - α) ^ k * (1 + k * α) ≤ 1
  | 0 => by simp
  | k + 1 => by
    have ih := pow_mul_le_one h0 h1 k
    have hp : 0 ≤ (1 - α) ^ k := pow_nonneg (by linarith) k
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    push_cast
    have : (1 - α) * (1 + (k + 1) * α) ≤ 1 + k * α := by
      nlinarith [mul_nonneg (add_nonneg hk zero_le_one) (mul_nonneg h0 h0)]
    calc (1 - α) ^ (k + 1) * (1 + (k + 1) * α) = (1 - α) ^ k * ((1 - α) * (1 + (k + 1) * α)) := by
          ring
      _ ≤ (1 - α) ^ k * (1 + k * α) := mul_le_mul_of_nonneg_left this hp
      _ ≤ 1 := ih

/-- **Schnirelmann's basis theorem**: if `0 ∈ A` and `A` has positive Schnirelmann density, here
`n ≤ q · |A ∩ [1, n]|` for all `n`, then every natural number is a sum of `k` elements of `A` for
some fixed `k`. -/
theorem exists_nsmul_eq_univ (A : Set ℕ) (hA0 : 0 ∈ A) (q : ℕ)
    (hA : ∀ n : ℕ, n ≤ q * #((Icc 1 n).filter (· ∈ A))) : ∃ k : ℕ, k • A = Set.univ := by
  have hq : 1 ≤ q := by
    have := hA 1
    by_contra h
    simp only [show q = 0 by omega, zero_mul] at this
    omega
  set α : ℚ := 1 / q with hα
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq
  have hαq : α * q = 1 := by rw [hα]; field_simp
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hqpos]
    exact_mod_cast hq
  have hAα : ∀ n : ℕ, α * n ≤ #((Icc 1 n).filter (· ∈ A)) := by
    intro n
    have h := hA n
    have h' : (n : ℚ) ≤ q * #((Icc 1 n).filter (· ∈ A)) := by exact_mod_cast h
    calc α * n ≤ α * (q * #((Icc 1 n).filter (· ∈ A))) := mul_le_mul_of_nonneg_left h' hα0
      _ = #((Icc 1 n).filter (· ∈ A)) := by rw [← mul_assoc, hαq, one_mul]
  have hdens : ∀ k : ℕ, ∀ n : ℕ,
      (1 - (1 - α) ^ (k + 1)) * n ≤ #((Icc 1 n).filter (· ∈ (k + 1) • A)) := by
    intro k
    induction k with
    | zero => intro n; simpa [one_nsmul] using hAα n
    | succ k ih =>
      intro n
      have h := GraphClassics.Schnirelmann.schnirelmann ((k + 1) • A) A (zero_mem_nsmul hA0 _)
        hA0 (1 - (1 - α) ^ (k + 1)) α ih hAα n
      rw [show (k + 1 + 1) • A = (k + 1) • A + A from succ_nsmul A (k + 1)]
      calc (1 - (1 - α) ^ (k + 1 + 1)) * n
          = (1 - (1 - α) ^ (k + 1) + α - (1 - (1 - α) ^ (k + 1)) * α) * n := by ring
        _ ≤ _ := h
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hhalf : (1 - α) ^ (k + 1) * 2 ≤ 1 := by
    have h := pow_mul_le_one hα0 hα1 (k + 1)
    have : ((k + 1 : ℕ) : ℚ) * α = 1 := by rw [mul_comm]; exact hαq
    rwa [this, show (1 : ℚ) + 1 = 2 by norm_num] at h
  refine ⟨(k + 1) + (k + 1), ?_⟩
  rw [add_nsmul, Set.eq_univ_iff_forall]
  intro n
  apply mem_add_of_le _ _ (zero_mem_nsmul hA0 _) (zero_mem_nsmul hA0 _) n
  have h := hdens k n
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have h2 : (n : ℚ) ≤ (#((Icc 1 n).filter (· ∈ (k + 1) • A)) : ℚ) +
      #((Icc 1 n).filter (· ∈ (k + 1) • A)) := by nlinarith
  exact_mod_cast h2

end GraphClassics.SchnirelmannBasis
