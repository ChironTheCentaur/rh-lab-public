import GraphClassics.HammingBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Plotkin bound

A `q`-ary code of length `n` with minimum distance at least `d` has
`|C| (q d - (q - 1) n) ≤ q d` (Plotkin 1960): `card_mul_le_of_le_dist`. When `q d > (q - 1) n` this
bounds `|C| ≤ q d / (q d - (q - 1) n)`; for binary codes, `|C| ≤ 2d / (2d - n)` when `2d > n`.

## Proof

Sum `dist c c'` over all ordered pairs of codewords. Pairs with `c ≠ c'` give at least
`|C| (|C| - 1) d`. Coordinate by coordinate, if `m_a` codewords have letter `a` at position `i`, then
`|C|² - ∑_a m_a²` pairs differ there, and `q ∑_a m_a² ≥ |C|²` by Cauchy–Schwarz, so the sum is at
most `n |C|² (q - 1) / q`.
-/

open Finset

open GraphClassics.Hamming in
/-- **Plotkin bound**: a code of length `n` over `q` letters with minimum distance at least `d` has
`|C| (q d - (q - 1) n) ≤ q d`. -/
theorem card_mul_le_of_le_dist {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] (C : Finset (ι → A)) (d : ℕ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → d ≤ dist c c') :
    (#C : ℤ) * (Fintype.card A * d - (Fintype.card A - 1) * Fintype.card ι) ≤
      Fintype.card A * d := by
  set q := Fintype.card A
  set n := Fintype.card ι
  set N := #C
  -- `m i a` codewords have letter `a` at position `i`
  let m : ι → A → ℕ := fun i a => #(C.filter fun c => c i = a)
  have hm : ∀ i, ∑ a, m i a = N := fun i => (card_eq_sum_card_fiberwise fun c _ =>
    mem_univ (c i)).symm
  -- pairs agreeing at `i`
  have hagree : ∀ i, ∑ c ∈ C, ∑ c' ∈ C, (if c i = c' i then 1 else 0 : ℤ) =
      ∑ a, (m i a : ℤ) ^ 2 := by
    intro i
    have h1 : ∀ c ∈ C, ∑ c' ∈ C, (if c i = c' i then 1 else 0 : ℤ) = m i (c i) := by
      intro c _
      rw [sum_boole]
      simp only [m, eq_comm]
    rw [sum_congr rfl h1, ← sum_fiberwise C (fun c => c i)]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, nsmul_eq_mul, sq]
  -- Cauchy–Schwarz per coordinate
  have hcs : ∀ i, (N : ℤ) ^ 2 ≤ q * ∑ a, (m i a : ℤ) ^ 2 := by
    intro i
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset A)) (f := fun a => (m i a : ℤ))
    rw [← Nat.cast_sum, hm i, card_univ] at this
    exact this
  -- distance as `n` minus agreements
  have hdist : ∀ c c' : ι → A, (dist c c' : ℤ) = n - ∑ i, (if c i = c' i then 1 else 0 : ℤ) := by
    intro c c'
    have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => c i = c' i)
    rw [card_univ] at this
    rw [sum_boole, dist]
    simp only [ne_eq]
    omega
  -- the total of all distances
  set S := ∑ c ∈ C, ∑ c' ∈ C, (dist c c' : ℤ)
  have hS : S = N * N * n - ∑ i, ∑ a, (m i a : ℤ) ^ 2 := by
    have hswap : ∑ c ∈ C, ∑ c' ∈ C, ∑ i, (if c i = c' i then 1 else 0 : ℤ) =
        ∑ i, ∑ c ∈ C, ∑ c' ∈ C, (if c i = c' i then 1 else 0 : ℤ) := by
      calc _ = ∑ c ∈ C, ∑ i, ∑ c' ∈ C, (if c i = c' i then 1 else 0 : ℤ) :=
            sum_congr rfl fun c _ => sum_comm
        _ = _ := sum_comm
    simp only [S, hdist, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [hswap, sum_congr rfl fun i _ => hagree i]
    ring
  -- distinct pairs are far apart
  have hlow : (N : ℤ) * ((N - 1) * d) ≤ S := by
    rw [show (N : ℤ) * ((N - 1) * d) = ∑ _c ∈ C, ((N - 1) * d : ℤ) by
      rw [sum_const, nsmul_eq_mul]]
    refine sum_le_sum fun c hc => ?_
    rw [← add_sum_erase C _ hc]
    have h0 : (dist c c : ℤ) = 0 := by simp [dist]
    have := card_nsmul_le_sum (C.erase c) (fun c' => (dist c c' : ℤ)) (d : ℤ) fun c' hc' => by
      have := hC c hc c' (mem_of_mem_erase hc') (ne_of_mem_erase hc').symm
      exact_mod_cast this
    rw [nsmul_eq_mul, card_erase_of_mem hc, Nat.cast_sub (card_pos.2 ⟨c, hc⟩)] at this
    push_cast at this
    linarith
  have hsumcs : (n : ℤ) * N ^ 2 ≤ q * ∑ i, ∑ a, (m i a : ℤ) ^ 2 := by
    rw [mul_sum]
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => hcs i
    rwa [sum_const, card_univ, nsmul_eq_mul] at this
  have hmain : (N : ℤ) * ((N - 1) * (q * d)) ≤ N * ((q - 1) * n * N) := by
    have h1 : (q : ℤ) * (N * ((N - 1) * d)) ≤ q * S :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    rw [hS] at h1
    nlinarith
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hN]; simp; positivity
  · have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    have := le_of_mul_le_mul_left hmain hN'
    nlinarith
