import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# The Erdős–Turán bound for Sidon sets

A finite set `A ⊆ ℕ` is a *Sidon set* if all sums `a + b` (`a, b ∈ A`) are distinct up to order.
Erdős and Turán (1941) showed that a Sidon set in `{0, …, n - 1}` has at most
`√n + O(n^{1/4})` elements. Their argument, in the form refined by Lindström (1969), is the
window-counting inequality proved here:

* `GraphClassics.Sidon.erdosTuran`: if `A ⊆ {0, …, n - 1}` is Sidon and `k = #A`, then for
  every `u`, `k² u ≤ (n + u - 1) (k + u - 1)`.
* `GraphClassics.Sidon.card_le_of_le_pow_four`: with `u = m³`, a Sidon set in
  `{0, …, n - 1}` with `n ≤ m⁴` has at most `m² + m` elements, i.e. `#A ≤ √n + n^{1/4}`
  when `n` is a fourth power.

## Proof

Slide a window of length `u` over `{0, …, n + u - 2}`; window `j` holds the points
`x ∈ A` with `x ≤ j < x + u`, and `s_j` counts them. Every point lies in exactly `u`
windows, so `∑ s_j = k u`. A pair `a ≤ b` shares `a + u - b` windows, so
`∑ s_j² = k u + 2 ∑_{a < b} (u - (b - a))`. Because `A` is Sidon, the differences `b - a`
are distinct, so the last sum is at most `∑_{e = 1}^{u - 1} (u - e) = u (u - 1) / 2`.
Cauchy–Schwarz on the `n + u - 1` windows gives `(k u)² ≤ (n + u - 1) (k u + u (u - 1))`.
-/

open Finset

namespace GraphClassics.Sidon

/-- `A` is a Sidon set: `a + b = c + d` with all four in `A` forces `{a, b} = {c, d}`. -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

instance (A : Finset ℕ) : Decidable (IsSidon A) := by unfold IsSidon; infer_instance

/-- Window indicator: `x` lies in window `j`, the interval `[j + 1 - u, j]`. -/
def w (u x j : ℕ) : ℕ := if x ≤ j ∧ j < x + u then 1 else 0

/-- Number of windows shared by `a` and `b`. -/
def P (n u a b : ℕ) : ℕ := ∑ j ∈ range (n + u - 1), w u a j * w u b j

theorem P_comm (n u a b : ℕ) : P n u a b = P n u b a := by
  unfold P; exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Two points `a ≤ b < n` share `a + u - b` windows. -/
theorem P_eq {n u a b : ℕ} (hab : a ≤ b) (hb : b < n) : P n u a b = a + u - b := by
  unfold P w
  have : ∀ j, (if a ≤ j ∧ j < a + u then 1 else 0) * (if b ≤ j ∧ j < b + u then 1 else 0)
      = if j ∈ Ico b (a + u) then 1 else 0 := by
    intro j
    simp only [mem_Ico]
    split_ifs <;> omega
  simp only [this]
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter,
    inter_eq_right.mpr (fun j hj => by simp only [mem_Ico, mem_range] at hj ⊢; omega),
    Nat.card_Ico]

/-- Every point `x < n` lies in exactly `u` windows. -/
theorem sum_w {n u x : ℕ} (hx : x < n) : ∑ j ∈ range (n + u - 1), w u x j = u := by
  have h := P_eq (u := u) (le_refl x) hx
  unfold P at h
  rw [show x + u - x = u by omega] at h
  refine Eq.trans (sum_congr rfl fun j _ => ?_) h
  unfold w; split_ifs <;> simp

/-- `∑_{k < v} (v - k) = v (v + 1) / 2`. -/
theorem sum_range_sub_mul_two (v : ℕ) : (∑ k ∈ range v, (v - k)) * 2 = v * (v + 1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ, show v + 1 - v = 1 by omega,
      sum_congr rfl (g := fun k => (v - k) + 1) (fun k hk => by
        simp only [mem_range] at hk; omega),
      sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    have := ih
    nlinarith

/-- `2 ∑_{e = 1}^{u - 1} (u - e) = u (u - 1)`. -/
theorem sum_Ico_mul_two (u : ℕ) : (∑ e ∈ Ico 1 u, (u - e)) * 2 = u * (u - 1) := by
  rcases u with _ | v
  · simp
  · rw [sum_Ico_eq_sum_range, show v + 1 - 1 = v by omega,
      sum_congr rfl (g := fun k => v - k) (fun k _ => by omega), sum_range_sub_mul_two, mul_comm]

/-- Off the diagonal the shared-window counts total at most `u (u - 1)`. -/
theorem sum_offDiag_le {A : Finset ℕ} {n u : ℕ} (hS : IsSidon A) (hA : ∀ a ∈ A, a < n) :
    ∑ p ∈ A.offDiag, P n u p.1 p.2 ≤ u * (u - 1) := by
  set L := A.offDiag.filter (fun p => p.1 < p.2)
  have hsplit := sum_filter_add_sum_filter_not A.offDiag (fun p => p.1 < p.2)
    (fun p => P n u p.1 p.2)
  have hswap : ∑ p ∈ A.offDiag.filter (fun p => ¬ p.1 < p.2), P n u p.1 p.2
      = ∑ p ∈ L, P n u p.1 p.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro p hp
      simp only [mem_filter, mem_offDiag, L] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, by
        rcases p with ⟨a, b⟩; simp only [Prod.fst_swap, Prod.snd_swap] at *; omega⟩
    · intro p hp
      simp only [mem_filter, mem_offDiag, L] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, by
        rcases p with ⟨a, b⟩; simp only [Prod.fst_swap, Prod.snd_swap] at *; omega⟩
    · intro p _; exact P_comm n u p.1 p.2
  -- On `L` the count is a function of the difference, which is injective there.
  have hL : ∑ p ∈ L, P n u p.1 p.2 ≤ ∑ e ∈ Ico 1 u, (u - e) := by
    have hrw : ∑ p ∈ L, P n u p.1 p.2 = ∑ p ∈ L, (u - (p.2 - p.1)) := by
      refine sum_congr rfl fun p hp => ?_
      simp only [mem_filter, mem_offDiag, L] at hp
      rw [P_eq hp.2.le (hA _ hp.1.2.1)]; omega
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) L := by
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
      simp only [mem_coe, mem_filter, mem_offDiag, L] at hp hq h
      have hsum : b + c = d + a := by omega
      rcases hS b hp.1.2.1 c hq.1.1 d hq.1.2.1 a hp.1.1 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · omega
    rw [hrw, ← sum_image (f := fun e => u - e) hinj,
      ← sum_filter_of_ne (p := fun e => e < u) (fun e _ he => by omega)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro e he
    simp only [mem_filter, mem_image, L, mem_offDiag] at he
    obtain ⟨⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩, hu⟩ := he
    simp only [mem_Ico] at hab ⊢; omega
  have h2 := sum_Ico_mul_two u
  have e : ∑ p ∈ A.offDiag, P n u p.1 p.2 = ∑ p ∈ L, P n u p.1 p.2 + ∑ p ∈ L, P n u p.1 p.2 := by
    rw [← hsplit, hswap]
  rw [e]
  omega

/-- **Erdős–Turán (1941), in Lindström's form.** A Sidon set `A ⊆ {0, …, n - 1}` with
`k = #A` satisfies `k² u ≤ (n + u - 1) (k + u - 1)` for every `u`. -/
theorem erdosTuran {A : Finset ℕ} {n : ℕ} (hS : IsSidon A) (hA : ∀ a ∈ A, a < n) (u : ℕ) :
    #A ^ 2 * u ≤ (n + u - 1) * (#A + u - 1) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  set s : ℕ → ℕ := fun j => ∑ a ∈ A, w u a j
  have hsum : ∑ j ∈ range (n + u - 1), s j = #A * u := by
    simp only [s]
    rw [sum_comm, sum_congr rfl (fun a ha => sum_w (hA a ha)), sum_const, smul_eq_mul]
  have hsq : ∑ j ∈ range (n + u - 1), s j ^ 2 = ∑ p ∈ A ×ˢ A, P n u p.1 p.2 := by
    simp only [s, sq, sum_mul_sum, P]
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
  have hdiag : ∑ p ∈ A.diag, P n u p.1 p.2 = #A * u := by
    rw [sum_congr rfl (g := fun _ => u) (fun p hp => by
      rw [mem_diag] at hp; rw [← hp.2, P_eq le_rfl (hA _ hp.1)]; omega),
      sum_const, diag_card, smul_eq_mul]
  have hsplit : ∑ p ∈ A ×ˢ A, P n u p.1 p.2
      = ∑ p ∈ A.diag, P n u p.1 p.2 + ∑ p ∈ A.offDiag, P n u p.1 p.2 := by
    rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag A)]
  have hoff := sum_offDiag_le (u := u) hS hA
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (n + u - 1)) (f := s)
  rw [hsum, hsq, hsplit, hdiag, card_range] at hcs
  have key : u * (#A ^ 2 * u) ≤ u * ((n + u - 1) * (#A + u - 1)) := by
    calc u * (#A ^ 2 * u) = (#A * u) ^ 2 := by ring
      _ ≤ (n + u - 1) * (#A * u + ∑ p ∈ A.offDiag, P n u p.1 p.2) := hcs
      _ ≤ (n + u - 1) * (#A * u + u * (u - 1)) := by gcongr
      _ = u * ((n + u - 1) * (#A + u - 1)) := by
        rw [show #A + u - 1 = #A + (u - 1) by omega]; ring
  exact Nat.le_of_mul_le_mul_left key hu

/-- **Erdős–Turán with `u = m³`.** A Sidon set in `{0, …, n - 1}` with `n ≤ m⁴` has at most
`m² + m` elements. -/
theorem card_le_of_le_pow_four {A : Finset ℕ} {n m : ℕ} (hS : IsSidon A)
    (hA : ∀ a ∈ A, a < n) (hn : n ≤ m ^ 4) : #A ≤ m ^ 2 + m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : A = ∅ := eq_empty_of_forall_notMem fun a ha => by
      have := hA a ha; simp at hn; omega
    simp [this]
  have h := erdosTuran hS hA (m ^ 3)
  have hm3 : 0 < m ^ 3 := by positivity
  set k := #A
  by_contra hk
  replace hk := not_le.mp hk
  have h1 : k ^ 2 * m ^ 3 ≤ (m ^ 4 + m ^ 3) * (k + m ^ 3) := by
    calc k ^ 2 * m ^ 3 ≤ (n + m ^ 3 - 1) * (k + m ^ 3 - 1) := h
      _ ≤ (m ^ 4 + m ^ 3) * (k + m ^ 3) := by gcongr <;> omega
  have h2 : k ^ 2 ≤ (m + 1) * (k + m ^ 3) := by
    refine Nat.le_of_mul_le_mul_right ?_ hm3
    calc k ^ 2 * m ^ 3 ≤ (m ^ 4 + m ^ 3) * (k + m ^ 3) := h1
      _ = (m + 1) * (k + m ^ 3) * m ^ 3 := by ring
  have hk' : m ^ 2 + m + 1 ≤ k := hk
  zify at h2 hk' hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') (by positivity : (0 : ℤ) ≤ k + m ^ 2),
    pow_pos hm 2, pow_pos hm 3]

/-- A five-element Sidon set inside `{0, …, 12}`. -/
theorem example_sidon : IsSidon {0, 1, 3, 7, 12} := by decide

/-- Control: without the Sidon hypothesis the inequality fails, e.g. for `A = {0, …, 15}`,
`n = 16`, `u = 8`. -/
theorem sidon_control : ¬ (#(range 16) ^ 2 * 8 ≤ (16 + 8 - 1) * (#(range 16) + 8 - 1)) := by
  simp

/-- Control: `{0, …, 15}` is not Sidon. -/
theorem not_sidon_range : ¬ IsSidon (range 16) := by decide

end GraphClassics.Sidon
