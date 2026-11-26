import Mathlib.Combinatorics.Pigeonhole

/-!
# Monochromatic triangles in many colours, and Schur's theorem

* `exists_mono_triangle_of_colouring`: for every number `r` of colours there is `N` such that
  every colouring of the pairs `a < b < N` with `r` colours has a monochromatic triangle (the
  multicolour Ramsey number `R(3; r)` is finite).
* `exists_mono_add_of_colouring` (**Schur 1916**): for every `r` there is `M` such that every
  colouring of the positive integers with `r` colours has `x, y ≥ 1`, `x + y ≤ M`, with `x`, `y`
  and `x + y` all the same colour.

## Proof

Triangles: induction on the number of colours. Take the least vertex `v`; by pigeonhole many of
the others are joined to `v` in one colour `i`. Among those, an edge of colour `i` closes a
triangle with `v`; otherwise they use only the other colours, and induction applies.

Schur: colour the pair `a < b` by the colour of `b - a`. A monochromatic triangle `a < b < d`
gives `x = b - a`, `y = d - b`, `x + y = d - a`.
-/

namespace GraphClassics.Schur

open Finset

/-- A sufficient number of vertices for `k` colours. -/
def bound : ℕ → ℕ
  | 0 => 2
  | k + 1 => (k + 1) * bound k + 2

lemma core : ∀ k (C : Finset ℕ), #C = k → ∀ S : Finset ℕ, bound k ≤ #S → ∀ c : ℕ → ℕ → ℕ,
    (∀ a ∈ S, ∀ b ∈ S, a < b → c a b ∈ C) →
    ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d := by
  intro k
  induction k with
  | zero =>
    intro C hC S hS c hc
    rw [card_eq_zero] at hC
    subst hC
    have h2 : 1 < #S := by simp only [bound] at hS; omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact absurd (hc a ha b hb h) (notMem_empty _)
    · exact absurd (hc b hb a ha h) (notMem_empty _)
  | succ k ih =>
    intro C hC S hS c hc
    have hSne : S.Nonempty := card_pos.mp (by simp only [bound] at hS; omega)
    set v := S.min' hSne
    have hv : v ∈ S := S.min'_mem hSne
    set T := S.erase v
    have hvT : ∀ t ∈ T, v < t := fun t ht =>
      lt_of_le_of_ne (S.min'_le t (mem_of_mem_erase ht)) (ne_of_mem_erase ht).symm
    have hT : #T = #S - 1 := card_erase_of_mem hv
    have hmaps : ∀ t ∈ T, c v t ∈ C := fun t ht => hc v hv t (mem_of_mem_erase ht) (hvT t ht)
    have hlt : #C * (bound k - 1) < #T := by
      have h1 : (k + 1) * (bound k - 1) ≤ (k + 1) * bound k := Nat.mul_le_mul_left _ (by omega)
      simp only [bound] at hS
      rw [hC]
      omega
    obtain ⟨i, hi, hF⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
    set F := T.filter (fun t => c v t = i) with hFdef
    have hFS : ∀ t ∈ F, t ∈ S := fun t ht => mem_of_mem_erase (mem_filter.mp ht).1
    by_cases h : ∃ a ∈ F, ∃ b ∈ F, a < b ∧ c a b = i
    · obtain ⟨a, ha, b, hb, hab, habi⟩ := h
      have hva := (mem_filter.mp ha).2
      have hvb := (mem_filter.mp hb).2
      exact ⟨v, hv, a, hFS a ha, b, hFS b hb, hvT a (mem_filter.mp ha).1, hab,
        by rw [hva, hvb], by rw [hva, habi]⟩
    · push Not at h
      obtain ⟨a, ha, b, hb, d, hd, hab, hbd, h1, h2⟩ :=
        ih (C.erase i) (by rw [card_erase_of_mem hi, hC]; rfl) F (by omega) c
          (fun a ha b hb hab => mem_erase.mpr ⟨h a ha b hb hab, hc a (hFS a ha) b (hFS b hb) hab⟩)
      exact ⟨a, hFS a ha, b, hFS b hb, d, hFS d hd, hab, hbd, h1, h2⟩

end GraphClassics.Schur

open GraphClassics.Schur Finset in
/-- **Multicolour Ramsey for triangles**: for every number `r` of colours there is `N` such that
every `r`-colouring of the pairs `a < b` below `N` has a monochromatic triangle `a < b < d`. -/
theorem exists_mono_triangle_of_colouring (r : ℕ) : ∃ N, ∀ c : ℕ → ℕ → Fin r,
    ∃ a b d, a < b ∧ b < d ∧ d < N ∧ c a b = c a d ∧ c a b = c b d := by
  refine ⟨bound r, fun c => ?_⟩
  obtain ⟨a, ha, b, -, d, hd, hab, hbd, h1, h2⟩ :=
    core r (range r) (card_range r) (range (bound r)) (by simp) (fun a b => (c a b : ℕ))
      (fun a _ b _ _ => mem_range.mpr (c a b).2)
  exact ⟨a, b, d, hab, hbd, mem_range.mp hd, Fin.ext h1, Fin.ext h2⟩

/-- **Schur's theorem**: for every number `r` of colours there is `M` such that every `r`-colouring
of the positive integers has `x, y ≥ 1` with `x + y ≤ M` and `x`, `y`, `x + y` of one colour. -/
theorem exists_mono_add_of_colouring (r : ℕ) : ∃ M, ∀ χ : ℕ → Fin r,
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ M ∧ χ x = χ y ∧ χ x = χ (x + y) := by
  obtain ⟨N, hN⟩ := exists_mono_triangle_of_colouring r
  refine ⟨N, fun χ => ?_⟩
  obtain ⟨a, b, d, hab, hbd, hdN, h1, h2⟩ := hN fun a b => χ (b - a)
  refine ⟨b - a, d - b, by omega, by omega, by omega, ?_, ?_⟩
  · rw [h2]
  · rw [h1]
    congr 1
    omega
