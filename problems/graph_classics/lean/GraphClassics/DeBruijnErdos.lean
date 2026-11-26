import GraphClassics.Fisher

/-!
# The de Bruijn–Erdős theorem

A finite linear space (every two points lie on exactly one line) on `n ≥ 2` points in which no line
contains every point has at least `n` lines (de Bruijn and Erdős 1948):
`card_le_card_lines_of_linear_space`.

## Proof

Represent each point `x` by the set of lines through it. Two distinct points share exactly one line,
so these sets pairwise meet in exactly one element, and they are distinct and nonempty unless all
points lie on one line. Fisher's inequality (`card_le_of_card_inter_eq`, with `λ = 1`, over the
set of lines) gives `n ≤ #lines`.
-/

open Finset

/-- **de Bruijn–Erdős**: if any two of `n ≥ 2` points lie on exactly one line and no line contains
all points, there are at least `n` lines. -/
theorem card_le_card_lines_of_linear_space {α : Type*} [Fintype α] [DecidableEq α]
    (L : Finset (Finset α)) (hn : 2 ≤ Fintype.card α)
    (hpair : ∀ x y : α, x ≠ y → #(L.filter fun l => x ∈ l ∧ y ∈ l) = 1)
    (hnd : ∀ l ∈ L, l ≠ univ) :
    Fintype.card α ≤ #L := by
  let S : α → Finset L := fun x => univ.filter fun l => x ∈ l.1
  have hinter : ∀ x y, x ≠ y → #(S x ∩ S y) = 1 := by
    intro x y hxy
    rw [← hpair x y hxy]
    have : S x ∩ S y = univ.filter fun l : L => x ∈ l.1 ∧ y ∈ l.1 := by
      ext l; simp [S]
    rw [this]
    refine card_bij (fun l _ => l.1) (fun l hl => ?_) (fun l _ l' _ h => Subtype.ext h)
      (fun l hl => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hl
      exact mem_filter.2 ⟨l.2, hl⟩
    · obtain ⟨hlL, hl⟩ := mem_filter.1 hl
      exact ⟨⟨l, hlL⟩, by simpa using hl, rfl⟩
  -- every point lies on a line
  have hne : ∀ x, (S x).Nonempty := by
    intro x
    obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    have := hinter x y (Ne.symm hyx)
    obtain ⟨l, hl⟩ := card_pos.1 (by omega : 0 < #(S x ∩ S y))
    exact ⟨l, (mem_inter.1 hl).1⟩
  -- distinct points have distinct line sets
  have hinj : Function.Injective S := by
    intro x y hSxy
    by_contra hxy
    have h1 := hinter x y hxy
    rw [hSxy, inter_self] at h1
    obtain ⟨l0, hl0⟩ := card_eq_one.1 h1
    -- every point `z` lies on `l0`
    apply hnd l0.1 l0.2
    ext z
    simp only [mem_univ, iff_true]
    by_cases hzy : z = y
    · subst hzy
      have : l0 ∈ S z := hl0 ▸ mem_singleton_self l0
      simpa [S] using this
    · obtain ⟨m, hm⟩ := card_pos.1 (by rw [hinter y z (Ne.symm hzy)]; omega :
        0 < #(S y ∩ S z))
      have hmy : m ∈ S y := (mem_inter.1 hm).1
      rw [hl0, mem_singleton] at hmy
      have hmz := (mem_inter.1 hm).2
      rw [hmy] at hmz
      simpa [S] using hmz
  have hF := card_le_of_card_inter_eq (univ.image S) 1 le_rfl
    (fun A hA => by obtain ⟨x, -, rfl⟩ := mem_image.1 hA; exact hne x)
    (fun A hA B hB hAB => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hA
      obtain ⟨y, -, rfl⟩ := mem_image.1 hB
      exact hinter x y fun h => hAB (h ▸ rfl))
  rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at hF
