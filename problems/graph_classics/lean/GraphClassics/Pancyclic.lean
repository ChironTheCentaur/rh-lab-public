import GraphClassics.Camion

/-!
# Strong tournaments are pancyclic

A strongly connected tournament on `n ≥ 3` vertices has a cycle of every length `ℓ` with
`3 ≤ ℓ ≤ n` (Harary and Moser 1966; Moon 1966 strengthened it to every vertex):
`GraphClassics.Camion.exists_cycle_of_length_of_strongly_connected`.

A cycle of length `ℓ` is a sequence `f 0, f 1, …, f ℓ = f 0` with `R (f t) (f (t + 1))` and
`f` injective on `[0, ℓ)`, as in `GraphClassics.Camion`.

## Proof

A tournament with a cycle has a triangle: on a longer cycle `f 0 → f 1 → f 2 → ⋯`, either
`f 2 → f 0` closes a triangle or the chord `f 0 → f 2` skips `f 1` and gives a shorter cycle.
A cycle that misses a vertex of a strong tournament can be lengthened by one (`Camion.grow`,
the step of Camion's theorem), so from the triangle every length up to `n` is reached.
-/

namespace GraphClassics.Camion

variable {V : Type*} {R : V → V → Prop}

/-- A tournament with a cycle of length at least `3` has a triangle. -/
lemma exists_triangle (htot : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∀ m (f : ℕ → V), IsCyc R m f → 3 ≤ m → ∃ g, IsCyc R 3 g := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro f h hm3
  obtain ⟨hm, hR, hcl, hinj⟩ := h
  have inj : ∀ p q, p < m → q < m → f p = f q → p = q := fun p q hp hq hpq => hinj hp hq hpq
  rcases Nat.lt_or_ge m 4 with hm4 | hm4
  · obtain rfl : m = 3 := by omega
    exact ⟨f, hm, hR, hcl, hinj⟩
  by_cases h20 : R (f 2) (f 0)
  · refine ⟨fun t => if t = 3 then f 0 else f t, by omega, fun t ht => ?_, by simp, ?_⟩
    · obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      · simpa using hR 0 (by omega)
      · simpa using hR 1 (by omega)
      · simpa using h20
    · intro a ha b hb hab
      simp only [Set.mem_Iio] at ha hb
      simp only [show a ≠ 3 by omega, show b ≠ 3 by omega, ↓reduceIte] at hab
      exact inj a b (by omega) (by omega) hab
  · have h02 : R (f 0) (f 2) :=
      (htot _ _ (fun h' => by have := inj 0 2 (by omega) (by omega) h'; omega)).resolve_right h20
    refine ih (m - 1) (by omega) (fun t => if t = 0 then f 0 else f (t + 1))
      ⟨by omega, fun t ht => ?_, ?_, fun a ha b hb hab => ?_⟩ (by omega)
    · by_cases ht0 : t = 0
      · subst ht0; simpa using h02
      · simp only [ht0, show t + 1 ≠ 0 by omega, ↓reduceIte]
        exact hR (t + 1) (by omega)
    · simp only [show m - 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_add_cancel (by omega : 1 ≤ m), hcl]
    · simp only [Set.mem_Iio] at ha hb
      simp only at hab
      split_ifs at hab with h1 h2 h2
      · omega
      · have := inj 0 (b + 1) (by omega) (by omega) hab; omega
      · have := inj (a + 1) 0 (by omega) (by omega) hab; omega
      · have := inj (a + 1) (b + 1) (by omega) (by omega) hab; omega

/-- A cycle shorter than the vertex count misses a vertex. -/
lemma exists_not_mem [Fintype V] {m : ℕ} {f : ℕ → V} (hm : m < Fintype.card V) :
    ∃ v, ∀ t < m, f t ≠ v := by
  classical
  by_contra hcov
  push Not at hcov
  have : Fintype.card V ≤ m :=
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ ((Finset.range m).image f).card := Finset.card_le_card fun v _ => by
          obtain ⟨t, ht, rfl⟩ := hcov v
          exact Finset.mem_image_of_mem f (Finset.mem_range.2 ht)
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m
  omega

/-- **Strong tournaments are pancyclic** (Harary–Moser 1966). A strongly connected tournament
has a cycle `f 0 → f 1 → ⋯ → f ℓ = f 0` through `ℓ` distinct vertices for every `ℓ` with
`3 ≤ ℓ ≤ card V`. -/
theorem exists_cycle_of_length_of_strongly_connected [Fintype V]
    (htot : ∀ x y, x ≠ y → R x y ∨ R y x) (hasym : ∀ x y, R x y → ¬ R y x)
    (hstrong : ∀ x y, x ≠ y → Relation.TransGen R x y) {ℓ : ℕ} (h3 : 3 ≤ ℓ)
    (hℓ : ℓ ≤ Fintype.card V) :
    ∃ f : ℕ → V, (∀ t < ℓ, R (f t) (f (t + 1))) ∧ f ℓ = f 0 ∧ Set.InjOn f (Set.Iio ℓ) := by
  classical
  have hirr : ∀ x, ¬ R x x := fun x hx => hasym x x hx hx
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  obtain ⟨m₀, f₀, h₀⟩ := exists_cyc ⟨x, (hstrong x y hxy).trans (hstrong y x hxy.symm)⟩
  have hm₀ : 3 ≤ m₀ := by
    have h2 := two_le hirr h₀
    by_contra hlt
    obtain rfl : m₀ = 2 := by omega
    have a := h₀.2.1 0 (by omega)
    have b := h₀.2.1 1 (by omega)
    rw [h₀.2.2.1] at b
    exact hasym _ _ a b
  obtain ⟨g₃, hg₃⟩ := exists_triangle htot m₀ f₀ h₀ hm₀
  suffices ∃ f, IsCyc R ℓ f by
    obtain ⟨f, hf⟩ := this
    exact ⟨f, hf.2.1, hf.2.2.1, hf.2.2.2⟩
  induction ℓ, h3 using Nat.le_induction with
  | base => exact ⟨g₃, hg₃⟩
  | succ k hk ih =>
    obtain ⟨f, hf⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := exists_not_mem (f := f) (by omega : k < Fintype.card V)
    exact grow hirr htot hstrong hf hv

end GraphClassics.Camion
