import GraphClassics.King

/-!
# The king chicken theorems

A *king* of a tournament `R` (`GraphClassics.Kings.IsKing`) is a vertex from which every other
vertex is reached in one or two steps.

* `GraphClassics.Kings.isKing_of_mem_in`: a king of the subtournament on the in-neighbours of a
  vertex `v` is a king of the whole tournament.
* `exists_three_kings_of_tournament` (Maurer 1980): a finite tournament in which every vertex
  is beaten by some vertex has at least three kings.
* `card_kings_of_tournament` (Maurer 1980): a nonempty finite tournament has exactly one king
  (when some vertex beats all others) or at least three; never exactly two (nor zero).

## Proof

For the subtournament fact: a vertex outside `v`'s in-neighbourhood and other than `v` is beaten
by `v`, which the king beats. Then take a king `k₁` (Landau), a king `k₂` among the in-neighbours
of `k₁`, and a king `k₃` among the in-neighbours of `k₂`; `k₃ ≠ k₁` because `k₂` beats `k₁`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Kings

open Finset

variable {α : Type*} [Fintype α] (R : α → α → Prop)

/-- `k` reaches every other vertex in one or two steps. -/
def IsKing (k : α) : Prop := ∀ y, y ≠ k → R k y ∨ ∃ z, R k z ∧ R z y

/-- A king of the subtournament on the in-neighbours of `v` is a king of the tournament. -/
lemma isKing_of_mem_in (htot : ∀ x y, x ≠ y → R x y ∨ R y x) (v : α)
    (w : {u // R u v})
    (hw : ∀ y : {u // R u v}, y ≠ w → R w y ∨ ∃ z : {u // R u v}, R w z ∧ R z y) :
    IsKing R w.1 := by
  intro y hy
  by_cases hyv : R y v
  · rcases hw ⟨y, hyv⟩ (fun h => hy (congrArg Subtype.val h)) with h | ⟨z, hz1, hz2⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz1, hz2⟩
  · by_cases hyv' : y = v
    · subst hyv'
      exact Or.inl w.2
    · exact Or.inr ⟨v, w.2, (htot v y (Ne.symm hyv')).resolve_right hyv⟩

lemma exists_king_in (hirr : ∀ x, ¬ R x x) (htot : ∀ x y, x ≠ y → R x y ∨ R y x) (v : α)
    (hv : ∃ u, R u v) : ∃ w, R w v ∧ IsKing R w := by
  classical
  obtain ⟨u, hu⟩ := hv
  have : Nonempty {u // R u v} := ⟨⟨u, hu⟩⟩
  obtain ⟨w, hw⟩ := exists_king_of_tournament (fun a b : {u // R u v} => R a b)
    (fun x => hirr x) (fun x y hxy => htot x y (fun h => hxy (Subtype.ext h)))
  exact ⟨w.1, w.2, isKing_of_mem_in R htot v w hw⟩

end GraphClassics.Kings

open GraphClassics.Kings in
/-- **Three kings** (Maurer 1980). In a nonempty finite tournament where every vertex is beaten
by some vertex, there are three distinct kings. -/
theorem exists_three_kings_of_tournament {α : Type*} [Fintype α] [Nonempty α]
    (R : α → α → Prop) (hirr : ∀ x, ¬ R x x) (htot : ∀ x y, x ≠ y → R x y ∨ R y x)
    (hasym : ∀ x y, R x y → ¬ R y x) (hbeat : ∀ v, ∃ u, R u v) :
    ∃ k₁ k₂ k₃, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ IsKing R k₁ ∧ IsKing R k₂ ∧ IsKing R k₃ := by
  obtain ⟨k₁, hk₁⟩ := exists_king_of_tournament R hirr htot
  obtain ⟨k₂, h21, hk₂⟩ := exists_king_in R hirr htot k₁ (hbeat k₁)
  obtain ⟨k₃, h32, hk₃⟩ := exists_king_in R hirr htot k₂ (hbeat k₂)
  refine ⟨k₁, k₂, k₃, ?_, ?_, ?_, hk₁, hk₂, hk₃⟩
  · rintro rfl
    exact hirr _ h21
  · rintro rfl
    exact hasym _ _ h21 h32
  · rintro rfl
    exact hirr _ h32

open GraphClassics.Kings Finset in
/-- **No tournament has exactly two kings** (Maurer 1980). A nonempty finite tournament has
exactly one king, when some vertex beats all others, and otherwise at least three. -/
theorem card_kings_of_tournament {α : Type*} [Fintype α] [Nonempty α] (R : α → α → Prop)
    [DecidablePred (IsKing R)] (hirr : ∀ x, ¬ R x x) (htot : ∀ x y, x ≠ y → R x y ∨ R y x)
    (hasym : ∀ x y, R x y → ¬ R y x) :
    #(univ.filter (IsKing R)) = 1 ∨ 3 ≤ #(univ.filter (IsKing R)) := by
  by_cases hem : ∃ v, ∀ u, ¬ R u v
  · obtain ⟨v, hv⟩ := hem
    left
    rw [card_eq_one]
    refine ⟨v, ?_⟩
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hk
      by_contra hkv
      rcases hk v (Ne.symm hkv) with h | ⟨z, -, hz⟩
      · exact hv k h
      · exact hv z hz
    · rintro rfl
      intro y hy
      exact Or.inl ((htot k y (Ne.symm hy)).resolve_right (hv y))
  · push Not at hem
    right
    obtain ⟨k₁, k₂, k₃, h12, h13, h23, hk₁, hk₂, hk₃⟩ :=
      exists_three_kings_of_tournament R hirr htot hasym hem
    have := (two_lt_card (s := univ.filter (IsKing R))).2
      ⟨k₁, by simpa using hk₁, k₂, by simpa using hk₂, k₃, by simpa using hk₃, h12, h13, h23⟩
    omega
