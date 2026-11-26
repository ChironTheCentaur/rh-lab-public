import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic

/-!
# Rédei's theorem: every tournament has a Hamiltonian path

Let `R` be a relation on a finite type with `R x y ∨ R y x` for all `x ≠ y` (a tournament, or
more generally a semicomplete digraph). Then some list containing every element exactly once has
`R` between consecutive entries (Rédei 1934): `exists_list_isChain_of_tournament`.

## Proof

Insert the vertices one at a time. To insert `v` into a path `a :: t`: if `R v a`, put `v` in
front; otherwise `R a v`, insert `v` into `t` and keep `a` in front. The insertion into `t`
starts with `v` or with the old head of `t`, and `a` relates to both.
-/

namespace GraphClassics.Redei

variable {α : Type*} (R : α → α → Prop)

lemma exists_insert (htot : ∀ x y, x ≠ y → R x y ∨ R y x) (v : α) :
    ∀ l : List α, v ∉ l → l.IsChain R →
      ∃ l' : List α, l'.Perm (v :: l) ∧ l'.IsChain R ∧ (l'.head? = some v ∨ l'.head? = l.head?)
  | [], _, _ => ⟨[v], List.Perm.refl _, List.isChain_singleton _, Or.inl rfl⟩
  | a :: t, hv, hch => by
    have hva : v ≠ a := fun h => hv (h ▸ List.mem_cons_self)
    rcases htot v a hva with h | h
    · exact ⟨v :: a :: t, List.Perm.refl _, List.isChain_cons_cons.mpr ⟨h, hch⟩, Or.inl rfl⟩
    · have hvt : v ∉ t := fun ht => hv (List.mem_cons_of_mem _ ht)
      obtain ⟨t', hperm, hch', hhead⟩ := exists_insert htot v t hvt hch.tail
      refine ⟨a :: t', ?_, ?_, Or.inr rfl⟩
      · exact (hperm.cons a).trans (List.Perm.swap v a t)
      · cases t' with
        | nil => exact List.isChain_singleton _
        | cons b t'' =>
          refine List.isChain_cons_cons.mpr ⟨?_, hch'⟩
          simp only [List.head?_cons, Option.some.injEq] at hhead
          rcases hhead with rfl | hb
          · exact h
          · cases t with
            | nil => simp at hb
            | cons c t₀ =>
              simp only [List.head?_cons, Option.some.injEq] at hb
              subst hb
              exact (List.isChain_cons_cons.mp hch).1

end GraphClassics.Redei

open GraphClassics.Redei in
/-- **Rédei's theorem**: in a finite tournament (any relation `R` with `R x y ∨ R y x` for
`x ≠ y`), some list of all elements, each exactly once, has `R` between consecutive entries:
a Hamiltonian path. -/
theorem exists_list_isChain_of_tournament {α : Type*} [Fintype α] (R : α → α → Prop)
    (htot : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.IsChain R := by
  classical
  have key : ∀ s : Finset α, ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ s) ∧ l.IsChain R := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨[], List.nodup_nil, by simp, List.IsChain.nil⟩
    | @insert v s hv ih =>
      obtain ⟨l, hnd, hmem, hch⟩ := ih
      have hvl : v ∉ l := fun h => hv ((hmem v).mp h)
      obtain ⟨l', hperm, hch', -⟩ := exists_insert R htot v l hvl hch
      refine ⟨l', hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hvl, hnd⟩), fun x => ?_, hch'⟩
      rw [hperm.mem_iff, List.mem_cons, hmem, Finset.mem_insert]
  obtain ⟨l, hnd, hmem, hch⟩ := key Finset.univ
  exact ⟨l, hnd, fun x => (hmem x).mpr (Finset.mem_univ x), hch⟩
