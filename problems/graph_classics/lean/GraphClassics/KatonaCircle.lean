import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

/-!
# Katona's circle: intersecting arcs

Place `0, 1, …, n - 1` on a circle. The arc starting at `s` with `k` points is
`{s, s + 1, …, s + k - 1}` (mod `n`); here it is `GraphClassics.KatonaCircle.arc n k s`, the points
`x` whose forward distance `GraphClassics.KatonaCircle.fwd n s x = (x - s) mod n` from `s` is below
`k`. A set `S` of starting points is intersecting when any two of its arcs meet.

* `GraphClassics.KatonaCircle.arc_meet_iff`: for `0 < k`, the arcs at `s` and `t` meet exactly when
  one of `fwd s t`, `fwd t s` is below `k`.
* `GraphClassics.KatonaCircle.card_le`: **Katona's circular Erdős–Ko–Rado theorem.** If
  `0 < k`, `2 k ≤ n` and the arcs starting in `S` pairwise meet, then `#S ≤ k`.
* `GraphClassics.KatonaCircle.card_eq`: the bound is attained, by the `k` arcs starting at
  `0, …, k - 1`, which all contain `k - 1`.
* `GraphClassics.KatonaCircle.control`: `2 k ≤ n` is needed; for `n = 3`, `k = 2` all three arcs
  pairwise meet.

As stated in P. Frankl, "Old and new applications of Katona's circle", arXiv:2011.14252v1
(Theorem 3.2, "Circular Erdős–Ko–Rado Theorem", credited there to Katona; read 2026-10-15), and
the proof follows the one given there. Katona's original paper was not checked. The
Erdős–Ko–Rado theorem itself (Mathlib's `Finset.erdos_ko_rado`), which Katona derived from this by
averaging over cyclic orders, is not re-proved here.

## Proof

Fix `s ∈ S`. Every other arc of `S` meets the arc at `s`, so it starts at `s + j` or ends at
`s + j - 1` for some `1 ≤ j ≤ k - 1`. For `n ≥ 2 k` the arc starting at `s + j` and the arc ending
at `s + j - 1` are disjoint, so the map sending each other arc to its `j` is injective, and `S`
has at most `1 + (k - 1)` members.
-/

namespace GraphClassics.KatonaCircle

open Finset

/-- Forward distance from `s` to `x` around the circle `Fin n`: `(x - s) mod n`. -/
def fwd (n : ℕ) (s x : Fin n) : ℕ := (n - s.val + x.val) % n

/-- The arc of `k` points starting at `s`. -/
def arc (n k : ℕ) (s : Fin n) : Finset (Fin n) := univ.filter (fun x => fwd n s x < k)

/-- The arcs starting in `S` pairwise meet. -/
def IsIntersecting (n k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, (arc n k s ∩ arc n k t).Nonempty

/-- Lemma of `card_le`: the forward distance without `mod`. -/
lemma fwd_eq {n : ℕ} (s x : Fin n) :
    fwd n s x = if s.val ≤ x.val then x.val - s.val else n - s.val + x.val := by
  have hs := s.isLt
  have hx := x.isLt
  unfold fwd
  split_ifs with h
  · have : n - s.val + x.val = (x.val - s.val) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Lemma of `card_le`: two arcs meet exactly when one starts within `k` steps after the other. -/
lemma arc_meet_iff {n k : ℕ} (hk : 0 < k) (s t : Fin n) :
    (arc n k s ∩ arc n k t).Nonempty ↔ fwd n s t < k ∨ fwd n t s < k := by
  have hs := s.isLt
  have ht := t.isLt
  constructor
  · rintro ⟨x, hx⟩
    simp only [arc, mem_inter, mem_filter, mem_univ, true_and] at hx
    have hxn := x.isLt
    simp only [fwd_eq] at hx ⊢
    split_ifs at hx ⊢ <;> omega
  · rintro (h | h)
    · refine ⟨t, ?_⟩
      simp only [arc, mem_inter, mem_filter, mem_univ, true_and]
      refine ⟨h, ?_⟩
      rw [fwd_eq]
      simp [hk]
    · refine ⟨s, ?_⟩
      simp only [arc, mem_inter, mem_filter, mem_univ, true_and]
      refine ⟨?_, h⟩
      rw [fwd_eq]
      simp [hk]

/-- Lemma of `card_le`: the start of an arc is determined by its distance from `s`. -/
lemma eq_of_fwd_eq {n : ℕ} {s t t' : Fin n} (h : fwd n s t = fwd n s t') : t = t' := by
  have hs := s.isLt
  have ht := t.isLt
  have ht' := t'.isLt
  simp only [fwd_eq] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- **Katona's circular Erdős–Ko–Rado theorem.** For `0 < k` and `2 k ≤ n`, a set of starting
points whose `k`-arcs pairwise meet has at most `k` members. -/
theorem card_le {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) {S : Finset (Fin n)}
    (hS : IsIntersecting n k S) : #S ≤ k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  let f : Fin n → ℕ := fun t => if fwd n s t < k then fwd n s t else fwd n s t + k - n
  have hsn := s.isLt
  have hmaps : ∀ t ∈ S, f t ∈ range k := by
    intro t ht
    have htn := t.isLt
    have hm := (arc_meet_iff hk s t).1 (hS s hs t ht)
    simp only [f, mem_range, fwd_eq] at hm ⊢
    split_ifs at hm ⊢ <;> omega
  have hinj : Set.InjOn f S := by
    intro t ht t' ht' hff
    have htn := t.isLt
    have htn' := t'.isLt
    have hm := (arc_meet_iff hk t t').1 (hS t ht t' ht')
    have hm1 := (arc_meet_iff hk s t).1 (hS s hs t ht)
    have hm2 := (arc_meet_iff hk s t').1 (hS s hs t' ht')
    apply eq_of_fwd_eq (s := s)
    simp only [f, fwd_eq] at hff hm hm1 hm2 ⊢
    split_ifs at hm hm1 hm2 hff ⊢ <;> omega
  calc #S ≤ #(range k) := card_le_card_of_injOn f hmaps hinj
    _ = k := card_range k

/-- The bound is attained: for `0 < k < n` the arcs starting at `0, …, k - 1` pairwise meet
(all contain `k - 1`). -/
theorem card_eq {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    IsIntersecting n k (univ.filter (fun s : Fin n => s.val < k)) ∧
      #(univ.filter (fun s : Fin n => s.val < k)) = k := by
  refine ⟨?_, ?_⟩
  · intro s hs t ht
    simp only [mem_filter, mem_univ, true_and] at hs ht
    rw [arc_meet_iff hk]
    simp only [fwd_eq]
    split_ifs <;> omega
  · have : (univ.filter (fun s : Fin n => s.val < k)) =
        (range k).attachFin (fun m hm => by simp at hm; omega) := by
      ext x; simp
    rw [this, card_attachFin, card_range]

/-- Control: without `2 k ≤ n` the bound fails. On the circle of `3` points the three `2`-arcs
pairwise meet. -/
theorem control : IsIntersecting 3 2 univ ∧ 2 < #(univ : Finset (Fin 3)) := by
  refine ⟨?_, by simp⟩
  intro s _ t _
  rw [arc_meet_iff (by decide)]
  simp only [fwd_eq]
  have := s.isLt
  have := t.isLt
  split_ifs <;> omega

end GraphClassics.KatonaCircle
