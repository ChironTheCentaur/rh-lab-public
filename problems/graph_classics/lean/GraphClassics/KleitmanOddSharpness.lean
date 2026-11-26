import GraphClassics.KleitmanDiameter

/-!
# Kleitman's diameter theorem: the odd bound is attained

For odd diameter `2t + 1 < n + 1`, `GraphClassics.KleitmanDiameter.card_le_of_symmDiff_le_odd` bounds
a family of subsets of `Fin (n + 1)` with pairwise symmetric difference at most `2t + 1` by
`2 ∑_{i ≤ t} C(n, i)`. The family `oddBall n t` attains it: the subsets `A` of `Fin (n + 1)` whose
part `A ∖ {0}` has at most `t` elements, that is `{0, 1} × (a Hamming ball of radius t in n
dimensions)`, the extremal example given for Kleitman's theorem in Huang, Klurman and Pohoata,
arXiv:1812.05989v1 (remarks after Theorem 1.1), read 2026-10-22.

* `GraphClassics.KleitmanDiameter.oddBall`
* `GraphClassics.KleitmanDiameter.oddBall_symmDiff_le`: pairwise symmetric difference `≤ 2t + 1`.
* `GraphClassics.KleitmanDiameter.oddBall_card`: `2 ∑_{i ≤ t} C(n, i)` members.
* `GraphClassics.KleitmanDiameter.bound_odd_attained`: both, against `bound (n + 1) (2t + 1)`.

`oddBall n t` is built as the image of `ball × Bool` under `(A, b) ↦ A.map succ`, with `0` added
when `b` holds.
-/

namespace GraphClassics.KleitmanDiameter

open Finset

/-- `A ⊆ Fin n` shifted into `{1, …, n} ⊆ Fin (n + 1)`, with `0` added when `b` holds. -/
def oddLift {n : ℕ} (p : Finset (Fin n) × Bool) : Finset (Fin (n + 1)) :=
  if p.2 then insert 0 (p.1.map (Fin.succEmb n)) else p.1.map (Fin.succEmb n)

lemma zero_notMem_map {n : ℕ} (A : Finset (Fin n)) : (0 : Fin (n + 1)) ∉ A.map (Fin.succEmb n) := by
  simp [Fin.succ_ne_zero]

lemma mem_oddLift_zero {n : ℕ} (p : Finset (Fin n) × Bool) : (0 : Fin (n + 1)) ∈ oddLift p ↔ p.2 = true := by
  unfold oddLift
  cases p.2 <;> simp

lemma mem_oddLift_succ {n : ℕ} (p : Finset (Fin n) × Bool) (y : Fin n) : y.succ ∈ oddLift p ↔ y ∈ p.1 := by
  unfold oddLift
  cases p.2 <;> simp [Fin.succ_ne_zero]

lemma oddLift_injective (n : ℕ) : Function.Injective (oddLift (n := n)) := by
  rintro ⟨A, b⟩ ⟨B, c⟩ h
  have hb : b = c := by
    have := mem_oddLift_zero (A, b)
    rw [h, mem_oddLift_zero] at this
    cases b <;> cases c <;> simp_all
  have hA : A = B := by
    ext y
    have := mem_oddLift_succ (A, b) y
    rw [h, mem_oddLift_succ] at this
    exact this.symm
  rw [hA, hb]

/-- The odd extremal family: `{0, 1} × (subsets of size ≤ t of an n-set)`, inside `Fin (n + 1)`. -/
def oddBall (n t : ℕ) : Finset (Finset (Fin (n + 1))) :=
  (((univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ t)) ×ˢ (univ : Finset Bool)).image oddLift

lemma symmDiff_oddLift_subset {n : ℕ} (p q : Finset (Fin n) × Bool) :
    symmDiff (oddLift p) (oddLift q) ⊆ insert 0 ((symmDiff p.1 q.1).map (Fin.succEmb n)) := by
  intro x hx
  rw [mem_insert]
  cases x using Fin.cases with
  | zero => exact Or.inl rfl
  | succ y =>
    right
    rw [mem_symmDiff, mem_oddLift_succ, mem_oddLift_succ] at hx
    simpa [mem_symmDiff] using hx

/-- **Odd sharpness, part 1**: members of `oddBall n t` differ in at most `2t + 1` elements. -/
theorem oddBall_symmDiff_le (n t : ℕ) :
    ∀ A ∈ oddBall n t, ∀ B ∈ oddBall n t, (symmDiff A B).card ≤ 2 * t + 1 := by
  intro A hA B hB
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hA
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hB
  have h := ball_symmDiff_le n t p.1 (mem_product.1 hp).1 q.1 (mem_product.1 hq).1
  calc (symmDiff (oddLift p) (oddLift q)).card
      ≤ (insert 0 ((symmDiff p.1 q.1).map (Fin.succEmb n))).card :=
        card_le_card (symmDiff_oddLift_subset p q)
    _ ≤ ((symmDiff p.1 q.1).map (Fin.succEmb n)).card + 1 := card_insert_le _ _
    _ ≤ 2 * t + 1 := by rw [card_map]; omega

/-- **Odd sharpness, part 2**: `oddBall n t` has `2 ∑_{i ≤ t} C(n, i)` members. -/
theorem oddBall_card (n t : ℕ) :
    (oddBall n t).card = 2 * ∑ i ∈ range (t + 1), n.choose i := by
  unfold oddBall
  rw [card_image_of_injective _ (oddLift_injective n), card_product, ball_card, card_univ,
    Fintype.card_bool, mul_comm]

/-- **Kleitman's odd bound is attained**: for every `n` and `t`, `oddBall n t` is a family of
subsets of `Fin (n + 1)` with pairwise symmetric difference at most `2t + 1` and exactly
`bound (n + 1) (2t + 1)` members. -/
theorem bound_odd_attained (n t : ℕ) :
    (∀ A ∈ oddBall n t, ∀ B ∈ oddBall n t, (symmDiff A B).card ≤ 2 * t + 1) ∧
      (oddBall n t).card = bound (n + 1) (2 * t + 1) := by
  refine ⟨oddBall_symmDiff_le n t, ?_⟩
  rw [oddBall_card, bound_odd, Nat.add_sub_cancel]

end GraphClassics.KleitmanDiameter
