import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max

/-!
# Seymour's second neighbourhood conjecture for tournaments

Every finite nonempty tournament has a vertex `x` whose second out-neighbourhood (the vertices at
distance exactly two from `x`) is at least as large as its out-neighbourhood (Fisher 1996; the
proof here is Havet and Thomassé's, 2000):
`GraphClassics.SecondNeighbourhood.exists_card_le_card_second`.

## Proof

Order the vertices `v₁, …, vₙ` to maximise the number of forward arcs (a median order). Moving
`vₖ` in front of `vᵢ, …, vₖ₋₁` would otherwise gain arcs, so `vₖ` is beaten by at least as many of
those vertices as it beats. Let `x = vₙ`, and call an in-neighbour of `x` bad if no out-neighbour
of `x` before it beats it. If there is no bad vertex, the in-neighbours of `x`, at least as many as
its out-neighbours, are all at distance two. Otherwise let `b` be the first bad vertex: `b` beats
every out-neighbour of `x` before it, so before `b` the out-neighbours of `x` are at most the
out-neighbours of `b`, at most the in-neighbours of `b`, which are all at distance two; and the part
after `b` is again a median order ending in `x`.
-/

open Finset

namespace GraphClassics.SecondNeighbourhood

variable {V : Type*} (R : V → V → Prop) [DecidableRel R]

/-- The number of forward arcs of an ordering. -/
def fwd : List V → ℕ
  | [] => 0
  | a :: l => l.countP (fun z => R a z) + fwd l

/-- The ordering `l` beats every rearrangement that moves one vertex `y` in front of a block `m`:
`y` is beaten by at least as many vertices of `m` as it beats. -/
def Feedback (l : List V) : Prop :=
  ∀ A m : List V, ∀ y : V, ∀ C : List V, l = A ++ m ++ y :: C →
    m.countP (fun z => R y z) ≤ m.countP (fun z => R z y)

variable {R}

lemma fwd_append_perm (A : List V) {L₁ L₂ : List V} (h : L₁.Perm L₂) :
    fwd R (A ++ L₁) + fwd R L₂ = fwd R (A ++ L₂) + fwd R L₁ := by
  induction A with
  | nil => simp only [List.nil_append]; omega
  | cons a A ih =>
    simp only [List.cons_append, fwd, List.countP_append, h.countP_eq]
    omega

lemma fwd_move (m C : List V) (y : V) :
    fwd R (m ++ y :: C) = fwd R (m ++ C) + C.countP (fun z => R y z) +
      m.countP (fun z => R z y) := by
  induction m with
  | nil => simp [fwd]; omega
  | cons a m ih =>
    simp only [List.cons_append, fwd, List.countP_append, List.countP_cons, ih]
    split_ifs <;> simp_all <;> omega

lemma feedback_of_max {l : List V}
    (hmax : ∀ l' : List V, l'.Perm l → fwd R l' ≤ fwd R l) : Feedback R l := by
  intro A m y C hl
  have hperm : (A ++ y :: (m ++ C)).Perm l := by
    rw [hl, List.append_assoc]
    exact List.Perm.append_left A (List.perm_middle.symm.trans (by simp))
  have h1 := hmax _ hperm
  have h2 := fwd_append_perm (R := R) A (L₁ := m ++ y :: C) (L₂ := y :: (m ++ C))
    List.perm_middle
  rw [hl, List.append_assoc] at h1
  have h3 := fwd_move (R := R) m C y
  simp only [fwd, List.countP_append] at h2
  omega

lemma Feedback.suffix {B s : List V} (h : Feedback R (B ++ s)) : Feedback R s := by
  intro A m y C hs
  exact h (B ++ A) m y C (by rw [hs]; simp)

variable (hasym : ∀ a b, R a b → ¬ R b a) (htot : ∀ a b, a ≠ b → R a b ∨ R b a)
include hasym htot

/-- The core count: for a feedback order `s ++ [x]`, the out-neighbours of `x` in `s` are at most
the vertices of `s` at distance two from `x` through `s`. -/
lemma key (x : V) : ∀ n, ∀ s : List V, s.length = n → x ∉ s → Feedback R (s ++ [x]) →
    s.countP (fun z => R x z) ≤
      s.countP (fun z => ¬ R x z ∧ ∃ y ∈ s, R x y ∧ R y z) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hx hfb
    classical
    by_cases hbad : ∃ k, ∃ p b q, s = p ++ b :: q ∧ p.length = k ∧ ¬ R x b ∧
        ∀ y ∈ p, R x y → ¬ R y b
    · let k := Nat.find hbad
      obtain ⟨p, b, q, hs, hk, hxb, hb⟩ := Nat.find_spec hbad
      have hmin : ∀ p' b' q', s = p' ++ b' :: q' → p'.length < k → ¬ R x b' →
          ∃ y ∈ p', R x y ∧ R y b' := by
        intro p' b' q' hs' hlt hxb'
        by_contra hno
        push Not at hno
        exact Nat.find_min hbad hlt ⟨p', b', q', hs', rfl, hxb', hno⟩
      -- every in-neighbour-side vertex of `p` is at distance two
      have hgood : ∀ z ∈ p, ¬ R x z → ∃ y ∈ s, R x y ∧ R y z := by
        intro z hz hxz
        obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hz
        obtain ⟨y, hy, hxy, hyz⟩ := hmin p₁ z (p₂ ++ b :: q) (by rw [hs]; simp)
          (by
            have h' := hk
            simp only [List.length_append, List.length_cons] at h'
            show p₁.length < Nat.find hbad
            omega) hxz
        exact ⟨y, by rw [hs]; simp [hy], hxy, hyz⟩
      have hp1 : p.countP (fun z => R x z) ≤ p.countP (fun z => R b z) := by
        apply List.countP_mono_left
        intro z hz hxz
        simp only [decide_eq_true_eq] at hxz ⊢
        have hzb : z ≠ b := fun h => hxb (h ▸ hxz)
        exact (htot z b hzb).resolve_left (hb z hz hxz)
      have hp2 : p.countP (fun z => R b z) ≤ p.countP (fun z => R z b) :=
        hfb [] p b (q ++ [x]) (by rw [hs]; simp)
      have hp3 : p.countP (fun z => R z b) ≤
          p.countP (fun z => ¬ R x z ∧ ∃ y ∈ s, R x y ∧ R y z) := by
        apply List.countP_mono_left
        intro z hz hzb
        simp only [decide_eq_true_eq] at hzb ⊢
        have hxz : ¬ R x z := fun h => hb z hz h hzb
        exact ⟨hxz, hgood z hz hxz⟩
      have hxq : x ∉ q := fun h => hx (by rw [hs]; simp [h])
      have hfbq : Feedback R (q ++ [x]) := Feedback.suffix (B := p ++ [b]) (by
        rw [show p ++ [b] ++ (q ++ [x]) = s ++ [x] by rw [hs]; simp]
        exact hfb)
      have hq := ih q.length (by rw [← hn, hs]; simp; omega) q rfl hxq hfbq
      have hq' : q.countP (fun z => ¬ R x z ∧ ∃ y ∈ q, R x y ∧ R y z) ≤
          q.countP (fun z => ¬ R x z ∧ ∃ y ∈ s, R x y ∧ R y z) := by
        apply List.countP_mono_left
        intro z _ hz
        simp only [decide_eq_true_eq] at hz ⊢
        obtain ⟨hxz, y, hy, hxy, hyz⟩ := hz
        exact ⟨hxz, y, by rw [hs]; simp [hy], hxy, hyz⟩
      set g := (fun z => decide (¬ R x z ∧ ∃ y ∈ s, R x y ∧ R y z)) with hg
      have hgb : 0 ≤ (if g b = true then 1 else 0) := Nat.zero_le _
      rw [hs, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons]
      simp only [hxb, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · push Not at hbad
      have hall : s.countP (fun z => R x z) ≤ s.countP (fun z => R z x) :=
        hfb [] s x [] (by simp)
      refine hall.trans (List.countP_mono_left fun z hz hzx => ?_)
      simp only [decide_eq_true_eq] at hzx ⊢
      have hxz : ¬ R x z := hasym z x hzx
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
      obtain ⟨y, hy, hxy, hyz⟩ := hbad p.length p z q hpq rfl hxz
      exact ⟨hxz, y, by rw [hpq]; simp [hy], hxy, hyz⟩

/-- **Seymour's second neighbourhood conjecture for tournaments** (Fisher 1996; Havet–Thomassé
2000): a finite nonempty tournament has a vertex `x` with at least as many vertices at distance
exactly two as out-neighbours. -/
theorem exists_card_le_card_second [Fintype V] [DecidableEq V] [Nonempty V] :
    ∃ x, #(univ.filter fun z => R x z) ≤
      #(univ.filter fun z => ¬ R x z ∧ z ≠ x ∧ ∃ y, R x y ∧ R y z) := by
  classical
  let P := (univ : Finset V).toList.permutations.toFinset
  have hP : P.Nonempty := ⟨_, List.mem_toFinset.2 (List.mem_permutations.2 (List.Perm.refl _))⟩
  obtain ⟨l, hl, hmax⟩ := exists_max_image P (fwd R) hP
  have hperm : l.Perm (univ : Finset V).toList := List.mem_permutations.1 (List.mem_toFinset.1 hl)
  have hfb : Feedback R l := feedback_of_max fun l' hl' =>
    hmax l' (List.mem_toFinset.2 (List.mem_permutations.2 (hl'.trans hperm)))
  have hnd : l.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hne : l ≠ [] := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have : v ∈ l := hperm.mem_iff.2 (Finset.mem_toList.2 (mem_univ v))
    rw [h] at this
    simp at this
  set x := l.getLast hne
  set s := l.dropLast
  have hls : l = s ++ [x] := (List.dropLast_append_getLast hne).symm
  have hxs : x ∉ s := by
    rw [hls] at hnd
    have := (List.nodup_append.1 hnd).2.2
    simp only [List.mem_singleton] at this
    exact fun h => this x h x rfl rfl
  have hk := key hasym htot x s.length s rfl hxs (hls ▸ hfb)
  refine ⟨x, ?_⟩
  have hcard : ∀ (p : V → Prop) [DecidablePred p], #(univ.filter p) = l.countP (fun z => p z) := by
    intro p _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext z
    simp [hperm.mem_iff]
  rw [hcard, hcard, hls, List.countP_append, List.countP_append]
  have hxx : ¬ R x x := fun h => hasym x x h h
  simp only [List.countP_singleton, hxx, decide_false]
  refine Nat.le_add_right_of_le (hk.trans (List.countP_mono_left fun z hz h => ?_))
  simp only [decide_eq_true_eq] at h ⊢
  obtain ⟨hxz, y, -, hxy, hyz⟩ := h
  exact ⟨hxz, fun h' => hxs (h' ▸ hz), y, hxy, hyz⟩

end GraphClassics.SecondNeighbourhood
