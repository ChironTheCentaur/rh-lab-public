import Mathlib.Data.List.Infix
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Basic
import Mathlib.Data.Finset.Max

/-!
# The Chen–Fox–Lyndon factorization

A Lyndon word is a nonempty word strictly smaller, lexicographically, than each of its proper
nonempty suffixes. Every finite word over a linearly ordered alphabet factors uniquely as a
concatenation `l₁ l₂ ⋯ l_k` of Lyndon words with `l₁ ≥ l₂ ≥ ⋯ ≥ l_k`
(Chen, Fox and Lyndon 1958). Lexicographic order is Lean's order on `List α`.

* `GraphClassics.ChenFoxLyndon.lt_cases`: if `a < b`, either `b` extends `a`, or `a ++ c < b ++ d`
  for all `c, d`.
* `GraphClassics.ChenFoxLyndon.isLyndon_of_min`: a minimal nonempty suffix of a word is Lyndon.
* `GraphClassics.ChenFoxLyndon.last_le_suffix`: the last factor of a factorization is at most
  every nonempty suffix of the word.
* `GraphClassics.ChenFoxLyndon.exists_factorization`, `factorization_unique`,
  `existsUnique_factorization`: the theorem.
* `GraphClassics.ChenFoxLyndon.example_factorization`, `order_control`, `lyndon_control`:
  `20101 = (2)(01)(01)`; without the order condition `012 = (01)(2) = (012)` has two
  factorizations into Lyndon words; and the square `0101` is not Lyndon.
-/

namespace GraphClassics.ChenFoxLyndon

variable {α : Type*} [LinearOrder α]

/-- A Lyndon word: nonempty and smaller than each proper nonempty suffix. -/
def IsLyndon (w : List α) : Prop := w ≠ [] ∧ ∀ s ∈ w.tails, s ≠ [] → s ≠ w → w < s

instance (w : List α) : Decidable (IsLyndon w) := by unfold IsLyndon; infer_instance

/-- A Chen–Fox–Lyndon factorization: Lyndon factors in nonincreasing order. -/
def IsCFL (ls : List (List α)) : Prop := (∀ l ∈ ls, IsLyndon l) ∧ ls.Pairwise (· ≥ ·)

instance (ls : List (List α)) : Decidable (IsCFL ls) := by unfold IsCFL; infer_instance

/-- Mathlib's order on `List α` is the lexicographic one. -/
theorem lt_iff_lex {a b : List α} : a < b ↔ List.Lex (· < ·) a b := Iff.rfl

theorem cancel_lt (c a b : List α) : c ++ a < c ++ b ↔ a < b := by
  rw [lt_iff_lex, lt_iff_lex]
  induction c with
  | nil => rfl
  | cons x c ih => simp [List.cons_lex_cons_iff, ih]

theorem cancel_le (c a b : List α) : c ++ a ≤ c ++ b ↔ a ≤ b := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt, cancel_lt, List.append_cancel_left_eq]

theorem lt_append {z r : List α} (hr : r ≠ []) : z < z ++ r := by
  rw [lt_iff_lex]
  induction z with
  | nil => obtain ⟨y, r', rfl⟩ := List.exists_cons_of_ne_nil hr; exact List.Lex.nil
  | cons x z ih => exact List.Lex.cons ih

theorem le_append (z r : List α) : z ≤ z ++ r := by
  rcases eq_or_ne r [] with rfl | hr
  · simp
  · exact (lt_append hr).le

theorem lt_cases : ∀ (a b : List α), a < b →
    (∃ t, t ≠ [] ∧ b = a ++ t) ∨ ∀ c d : List α, a ++ c < b ++ d
  | [], b, h => by
    obtain ⟨y, b', rfl⟩ : ∃ y b', b = y :: b' := by
      cases b with
      | nil => exact absurd (lt_iff_lex.mp h) List.not_lex_nil
      | cons y b' => exact ⟨y, b', rfl⟩
    exact Or.inl ⟨y :: b', List.cons_ne_nil _ _, rfl⟩
  | x :: a, [], h => absurd (lt_iff_lex.mp h) List.not_lex_nil
  | x :: a, y :: b, h => by
    rcases List.cons_lex_cons_iff.mp (lt_iff_lex.mp h) with hxy | ⟨rfl, hab⟩
    · exact Or.inr fun c d => List.Lex.rel hxy
    · rcases lt_cases a b hab with ⟨t, ht, rfl⟩ | hr
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr fun c d => List.Lex.cons (hr c d)

/-- `z ≤ t` implies `z ≤ t ++ r`. -/
theorem le_append_of_le {z t : List α} (h : z ≤ t) (r : List α) : z ≤ t ++ r := by
  rcases h.lt_or_eq with h | rfl
  · rcases lt_cases z t h with ⟨u, hu, rfl⟩ | hr
    · rw [List.append_assoc]; exact (lt_append (by simp [hu])).le
    · simpa using (hr [] r).le
  · exact le_append z r

omit [LinearOrder α] in
theorem length_lt_of_suffix {s w : List α} (h : s <:+ w) (hne : s ≠ w) : s.length < w.length := by
  obtain ⟨p, rfl⟩ := h
  rcases p with _ | ⟨x, p⟩
  · exact absurd rfl hne
  · simp only [List.cons_append, List.length_cons, List.length_append]; omega

/-- A Lyndon word is at most each of its nonempty suffixes. -/
theorem IsLyndon.le_suffix {l t : List α} (hl : IsLyndon l) (ht : t <:+ l) (ht0 : t ≠ []) :
    l ≤ t := by
  by_cases e : t = l
  · rw [e]
  · exact (hl.2 t ((List.mem_tails t l).mpr ht) ht0 e).le

/-- A minimal nonempty suffix is Lyndon. -/
theorem isLyndon_of_min {w m : List α} (hm : m ≠ []) (hmw : m <:+ w)
    (hmin : ∀ s, s ≠ [] → s <:+ w → m ≤ s) : IsLyndon m := by
  refine ⟨hm, fun s hs hs0 hsm => ?_⟩
  have hsuf := (List.mem_tails s m).mp hs
  have hle := hmin s hs0 (hsuf.trans hmw)
  refine lt_of_le_of_ne hle fun e => ?_
  exact (length_lt_of_suffix hsuf hsm).ne (by rw [e])

theorem exists_min_suffix {w : List α} (hw : w ≠ []) :
    ∃ m, m ≠ [] ∧ m <:+ w ∧ ∀ s, s ≠ [] → s <:+ w → m ≤ s := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (List α), ∀ s, s ∈ S ↔ s ≠ [] ∧ s <:+ w :=
    ⟨(w.tails.filter (· ≠ [])).toFinset, fun s => by simp [List.mem_tails, and_comm]⟩
  have hne : S.Nonempty := ⟨w, (hS w).mpr ⟨hw, List.suffix_refl w⟩⟩
  have hm := (hS _).mp (S.min'_mem hne)
  exact ⟨S.min' hne, hm.1, hm.2, fun s hs0 hs => S.min'_le s ((hS s).mpr ⟨hs0, hs⟩)⟩

/-- **Existence** of the factorization. -/
theorem exists_factorization : ∀ w : List α, ∃ ls, IsCFL ls ∧ ls.flatten = w := by
  intro w
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases eq_or_ne w [] with rfl | hw
    · exact ⟨[], ⟨by simp, List.Pairwise.nil⟩, rfl⟩
    obtain ⟨m, hm0, ⟨w', rfl⟩, hmin⟩ := exists_min_suffix hw
    have hlen : w'.length < n := by simp [← h, List.length_pos_iff.mpr hm0]
    obtain ⟨ls', ⟨hly, hpw⟩, rfl⟩ := ih _ hlen w' rfl
    have hm := isLyndon_of_min hm0 (List.suffix_append _ _) hmin
    refine ⟨ls' ++ [m], ⟨?_, ?_⟩, by simp⟩
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hly l hl
      · rw [List.mem_singleton.mp hl]; exact hm
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun l hl z hz => ?_⟩
      rw [List.mem_singleton.mp hz]
      -- the last factor `l'` of `ls'` is at least `m`
      obtain ⟨ls'', l', rfl⟩ : ∃ ls'' l', ls' = ls'' ++ [l'] := by
        rcases List.eq_nil_or_concat ls' with e | ⟨L, b, e⟩
        · subst e; simp at hl
        · exact ⟨L, b, by simpa using e⟩
      have hl'm : m ≤ l' := by
        by_contra hlt
        have hlt := lt_of_not_ge hlt
        have hl'0 : l' ≠ [] := (hly l' (by simp)).1
        rcases lt_cases l' m hlt with ⟨t, ht0, rfl⟩ | hr
        · -- `m = l' ++ t`, and `l' ++ m` is a suffix of the word
          have h1 := hmin (l' ++ (l' ++ t)) (by simp [hl'0]) (by
            simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]
            exact List.suffix_append _ _)
          rw [cancel_le] at h1
          have h2 := hm.2 t ((List.mem_tails _ _).mpr (List.suffix_append _ _)) ht0 (by
            intro e; have := congrArg List.length e
            rw [List.length_append] at this
            exact hl'0 (List.length_eq_zero_iff.mp (by omega)))
          exact absurd h2 (not_lt_of_ge h1)
        · have h1 := hmin (l' ++ m) (by simp [hm0]) (by
            simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]
            exact List.suffix_append _ _)
          exact absurd (by simpa using hr m []) (not_lt_of_ge h1)
      rcases List.mem_append.mp hl with hl | hl
      · exact le_trans hl'm ((List.pairwise_append.mp hpw).2.2 l hl l' (by simp))
      · rw [List.mem_singleton.mp hl]; exact hl'm

/-- The last factor is at most every nonempty suffix of the word. -/
theorem last_le_suffix : ∀ (ls : List (List α)) (z : List α), IsCFL (ls ++ [z]) →
    ∀ s, s ≠ [] → s <:+ (ls ++ [z]).flatten → z ≤ s
  | [], z, ⟨hly, _⟩, s, hs0, hs => by
    simp only [List.nil_append, List.flatten_singleton] at hs
    exact (hly z (by simp)).le_suffix hs hs0
  | l :: ls, z, ⟨hly, hpw⟩, s, hs0, hs => by
    have hrest : IsCFL (ls ++ [z]) :=
      ⟨fun x hx => hly x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hpw).2⟩
    have hzl : z ≤ l := (List.pairwise_cons.mp hpw).1 z (by simp)
    simp only [List.cons_append, List.flatten_cons] at hs
    obtain ⟨u, hu⟩ := hs
    rcases List.append_eq_append_iff.mp hu with ⟨a', rfl, rfl⟩ | ⟨c', rfl, he⟩
    · -- `s = a' ++ rest` with `a'` a suffix of `l`
      rcases eq_or_ne a' [] with rfl | ha'
      · exact last_le_suffix ls z hrest _ hs0 (List.suffix_refl _)
      · have := (hly _ List.mem_cons_self).le_suffix (List.suffix_append u a') ha'
        exact le_append_of_le (hzl.trans this) _
    · exact last_le_suffix ls z hrest s hs0 ⟨c', he.symm⟩

theorem eq_nil_of_flatten {ls : List (List α)} (h : IsCFL ls) (hf : ls.flatten = []) : ls = [] := by
  rcases ls with _ | ⟨l, ls⟩
  · rfl
  · exact absurd (List.flatten_eq_nil_iff.mp hf l (by simp)) (h.1 l (by simp)).1

/-- **Uniqueness** of the factorization. -/
theorem factorization_unique : ∀ (n : ℕ) (ls₁ ls₂ : List (List α)), ls₁.flatten.length = n →
    IsCFL ls₁ → IsCFL ls₂ → ls₁.flatten = ls₂.flatten → ls₁ = ls₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ls₁ ls₂ hn h₁ h₂ he
    rcases List.eq_nil_or_concat ls₁ with rfl | ⟨a, z₁, rfl⟩
    · exact (eq_nil_of_flatten h₂ (by simpa using he.symm)).symm
    rcases List.eq_nil_or_concat ls₂ with rfl | ⟨b, z₂, rfl⟩
    · exact eq_nil_of_flatten h₁ (by simpa using he)
    simp only [List.concat_eq_append] at *
    have hz₁ : z₁ ≠ [] := (h₁.1 z₁ (by simp)).1
    have hz₂ : z₂ ≠ [] := (h₂.1 z₂ (by simp)).1
    have s₁ : z₁ <:+ (a ++ [z₁]).flatten := by simp
    have s₂ : z₂ <:+ (b ++ [z₂]).flatten := by simp
    have e12 := last_le_suffix a z₁ h₁ z₂ hz₂ (he ▸ s₂)
    have e21 := last_le_suffix b z₂ h₂ z₁ hz₁ (he.symm ▸ s₁)
    have hz : z₁ = z₂ := le_antisymm e12 e21
    subst hz
    have hab : a.flatten = b.flatten := by simpa using he
    have := ih a.flatten.length (by
      rw [← hn]; simp [List.length_pos_iff.mpr hz₁]) a b rfl
      ⟨fun l hl => h₁.1 l (by simp [hl]), (List.pairwise_append.mp h₁.2).1⟩
      ⟨fun l hl => h₂.1 l (by simp [hl]), (List.pairwise_append.mp h₂.2).1⟩ hab
    rw [this]

/-- **Chen–Fox–Lyndon (1958).** Every word is uniquely a nonincreasing product of Lyndon
words. -/
theorem existsUnique_factorization (w : List α) : ∃! ls, IsCFL ls ∧ ls.flatten = w := by
  obtain ⟨ls, h, hw⟩ := exists_factorization w
  exact ⟨ls, ⟨h, hw⟩, fun ls' ⟨h', hw'⟩ =>
    factorization_unique _ ls' ls rfl h' h (hw'.trans hw.symm)⟩

/-- Example: `20101 = (2)(01)(01)`. -/
theorem example_factorization :
    IsCFL ([[2], [0, 1], [0, 1]] : List (List ℕ)) ∧ ([[2], [0, 1], [0, 1]] : List (List ℕ)).flatten
      = [2, 0, 1, 0, 1] := by decide

/-- Control: the order condition is needed; `012` is `(01)(2)` and `(012)`, both products of
Lyndon words, and only the second is nonincreasing. -/
theorem order_control :
    (∀ l ∈ ([[0, 1], [2]] : List (List ℕ)), IsLyndon l) ∧ IsLyndon ([0, 1, 2] : List ℕ) ∧
      ¬ IsCFL ([[0, 1], [2]] : List (List ℕ)) := by decide

/-- Control: the square `0101` is not a Lyndon word. -/
theorem lyndon_control : ¬ IsLyndon ([0, 1, 0, 1] : List ℕ) := by decide

end GraphClassics.ChenFoxLyndon
