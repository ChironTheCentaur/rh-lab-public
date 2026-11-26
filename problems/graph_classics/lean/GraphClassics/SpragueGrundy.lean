import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.GameAdd
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The Sprague–Grundy theorem

An impartial game is a set of positions with finitely many moves from each and no infinite play.
The Grundy value of a position is the least natural number not among the values of its options
(`mex`). A position is lost for the player to move exactly when its Grundy value is `0`, and the
Grundy value of a sum of two games (move in either component) is the XOR of the components'
values (Sprague 1935, Grundy 1939).

* `GraphClassics.SpragueGrundy.grundy_eq`: `g x = mex {g y : y an option of x}`.
* `GraphClassics.SpragueGrundy.eq_grundy`: any `f` that differs from `f x` on the options of `x`
  and takes every smaller value there is the Grundy function.
* `GraphClassics.SpragueGrundy.grundy_eq_zero_iff`, `kernel_iff`: losing positions are the ones
  of Grundy value `0`.
* `GraphClassics.SpragueGrundy.grundy_sum`: `g (x, y) = g x ⊕ g y` in the sum of two games.
* `GraphClassics.SpragueGrundy.grundy_nim`, `nim_sum_two`, `add_control`: a Nim heap of size `n`
  has value `n`, so two heaps `a, b` have value `a ⊕ b`; and the value of a sum is not the
  ordinary sum (`1 ⊕ 1 = 0 ≠ 2`).
-/

namespace GraphClassics.SpragueGrundy

/-- An impartial game: finitely many options per position, no infinite play. -/
structure Game (α : Type*) where
  mv : α → Finset α
  wf : WellFounded fun y x => y ∈ mv x

/-- The minimum excluded value. -/
def mex (S : Finset ℕ) : ℕ :=
  Nat.find (⟨S.sup id + 1, fun h => by have := Finset.le_sup (f := id) h; simp only [id] at this; omega⟩ :
    ∃ n, n ∉ S)

theorem mex_notMem (S : Finset ℕ) : mex S ∉ S := Nat.find_spec (p := (· ∉ S)) _

theorem mem_of_lt_mex {S : Finset ℕ} {k : ℕ} (h : k < mex S) : k ∈ S := by
  by_contra hk; exact Nat.find_min _ h hk

theorem mex_unique {S : Finset ℕ} {n : ℕ} (h1 : n ∉ S) (h2 : ∀ k < n, k ∈ S) : mex S = n := by
  rcases lt_trichotomy (mex S) n with h | h | h
  · exact absurd (h2 _ h) (mex_notMem S)
  · exact h
  · exact absurd (mem_of_lt_mex h) h1

variable {α β : Type*}

/-- The Grundy value. -/
def grundy (G : Game α) : α → ℕ :=
  G.wf.fix fun x g => mex ((G.mv x).attach.image fun y => g y.1 y.2)

theorem grundy_eq (G : Game α) (x : α) : grundy G x = mex ((G.mv x).image (grundy G)) := by
  rw [grundy, WellFounded.fix_eq]
  congr 1
  ext k
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e⟩⟩

theorem grundy_ne {G : Game α} {x y : α} (hy : y ∈ G.mv x) : grundy G y ≠ grundy G x := by
  intro e
  have := mex_notMem ((G.mv x).image (grundy G))
  rw [← grundy_eq] at this
  exact this (Finset.mem_image.mpr ⟨y, hy, e⟩)

theorem exists_grundy {G : Game α} {x : α} {k : ℕ} (hk : k < grundy G x) :
    ∃ y ∈ G.mv x, grundy G y = k := by
  rw [grundy_eq] at hk
  simpa using mem_of_lt_mex hk

/-- **Characterisation.** A function that differs from `f x` on the options of `x` and takes
every smaller value there is the Grundy function. -/
theorem eq_grundy (G : Game α) (f : α → ℕ) (h1 : ∀ x, ∀ y ∈ G.mv x, f y ≠ f x)
    (h2 : ∀ x, ∀ k < f x, ∃ y ∈ G.mv x, f y = k) (x : α) : f x = grundy G x := by
  induction x using G.wf.induction with
  | _ x ih =>
    rw [grundy_eq]
    have himg : (G.mv x).image (grundy G) = (G.mv x).image f :=
      Finset.image_congr fun y hy => (ih y hy).symm
    rw [himg]
    refine (mex_unique ?_ ?_).symm
    · simp only [Finset.mem_image, not_exists, not_and]; exact fun y hy => h1 x y hy
    · intro k hk; simpa using h2 x k hk

/-- Losing positions have Grundy value `0`. -/
theorem grundy_eq_zero_iff (G : Game α) (x : α) :
    grundy G x = 0 ↔ ∀ y ∈ G.mv x, grundy G y ≠ 0 := by
  constructor
  · intro h y hy; rw [← h]; exact grundy_ne hy
  · intro h
    by_contra hx
    obtain ⟨y, hy, hy0⟩ := exists_grundy (Nat.pos_of_ne_zero hx)
    exact h y hy hy0

/-- Any predicate satisfying the normal-play rule (`P x` iff no option satisfies `P`) is
"Grundy value `0`". -/
theorem kernel_iff (G : Game α) (P : α → Prop) (hP : ∀ x, P x ↔ ∀ y ∈ G.mv x, ¬ P y) (x : α) :
    P x ↔ grundy G x = 0 := by
  induction x using G.wf.induction with
  | _ x ih =>
    rw [hP, grundy_eq_zero_iff]
    exact forall₂_congr fun y hy => by rw [ih y hy]

variable [DecidableEq α] [DecidableEq β]

/-- The sum of two games: move in exactly one component. -/
def Game.sum (G : Game α) (H : Game β) : Game (α × β) where
  mv p := (G.mv p.1).image (fun a => (a, p.2)) ∪ (H.mv p.2).image (fun b => (p.1, b))
  wf := Subrelation.wf (fun {y x} h => by
      obtain ⟨x1, x2⟩ := x
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        exact Prod.GameAdd.fst ha
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
        exact Prod.GameAdd.snd hb)
    (G.wf.prod_gameAdd H.wf)

theorem xor_cancel_right {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  simpa [Nat.xor_assoc] using congrArg (· ^^^ c) h

theorem xor_cancel_left {a b c : ℕ} (h : c ^^^ a = c ^^^ b) : a = b := by
  simpa [← Nat.xor_assoc] using congrArg (c ^^^ ·) h

/-- `g ⊕ (g ⊕ h ⊕ k) ⊕ h = k`. -/
theorem xor_id1 (g h k : ℕ) : g ^^^ (g ^^^ h ^^^ k) ^^^ h = k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  generalize g.testBit i = p; generalize h.testBit i = q; generalize k.testBit i = r
  revert p q r; decide

/-- `g ⊕ (h ⊕ (g ⊕ h ⊕ k)) = k`. -/
theorem xor_id2 (g h k : ℕ) : g ^^^ (h ^^^ (g ^^^ h ^^^ k)) = k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  generalize g.testBit i = p; generalize h.testBit i = q; generalize k.testBit i = r
  revert p q r; decide

theorem lt_xor_of_testBit {u w b : ℕ} (hu : u.testBit b = true) (hw : w.testBit b = true)
    (hhi : ∀ j, b < j → w.testBit j = false) : u ^^^ w < u :=
  Nat.lt_of_testBit b (by simp [Nat.testBit_xor, hu, hw]) hu fun j hj => by
    simp [Nat.testBit_xor, hhi j hj]

/-- **Sprague–Grundy.** The Grundy value of a sum is the XOR of the Grundy values. -/
theorem grundy_sum (G : Game α) (H : Game β) (x : α) (y : β) :
    grundy (G.sum H) (x, y) = grundy G x ^^^ grundy H y := by
  refine (eq_grundy (G.sum H) (fun p => grundy G p.1 ^^^ grundy H p.2) ?_ ?_ (x, y)).symm
  · rintro ⟨x, y⟩ p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      intro e
      exact grundy_ne ha (xor_cancel_right e)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      intro e
      exact grundy_ne hb (xor_cancel_left e)
  · rintro ⟨x, y⟩ k hk
    simp only at hk
    set X := grundy G x ^^^ grundy H y
    set w := k ^^^ X
    have hw0 : w ≠ 0 := by
      intro e; have : k = X := by simpa [w] using congrArg (· ^^^ X) e
      omega
    set b := w.log2
    have hwb : w.testBit b = true := Nat.testBit_log2 hw0
    have hhi : ∀ j, b < j → w.testBit j = false := fun j hj =>
      Nat.testBit_eq_false_of_lt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hj))
    have hXb : X.testBit b = true := by
      by_contra hX
      have hX : X.testBit b = false := by simpa using hX
      have hkb : k.testBit b = true := by
        have := hwb; simp only [w, Nat.testBit_xor, hX] at this; simpa using this
      have : X < k := Nat.lt_of_testBit b hX hkb fun j hj => by
        have := hhi j hj; simp only [w, Nat.testBit_xor] at this
        revert this; cases k.testBit j <;> cases X.testBit j <;> simp
      omega
    have hsplit : (grundy G x).testBit b = true ∨ (grundy H y).testBit b = true := by
      have := hXb; simp only [X, Nat.testBit_xor] at this
      revert this; cases (grundy G x).testBit b <;> cases (grundy H y).testBit b <;> simp
    rcases hsplit with hg | hg
    · obtain ⟨a, ha, hav⟩ := exists_grundy (lt_xor_of_testBit hg hwb hhi)
      refine ⟨(a, y), Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha), ?_⟩
      simp only [hav, w, X]
      rw [Nat.xor_comm k]; exact xor_id1 _ _ _
    · obtain ⟨c, hc, hcv⟩ := exists_grundy (lt_xor_of_testBit hg hwb hhi)
      refine ⟨(x, c), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), ?_⟩
      simp only [hcv, w, X]
      rw [Nat.xor_comm k]; exact xor_id2 _ _ _

/-- A Nim heap: from `n` move to any smaller size. -/
def nim : Game ℕ where
  mv n := Finset.range n
  wf := Subrelation.wf (fun h => Finset.mem_range.mp h) wellFounded_lt

theorem grundy_nim (n : ℕ) : grundy nim n = n :=
  (eq_grundy nim id (fun _ _ hy => (Finset.mem_range.mp hy).ne)
    (fun _ k hk => ⟨k, Finset.mem_range.mpr hk, rfl⟩) n).symm

/-- Two Nim heaps: Bouton's rule as a special case. -/
theorem nim_sum_two (a b : ℕ) : grundy (nim.sum nim) (a, b) = a ^^^ b := by
  rw [grundy_sum, grundy_nim, grundy_nim]

/-- Control: the value of a sum is not the ordinary sum; two heaps of size `1` have value `0`. -/
theorem add_control : grundy (nim.sum nim) (1, 1) = 0 ∧ grundy nim 1 + grundy nim 1 = 2 := by
  rw [nim_sum_two, grundy_nim]; decide

end GraphClassics.SpragueGrundy
