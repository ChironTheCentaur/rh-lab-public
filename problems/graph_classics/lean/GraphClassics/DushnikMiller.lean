import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Dushnik–Miller: the standard example has dimension `n`

The **dimension** of a partial order `P` is the least number of linear extensions of `P` whose
intersection is `P` (a *realizer*). The **standard example** `S_n` has elements
`a₁, …, aₙ, b₁, …, bₙ` with `aᵢ < bⱼ` exactly when `i ≠ j`, and no other strict relations.
Dushnik and Miller (1941) showed `dim S_n = n` for `n ≥ 2`; it is the basic example of a poset
of large dimension.

Elements are `Fin n × Bool`, with `(i, false) = aᵢ` and `(i, true) = bᵢ`.

* `GraphClassics.DushnikMiller.le_of_isRealizer`: every realizer of `S_n` has at least `n`
  linear extensions.
* `GraphClassics.DushnikMiller.isRealizer_rk`: for `n ≥ 2` the `n` extensions
  `a… < bₖ < aₖ < b…` realize `S_n`.
* `GraphClassics.DushnikMiller.dim_standard`: both, so `dim S_n = n`.
* `GraphClassics.DushnikMiller.three_example`, `single_control`: `S_3` has a realizer of size 3, and
  the single linear extension `rk 0` of `S_2` is not a realizer.

## Proof

A realizer must reverse each incomparable pair `(aᵢ, bᵢ)`, i.e. put `bᵢ` below `aᵢ` in some
extension. One extension cannot reverse two of them: `bᵢ ≤ aᵢ < bⱼ ≤ aⱼ < bᵢ`. So choosing a
reversing extension for each `i` is injective.
-/

namespace GraphClassics.DushnikMiller

variable {α : Type*}

/-- `L` is a linear extension of the relation `P`. -/
structure IsLinExt (P L : α → α → Prop) : Prop where
  refl : ∀ p, L p p
  antisymm : ∀ p q, L p q → L q p → p = q
  trans : ∀ p q r, L p q → L q r → L p r
  total : ∀ p q, L p q ∨ L q p
  ext : ∀ p q, P p q → L p q

/-- A realizer of `P`: linear extensions whose intersection is `P`. -/
def IsRealizer {ι : Type*} (P : α → α → Prop) (L : ι → α → α → Prop) : Prop :=
  (∀ j, IsLinExt P (L j)) ∧ ∀ p q, (∀ j, L j p q) → P p q

/-- The standard example `S_n`. -/
def S (n : ℕ) (p q : Fin n × Bool) : Prop :=
  p = q ∨ (p.2 = false ∧ q.2 = true ∧ p.1 ≠ q.1)

/-- **Lower bound.** A realizer of `S_n` has at least `n` members. -/
theorem le_of_isRealizer {n t : ℕ} (L : Fin t → Fin n × Bool → Fin n × Bool → Prop)
    (h : IsRealizer (S n) L) : n ≤ t := by
  have hrev : ∀ i : Fin n, ∃ j, ¬ L j (i, false) (i, true) := by
    intro i
    by_contra hc
    simp only [not_exists, not_not] at hc
    rcases h.2 _ _ hc with e | ⟨-, -, hne⟩
    · simp at e
    · exact hne rfl
  choose f hf using hrev
  have hinj : Function.Injective f := by
    intro i i' hii'
    by_contra hne
    have Lj := h.1 (f i)
    have h1 : L (f i) (i, true) (i, false) := (Lj.total _ _).resolve_left (hf i)
    have h2 : L (f i) (i', true) (i', false) := by
      rw [hii']; exact ((h.1 (f i')).total _ _).resolve_left (hf i')
    have h3 : L (f i) (i, false) (i', true) := Lj.ext _ _ (Or.inr ⟨rfl, rfl, hne⟩)
    have h4 : L (f i) (i', false) (i, true) := Lj.ext _ _ (Or.inr ⟨rfl, rfl, Ne.symm hne⟩)
    exact hf i (Lj.trans _ _ _ h3 (Lj.trans _ _ _ h2 h4))
  simpa using Fintype.card_le_of_injective f hinj

/-- The rank of an element in the `k`-th extension `a… < bₖ < aₖ < b…`. -/
def rk (n : ℕ) (k : Fin n) (p : Fin n × Bool) : ℕ :=
  if p.2 then (if p.1 = k then n else n + 2 + p.1) else (if p.1 = k then n + 1 else p.1)

theorem rk_inj (n : ℕ) (k : Fin n) : Function.Injective (rk n k) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi := i.2; have hj := j.2
  cases b <;> cases c <;> simp only [rk, Bool.false_eq_true, ↓reduceIte] at h <;>
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp only [hik, hjk, ↓reduceIte] at h <;>
    first
    | (subst hik; subst hjk; rfl)
    | omega
    | (have : i = j := Fin.ext (by omega); subst this; rfl)

/-- Each `rk n k` gives a linear extension of `S_n`. -/
theorem isLinExt_rk (n : ℕ) (k : Fin n) : IsLinExt (S n) fun p q => rk n k p ≤ rk n k q where
  refl _ := le_refl _
  antisymm _ _ h1 h2 := rk_inj n k (le_antisymm h1 h2)
  trans _ _ _ := le_trans
  total _ _ := le_total _ _
  ext := by
    rintro ⟨i, b⟩ ⟨j, c⟩ (e | ⟨hb, hc, hne⟩)
    · rw [e]
    · simp only at hb hc hne
      subst hb; subst hc
      have hi := i.2; have hj := j.2
      simp only [rk, Bool.false_eq_true, ↓reduceIte]
      by_cases hik : i = k <;> by_cases hjk : j = k <;> simp only [hik, hjk, ↓reduceIte] <;>
        omega

/-- **Upper bound.** For `n ≥ 2` the extensions `rk n k` realize `S_n`. -/
theorem isRealizer_rk {n : ℕ} (hn : 2 ≤ n) :
    IsRealizer (S n) fun k p q => rk n k p ≤ rk n k q := by
  refine ⟨isLinExt_rk n, ?_⟩
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi := i.2; have hj := j.2
  cases b <;> cases c
  · -- `aᵢ, aⱼ`
    by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    · have := h i
      simp only [rk, Bool.false_eq_true, ↓reduceIte, Ne.symm hij] at this
      omega
  · -- `aᵢ, bⱼ`
    by_cases hij : i = j
    · subst hij
      have := h i
      simp only [rk, Bool.false_eq_true, ↓reduceIte] at this
      omega
    · exact Or.inr ⟨rfl, rfl, hij⟩
  · -- `bᵢ, aⱼ`: use an extension with `k ≠ i`
    have hk : ∃ k : Fin n, k ≠ i := by
      by_cases h0 : (i : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
      · exact ⟨⟨0, by omega⟩, fun e => h0 (by rw [← e])⟩
    obtain ⟨k, hk⟩ := hk
    have := h k
    simp only [rk, Bool.false_eq_true, ↓reduceIte, Ne.symm hk] at this
    split_ifs at this <;> omega
  · -- `bᵢ, bⱼ`
    by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    · have := h j
      simp only [rk, ↓reduceIte, hij] at this
      omega

/-- **Dushnik–Miller (1941).** For `n ≥ 2`, `S_n` has a realizer of size `n` and none smaller. -/
theorem dim_standard {n : ℕ} (hn : 2 ≤ n) :
    (∃ L : Fin n → Fin n × Bool → Fin n × Bool → Prop, IsRealizer (S n) L) ∧
      ∀ t (L : Fin t → Fin n × Bool → Fin n × Bool → Prop), IsRealizer (S n) L → n ≤ t :=
  ⟨⟨_, isRealizer_rk hn⟩, fun _ L h => le_of_isRealizer L h⟩

/-- Example: `S_3` has a realizer of size 3. -/
theorem three_example : ∃ L : Fin 3 → Fin 3 × Bool → Fin 3 × Bool → Prop, IsRealizer (S 3) L :=
  ⟨_, isRealizer_rk (le_refl _ |>.trans (by decide))⟩

/-- Control: `rk 2 0` is a linear extension of `S_2`, but on its own it is not a realizer. -/
theorem single_control :
    IsLinExt (S 2) (fun p q => rk 2 0 p ≤ rk 2 0 q) ∧
      ¬ IsRealizer (S 2) (fun (_ : Fin 1) p q => rk 2 0 p ≤ rk 2 0 q) :=
  ⟨isLinExt_rk 2 0, fun h => absurd (le_of_isRealizer _ h) (by decide)⟩

end GraphClassics.DushnikMiller
