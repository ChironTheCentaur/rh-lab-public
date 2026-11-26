import Mathlib.Order.ModularLattice
import Mathlib.Data.Finset.Sups

/-!
# The `N₅` and `M₃` theorems of Dedekind and Birkhoff

For a lattice `α`:

* `GraphClassics.DedekindBirkhoff.isModularLattice_iff_forall_not_isPentagon` (Dedekind 1900): `α`
  is modular (Mathlib's `IsModularLattice`) exactly when it contains no pentagon, that is no
  `a < c` and `b` with `a ⊓ b = c ⊓ b` and `a ⊔ b = c ⊔ b`. Such `a, b, c` with `a ⊓ b` and `a ⊔ b`
  form a copy of `N₅` (`IsPentagon.not_le`: `b` is incomparable with `a` and `c`).
* `GraphClassics.DedekindBirkhoff.distrib_iff` (Birkhoff 1934): `α` is distributive exactly when
  it contains neither a pentagon nor a diamond, that is three distinct elements with one common
  pairwise meet and one common pairwise join (a copy of `M₃`).
* `GraphClassics.DedekindBirkhoff.distrib_iff_cancel`: `α` is distributive exactly when
  `a ⊓ b = c ⊓ b` and `a ⊔ b = c ⊔ b` force `a = c`; and
  `GraphClassics.DedekindBirkhoff.distrib_of_daykin` (Daykin 1977, the converse that Mathlib's
  `FourFunctions.lean` lists as a TODO): if `|s| |t| ≤ |s ⊼ t| |s ⊻ t|` for all finite `s, t`, then `α`
  is distributive.
* `GraphClassics.DedekindBirkhoff.distrib_iff_median`: a modular lattice is distributive exactly
  when `(x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x) = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)` for all `x, y, z`.

## Proof

If `x ≤ z` and `(x ⊔ y) ⊓ z > x ⊔ (y ⊓ z)`, the two sides and `y` form a pentagon; conversely a
pentagon violates the modular law at `a ≤ c`. In a modular lattice let `d` and `e` be the two sides
of the median identity (`d ≤ e` always). Then `x ⊓ e = x ⊓ (y ⊔ z)` and `x ⊓ d = (x ⊓ y) ⊔ (x ⊓ z)`,
so `d = e` gives distributivity; and `x' = (x ⊓ e) ⊔ d`, `y'`, `z'` pairwise meet in `d` and join
in `e`, so `d < e` gives a diamond (Grätzer, *Lattice Theory: Foundation*, Theorem 101).
-/

namespace GraphClassics.DedekindBirkhoff

variable {α : Type*} [Lattice α]

/-- `a < c` and `b` span a pentagon `N₅`: `b` has the same meet and the same join with both. -/
def IsPentagon (a b c : α) : Prop := a < c ∧ a ⊓ b = c ⊓ b ∧ a ⊔ b = c ⊔ b

/-- `x, y, z` span a diamond `M₃`: distinct, with one common pairwise meet and one common pairwise
join. -/
def IsDiamond (x y z : α) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x ⊓ y = y ⊓ z ∧ y ⊓ z = z ⊓ x ∧ x ⊔ y = y ⊔ z ∧ y ⊔ z = z ⊔ x

/-- In a pentagon `b` is incomparable with `a` and `c`. -/
lemma IsPentagon.not_le {a b c : α} (h : IsPentagon a b c) :
    ¬ b ≤ c ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ c ≤ b := by
  obtain ⟨hac, hi, hs⟩ := h
  have h1 : ¬ b ≤ c := by
    intro hbc
    have hba : b ≤ a := by
      have : c ⊓ b = b := inf_eq_right.2 hbc
      rw [← hi] at this
      rw [← this]
      exact inf_le_left
    rw [sup_eq_left.2 hba, sup_eq_left.2 hbc] at hs
    exact hac.ne hs
  have h2 : ¬ a ≤ b := by
    intro hab
    have hcb : c ≤ b := by
      have : a ⊔ b = b := sup_eq_right.2 hab
      rw [hs] at this
      rw [← this]
      exact le_sup_left
    rw [inf_eq_left.2 hab, inf_eq_left.2 hcb] at hi
    exact hac.ne hi
  exact ⟨h1, h2, fun h => h1 (h.trans hac.le), fun h => h2 (hac.le.trans h)⟩

/-- **Dedekind's `N₅` theorem**: a lattice is modular exactly when it has no pentagon. -/
theorem isModularLattice_iff_forall_not_isPentagon :
    IsModularLattice α ↔ ∀ a b c : α, ¬ IsPentagon a b c := by
  constructor
  · intro _ a b c ⟨hac, hi, hs⟩
    exact hac.ne (eq_of_le_of_inf_le_of_sup_le hac.le hi.ge hs.ge)
  · intro h
    refine ⟨fun {x} y {z} hxz => ?_⟩
    by_contra hlt
    have hac : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
      sup_le (le_inf le_sup_left hxz) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
    refine h (x ⊔ y ⊓ z) y ((x ⊔ y) ⊓ z) ⟨lt_of_le_of_ne hac fun he => hlt he.ge, ?_, ?_⟩
    · refine le_antisymm (inf_le_inf_right _ hac) (le_inf ?_ inf_le_right)
      exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans le_sup_right
    · refine le_antisymm (sup_le_sup_right hac _) (sup_le ?_ le_sup_right)
      exact inf_le_left.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)

/-- The lower side of the median identity. -/
def med (x y z : α) : α := x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x

/-- The upper side of the median identity. -/
def dmed (x y z : α) : α := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)

lemma med_rot (x y z : α) : med y z x = med x y z := by
  simp only [med]; ac_rfl

lemma dmed_rot (x y z : α) : dmed y z x = dmed x y z := by
  simp only [dmed]; ac_rfl

lemma med_le_dmed (x y z : α) : med x y z ≤ dmed x y z := by
  simp only [med, dmed]
  refine sup_le (sup_le ?_ ?_) ?_ <;> refine le_inf (le_inf ?_ ?_) ?_ <;>
    first
    | exact inf_le_left.trans le_sup_left
    | exact inf_le_left.trans le_sup_right
    | exact inf_le_right.trans le_sup_left

lemma inf_dmed (x y z : α) : x ⊓ dmed x y z = x ⊓ (y ⊔ z) := by
  simp only [dmed]
  refine le_antisymm (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right))) ?_
  exact le_inf inf_le_left (le_inf (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
    (inf_le_left.trans le_sup_right))

variable [IsModularLattice α]

lemma inf_med (x y z : α) : x ⊓ med x y z = x ⊓ y ⊔ x ⊓ z := by
  simp only [med]
  have ha : x ⊓ y ⊔ z ⊓ x ≤ x := sup_le inf_le_left inf_le_right
  have hm : x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x = (x ⊓ y ⊔ z ⊓ x) ⊔ y ⊓ z := by ac_rfl
  rw [hm, inf_comm, sup_inf_assoc_of_le _ ha, inf_comm z x]
  refine le_antisymm (sup_le le_rfl ?_) le_sup_left
  exact (le_inf (inf_le_right) (inf_le_left.trans inf_le_left)).trans le_sup_left

/-- The key modular computation: `(x ⊔ y ⊓ z) ⊓ (y ⊔ z ⊓ x) ≤ med x y z`. -/
lemma key_le (x y z : α) : (x ⊔ y ⊓ z) ⊓ (y ⊔ z ⊓ x) ≤ med x y z := by
  have m1 : (z ⊓ x ⊔ y) ⊓ x = z ⊓ x ⊔ y ⊓ x := sup_inf_assoc_of_le y inf_le_right
  have m2 : (y ⊓ z ⊔ x) ⊓ (y ⊔ z ⊓ x) = y ⊓ z ⊔ x ⊓ (y ⊔ z ⊓ x) :=
    sup_inf_assoc_of_le x (inf_le_left.trans le_sup_left)
  have m3 : x ⊓ (y ⊔ z ⊓ x) = z ⊓ x ⊔ y ⊓ x := by
    rw [← m1, inf_comm x, sup_comm y]
  rw [sup_comm x, m2, m3]
  simp only [med]
  exact sup_le (le_sup_of_le_left le_sup_right)
    (sup_le le_sup_right (le_sup_of_le_left (le_sup_of_le_left (by rw [inf_comm]))))

/-- The dual computation: `dmed x y z ≤ x ⊓ (y ⊔ z) ⊔ y ⊓ (z ⊔ x)`. -/
lemma le_key (x y z : α) : dmed x y z ≤ x ⊓ (y ⊔ z) ⊔ y ⊓ (z ⊔ x) := by
  have n1 : (y ⊔ x) ⊓ (y ⊔ z) = y ⊔ x ⊓ (y ⊔ z) := sup_inf_assoc_of_le x le_sup_left
  have n2 : (x ⊓ (y ⊔ z) ⊔ y) ⊓ (z ⊔ x) = x ⊓ (y ⊔ z) ⊔ y ⊓ (z ⊔ x) :=
    sup_inf_assoc_of_le y (inf_le_left.trans le_sup_right)
  rw [← n2, sup_comm _ y, ← n1]
  simp only [dmed]
  exact le_inf (le_inf (inf_le_left.trans (inf_le_left.trans (le_of_eq (sup_comm x y))))
    (inf_le_left.trans inf_le_right)) inf_le_right

/-- `x' = (x ⊓ e) ⊔ d` and `y' = (y ⊓ e) ⊔ d` meet in `d` and join in `e`. -/
lemma pair (x y z : α) :
    (x ⊓ dmed x y z ⊔ med x y z) ⊓ (y ⊓ dmed x y z ⊔ med x y z) = med x y z ∧
      (x ⊓ dmed x y z ⊔ med x y z) ⊔ (y ⊓ dmed x y z ⊔ med x y z) = dmed x y z := by
  have hde := med_le_dmed x y z
  constructor
  · refine le_antisymm (le_trans (inf_le_inf ?_ ?_) (key_le x y z)) (le_inf le_sup_right le_sup_right)
    · refine sup_le (inf_le_left.trans le_sup_left) ?_
      simp only [med]
      exact sup_le (sup_le (inf_le_left.trans le_sup_left) le_sup_right)
        (inf_le_right.trans le_sup_left)
    · refine sup_le (inf_le_left.trans le_sup_left) ?_
      simp only [med]
      exact sup_le (sup_le (inf_le_right.trans le_sup_left) (inf_le_left.trans le_sup_left))
        le_sup_right
  · refine le_antisymm (sup_le (sup_le inf_le_right hde) (sup_le inf_le_right hde)) ?_
    refine (le_key x y z).trans (sup_le_sup ?_ ?_)
    · rw [← inf_dmed]; exact le_sup_left
    · have : y ⊓ dmed x y z = y ⊓ (z ⊔ x) := by rw [← dmed_rot, inf_dmed]
      rw [← this]; exact le_sup_left

/-- In a modular lattice, `d < e` for some `x, y, z` gives a diamond. -/
lemma isDiamond_of_med_ne (x y z : α) (h : med x y z ≠ dmed x y z) :
    IsDiamond (x ⊓ dmed x y z ⊔ med x y z) (y ⊓ dmed x y z ⊔ med x y z)
      (z ⊓ dmed x y z ⊔ med x y z) := by
  obtain ⟨i1, s1⟩ := pair x y z
  obtain ⟨i2, s2⟩ := pair y z x
  obtain ⟨i3, s3⟩ := pair z x y
  rw [dmed_rot, med_rot] at i2 s2
  rw [← dmed_rot, ← med_rot] at i3 s3
  have ne : ∀ p q : α, p ⊓ q = med x y z → p ⊔ q = dmed x y z → p ≠ q := by
    intro p q hi hs hpq
    subst hpq
    rw [inf_idem] at hi
    rw [sup_idem] at hs
    exact h (hi.symm.trans hs)
  exact ⟨ne _ _ i1 s1, ne _ _ i2 s2, ne _ _ i3 s3, i1.trans i2.symm, i2.trans i3.symm,
    s1.trans s2.symm, s2.trans s3.symm⟩

omit [IsModularLattice α] in
/-- A distributive lattice has no diamond. -/
lemma not_isDiamond_of_distrib (hd : ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) (x y z : α) :
    ¬ IsDiamond x y z := by
  rintro ⟨hxy, -, -, hi1, hi2, hs1, hs2⟩
  have hxz : x ⊓ z = x ⊓ y := by rw [inf_comm, ← hi2, ← hi1]
  have hyx : y ⊓ x = x ⊓ y := inf_comm _ _
  have hyz : y ⊓ z = x ⊓ y := hi1.symm
  have hx : x = x ⊓ y := by
    have : x ≤ y ⊔ z := hs1 ▸ le_sup_left
    calc x = x ⊓ (y ⊔ z) := (inf_eq_left.2 this).symm
      _ = x ⊓ y := by rw [hd, hxz, sup_idem]
  have hy : y = x ⊓ y := by
    have : y ≤ z ⊔ x := hs2 ▸ le_sup_left
    calc y = y ⊓ (z ⊔ x) := (inf_eq_left.2 this).symm
      _ = x ⊓ y := by rw [hd, hyz, hyx, sup_idem]
  exact hxy (hx.trans hy.symm)

/-- A modular lattice is distributive exactly when the median identity holds. -/
theorem distrib_iff_median :
    (∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔ ∀ x y z : α, med x y z = dmed x y z := by
  constructor
  · intro hd x y z
    by_contra hne
    exact not_isDiamond_of_distrib hd _ _ _ (isDiamond_of_med_ne x y z hne)
  · intro hm x y z
    rw [← inf_dmed, ← hm, inf_med]

omit [IsModularLattice α] in
/-- **Birkhoff's `M₃`–`N₅` theorem**: a lattice is distributive exactly when it has neither a
pentagon nor a diamond. -/
theorem distrib_iff :
    (∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
      (∀ a b c : α, ¬ IsPentagon a b c) ∧ ∀ x y z : α, ¬ IsDiamond x y z := by
  constructor
  · intro hd
    refine ⟨isModularLattice_iff_forall_not_isPentagon.1 ⟨fun {x} y {z} hxz => ?_⟩,
      not_isDiamond_of_distrib hd⟩
    rw [inf_comm, hd, inf_eq_right.2 hxz, inf_comm]
  · rintro ⟨hp, hdia⟩
    have := isModularLattice_iff_forall_not_isPentagon.2 hp
    refine distrib_iff_median.2 fun x y z => ?_
    by_contra hne
    exact hdia _ _ _ (isDiamond_of_med_ne x y z hne)

omit [IsModularLattice α] in
/-- **Cancellation criterion**: a lattice is distributive exactly when `a ⊓ b = c ⊓ b` and
`a ⊔ b = c ⊔ b` force `a = c`. -/
theorem distrib_iff_cancel :
    (∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
      ∀ a b c : α, a ⊓ b = c ⊓ b → a ⊔ b = c ⊔ b → a = c := by
  constructor
  · intro hd a b c hi hs
    calc a = a ⊓ (c ⊔ b) := by rw [← hs, inf_sup_self]
      _ = a ⊓ c ⊔ c ⊓ b := by rw [hd, hi]
      _ = c ⊓ (a ⊔ b) := by rw [hd, inf_comm c a]
      _ = c := by rw [hs, inf_sup_self]
  · intro hc
    refine distrib_iff.2 ⟨fun a b c ⟨hac, hi, hs⟩ => hac.ne (hc a b c hi hs), ?_⟩
    rintro x y z ⟨hxy, -, -, hi1, hi2, hs1, hs2⟩
    refine hxy (hc x z y ?_ ?_)
    · rw [inf_comm x z, ← hi2, ← hi1]
    · rw [sup_comm x z, ← hs2, ← hs1]

open scoped FinsetFamily in
omit [IsModularLattice α] in
/-- **Daykin's converse** (1977): a lattice in which `|s| |t| ≤ |s ⊼ t| |s ⊻ t|` for all finite sets
`s` and `t` is distributive (Mathlib proves the inequality for distributive lattices,
`Finset.le_card_infs_mul_card_sups`). Only `|s| = 2`, `|t| = 1` is used. -/
theorem distrib_of_daykin [DecidableEq α]
    (h : ∀ s t : Finset α, s.card * t.card ≤ (s ⊼ t).card * (s ⊻ t).card) :
    ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by
  refine distrib_iff_cancel.2 fun a b c hi hs => ?_
  by_contra hac
  have := h {a, c} {b}
  rw [Finset.infs_singleton, Finset.sups_singleton, Finset.card_singleton, Finset.card_pair hac,
    Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton,
    hi, hs] at this
  simp at this

end GraphClassics.DedekindBirkhoff
