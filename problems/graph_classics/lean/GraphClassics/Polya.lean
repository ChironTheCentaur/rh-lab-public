import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Pólya enumeration theorem (counting form)

Let a finite group `G` act on a finite set `X`, and let `C` be a finite set of colours. Then the
number `N` of colourings `X → C` up to the action of `G` satisfies

  `N · |G| = ∑_{g ∈ G} |C|^{c(g)}`,

where `c(g)` is the number of cycles of `g` on `X`, i.e. the number of orbits of the cyclic group
`⟨g⟩` (Redfield 1927, Pólya 1937). `G` acts on colourings by `(g • f) x = f (g⁻¹ • x)`,
Mathlib's `arrowAction`.

* `GraphClassics.Polya.mem_fixedBy_iff`, `fixed_zpow`: a colouring is fixed by `g` iff it is
  constant along `g`, and then it is constant on the orbits of `⟨g⟩`.
* `GraphClassics.Polya.fixedByEquiv`: colourings fixed by `g` are colourings of the `⟨g⟩`-orbits.
* `GraphClassics.Polya.card_fixedBy`: `|Fix(g)| = |C|^{c(g)}`.
* `GraphClassics.Polya.polya`: the theorem.
* `GraphClassics.Polya.two_beads`, `cycles_control`: colourings of two beads up to swapping
  number `N` with `2N = k² + k`; and with `|X|` in place of `c(g)` the identity fails.

## Proof

Burnside's lemma (Mathlib's `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`) applied to
the action on colourings, plus `fixedByEquiv`.
-/

open MulAction

namespace GraphClassics.Polya

attribute [local instance] arrowAction

variable {G X C : Type*} [Group G] [MulAction G X]

theorem mem_fixedBy_iff (g : G) (f : X → C) :
    f ∈ fixedBy (X → C) g ↔ ∀ x, f (g • x) = f x := by
  rw [mem_fixedBy]
  constructor
  · intro h x
    rw [← congrFun h (g • x)]
    show f (g⁻¹ • g • x) = f x
    rw [inv_smul_smul]
  · intro h
    funext x
    show f (g⁻¹ • x) = f x
    rw [← h (g⁻¹ • x), smul_inv_smul]

theorem fixed_zpow {g : G} {f : X → C} (hf : ∀ x, f (g • x) = f x) (k : ℤ) (x : X) :
    f ((g ^ k) • x) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add_one, mul_smul, ih, hf]
  | pred n ih => rw [zpow_sub_one, mul_smul, ih, ← hf (g⁻¹ • x), smul_inv_smul]

theorem fixed_orbit {g : G} {f : X → C} (hf : ∀ x, f (g • x) = f x) {a b : X}
    (h : orbitRel (Subgroup.zpowers g) X a b) : f a = f b := by
  rw [orbitRel_apply, mem_orbit_iff] at h
  obtain ⟨⟨u, hu⟩, rfl⟩ := h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  exact fixed_zpow hf k b

/-- Colourings fixed by `g` are colourings of the orbits of `⟨g⟩`. -/
def fixedByEquiv (g : G) :
    fixedBy (X → C) g ≃ (orbitRel.Quotient (Subgroup.zpowers g) X → C) where
  toFun f := Quotient.lift f.1 fun _ _ h => fixed_orbit ((mem_fixedBy_iff g f.1).mp f.2) h
  invFun q := ⟨fun x => q (Quotient.mk _ x), (mem_fixedBy_iff g _).mpr fun _ =>
    congrArg q (Quotient.sound ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩)⟩
  left_inv _ := rfl
  right_inv _ := funext fun x => Quotient.inductionOn x fun _ => rfl

theorem card_fixedBy [Finite X] (g : G) :
    Nat.card (fixedBy (X → C) g) = Nat.card C ^ Nat.card (orbitRel.Quotient (Subgroup.zpowers g) X) := by
  rw [Nat.card_congr (fixedByEquiv g), Nat.card_fun]

/-- **Pólya enumeration (counting form).** -/
theorem polya [Fintype G] [Finite X] [Finite C] :
    Nat.card (orbitRel.Quotient G (X → C)) * Nat.card G =
      ∑ g : G, Nat.card C ^ Nat.card (orbitRel.Quotient (Subgroup.zpowers g) X) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype C := Fintype.ofFinite C
  have : Fintype (orbitRel.Quotient G (X → C)) := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G (X → C)
  simp only [← Nat.card_eq_fintype_card] at h
  rw [← h]
  exact Finset.sum_congr rfl fun g _ => card_fixedBy g

/-- The identity has `|X|` cycles. -/
theorem card_orbits_one [Finite X] :
    Nat.card (orbitRel.Quotient (Subgroup.zpowers (1 : G)) X) = Nat.card X := by
  refine (Nat.card_eq_of_bijective (Quotient.mk _) ⟨fun a b h => ?_, Quotient.mk_surjective⟩).symm
  obtain ⟨⟨u, hu⟩, hb⟩ := Quotient.exact h
  rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hu
  subst hu
  simpa using hb.symm

/-- The swap of two beads has one cycle. -/
theorem card_orbits_swap :
    Nat.card (orbitRel.Quotient (Subgroup.zpowers (Equiv.swap (0 : Fin 2) 1)) (Fin 2)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun p q => Quotient.inductionOn₂ p q fun a b => Quotient.sound ?_⟩,
    ⟨Quotient.mk _ 0⟩⟩
  have : a = b ∨ a = Equiv.swap (0 : Fin 2) 1 b := by revert a b; decide
  rcases this with rfl | rfl
  · exact ⟨1, one_smul _ _⟩
  · exact ⟨⟨_, Subgroup.mem_zpowers _⟩, rfl⟩

theorem univ_perm_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

/-- Example: `k`-colourings of two beads up to swapping number `N` with `2N = k² + k`. -/
theorem two_beads (k : ℕ) :
    Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 2)) (Fin 2 → Fin k)) * 2 = k ^ 2 + k := by
  have h := polya (G := Equiv.Perm (Fin 2)) (X := Fin 2) (C := Fin k)
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 2)), Fintype.card_perm, Fintype.card_fin,
    Nat.card_fin, univ_perm_two,
    Finset.sum_pair (by decide), card_orbits_one, card_orbits_swap] at h
  simpa using h

/-- Control: with `|X|` in place of the number of cycles the identity fails. For two beads in
two colours `N · |G| = 3 · 2 = 6`, while `∑_g 2^{|X|} = 2 · 4 = 8`. -/
theorem cycles_control :
    Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 2)) (Fin 2 → Fin 2)) * 2 ≠
      ∑ _g : Equiv.Perm (Fin 2), 2 ^ Nat.card (Fin 2) := by
  rw [two_beads, univ_perm_two,
    Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide)]
  simp

end GraphClassics.Polya
