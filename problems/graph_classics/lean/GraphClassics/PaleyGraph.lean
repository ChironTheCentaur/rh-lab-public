import GraphClassics.Paley
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Paley graphs

For a finite field `F` with `q ≡ 1 (mod 4)` elements and quadratic character `χ`, the Paley graph
joins `a` and `b` when `a − b` is a nonzero square, i.e. `χ(a − b) = 1` (symmetric because `−1` is a
square).

* `GraphClassics.PaleyGraph.isSRGWith` (Paley 1933; Sachs 1962): the Paley graph is strongly regular
  with parameters `(q, (q − 1)/2, (q − 5)/4, (q − 1)/4)`, in the sense of Mathlib's
  `SimpleGraph.IsSRGWith`;
* `GraphClassics.PaleyGraph.selfComplementary` (Sachs 1962): it is isomorphic to its complement,
  via multiplication by a non-square.

## Proof

For `z ≠ a`, `[χ(a − z) = 1] = (1 + χ(a − z)) / 2`, so `2 · deg a = ∑_{z ≠ a} (1 + χ(a − z)) = q − 1`
since `∑ χ = 0`. For `a ≠ b` with `s = χ(a − b) = χ(b − a)`, the common neighbours satisfy
`4 · #N(a, b) = ∑_z (1 + χ(a − z))(1 + χ(b − z)) − 2(1 + s) = (q − 1) − 2(1 + s)`, using the
correlation `∑_z χ(a − z) χ(b − z) = −1` from `GraphClassics.Paley.sum_chi_sub_mul`. So
`#N(a, b) = (q − 5)/4` when `s = 1` and `(q − 1)/4` when `s = −1`.
-/

namespace GraphClassics.PaleyGraph

open Finset GraphClassics.Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem ringChar_ne_two' (hF : Fintype.card F % 4 = 1) : ringChar F ≠ 2 := by
  intro h
  have := FiniteField.even_card_iff_char_two.mp h
  omega

theorem chi_neg_one' (hF : Fintype.card F % 4 = 1) : quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by omega))

theorem chi_sub_comm (hF : Fintype.card F % 4 = 1) (a b : F) :
    quadraticChar F (b - a) = quadraticChar F (a - b) := by
  rw [show b - a = -1 * (a - b) by ring, map_mul, chi_neg_one' hF, one_mul]

variable (F) in
/-- The Paley graph of a field with `q ≡ 1 (mod 4)` elements: `a ~ b` when `χ(a − b) = 1`. -/
def paleyGraph (hF : Fintype.card F % 4 = 1) : SimpleGraph F where
  Adj a b := a ≠ b ∧ quadraticChar F (a - b) = 1
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [chi_sub_comm hF]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (hF : Fintype.card F % 4 = 1) : DecidableRel (paleyGraph F hF).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ quadraticChar F (a - b) = 1))

theorem chi_dichotomy {x : F} (hx : x ≠ 0) : quadraticChar F x = 1 ∨ quadraticChar F x = -1 :=
  quadraticChar_dichotomy hx

omit [Fintype F] [DecidableEq F] in
theorem sub_ne_zero_of_ne' {a z : F} (h : a ≠ z) : a - z ≠ 0 := sub_ne_zero.mpr h

/-- `2 · deg a = q − 1`. -/
theorem two_mul_degree (hF : Fintype.card F % 4 = 1) (a : F) :
    2 * ((univ.filter fun z => a ≠ z ∧ quadraticChar F (a - z) = 1).card : ℤ) =
      Fintype.card F - 1 := by
  have hpt : ∀ z : F, 2 * (if a ≠ z ∧ quadraticChar F (a - z) = 1 then (1 : ℤ) else 0) =
      (1 + quadraticChar F (a - z)) - (if a = z then 1 else 0) := by
    intro z
    by_cases h : a = z
    · subst h
      simp
    · rcases chi_dichotomy (sub_ne_zero_of_ne' h) with h1 | h1 <;> simp [h, h1]
  rw [card_filter, Nat.cast_sum, mul_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hpt]
  rw [sum_sub_distrib, sum_add_distrib, sum_chi_sub (ringChar_ne_two' hF), sum_ite_eq]
  simp

/-- `4 · #N(a, b) = q − 3 − 2 χ(a − b)` for `a ≠ b`. -/
theorem four_mul_common (hF : Fintype.card F % 4 = 1) {a b : F} (hab : a ≠ b) :
    4 * ((univ.filter fun z => (a ≠ z ∧ quadraticChar F (a - z) = 1) ∧
        (b ≠ z ∧ quadraticChar F (b - z) = 1)).card : ℤ) =
      Fintype.card F - 3 - 2 * quadraticChar F (a - b) := by
  set s := quadraticChar F (a - b) with hs
  have hba : quadraticChar F (b - a) = s := chi_sub_comm hF a b
  have hpt : ∀ z : F, 4 * (if (a ≠ z ∧ quadraticChar F (a - z) = 1) ∧
      (b ≠ z ∧ quadraticChar F (b - z) = 1) then (1 : ℤ) else 0) =
      (1 + quadraticChar F (a - z)) * (1 + quadraticChar F (b - z)) -
        (if a = z then 1 + s else 0) - (if b = z then 1 + s else 0) := by
    intro z
    by_cases h1 : a = z
    · subst h1
      simp [Ne.symm hab, hba]
    · by_cases h2 : b = z
      · subst h2
        simp [h1, hs]
      · rcases chi_dichotomy (sub_ne_zero_of_ne' h1) with e1 | e1 <;>
          rcases chi_dichotomy (sub_ne_zero_of_ne' h2) with e2 | e2 <;>
          simp [h1, h2, e1, e2]
  rw [card_filter, Nat.cast_sum, mul_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hpt]
  rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq]
  simp only [mem_univ, ite_true]
  have hexp : ∀ z : F, (1 + quadraticChar F (a - z)) * (1 + quadraticChar F (b - z)) =
      1 + quadraticChar F (a - z) + quadraticChar F (b - z) +
        quadraticChar F (a - z) * quadraticChar F (b - z) := fun z => by ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_chi_sub (ringChar_ne_two' hF),
    sum_chi_sub (ringChar_ne_two' hF), sum_chi_sub_mul (ringChar_ne_two' hF) hab]
  simp
  ring

theorem card_commonNeighbors (hF : Fintype.card F % 4 = 1) (a b : F) :
    Fintype.card ((paleyGraph F hF).commonNeighbors a b) =
      (univ.filter fun z => (a ≠ z ∧ quadraticChar F (a - z) = 1) ∧
        (b ≠ z ∧ quadraticChar F (b - z) = 1)).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext z
  simp [SimpleGraph.mem_commonNeighbors, paleyGraph]

/-- **Paley graphs are strongly regular** with parameters `(q, (q − 1)/2, (q − 5)/4, (q − 1)/4)`. -/
theorem isSRGWith (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).IsSRGWith (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) where
  card := rfl
  regular := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have h := two_mul_degree hF a
    have hq := Fintype.card_pos (α := F)
    have : (univ.filter ((paleyGraph F hF).Adj a)) =
        univ.filter fun z => a ≠ z ∧ quadraticChar F (a - z) = 1 := rfl
    rw [this]
    omega
  of_adj := by
    intro a b hab
    rw [card_commonNeighbors]
    have h := four_mul_common hF hab.1
    rw [hab.2] at h
    omega
  of_not_adj := by
    intro a b hne hnadj
    rw [card_commonNeighbors]
    have h := four_mul_common hF hne
    have hs : quadraticChar F (a - b) = -1 := by
      rcases chi_dichotomy (sub_ne_zero_of_ne' hne) with e | e
      · exact absurd ⟨hne, e⟩ hnadj
      · exact e
    rw [hs] at h
    omega

/-- **Paley graphs are self-complementary**: multiplication by a non-square maps the Paley graph
isomorphically onto its complement. -/
theorem selfComplementary (hF : Fintype.card F % 4 = 1) :
    Nonempty (paleyGraph F hF ≃g (paleyGraph F hF)ᶜ) := by
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one (ringChar_ne_two' hF)
  have hn0 : n ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hn; norm_num at hn
  refine ⟨⟨Equiv.mulLeft₀ n hn0, ?_⟩⟩
  intro a b
  simp only [Equiv.mulLeft₀_apply, SimpleGraph.compl_adj, paleyGraph, ne_eq, mul_right_inj' hn0,
    ← mul_sub, map_mul, hn]
  by_cases hab : a = b
  · simp [hab]
  · rcases chi_dichotomy (sub_ne_zero_of_ne' hab) with e | e <;> simp [hab, e]

instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- Example: the Paley graph on `ZMod 13` is strongly regular with parameters `(13, 6, 2, 3)`. -/
theorem isSRGWith_thirteen : (paleyGraph (ZMod 13) (by simp)).IsSRGWith 13 6 2 3 := by
  have h := isSRGWith (F := ZMod 13) (by simp)
  simpa using h

/-- Control: the parameter `λ` is not `3` (`0` and `1` are adjacent, as `−1 = 5²` in `ZMod 13`). -/
theorem not_isSRGWith_thirteen : ¬ (paleyGraph (ZMod 13) (by simp)).IsSRGWith 13 6 3 3 := by
  intro h
  have hadj : (paleyGraph (ZMod 13) (by simp)).Adj 0 1 := by
    refine ⟨by decide, ?_⟩
    rw [zero_sub]
    exact chi_neg_one' (by simp)
  have h1 := h.of_adj 0 1 hadj
  have h2 := isSRGWith_thirteen.of_adj 0 1 hadj
  omega

end GraphClassics.PaleyGraph
