import GraphClassics.Paley

/-!
# Paley tournaments

For a finite field `F` with `q ≡ 3 (mod 4)` elements and quadratic character `χ`, the Paley
tournament has an arc `a → b` when `b − a` is a nonzero square, i.e. `χ(b − a) = 1`. Since `−1` is
not a square, exactly one of `a → b`, `b → a` holds for `a ≠ b`.

* `GraphClassics.PaleyTournament.isTournament`: it is a tournament;
* `GraphClassics.PaleyTournament.two_mul_outdeg`: it is regular, every out-degree being `(q − 1)/2`;
* `GraphClassics.PaleyTournament.four_mul_common_out` (Reid–Brown 1972): it is doubly regular, every
  two distinct vertices having exactly `(q − 3)/4` common out-neighbours.

## Proof

For `b ≠ a`, `[a → b] = (1 + χ(b − a)) / 2`. Summing over `b`, with `∑ χ = 0`, gives `2 · d⁺(a) = q − 1`.
For `a ≠ c`, `4 [a → b][c → b] = (1 + χ(b − a))(1 + χ(b − c))` except at `b = a` and `b = c`, where the
right side is `1 + χ(a − c)` and `1 + χ(c − a)`, which add up to `2`. The correlation
`∑_b χ(a − b) χ(c − b) = −1` (`GraphClassics.Paley.sum_chi_sub_mul`) then gives `q − 1 − 2 = q − 3`.
-/

namespace GraphClassics.PaleyTournament

open Finset GraphClassics.Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Paley tournament relation: `a → b` when `χ(b − a) = 1`. -/
def beats (a b : F) : Prop := a ≠ b ∧ quadraticChar F (b - a) = 1

instance : DecidableRel (beats (F := F)) :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ quadraticChar F (b - a) = 1))

omit [Fintype F] [DecidableEq F] in
theorem sub_ne_zero_of_ne'' {a z : F} (h : a ≠ z) : z - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)

/-- **The Paley relation is a tournament** when `q ≡ 3 (mod 4)`: it is irreflexive, and for `a ≠ b`
exactly one of `a → b` and `b → a` holds. -/
theorem isTournament (hF : Fintype.card F % 4 = 3) :
    (∀ a : F, ¬ beats a a) ∧ ∀ a b : F, a ≠ b → (beats a b ↔ ¬ beats b a) := by
  refine ⟨fun a h => h.1 rfl, fun a b hab => ?_⟩
  have hs := chi_sub_swap hF b a
  unfold beats
  rcases quadraticChar_dichotomy (sub_ne_zero_of_ne'' hab) with e | e <;> rw [hs] at * <;>
    simp [hab, Ne.symm hab, e]

theorem sum_chi_sub' (hF : Fintype.card F % 4 = 3) (a : F) :
    ∑ b : F, quadraticChar F (b - a) = 0 := by
  simp_rw [chi_sub_swap hF a]
  rw [sum_neg_distrib, sum_chi_sub (ringChar_ne_two hF), neg_zero]

/-- **Regularity**: `2 · d⁺(a) = q − 1`. -/
theorem two_mul_outdeg (hF : Fintype.card F % 4 = 3) (a : F) :
    2 * ((univ.filter fun b => beats a b).card : ℤ) = Fintype.card F - 1 := by
  have hpt : ∀ b : F, 2 * (if beats a b then (1 : ℤ) else 0) =
      (1 + quadraticChar F (b - a)) - (if a = b then 1 else 0) := by
    intro b
    by_cases h : a = b
    · subst h
      simp [beats]
    · rcases quadraticChar_dichotomy (sub_ne_zero_of_ne'' h) with e | e <;> simp [beats, h, e]
  rw [card_filter, Nat.cast_sum, mul_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hpt]
  rw [sum_sub_distrib, sum_add_distrib, sum_chi_sub' hF, sum_ite_eq]
  simp

/-- **Double regularity** (Reid–Brown): `4 · #{b : a → b, c → b} = q − 3` for `a ≠ c`. -/
theorem four_mul_common_out (hF : Fintype.card F % 4 = 3) {a c : F} (hac : a ≠ c) :
    4 * ((univ.filter fun b => beats a b ∧ beats c b).card : ℤ) = Fintype.card F - 3 := by
  have hca : quadraticChar F (c - a) = -quadraticChar F (a - c) := chi_sub_swap hF a c
  have hpt : ∀ b : F, 4 * (if beats a b ∧ beats c b then (1 : ℤ) else 0) =
      (1 + quadraticChar F (b - a)) * (1 + quadraticChar F (b - c)) -
        (if a = b then 1 + quadraticChar F (a - c) else 0) -
        (if c = b then 1 + quadraticChar F (c - a) else 0) := by
    intro b
    by_cases h1 : a = b
    · subst h1
      simp [beats, Ne.symm hac]
    · by_cases h2 : c = b
      · subst h2
        simp [beats, h1]
      · rcases quadraticChar_dichotomy (sub_ne_zero_of_ne'' h1) with e1 | e1 <;>
          rcases quadraticChar_dichotomy (sub_ne_zero_of_ne'' h2) with e2 | e2 <;>
          simp [beats, h1, h2, e1, e2]
  have hprod : ∀ b : F, quadraticChar F (b - a) * quadraticChar F (b - c) =
      quadraticChar F (a - b) * quadraticChar F (c - b) := by
    intro b
    rw [chi_sub_swap hF a b, chi_sub_swap hF c b]
    ring
  rw [card_filter, Nat.cast_sum, mul_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hpt]
  rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq]
  simp only [mem_univ, ite_true]
  have hexp : ∀ b : F, (1 + quadraticChar F (b - a)) * (1 + quadraticChar F (b - c)) =
      1 + quadraticChar F (b - a) + quadraticChar F (b - c) +
        quadraticChar F (a - b) * quadraticChar F (c - b) := fun b => by rw [← hprod]; ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_chi_sub' hF, sum_chi_sub' hF,
    sum_chi_sub_mul (ringChar_ne_two hF) hac, hca]
  simp
  ring

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Example: in the Paley tournament on `ZMod 7` (arcs `a → a + 1, a + 2, a + 4`) every two vertices
have exactly one common out-neighbour. -/
theorem common_out_seven {a c : ZMod 7} (hac : a ≠ c) :
    (univ.filter fun b => beats a b ∧ beats c b).card = 1 := by
  have h := four_mul_common_out (F := ZMod 7) (by simp) hac
  simp at h
  omega

instance fact_prime_five' : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Control: for `q = 5 ≡ 1 (mod 4)` the relation is not a tournament: `0 → 1` and `1 → 0`. -/
theorem not_isTournament_five : beats (0 : ZMod 5) 1 ∧ beats (1 : ZMod 5) 0 := by
  refine ⟨⟨by decide, by simp⟩, ⟨by decide, ?_⟩⟩
  rw [zero_sub]
  exact (quadraticChar_one_iff_isSquare (by decide)).mpr ⟨2, by decide⟩

end GraphClassics.PaleyTournament
