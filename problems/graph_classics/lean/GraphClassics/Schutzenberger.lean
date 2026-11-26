import GraphClassics.SymmetricDesign
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp

/-!
# Schützenberger's theorem on symmetric designs

**Schützenberger (1949)**: if a symmetric 2-`(v, k, λ)` design exists with `v` even, then `k − λ`
is a perfect square (`GraphClassics.Schutzenberger.isSquare_sub`). This is the even case of the
Bruck–Ryser–Chowla theorem; the odd case (a Diophantine condition) is not proved here.

* `GraphClassics.Schutzenberger.isSquare_sub`: the theorem, with the definitions of
  `GraphClassics.SymmetricDesign` (`pts`, `blks2`): `|P| = |B|`, every block has `k ≥ 2` points,
  every two distinct points lie in `λ` blocks.
* `GraphClassics.Schutzenberger.sq_det`: `(det N)² = (k − λ)^(v − 1) k²` for the incidence matrix.
* `GraphClassics.Schutzenberger.no_22_7_2`: there is no symmetric 2-`(22, 7, 2)` design (a
  biplane of order 5), since `7 − 2 = 5` is not a square.

## Proof

With `N` the `v × v` incidence matrix, `N Nᵀ = (k − λ) I + λ J` (every point lies in `k` blocks,
`GraphClassics.SymmetricDesign.card_blks`). By the matrix determinant lemma
`det(N Nᵀ) = (k − λ)^v (1 + vλ / (k − λ)) = (k − λ)^(v−1) (k + λ(v − 1)) = (k − λ)^(v−1) k²`,
using `λ (v − 1) = k (k − 1)`. So `(k − λ)^(v − 1) k²` is the square of the integer `det N`; with
`v − 1` odd this makes `k − λ` a square.
-/

open Finset Matrix GraphClassics.SymmetricDesign

namespace GraphClassics.Schutzenberger

/-- If `d² = a^(2r+1) c²` in `ℤ` with `a, c ≠ 0`, then `a` is a square. -/
lemma exists_sq_of_sq_eq {a c d : ℤ} {r : ℕ} (hc : c ≠ 0) (ha : a ≠ 0)
    (h : d ^ 2 = a ^ (2 * r + 1) * c ^ 2) : ∃ t, a = t ^ 2 := by
  set e := a ^ r * c
  have he : e ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) hc
  have h' : d ^ 2 = a * e ^ 2 := by rw [h]; ring
  have hdvd : e ^ 2 ∣ d ^ 2 := ⟨a, by rw [h']; ring⟩
  obtain ⟨t, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hdvd
  refine ⟨t, ?_⟩
  have h0 : e ^ 2 * (t ^ 2 - a) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h0) he
  · linear_combination -h0

set_option linter.unusedSectionVars false

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
  {inc : P → B → Prop} [DecidableRel inc]

/-- The square incidence matrix, columns indexed through a bijection `e : P ≃ B`. -/
def N (inc : P → B → Prop) [DecidableRel inc] (e : P ≃ B) : Matrix P P ℤ :=
  fun p p' => if inc p (e p') then 1 else 0

lemma mul_transpose_apply (e : P ≃ B) (p q : P) :
    (N inc e * (N inc e)ᵀ) p q = #(blks2 inc p q) := by
  simp only [mul_apply, transpose_apply, N, mul_ite, mul_one, mul_zero]
  rw [e.sum_comp (fun b => if inc q b then (if inc p b then (1 : ℤ) else 0) else 0), blks2,
    natCast_card_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hp : inc p b <;> by_cases hq : inc q b <;> simp [hp, hq]

/-- **The determinant**: `(det N)² = (k − λ)^(v − 1) k²`. -/
theorem sq_det (hcard : Fintype.card P = Fintype.card B) {k lam : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ b, #(pts inc b) = k) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam)
    (hlk : lam < k) (hrep : k * (k - 1) = lam * (Fintype.card P - 1))
    (hv0 : 0 < Fintype.card P) (e : P ≃ B) :
    (N inc e).det ^ 2 = ((k - lam : ℕ) : ℤ) ^ (Fintype.card P - 1) * (k : ℤ) ^ 2 := by
  have hr := card_blks hcard hk2 hk hl
  set a : ℚ := ((k - lam : ℕ) : ℚ) with ha_def
  have ha : a = (k : ℚ) - lam := by rw [ha_def, Nat.cast_sub hlk.le]
  have ha0 : a ≠ 0 := by rw [ha, sub_ne_zero]; exact_mod_cast hlk.ne'
  set Nq := (N inc e).map (Int.castRingHom ℚ)
  have hmat : Nq * Nqᵀ = a • (1 + replicateCol Unit (fun _ : P => (1 : ℚ)) *
      replicateRow Unit (fun _ : P => (lam : ℚ) / a)) := by
    ext p q
    have hNN : (Nq * Nqᵀ) p q = ((N inc e * (N inc e)ᵀ) p q : ℚ) := by
      rw [show Nq * Nqᵀ = (N inc e * (N inc e)ᵀ).map (Int.castRingHom ℚ) by
        rw [Matrix.map_mul, transpose_map]]
      rfl
    rw [hNN, mul_transpose_apply]
    simp only [Matrix.smul_apply, Matrix.add_apply, one_apply, mul_apply, replicateCol_apply,
      replicateRow_apply, Fintype.sum_unique, one_mul, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [card_blks2_self, hr, ↓reduceIte]
      field_simp
      rw [ha]; push_cast; ring
    · simp only [hl p q hpq, hpq, ↓reduceIte]
      field_simp
      push_cast; ring
  have hdet : Nq.det ^ 2 = a ^ Fintype.card P * (1 + Fintype.card P * ((lam : ℚ) / a)) := by
    rw [show Nq.det ^ 2 = (Nq * Nqᵀ).det by rw [det_mul, det_transpose, sq], hmat, det_smul,
      det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, sum_const, card_univ]
  have hv1 : Fintype.card P = (Fintype.card P - 1) + 1 := by omega
  have hrepq : (k : ℚ) * ((k : ℚ) - 1) = lam * ((Fintype.card P : ℚ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℚ) hrep
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ Fintype.card P)]
      at this
    exact this
  have key : (((N inc e).det : ℚ)) ^ 2 = a ^ (Fintype.card P - 1) * (k : ℚ) ^ 2 := by
    have hcast : (((N inc e).det : ℤ) : ℚ) = Nq.det := RingHom.map_det (Int.castRingHom ℚ) (N inc e)
    rw [hcast, hdet]
    conv_lhs => rw [hv1, pow_succ]
    rw [mul_assoc, ← hv1]
    congr 1
    rw [ha] at ha0 ⊢
    field_simp
    linear_combination (-1 : ℚ) * hrepq
  have : (((N inc e).det ^ 2 : ℤ) : ℚ) =
      ((((k - lam : ℕ) : ℤ) ^ (Fintype.card P - 1) * (k : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast; rw [← key]; push_cast; rfl
  exact_mod_cast this

/-- **Schützenberger's theorem** (1949): in a symmetric 2-`(v, k, λ)` design with `v` even (and
`k ≥ 2`), `k − λ` is a perfect square. -/
theorem isSquare_sub (hcard : Fintype.card P = Fintype.card B) {k lam : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ b, #(pts inc b) = k) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam)
    (hv : Even (Fintype.card P)) (hv0 : 0 < Fintype.card P) : IsSquare (k - lam) := by
  classical
  have hr := card_blks hcard hk2 hk hl
  obtain ⟨m, hm⟩ := hv
  obtain ⟨p₀, q₀, hpq⟩ : ∃ p q : P, p ≠ q := Fintype.one_lt_card_iff.1 (by omega)
  have hlk : lam ≤ k := by
    rw [← hl p₀ q₀ hpq, ← hr p₀]
    refine card_le_card fun b hb => ?_
    simp only [blks2, blks, mem_filter, mem_univ, true_and] at hb ⊢
    exact hb.1
  by_cases ha : k - lam = 0
  · rw [ha]; exact ⟨0, rfl⟩
  have hrep : k * (k - 1) = lam * (Fintype.card P - 1) := by
    have := replication hk hl p₀
    rwa [hr p₀] at this
  have h := sq_det hcard hk2 hk hl (by omega) hrep hv0 (Fintype.equivOfCardEq hcard)
  rw [show Fintype.card P - 1 = 2 * (m - 1) + 1 by omega] at h
  obtain ⟨t, ht⟩ := exists_sq_of_sq_eq (by exact_mod_cast (by omega : k ≠ 0))
    (by exact_mod_cast ha) h
  refine ⟨t.natAbs, ?_⟩
  have : ((k - lam : ℕ) : ℤ) = (t.natAbs : ℤ) * (t.natAbs : ℤ) := by
    rw [ht, ← sq, Int.natAbs_sq]
  exact_mod_cast this

/-- **No biplane of order 5**: there is no symmetric 2-`(22, 7, 2)` design, although
`λ (v − 1) = 42 = k (k − 1)` passes the counting test. -/
theorem no_22_7_2 (inc : Fin 22 → Fin 22 → Prop) [DecidableRel inc]
    (hk : ∀ b, #(pts inc b) = 7) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = 2) : False := by
  obtain ⟨t, ht⟩ := isSquare_sub rfl (by norm_num) hk hl (by decide) (by decide)
  exact Nat.not_exists_sq (m := 2) (by norm_num) (by norm_num) ⟨t, ht.symm⟩

/-- Non-vacuity: the complements of the points of `Fin 4` form a symmetric 2-`(4, 3, 2)` design
(`v` even), and `3 − 2 = 1` is a square. -/
theorem four_example : (∀ b : Fin 4, #(pts (fun p b : Fin 4 => p ≠ b) b) = 3) ∧
    (∀ p q : Fin 4, p ≠ q → #(blks2 (fun p b : Fin 4 => p ≠ b) p q) = 2) ∧ IsSquare (3 - 2) :=
  ⟨by decide, by decide, ⟨1, rfl⟩⟩

/-- Control: `v` must be even. The Fano plane is a symmetric 2-`(7, 3, 1)` design and `3 − 1 = 2`
is not a square. -/
theorem fano_control :
    (∀ b : Fin 7, #(pts (fun p b : Fin 7 => p - b ∈ ({0, 1, 3} : Finset (Fin 7))) b) = 3) ∧
    (∀ p q : Fin 7, p ≠ q →
      #(blks2 (fun p b : Fin 7 => p - b ∈ ({0, 1, 3} : Finset (Fin 7))) p q) = 1) ∧
    ¬ IsSquare (3 - 1) := by
  refine ⟨by decide, by decide, fun ⟨t, ht⟩ => ?_⟩
  exact Nat.not_exists_sq (m := 1) (by norm_num) (by norm_num) ⟨t, ht.symm⟩

end GraphClassics.Schutzenberger
