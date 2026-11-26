import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fin.VecNotation

/-!
# The Hoffman–Singleton theorem

**Hoffman–Singleton (1960)**: a strongly regular graph with parameters `(n, k, 0, 1)` (a Moore graph
of diameter 2: `k`-regular, adjacent vertices have no common neighbour, non-adjacent ones exactly
one) has `k ∈ {0, 1, 2, 3, 7, 57}`. (`k = 0, 1` are the one-vertex graph and `K₂`; `2, 3, 7` are the
pentagon, the Petersen graph and the Hoffman–Singleton graph; `57` is open.)

* `GraphClassics.HoffmanSingleton.degree_mem`: the theorem, for Mathlib's `IsSRGWith n k 0 1`.
* `GraphClassics.HoffmanSingleton.trace_idempotent`: an idempotent matrix over a field has trace a
  natural number (its rank).
* `GraphClassics.HoffmanSingleton.trace_eq_mul_sub`: if `E² = E`, `QE = EQ = Q` and `Q² = s² E` with
  `s ≠ 0`, then `tr Q = s (a − b)` for natural numbers `a`, `b`.

## Proof

With `A` the adjacency matrix and `J` the all-ones matrix, `A² + A − (k − 1) I = J` and `n = k² + 1`.
Put `E = I − J/n` and `Q = 2A + I − ((2k + 1)/n) J`. Then `E² = E`, `QE = EQ = Q`,
`Q² = (4k − 3) E` and `tr Q = n − 2k − 1 = k² − 2k`. If `4k − 3 = t²` is a perfect square,
`(E ± Q/t)/2` are idempotents, so `t ∣ k² − 2k`; as `16(k² − 2k) = t⁴ − 2t² − 15`, `t ∣ 15`
and `k ∈ {1, 3, 7, 57}`. Otherwise `X² − (4k − 3)` is irreducible over `ℚ`; over the field
`ℚ(√(4k − 3))` the same idempotents give `tr Q = √(4k − 3) · m` with `m ∈ ℤ`, which forces `m = 0`,
so `k² − 2k = 0`.
-/

open Matrix Finset

namespace GraphClassics.HoffmanSingleton

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An idempotent matrix over a field has trace a natural number. -/
theorem trace_idempotent {K : Type*} [Field K] (P : Matrix ι ι K) (h : P * P = P) :
    ∃ m : ℕ, P.trace = m := by
  have hid : IsIdempotentElem (Matrix.toLin' P) := by
    show _ * _ = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  exact ⟨_, (Matrix.trace_toLin'_eq P).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ hid).trace⟩

/-- If `E² = E`, `QE = EQ = Q` and `Q² = s² E` with `s ≠ 0` (characteristic not 2), then
`tr Q = s (a − b)` with `a, b` natural. -/
theorem trace_eq_mul_sub {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (Q E : Matrix ι ι K)
    (hE : E * E = E) (hQE : Q * E = Q) (hEQ : E * Q = Q) (s : K) (hs : s ≠ 0)
    (hQ : Q * Q = (s * s) • E) : ∃ a b : ℕ, Q.trace = s * ((a : K) - b) := by
  set P := (2 : K)⁻¹ • (E + s⁻¹ • Q)
  set R := (2 : K)⁻¹ • (E - s⁻¹ • Q)
  have hP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hE, hQE, hEQ,
      hQ, smul_smul, smul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hR : R * R = R := by
    simp only [R, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hE, hQE, hEQ,
      hQ, smul_smul, smul_sub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  obtain ⟨a, ha⟩ := trace_idempotent P hP
  obtain ⟨b, hb⟩ := trace_idempotent R hR
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb]
  simp only [P, R, trace_smul, trace_add, trace_sub, smul_eq_mul]
  field_simp
  ring

/-- If `E² = E`, `QE = EQ = Q` and `Q² = c E` over `ℚ` with `c` not the square of a rational,
then `tr Q = 0`. -/
theorem trace_eq_zero_of_not_sq (Q E : Matrix ι ι ℚ) (hE : E * E = E) (hQE : Q * E = Q)
    (hEQ : E * Q = Q) (c : ℚ) (hc : ∀ x : ℚ, x * x ≠ c) (hQ : Q * Q = c • E) : Q.trace = 0 := by
  open Polynomial in
  let f : ℚ[X] := X ^ 2 - C c
  have hf : f.natDegree = 2 := by simp only [f]; compute_degree!
  have hirr : Irreducible f := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hf]; decide) fun x hx => ?_
    simp only [f, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hx
    exact hc x (by linear_combination hx)
  have : Fact (Irreducible f) := ⟨hirr⟩
  let φ := algebraMap ℚ (AdjoinRoot f)
  set s := AdjoinRoot.root f
  have hs2 : s * s = φ c := by
    have := AdjoinRoot.isRoot_root f
    simp only [f, IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub,
      eval_pow, eval_X, eval_C] at this
    simp only [φ, AdjoinRoot.algebraMap_eq]
    linear_combination this
  have hinj : Function.Injective φ := φ.injective
  have hmap : ∀ M N : Matrix ι ι ℚ, (M * N).map φ = M.map φ * N.map φ := fun M N =>
    Matrix.map_mul
  have hs : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero, eq_comm, map_eq_zero_iff φ hinj] at hs2
    exact hc 0 (by rw [hs2, mul_zero])
  have h2 : (2 : AdjoinRoot f) ≠ 0 := by
    rw [show (2 : AdjoinRoot f) = φ 2 by simp]
    exact (map_ne_zero_iff φ hinj).2 two_ne_zero
  obtain ⟨a, b, hab⟩ := trace_eq_mul_sub h2 (Q.map φ) (E.map φ) (by rw [← hmap, hE])
    (by rw [← hmap, hQE]) (by rw [← hmap, hEQ]) s hs (by
      rw [← hmap, hQ, hs2]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul])
  have htr : (Q.map φ).trace = φ Q.trace := by simp [Matrix.trace, map_sum]
  rw [htr] at hab
  by_cases hab' : a = b
  · rw [hab', sub_self, mul_zero] at hab
    exact (map_eq_zero_iff φ hinj).1 hab
  · exfalso
    have hd : ((a : AdjoinRoot f) - b) = φ ((a : ℚ) - b) := by rw [map_sub, map_natCast, map_natCast]
    have hd0 : ((a : ℚ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab')
    have hsq : s = φ (Q.trace / ((a : ℚ) - b)) := by
      have hne : ((a : AdjoinRoot f) - b) ≠ 0 := by rw [hd]; exact (map_ne_zero_iff φ hinj).2 hd0
      rw [map_div₀, hab, ← hd, mul_div_assoc, div_self hne, mul_one]
    refine hc (Q.trace / ((a : ℚ) - b)) (hinj ?_)
    rw [map_mul, ← hsq, hs2]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hoffman–Singleton** (1960): a strongly regular graph with parameters `(n, k, 0, 1)` on a
nonempty vertex set has `k ∈ {0, 1, 2, 3, 7, 57}`. -/
theorem degree_mem [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ}
    (h : G.IsSRGWith n k 0 1) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
  have hn : Fintype.card V = n := h.card
  have hn0 : 0 < n := hn ▸ Fintype.card_pos
  have hkn : k < n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [← h.regular v, ← hn]
    exact G.degree_lt_card_verts v
  have hparam := h.param_eq G hn0
  have hnk : n = k * k + 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp at hparam; omega
    · have h1 : k * (k - 1) = k * k - k := Nat.mul_sub_one k k
      have h2 : k ≤ k * k := Nat.le_mul_self k
      simp only [Nat.sub_zero, mul_one] at hparam
      omega
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · exact Or.inl hk0
  -- the matrix identities over `ℚ`
  set A := G.adjMatrix ℚ
  set J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  set N : ℚ := (n : ℚ)
  have hN : N = (k : ℚ) ^ 2 + 1 := by simp only [N, hnk]; push_cast; ring
  have hN0 : N ≠ 0 := by rw [hN]; positivity
  have hAA : A * A = ((k : ℚ) - 1) • (1 : Matrix V V ℚ) + J - A := by
    have := h.matrix_eq (α := ℚ)
    rw [sq, ← Nat.cast_smul_eq_nsmul ℚ, zero_smul, add_zero, one_smul] at this
    rw [this]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.compl_adj, J, Matrix.of_apply, Matrix.one_apply, A, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases ha : G.Adj i j <;> simp [hij, ha]
  have hAJ : A * J = (k : ℚ) • J := by
    ext i j
    simp [A, J, SimpleGraph.adjMatrix_mul_apply, h.regular i]
  have hJA : J * A = (k : ℚ) • J := by
    ext i j
    simp [A, J, SimpleGraph.mul_adjMatrix_apply, h.regular j]
  have hJJ : J * J = N • J := by
    ext i j
    simp [J, Matrix.mul_apply, N, hn]
  set E : Matrix V V ℚ := 1 - N⁻¹ • J
  set Q : Matrix V V ℚ := (2 : ℚ) • A + 1 - ((2 * k + 1) / N) • J
  have hE : E * E = E := by
    simp only [E, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJJ, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hQE : Q * E = Q := by
    simp only [Q, E, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hJJ, hAJ, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hN] at *
    field_simp
    ring
  have hEQ : E * Q = Q := by
    simp only [Q, E, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hJJ, hJA, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hN] at *
    field_simp
    ring
  have hQQ : Q * Q = (4 * (k : ℚ) - 3) • E := by
    simp only [Q, E, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hJJ, hJA, hAJ, hAA,
      smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hN] at *
    field_simp
    ring
  have htrQ : Q.trace = (k : ℚ) ^ 2 - 2 * k := by
    simp only [Q, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, A,
      SimpleGraph.trace_adjMatrix, smul_eq_mul]
    have hJt : J.trace = N := by simp [J, Matrix.trace, N, hn]
    rw [hJt, hn]
    change (2 : ℚ) * 0 + N - (2 * k + 1) / N * N = _
    rw [div_mul_cancel₀ _ hN0, hN]
    ring
  by_cases hsq : ∃ t : ℕ, t * t = 4 * k - 3
  · obtain ⟨t, ht⟩ := hsq
    have ht0 : t ≠ 0 := by rintro rfl; omega
    have htq : (t : ℚ) * t = 4 * (k : ℚ) - 3 := by
      have : ((t * t : ℕ) : ℚ) = ((4 * k - 3 : ℕ) : ℚ) := by rw [ht]
      push_cast [Nat.cast_sub (by omega : 3 ≤ 4 * k)] at this
      exact this
    obtain ⟨a, b, hab⟩ := trace_eq_mul_sub two_ne_zero Q E hE hQE hEQ (t : ℚ)
      (by exact_mod_cast ht0) (by rw [htq]; exact hQQ)
    rw [htrQ] at hab
    have hz : ((k : ℤ) ^ 2 - 2 * k) = t * ((a : ℤ) - b) := by exact_mod_cast hab
    have htz : (t : ℤ) * t = 4 * k - 3 := by exact_mod_cast htq
    have hdvd : (t : ℤ) ∣ 15 :=
      ⟨t ^ 3 - 2 * t - 16 * ((a : ℤ) - b), by
        linear_combination (-16) * hz + (2 - ((t : ℤ) * t + 4 * k - 3)) * htz⟩
    have hdvd' : t ∣ 15 := by exact_mod_cast hdvd
    have hmem : t ∈ Nat.divisors 15 := Nat.mem_divisors.2 ⟨hdvd', by norm_num⟩
    rw [show Nat.divisors 15 = {1, 3, 5, 15} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> omega
  · have hnot : ∀ x : ℚ, x * x ≠ 4 * (k : ℚ) - 3 := by
      intro x hx
      have hc : ((4 * k - 3 : ℕ) : ℚ) = 4 * (k : ℚ) - 3 := by
        push_cast [Nat.cast_sub (by omega : 3 ≤ 4 * k)]; ring
      have : IsSquare ((4 * k - 3 : ℕ) : ℚ) := ⟨x, by rw [hc, hx]⟩
      obtain ⟨r, hr⟩ := Rat.isSquare_natCast_iff.1 this
      exact hsq ⟨r, hr.symm⟩
    have h0 := trace_eq_zero_of_not_sq Q E hE hQE hEQ _ hnot hQQ
    rw [htrQ] at h0
    have h0' : k * k = 2 * k := by
      have : ((k * k : ℕ) : ℚ) = ((2 * k : ℕ) : ℚ) := by push_cast; linear_combination h0
      exact_mod_cast this
    right; right; left
    exact Nat.eq_of_mul_eq_mul_right hk1 h0'

/-- The pentagon: `i ~ j` iff `j − i = ±1` in `ZMod`-style arithmetic on `Fin 5`. -/
def pentagon : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun i j => j = i + 1

instance : DecidableRel pentagon.Adj := fun i j => by
  unfold pentagon SimpleGraph.fromRel; infer_instance

/-- Non-vacuity: the pentagon is strongly regular with parameters `(5, 2, 0, 1)`, the `k = 2`
case. -/
theorem pentagon_isSRGWith : pentagon.IsSRGWith 5 2 0 1 where
  card := rfl
  regular := by intro v; revert v; decide
  of_adj := by decide
  of_not_adj := by intro v w; revert v w; decide

/-- The 2-subsets of `Fin 5`, listed. -/
def pairs : Fin 10 → Finset (Fin 5) := ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

/-- The Petersen graph as the Kneser graph `K(5, 2)`: 2-subsets of a 5-set, adjacent when
disjoint. -/
def petersen : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun i j => Disjoint (pairs i) (pairs j)

instance : DecidableRel petersen.Adj := fun i j => by
  unfold petersen SimpleGraph.fromRel; infer_instance

/-- Non-vacuity: the Petersen graph is strongly regular with parameters `(10, 3, 0, 1)`, the
`k = 3` case. -/
theorem petersen_isSRGWith : petersen.IsSRGWith 10 3 0 1 where
  card := rfl
  regular := by intro v; revert v; decide
  of_adj := by decide
  of_not_adj := by intro v w; revert v w; decide

/-- Control: the hypothesis `λ = 0` matters. The complete graph on five vertices is strongly
regular with `μ = 1` (vacuously) but `λ = 3`, and its degree `4` is not on the list. -/
theorem complete_control : (⊤ : SimpleGraph (Fin 5)).IsSRGWith 5 4 3 1 ∧
    ¬ (4 = 0 ∨ 4 = 1 ∨ 4 = 2 ∨ 4 = 3 ∨ 4 = 7 ∨ 4 = 57) :=
  ⟨SimpleGraph.IsSRGWith.top, by decide⟩

end GraphClassics.HoffmanSingleton
