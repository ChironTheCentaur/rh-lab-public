import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


/-!
# Sets with distinct subset sums: the Erdős–Moser bound

If `a₁, …, aₙ ≤ M` (`n ≥ 1`) are natural numbers whose `2ⁿ` subset sums are distinct, then
`4ⁿ ≤ 16 n M²`, i.e. `M ≥ 2ⁿ/(4√n)`: `GraphClassics.DistinctSums.erdos_moser`. The bound
`aₙ ≥ (1/4) n^(−1/2) 2ⁿ` and its second-moment proof are credited to Erdős and Moser (1955) in the
introduction of Q. Dubroff, J. Fox and M. W. Xu, "A note on the Erdős distinct subset sums
problem", arXiv:2006.12988, read 2026-10-14 in its ar5iv rendering; Erdős's 1955 paper was not
checked. Erdős's conjecture `aₙ ≥ c 2ⁿ` is not addressed.

## Proof

The signed sums `Σ ±aᵢ = 2 s_S − Σ aᵢ` over the `2ⁿ` subsets `S` have second moment
`Σ_S (Σ ±aᵢ)² = 2ⁿ Σ aᵢ²` (`sum_sq_d`, by induction: each new element turns `e²` into
`(e − a)² + (e + a)² = 2e² + 2a²`). They are `2ⁿ` distinct numbers `2x − A`, and `N` such numbers
have `Σ (2x − A)² ≥ 0² + 1² + ⋯ + (N − 1)²` (`g_le_sum`: the one of largest absolute value has it
at least `N − 1`, since at most `M + 1` integers `x` have `|2x − A| ≤ M`). So
`6 Σ aᵢ² ≥ (2ⁿ − 1)(2ⁿ⁺¹ − 1)` (`sum_sq_ge`), and `Σ aᵢ² ≤ n M²` finishes.

* `GraphClassics.DistinctSums.control`: `1, 1, 1, 1` have repeated subset sums and violate the
  bound.
-/

namespace GraphClassics.DistinctSums

open Finset

/-- `Σ_{x < N} x²`. -/
def g (N : ℕ) : ℤ := ∑ k ∈ range N, (k : ℤ) ^ 2

lemma six_g (N : ℕ) : 6 * g N = ((N : ℤ) - 1) * N * (2 * N - 1) := by
  induction N with
  | zero => simp [g]
  | succ N ih =>
    unfold g at *
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `N` distinct integers `x` with `|2x − A| ≤ M` number at most `M + 1`. -/
lemma card_le_of_abs_le {X : Finset ℤ} {A : ℤ} {M : ℕ} (h : ∀ x ∈ X, |2 * x - A| ≤ M) :
    #X ≤ M + 1 := by
  have := card_le_card_of_injOn (fun x : ℤ => (2 * x - A + M).toNat / 2) (t := range (M + 1))
    (fun x hx => by
      have := abs_le.mp (h x hx)
      simp only [coe_range, Set.mem_Iio]
      omega)
    (fun x hx y hy hxy => by
      have h1 := abs_le.mp (h x hx)
      have h2 := abs_le.mp (h y hy)
      simp only at hxy
      omega)
  simpa using this

/-- **Distinct integers spread out**: for distinct integers `x`, `Σ (2x − A)² ≥ Σ_{k < N} k²`. -/
lemma g_le_sum (A : ℤ) : ∀ (N : ℕ) (X : Finset ℤ), #X = N → g N ≤ ∑ x ∈ X, (2 * x - A) ^ 2 := by
  intro N
  induction N with
  | zero => intro X _; simp [g]; exact sum_nonneg fun _ _ => sq_nonneg _
  | succ N ih =>
    intro X hX
    have hne : X.Nonempty := card_pos.mp (by omega)
    obtain ⟨x0, hx0, hmax⟩ := exists_max_image X (fun x => |2 * x - A|) hne
    have hcard := card_le_of_abs_le (M := (2 * x0 - A).natAbs) (X := X) (A := A) fun x hx => by
      rw [Int.natCast_natAbs]; exact hmax x hx
    have hM : (N : ℤ) ≤ |2 * x0 - A| := by
      rw [← Int.natCast_natAbs]; omega
    rw [← add_sum_erase X _ hx0]
    have := ih (X.erase x0) (by rw [card_erase_of_mem hx0]; omega)
    unfold g at *
    rw [sum_range_succ]
    have h2 : (N : ℤ) ^ 2 ≤ (2 * x0 - A) ^ 2 := by
      rw [← sq_abs (2 * x0 - A)]
      exact pow_le_pow_left₀ (by positivity) hM 2
    linarith

/-- The signed sum `Σ_{i ∈ I} ±a_i`, with `+` on `S`. -/
def d {ι : Type*} [DecidableEq ι] (a : ι → ℤ) (S I : Finset ι) : ℤ :=
  ∑ i ∈ I, if i ∈ S then a i else -a i

/-- **The second moment of the signed sums**: `Σ_{S ⊆ I} (Σ_{i ∈ I} ±a_i)² = 2^|I| Σ_{i ∈ I} a_i²`. -/
lemma sum_sq_d {ι : Type*} [DecidableEq ι] (a : ι → ℤ) (I : Finset ι) :
    ∑ S ∈ I.powerset, d a S I ^ 2 = 2 ^ #I * ∑ i ∈ I, a i ^ 2 := by
  induction I using Finset.induction_on with
  | empty => simp [d]
  | insert j I hj ih =>
    rw [sum_powerset_insert hj, card_insert_of_notMem hj, sum_insert hj]
    have h1 : ∀ S ∈ I.powerset, d a S (insert j I) = d a S I - a j := by
      intro S hS
      have hjS : j ∉ S := fun h => hj (mem_powerset.mp hS h)
      rw [d, sum_insert hj, d]
      simp only [hjS, ↓reduceIte]
      ring
    have h2 : ∀ S ∈ I.powerset, d a (insert j S) (insert j I) = d a S I + a j := by
      intro S hS
      rw [d, sum_insert hj, d]
      simp only [mem_insert_self, ↓reduceIte]
      have : ∑ i ∈ I, (if i ∈ insert j S then a i else -a i) =
          ∑ i ∈ I, (if i ∈ S then a i else -a i) := by
        refine sum_congr rfl fun i hi => ?_
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [mem_insert, hij, false_or]
      rw [this]
      ring
    have e1 : ∑ S ∈ I.powerset, d a S (insert j I) ^ 2 = ∑ S ∈ I.powerset, (d a S I - a j) ^ 2 :=
      sum_congr rfl fun S hS => by rw [h1 S hS]
    have e2 : ∑ S ∈ I.powerset, d a (insert j S) (insert j I) ^ 2 =
        ∑ S ∈ I.powerset, (d a S I + a j) ^ 2 :=
      sum_congr rfl fun S hS => by rw [h2 S hS]
    rw [e1, e2]
    have : ∑ S ∈ I.powerset, (d a S I - a j) ^ 2 + ∑ S ∈ I.powerset, (d a S I + a j) ^ 2 =
        2 * ∑ S ∈ I.powerset, d a S I ^ 2 + 2 ^ (#I + 1) * a j ^ 2 := by
      rw [← sum_add_distrib, mul_sum]
      rw [show ∑ S ∈ I.powerset, ((d a S I - a j) ^ 2 + (d a S I + a j) ^ 2) =
        ∑ S ∈ I.powerset, (2 * d a S I ^ 2 + 2 * a j ^ 2) from
        sum_congr rfl fun S _ => by ring]
      rw [sum_add_distrib, ← mul_sum, sum_const, card_powerset, nsmul_eq_mul]
      push_cast
      ring
    rw [this, ih]
    ring

lemma d_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℤ) (S : Finset ι) :
    d a S univ = 2 * ∑ i ∈ S, a i - ∑ i, a i := by
  have : ∑ i ∈ S, a i = ∑ i, if i ∈ S then a i else 0 := by rw [sum_ite_mem, univ_inter]
  rw [d, this, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- **Distinct subset sums force a large second moment**: if the `2ⁿ` subset sums of
`a₁, …, aₙ` are distinct, then `6 Σ aᵢ² ≥ (2ⁿ − 1)(2ⁿ⁺¹ − 1)`. -/
theorem sum_sq_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℤ)
    (hinj : Function.Injective fun S : Finset ι => ∑ i ∈ S, a i) :
    ((2 : ℤ) ^ Fintype.card ι - 1) * (2 ^ (Fintype.card ι + 1) - 1) ≤ 6 * ∑ i, a i ^ 2 := by
  set n := Fintype.card ι
  have hX : #((univ : Finset ι).powerset.image fun S => ∑ i ∈ S, a i) = 2 ^ n := by
    rw [card_image_of_injective _ hinj, card_powerset, card_univ]
  have h1 := g_le_sum (∑ i, a i) _ _ hX
  rw [sum_image fun S _ T _ h => hinj h] at h1
  have h2 : ∑ S ∈ (univ : Finset ι).powerset, (2 * ∑ i ∈ S, a i - ∑ i, a i) ^ 2 =
      2 ^ n * ∑ i, a i ^ 2 := by
    rw [show (2 : ℤ) ^ n = 2 ^ #(univ : Finset ι) by rw [card_univ], ← sum_sq_d a univ]
    exact sum_congr rfl fun S _ => by rw [d_univ]
  rw [h2] at h1
  have h6 := six_g (2 ^ n)
  push_cast at h6
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  have : (2 ^ n : ℤ) * (((2 : ℤ) ^ n - 1) * (2 ^ (n + 1) - 1)) ≤ 2 ^ n * (6 * ∑ i, a i ^ 2) := by
    rw [pow_succ]; nlinarith
  exact le_of_mul_le_mul_left this hpos

/-- **Erdős–Moser**: if `a₁, …, aₙ ≤ M` (`n ≥ 1`) have distinct subset sums, then
`4ⁿ ≤ 16 n M²`, that is, `M ≥ 2ⁿ / (4 √n)`. -/
theorem erdos_moser {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ)
    (hinj : Function.Injective fun S : Finset (Fin n) => ∑ i ∈ S, a i) {M : ℕ}
    (hM : ∀ i, a i ≤ M) : 4 ^ n ≤ 16 * n * M ^ 2 := by
  have hinj' : Function.Injective fun S : Finset (Fin n) => ∑ i ∈ S, (a i : ℤ) := by
    intro S T h
    apply hinj
    simp only at h ⊢
    exact_mod_cast h
  have h := sum_sq_ge (fun i => (a i : ℤ)) hinj'
  rw [Fintype.card_fin] at h
  have hsum : ∑ i, ((a i : ℤ)) ^ 2 ≤ n * (M : ℤ) ^ 2 := by
    calc ∑ i, ((a i : ℤ)) ^ 2 ≤ ∑ _i : Fin n, (M : ℤ) ^ 2 :=
          sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
      _ = n * (M : ℤ) ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hx : (2 : ℤ) ≤ 2 ^ n := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have key : ((4 : ℤ) ^ n) ≤ 16 * n * (M : ℤ) ^ 2 := by
    rw [show (4 : ℤ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    rw [pow_succ] at h
    nlinarith
  exact_mod_cast key

/-- Control: `1, 1, 1, 1` do not have distinct subset sums (`{0}` and `{1}` both sum to 1), and
`4⁴ > 16 · 4 · 1²`, so the hypothesis is needed. -/
theorem control : (∑ i ∈ ({0} : Finset (Fin 4)), (fun _ => (1 : ℕ)) i) =
    ∑ i ∈ ({1} : Finset (Fin 4)), (fun _ => (1 : ℕ)) i ∧ 16 * 4 * 1 ^ 2 < 4 ^ 4 := by
  refine ⟨by simp, by norm_num⟩

end GraphClassics.DistinctSums
