import Mathlib.Combinatorics.Nullstellensatz

/-!
# Covering the cube minus a point by hyperplanes (Alon–Füredi 1993)

* `GraphClassics.AlonFuredi.coeff_prod_one_sub_X`: the coefficient of `∏_{j ∈ s} x_j` in
  `∏_{j ∈ s} (1 - x_j)` is `(-1)^|s|`.
* `GraphClassics.AlonFuredi.card_le_of_covers`: **Alon–Füredi**: over any field, hyperplanes
  `a_i · x = b_i` that avoid the origin (`b_i ≠ 0`) and cover every other point of `{0, 1}^n`
  number at least `n`.
* `GraphClassics.AlonFuredi.exists_cover`: the bound is attained by the `n` hyperplanes
  `x_1 + ⋯ + x_n = k`, `k = 1, …, n` (over a field of characteristic zero).

## Proof (Alon's Combinatorial Nullstellensatz)

With `m < n` such hyperplanes, `F = ∏_i (b_i - a_i · x) - (∏_i b_i) ∏_j (1 - x_j)` vanishes on
`{0, 1}^n`: at `0` both products are `∏ b_i`, elsewhere a hyperplane kills the first and a
coordinate `x_j = 1` the second. But `F` has total degree `n` and its coefficient of
`x_1 ⋯ x_n` is `-(∏ b_i)(-1)^n ≠ 0`, so Mathlib's Nullstellensatz gives a point of `{0, 1}^n`
where `F ≠ 0`.
-/

open Finset MvPolynomial

namespace GraphClassics.AlonFuredi

variable {K : Type*} [Field K]

/-- The coefficient of `∏_{j ∈ s} x_j` in `∏_{j ∈ s} (1 - x_j)` is `(-1)^|s|`. -/
lemma coeff_prod_one_sub_X {σ : Type*} [DecidableEq σ] (s : Finset σ) :
    (∏ j ∈ s, (1 - X j : MvPolynomial σ K)).coeff (∑ j ∈ s, Finsupp.single j 1) =
      (-1) ^ #s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdeg : (∏ j ∈ s, (1 - X j : MvPolynomial σ K)).totalDegree ≤ #s := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ j ∈ s, (1 - X j : MvPolynomial σ K).totalDegree ≤ ∑ _j ∈ s, 1 :=
            sum_le_sum fun j _ => (totalDegree_sub _ _).trans
              (max_le (by rw [totalDegree_one]; omega) ((totalDegree_X j).le))
        _ = #s := by simp
    have hd : (Finsupp.degree (∑ j ∈ s, Finsupp.single j 1 + Finsupp.single a 1 : σ →₀ ℕ)) =
        #s + 1 := by
      rw [map_add, map_sum]; simp
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha, sub_mul, one_mul, coeff_sub,
      add_comm (Finsupp.single a 1), coeff_eq_zero_of_totalDegree_lt
        (by rw [← Finsupp.degree_apply, hd]; omega),
      coeff_X_mul']
    have hmem : a ∈ (∑ j ∈ s, Finsupp.single j 1 + Finsupp.single a 1 : σ →₀ ℕ).support := by
      simp [Finsupp.mem_support_iff]
    simp only [hmem, ↓reduceIte]
    rw [add_tsub_cancel_right, ih, pow_succ]
    ring

/-- **Alon–Füredi** (1993): over a field, hyperplanes `a_i · x = b_i` avoiding the origin
(`b_i ≠ 0`) that cover every nonzero point of `{0, 1}^n` are at least `n` in number. -/
theorem card_le_of_covers (n m : ℕ) (a : Fin m → Fin n → K) (b : Fin m → K)
    (hb : ∀ i, b i ≠ 0)
    (hcover : ∀ x : Fin n → K, (∀ j, x j = 0 ∨ x j = 1) → x ≠ 0 →
      ∃ i, ∑ j, a i j * x j = b i) :
    n ≤ m := by
  classical
  by_contra! hmn
  let L : Fin m → MvPolynomial (Fin n) K := fun i => C (b i) - ∑ j, C (a i j) * X j
  let F : MvPolynomial (Fin n) K :=
    ∏ i, L i - C (∏ i, b i) * ∏ j, (1 - X j)
  let t : Fin n →₀ ℕ := ∑ j, Finsupp.single j 1
  have ht : ∀ j, t j = 1 := fun j => by simp [t, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have htdeg : t.degree = n := by simp [t, map_sum]
  have hL : ∀ i, (L i).totalDegree ≤ 1 := fun i =>
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega)
      (totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans
        (by rw [totalDegree_C, zero_add]; exact (totalDegree_X j).le)))
  have hprodL : (∏ i, L i).totalDegree ≤ m := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (L i).totalDegree ≤ ∑ _i : Fin m, 1 := sum_le_sum fun i _ => hL i
      _ = m := by simp
  have hprod1 : (C (∏ i, b i) * ∏ j : Fin n, (1 - X j : MvPolynomial (Fin n) K)).totalDegree
      ≤ n := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ j : Fin n, (1 - X j : MvPolynomial (Fin n) K).totalDegree ≤ ∑ _j : Fin n, 1 :=
          sum_le_sum fun j _ => (totalDegree_sub _ _).trans
            (max_le (by rw [totalDegree_one]; omega) ((totalDegree_X j).le))
      _ = n := by simp
  have hcoeff : F.coeff t = -((∏ i, b i) * (-1) ^ n) := by
    simp only [F, coeff_sub, coeff_C_mul]
    rw [coeff_eq_zero_of_totalDegree_lt (by rw [← Finsupp.degree_apply, htdeg]; omega),
      coeff_prod_one_sub_X, card_univ, Fintype.card_fin, zero_sub]
  have hcoeff0 : F.coeff t ≠ 0 := by
    rw [hcoeff, neg_ne_zero]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => hb i) (pow_ne_zero _ (by norm_num))
  have htot : F.totalDegree = t.degree := by
    apply le_antisymm
    · rw [htdeg]
      exact (totalDegree_sub _ _).trans (max_le (by omega) hprod1)
    · rw [Finsupp.degree_apply]
      exact le_totalDegree (mem_support_iff.2 hcoeff0)
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero F t hcoeff0 htot
    (fun _ => {0, 1}) (fun j => by rw [ht]; simp)
  have hs' : ∀ j, s j = 0 ∨ s j = 1 := fun j => by simpa using hs j
  apply hne
  simp only [F, L, map_sub, map_prod, map_mul, eval_C, map_sum, eval_X]
  by_cases h0 : s = 0
  · subst h0; simp
  · obtain ⟨i, hi⟩ := hcover s hs' h0
    obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
      by_contra! h; exact h0 (funext h)
    have hj1 : s j = 1 := (hs' j).resolve_left hj
    rw [prod_eq_zero (mem_univ i) (by rw [hi, sub_self]),
      prod_eq_zero (mem_univ j) (by rw [map_one, hj1, sub_self]), mul_zero, sub_zero]

/-- The bound is attained: in characteristic zero the `n` hyperplanes `x_1 + ⋯ + x_n = k`,
`k = 1, …, n`, avoid the origin and cover every other point of `{0, 1}^n`. -/
theorem exists_cover [CharZero K] (n : ℕ) :
    ∃ (a : Fin n → Fin n → K) (b : Fin n → K), (∀ i, b i ≠ 0) ∧
      ∀ x : Fin n → K, (∀ j, x j = 0 ∨ x j = 1) → x ≠ 0 → ∃ i, ∑ j, a i j * x j = b i := by
  classical
  refine ⟨fun _ _ => 1, fun i => (i.1 + 1 : ℕ), fun i => by simp only [Nat.cast_add_one]; exact Nat.cast_add_one_ne_zero _,
    fun x hx h0 => ?_⟩
  have hsum : ∑ j, x j = (#{j | x j = 1} : K) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases hx j with h | h <;> simp [h]
  obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h; exact h0 (funext h)
  have hpos : 0 < #{j | x j = 1} :=
    card_pos.2 ⟨j₀, mem_filter.2 ⟨mem_univ _, (hx j₀).resolve_left hj₀⟩⟩
  have hle : #{j | x j = 1} ≤ n := (card_filter_le _ _).trans (by simp)
  refine ⟨⟨#{j | x j = 1} - 1, by omega⟩, ?_⟩
  simp only [one_mul, hsum]
  congr 1
  omega

end GraphClassics.AlonFuredi
