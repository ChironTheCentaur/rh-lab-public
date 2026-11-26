import GraphClassics.Kakeya

/-!
# The skew Bollobás theorem

Let `(A_i, B_i)`, `i ∈ I`, be pairs of finite sets indexed by a linear order, with `|A_i| = a`,
`|B_i| ≤ b`, `A_i ∩ B_i = ∅` for every `i`, and `A_i ∩ B_j ≠ ∅` whenever `i < j`. Then
`|I| ≤ C(a + b, a)` (Frankl 1982; Kalai 1984; Lovász 1977 in its geometric form).

Bollobás's theorem (`card_le_choose_of_disjoint` in `GraphClassics.Bollobas`) asks for
`A_i ∩ B_j ≠ ∅` for all `i ≠ j`; here only one half of the cross conditions is assumed, so the
counting proof does not apply.

* `GraphClassics.SkewBollobas.card_le_choose`: the bound, for sets over any type.
* `GraphClassics.SkewBollobas.eval_f`: the evaluation identity the proof rests on.

## Proof (the polynomial method)

Send the elements injectively into `ℚ` (`g`). For each `i` let `P_i = ∏_{y ∈ A_i} (X - g y)`,
monic of degree `a`, and let `x_i ∈ ℚ^a` be its coefficients below degree `a`. For each `j` let
`f_j = ∏_{z ∈ B_j} (g(z)^a + ∑_{k < a} g(z)^k X_k)`, a polynomial in `a` variables of total
degree at most `b`. Then `f_j(x_i) = ∏_{z ∈ B_j} P_i(g z) = ∏_{z ∈ B_j} ∏_{y ∈ A_i} (g z - g y)`,
which is nonzero iff `A_i ∩ B_j = ∅`. So `f_i(x_i) ≠ 0` and `f_j(x_i) = 0` for `i < j`: the
`f_j` are linearly independent (evaluate a vanishing combination at `x_i` for the least `i` with
a nonzero coefficient), and they lie in the space of polynomials in `a` variables of total degree
at most `b`, of dimension `C(b + a, a)` (`GraphClassics.Kakeya.finrank_restrictTotalDegree`).
-/

open Finset MvPolynomial

namespace GraphClassics.SkewBollobas

/-- The monic polynomial with roots `g y`, `y ∈ A`. -/
noncomputable def P {α : Type*} (g : α → ℚ) (A : Finset α) : Polynomial ℚ :=
  ∏ y ∈ A, (Polynomial.X - Polynomial.C (g y))

/-- The coefficients of `P g A` below degree `a`. -/
noncomputable def pt {α : Type*} (g : α → ℚ) (A : Finset α) (a : ℕ) : Fin a → ℚ :=
  fun k => (P g A).coeff k

/-- The polynomial `∏_{z ∈ B} (g(z)^a + ∑_{k < a} g(z)^k X_k)`. -/
noncomputable def f {α : Type*} (g : α → ℚ) (B : Finset α) (a : ℕ) : MvPolynomial (Fin a) ℚ :=
  ∏ z ∈ B, (C (g z ^ a) + ∑ k : Fin a, C (g z ^ (k : ℕ)) * X k)

lemma monic_P {α : Type*} (g : α → ℚ) (A : Finset α) : (P g A).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

lemma natDegree_P {α : Type*} (g : α → ℚ) (A : Finset α) : (P g A).natDegree = #A := by
  rw [P, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp

/-- A monic polynomial of degree `a` evaluated at `t`. -/
lemma eval_P {α : Type*} (g : α → ℚ) (A : Finset α) (t : ℚ) :
    t ^ #A + ∑ k : Fin #A, t ^ (k : ℕ) * (P g A).coeff k = ∏ y ∈ A, (t - g y) := by
  have h := Polynomial.eval_eq_sum_range (p := P g A) t
  rw [natDegree_P, sum_range_succ, ← natDegree_P g A, (monic_P g A).coeff_natDegree, one_mul,
    natDegree_P] at h
  rw [P, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [h, add_comm, Fin.sum_univ_eq_sum_range (fun k => t ^ k * (P g A).coeff k)]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- **The evaluation identity**: `f_B(x_A) = ∏_{z ∈ B} ∏_{y ∈ A} (g z - g y)` when `|A| = a`. -/
theorem eval_f {α : Type*} (g : α → ℚ) (A B : Finset α) {a : ℕ} (hA : #A = a) :
    eval (pt g A a) (f g B a) = ∏ z ∈ B, ∏ y ∈ A, (g z - g y) := by
  subst hA
  rw [f, map_prod]
  refine prod_congr rfl fun z _ => ?_
  rw [← eval_P]
  simp [pt]

lemma totalDegree_f {α : Type*} (g : α → ℚ) (B : Finset α) (a : ℕ) :
    (f g B a).totalDegree ≤ #B := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun z _ => ?_
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X, zero_add]

/-- **Skew Bollobás theorem** (Frankl 1982, Kalai 1984, Lovász 1977): if `|A_i| = a`,
`|B_i| ≤ b`, `A_i ∩ B_i = ∅`, and `A_i ∩ B_j ≠ ∅` whenever `i < j`, then `|I| ≤ C(a + b, a)`. -/
theorem card_le_choose {α ι : Type*} [DecidableEq α] [LinearOrder ι] (A B : ι → Finset α)
    (I : Finset ι) (a b : ℕ) (hA : ∀ i ∈ I, #(A i) = a) (hB : ∀ i ∈ I, #(B i) ≤ b)
    (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i < j → ¬ Disjoint (A i) (B j)) :
    #I ≤ (a + b).choose a := by
  classical
  -- an embedding of the ground set into `ℚ`
  set U := I.biUnion fun i => A i ∪ B i
  let g : α → ℚ := fun x => if h : x ∈ U then ((U.equivFin ⟨x, h⟩ : ℕ) : ℚ) else 0
  have hg : ∀ x ∈ U, ∀ y ∈ U, g x = g y → x = y := by
    intro x hx y hy hxy
    simp only [g, hx, hy, ↓reduceDIte, Nat.cast_inj] at hxy
    exact congrArg Subtype.val (U.equivFin.injective (Fin.ext hxy))
  have hU : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U := fun i hi =>
    ⟨fun x hx => mem_biUnion.2 ⟨i, hi, mem_union_left _ hx⟩,
      fun x hx => mem_biUnion.2 ⟨i, hi, mem_union_right _ hx⟩⟩
  -- the evaluation matrix
  have hev : ∀ i ∈ I, ∀ j ∈ I, (eval (pt g (A i) a) (f g (B j) a) = 0 ↔ ¬ Disjoint (A i) (B j)) := by
    intro i hi j hj
    rw [eval_f g (A i) (B j) (hA i hi), prod_eq_zero_iff, not_disjoint_iff]
    constructor
    · rintro ⟨z, hz, h0⟩
      obtain ⟨y, hy, h0⟩ := prod_eq_zero_iff.1 h0
      exact ⟨y, hy, hg z ((hU j hj).2 hz) y ((hU i hi).1 hy) (sub_eq_zero.1 h0) ▸ hz⟩
    · rintro ⟨y, hy, hyB⟩
      exact ⟨y, hyB, prod_eq_zero hy (sub_self _)⟩
  -- linear independence
  have hli : LinearIndependent ℚ (fun i : I => f g (B i.1) a) := by
    rw [linearIndependent_iff']
    intro s c hc
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0s, hci0⟩ := hne
    obtain ⟨i, himem, himin⟩ := exists_min_image (s.filter fun i => c i ≠ 0) id
      ⟨i0, mem_filter.2 ⟨hi0s, hci0⟩⟩
    obtain ⟨his, hci⟩ := mem_filter.1 himem
    have h := congrArg (eval (pt g (A i.1) a)) hc
    rw [map_sum, map_zero, ← add_sum_erase s _ his, sum_eq_zero fun j hj => ?_, add_zero,
      smul_eval] at h
    · exact mul_ne_zero hci (fun h0 => (hev i.1 i.2 i.1 i.2).1 h0 (hdisj i.1 i.2)) h
    · rw [smul_eval]
      by_cases hcj : c j = 0
      · rw [hcj, zero_mul]
      · have hji : j ≠ i := ne_of_mem_erase hj
        have hle : i ≤ j := himin j (mem_filter.2 ⟨mem_of_mem_erase hj, hcj⟩)
        have hlt : i.1 < j.1 := lt_of_le_of_ne hle fun h => hji (Subtype.ext h).symm
        rw [(hev i.1 i.2 j.1 j.2).2 (hcross i.1 i.2 j.1 j.2 hlt), mul_zero]
  -- they lie in the polynomials of total degree at most `b`
  let W := restrictTotalDegree (Fin a) ℚ b
  have hmem : ∀ i : I, f g (B i.1) a ∈ W := fun i =>
    (mem_restrictTotalDegree _ _ _).2 ((totalDegree_f g _ a).trans (hB i.1 i.2))
  have hli' : LinearIndependent ℚ (fun i : I => (⟨f g (B i.1) a, hmem i⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hli
  have := hli'.fintype_card_le_finrank
  rw [Fintype.card_coe, GraphClassics.Kakeya.finrank_restrictTotalDegree, add_comm b a] at this
  exact this

/-- Non-vacuity, skew but not symmetric: `A_0 = {0}, B_0 = {1}, A_1 = {2}, B_1 = {0}` meet the
hypotheses with `a = b = 1` (`A_1 ∩ B_0 = ∅`, so Bollobás's symmetric theorem does not apply),
and attain the bound `C(2, 1) = 2`. -/
theorem skew_example : #(univ : Finset (Fin 2)) = (1 + 1).choose 1 ∧
    (∀ i : Fin 2, #(![{0}, {2}] i : Finset ℕ) = 1) ∧
    (∀ i : Fin 2, #(![{1}, {0}] i : Finset ℕ) ≤ 1) ∧
    (∀ i : Fin 2, Disjoint (![{0}, {2}] i : Finset ℕ) (![{1}, {0}] i)) ∧
    (∀ i j : Fin 2, i < j → ¬ Disjoint (![{0}, {2}] i : Finset ℕ) (![{1}, {0}] j)) ∧
    Disjoint (![{0}, {2}] 1 : Finset ℕ) (![{1}, {0}] 0) := by
  decide

/-- Control: the cross condition cannot be dropped. Three pairs `({i}, ∅)` have `|I| = 3 > C(1, 1)`
and violate only `A_i ∩ B_j ≠ ∅`. -/
theorem cross_control : ¬ ((univ : Finset (Fin 3)).card ≤ (1 + 0).choose 1) ∧
    ¬ (∀ i j : Fin 3, i < j → ¬ Disjoint ({(i : ℕ)} : Finset ℕ) ∅) := by
  decide

end GraphClassics.SkewBollobas
