import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.Order

/-!
# The chromatic polynomial

For a finite simple graph `G` on `n` vertices, the number of proper colourings of `G` with `k`
colours is a polynomial in `k` (Birkhoff 1912), monic of degree `n`. Mathlib lists chromatic
polynomials as a TODO in `Combinatorics/SimpleGraph/Coloring/Vertex.lean`.

* `GraphClassics.ChromaticPolynomial.numColorings G k`: the number of maps `V → Fin k` with
  adjacent vertices coloured differently; `natCard_coloring` identifies it with
  `Nat.card (G.Coloring (Fin k))`, Mathlib's colourings;
* `GraphClassics.ChromaticPolynomial.numColorings_eq_sum_choose`:
  `numColorings G k = Σ_{m ≤ n} C(k, m) · s_m`, where `s_m` is the number of proper colourings of
  `G` onto all of `Fin m`;
* `GraphClassics.ChromaticPolynomial.chromaticPolynomial G : ℚ[X]` with
  `eval_chromaticPolynomial` (its value at `k` is `numColorings G k`), `natCard_coloring_eq_eval`
  (the same with Mathlib's `G.Coloring (Fin k)`), and `chromaticPolynomial_monic`,
  `natDegree_chromaticPolynomial` (monic of degree `n`);
* `numColorings_pos_iff` (positive exactly when `G.Colorable k`), `numColorings_bot` (`k^n` for the
  edgeless graph) and `numColorings_top` (`k (k − 1) ⋯ (k − n + 1)` for the complete graph).

## Proof

Sort the proper colourings by their set of colours `S ⊆ Fin k`. Those using exactly the colours
`S` correspond, through the increasing bijection `Fin |S| → S`, to the proper colourings onto
`Fin |S|`, so `numColorings G k = Σ_{S} s_{|S|} = Σ_m C(k, m) s_m`, and `s_m = 0` for `m > n`. Then
`C(k, m) = k (k − 1) ⋯ (k − m + 1) / m!` is the value at `k` of the polynomial
`(1/m!) Π_{i<m} (X − i)`. For `m = n` a colouring onto `Fin n` is a bijection, and every bijection
is proper, so `s_n = n!` and the top term is the monic `Π_{i<n} (X − i)`.
-/

open Finset Polynomial

namespace GraphClassics.ChromaticPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of proper colourings of `G` with colours `Fin k`. -/
def numColorings (k : ℕ) : ℕ :=
  #{f : V → Fin k | ∀ u v, G.Adj u v → f u ≠ f v}

/-- The number of proper colourings of `G` that use every colour of `Fin m`. -/
def numSurj (m : ℕ) : ℕ :=
  #{f : V → Fin m | (∀ u v, G.Adj u v → f u ≠ f v) ∧ Function.Surjective f}

/-- **Mathlib's colourings**: `numColorings G k` counts `G.Coloring (Fin k)`. -/
theorem natCard_coloring (k : ℕ) : Nat.card (G.Coloring (Fin k)) = numColorings G k := by
  let e : G.Coloring (Fin k) ≃ {f : V → Fin k // ∀ u v, G.Adj u v → f u ≠ f v} :=
    { toFun := fun C => ⟨C, fun _ _ h => C.valid h⟩
      invFun := fun f => SimpleGraph.Coloring.mk f.1 fun h => f.2 _ _ h
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, numColorings]

/-- The proper colourings using exactly the colours `S` are counted by `numSurj G |S|`. -/
lemma card_image_eq {k : ℕ} (S : Finset (Fin k)) :
    #{f : V → Fin k | (∀ u v, G.Adj u v → f u ≠ f v) ∧ univ.image f = S} = numSurj G #S := by
  symm
  set e := S.orderEmbOfFin rfl
  have hrange : ∀ x, x ∈ S ↔ ∃ i, e i = x := by
    intro x
    rw [← Finset.mem_coe, ← S.range_orderEmbOfFin rfl]
    rfl
  refine card_bij (fun g _ => fun v => e (g v)) ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    refine ⟨fun u v h heq => hg.1 u v h (e.injective heq), ?_⟩
    ext x
    rw [hrange, mem_image]
    constructor
    · rintro ⟨v, -, rfl⟩
      exact ⟨g v, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨v, rfl⟩ := hg.2 i
      exact ⟨v, mem_univ _, rfl⟩
  · intro g₁ _ g₂ _ h
    funext v
    exact e.injective (congrFun h v)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    have hfS : ∀ v, ∃ i, e i = f v := fun v =>
      (hrange (f v)).1 (hf.2 ▸ mem_image_of_mem f (mem_univ v))
    choose g hg using hfS
    refine ⟨g, ?_, funext hg⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun u v h heq => hf.1 u v h (by rw [← hg u, ← hg v, heq]), fun i => ?_⟩
    have h0 : e i ∈ S := (hrange _).2 ⟨i, rfl⟩
    have h1 : e i ∈ univ.image f := by rw [hf.2]; exact h0
    obtain ⟨v, -, hv⟩ := mem_image.1 h1
    exact ⟨v, e.injective ((hg v).trans hv)⟩

/-- No colouring of `n` vertices uses more than `n` colours. -/
lemma numSurj_eq_zero {m : ℕ} (hm : Fintype.card V < m) : numSurj G m = 0 := by
  rw [numSurj, card_eq_zero, filter_eq_empty_iff]
  intro f _ hf
  have := Fintype.card_le_of_surjective f hf.2
  simp at this
  omega

/-- **Counting by colour sets**: `numColorings G k = Σ_{m ≤ n} C(k, m) s_m`. -/
theorem numColorings_eq_sum_choose (k : ℕ) :
    numColorings G k = ∑ m ∈ range (Fintype.card V + 1), k.choose m * numSurj G m := by
  have h1 : numColorings G k = ∑ S ∈ (univ : Finset (Fin k)).powerset, numSurj G #S := by
    rw [numColorings, card_eq_sum_card_fiberwise (f := fun f => univ.image f)
      (t := (univ : Finset (Fin k)).powerset) (fun _ _ => mem_powerset.2 (subset_univ _))]
    refine sum_congr rfl fun S _ => ?_
    rw [← card_image_eq G S, filter_filter]
  rw [h1, sum_powerset_apply_card (fun m => numSurj G m), card_univ, Fintype.card_fin]
  simp only [smul_eq_mul]
  have hk : ∀ m ∈ range (k + Fintype.card V + 1), m ∉ range (k + 1) →
      k.choose m * numSurj G m = 0 := by
    intro m _ hm
    rw [mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hn : ∀ m ∈ range (k + Fintype.card V + 1), m ∉ range (Fintype.card V + 1) →
      k.choose m * numSurj G m = 0 := by
    intro m _ hm
    rw [mem_range, not_lt] at hm
    rw [numSurj_eq_zero G (by omega), mul_zero]
  rw [sum_subset (range_subset_range.2 (by omega)) hk,
    sum_subset (range_subset_range.2 (by omega)) hn]

/-- The falling factorial as a product over `ℚ`. -/
lemma descFactorial_cast (k m : ℕ) :
    (k.descFactorial m : ℚ) = ∏ i ∈ range m, ((k : ℚ) - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rcases le_or_gt m k with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
      simp

/-- The binomial-coefficient polynomial `(1/m!) Π_{i<m} (X − i)`. -/
noncomputable def binomPoly (m : ℕ) : ℚ[X] :=
  C ((m.factorial : ℚ)⁻¹) * ∏ i ∈ range m, (X - C (i : ℚ))

lemma eval_binomPoly (k m : ℕ) : (binomPoly m).eval (k : ℚ) = k.choose m := by
  rw [binomPoly, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [← descFactorial_cast, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]

lemma monic_prod (m : ℕ) : (∏ i ∈ range m, (X - C (i : ℚ))).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma natDegree_prod (m : ℕ) : (∏ i ∈ range m, (X - C (i : ℚ))).natDegree = m := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

lemma degree_binomPoly_le (m : ℕ) : (binomPoly m).degree ≤ m := by
  rw [binomPoly]
  refine (degree_mul_le _ _).trans ?_
  refine (add_le_add degree_C_le (degree_le_natDegree)).trans ?_
  rw [natDegree_prod]
  simp

/-- **The chromatic polynomial** `Σ_{m ≤ n} s_m · C(X, m)` of a finite graph, over `ℚ`. -/
noncomputable def chromaticPolynomial : ℚ[X] :=
  ∑ m ∈ range (Fintype.card V + 1), C (numSurj G m : ℚ) * binomPoly m

/-- **Birkhoff (1912)**: the number of proper `k`-colourings is the chromatic polynomial at `k`. -/
theorem eval_chromaticPolynomial (k : ℕ) :
    (chromaticPolynomial G).eval (k : ℚ) = numColorings G k := by
  rw [chromaticPolynomial, eval_finsetSum, numColorings_eq_sum_choose, Nat.cast_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [eval_mul, eval_C, eval_binomPoly, Nat.cast_mul, mul_comm]

/-- The same with Mathlib's colourings: `Nat.card (G.Coloring (Fin k))` is the chromatic polynomial
at `k`. -/
theorem natCard_coloring_eq_eval (k : ℕ) :
    (Nat.card (G.Coloring (Fin k)) : ℚ) = (chromaticPolynomial G).eval (k : ℚ) := by
  rw [natCard_coloring, eval_chromaticPolynomial]

/-- A proper colouring of `n` vertices onto `Fin n` is a bijection, and every bijection is proper,
so there are `n!` of them. -/
lemma numSurj_card : numSurj G (Fintype.card V) = (Fintype.card V).factorial := by
  rw [← Fintype.card_equiv (Fintype.equivFin V), numSurj]
  symm
  change #(univ : Finset (V ≃ Fin (Fintype.card V))) = _
  refine card_bij (fun e _ => ⇑e) (fun e _ => ?_) (fun _ _ _ _ h => Equiv.coe_fn_injective h)
    (fun f hf => ?_)
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun u v h heq => G.ne_of_adj h (e.injective heq), e.surjective⟩
  · simp only [mem_filter, mem_univ, true_and] at hf
    have hb : Function.Bijective f :=
      (Fintype.bijective_iff_surjective_and_card f).2 ⟨hf.2, (Fintype.card_fin _).symm⟩
    exact ⟨Equiv.ofBijective f hb, mem_univ _, rfl⟩

/-- The top term of the chromatic polynomial is `Π_{i<n} (X − i)`. -/
lemma top_term : C (numSurj G (Fintype.card V) : ℚ) * binomPoly (Fintype.card V) =
    ∏ i ∈ range (Fintype.card V), (X - C (i : ℚ)) := by
  rw [numSurj_card, binomPoly, ← mul_assoc, ← C_mul]
  have : ((Fintype.card V).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [mul_inv_cancel₀ this, C_1, one_mul]

lemma degree_lower_lt :
    (∑ m ∈ range (Fintype.card V), C (numSurj G m : ℚ) * binomPoly m).degree <
      (∏ i ∈ range (Fintype.card V), (X - C (i : ℚ))).degree := by
  rw [degree_eq_natDegree (monic_prod _).ne_zero, natDegree_prod]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro m hm
  refine lt_of_le_of_lt ((degree_mul_le _ _).trans (add_le_add degree_C_le
    (degree_binomPoly_le m))) ?_
  rw [zero_add]
  exact_mod_cast mem_range.1 hm

/-- **The chromatic polynomial is monic.** -/
theorem chromaticPolynomial_monic : (chromaticPolynomial G).Monic := by
  rw [chromaticPolynomial, sum_range_succ, top_term]
  exact (monic_prod _).add_of_right (degree_lower_lt G)

/-- **The chromatic polynomial has degree `n`**, the number of vertices. -/
theorem natDegree_chromaticPolynomial : (chromaticPolynomial G).natDegree = Fintype.card V := by
  rw [chromaticPolynomial, sum_range_succ, top_term,
    natDegree_add_eq_right_of_degree_lt (degree_lower_lt G), natDegree_prod]

/-- **The chromatic polynomial detects colourability**: `G` is `k`-colourable (Mathlib's
`Colorable`) exactly when it has a proper `k`-colouring to count. -/
theorem numColorings_pos_iff (k : ℕ) : 0 < numColorings G k ↔ G.Colorable k := by
  rw [← natCard_coloring, Nat.card_pos_iff, SimpleGraph.Colorable]
  exact ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

/-- The edgeless graph on `n` vertices has `k^n` colourings. -/
theorem numColorings_bot (k : ℕ) :
    numColorings (⊥ : SimpleGraph V) k = k ^ Fintype.card V := by
  rw [numColorings, filter_true_of_mem fun f _ u v h => absurd h (by simp), card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- **The complete graph**: `K_n` has `k (k − 1) ⋯ (k − n + 1)` proper `k`-colourings. -/
theorem numColorings_top (k : ℕ) :
    numColorings (⊤ : SimpleGraph V) k = k.descFactorial (Fintype.card V) := by
  rw [numColorings_eq_sum_choose, sum_range_succ, numSurj_card,
    Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial _)]
  rw [sum_eq_zero, zero_add]
  intro m hm
  rw [numSurj, card_eq_zero.2, mul_zero]
  rw [filter_eq_empty_iff]
  intro f _ hf
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    exact hf.1 u v ((SimpleGraph.top_adj u v).2 hne) huv
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at this
  have := mem_range.1 hm
  omega

/- Sanity checks of the definition, by `decide`: `K₃` has `3! = 6` proper 3-colourings and none
with 2 colours, and the edgeless graph on two vertices has `3² = 9` colourings with 3 colours. -/
example : numColorings (⊤ : SimpleGraph (Fin 3)) 3 = 6 := by decide
example : numColorings (⊤ : SimpleGraph (Fin 3)) 2 = 0 := by decide
example : numColorings (⊥ : SimpleGraph (Fin 2)) 3 = 9 := by decide

end GraphClassics.ChromaticPolynomial
