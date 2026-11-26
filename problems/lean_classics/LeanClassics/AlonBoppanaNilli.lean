import Mathlib

/-!
# Nilli's test function for the Alon–Boppana bound

Let `G` be a finite `(q+1)`-regular graph, `q ≥ 1`, and let `L : V → ℕ` be a *layering* of `G` up to depth
`k`: adjacent vertices differ by at most one level, every vertex at a level `1 ≤ i ≤ k` has a neighbour one
level down, and every vertex at level `0` has a neighbour at level `0`. (The example is
`L x = min(dist(u, x), dist(v, x))` for an edge `uv`, truncated at `k + 1`: Nilli's edge-centred layers.)
Put `f x = q^{-L x / 2}` for `L x ≤ k` and `f x = 0` beyond. Then

  `⟨f, A f⟩ ≥ (2√q − (2√q − 1)/(k + 1)) ‖f‖²`

(A. Nilli, *On the second eigenvalue of a graph*, Discrete Math. 91 (1991) 207–210; Hoory–Linial–Wigderson,
*Expander graphs and their applications*, Bull. AMS 43 (2006), proof of Thm 5.3).

* `card_up_le`: a vertex at level `i ≤ k` has at most `q` neighbours at level `i + 1`.
* `card_level_succ_le`: `#S_{i+1} ≤ q · #S_i` for `i < k`.
* `nilli_bound`: the displayed inequality, with `⟨f, A f⟩ = f ⬝ᵥ (A *ᵥ f)`.
-/

open Finset Matrix SimpleGraph

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.AlonBoppanaNilli

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The layering hypotheses on `L : V → ℕ`, up to depth `k`. -/
structure IsLayering (L : V → ℕ) (k : ℕ) : Prop where
  adj_le : ∀ x y, G.Adj x y → L y ≤ L x + 1
  down : ∀ y, 0 < L y → L y ≤ k → ∃ x, G.Adj x y ∧ L x + 1 = L y
  zero : ∀ x, L x = 0 → ∃ y, G.Adj x y ∧ L y = 0

/-- Nilli's test function. -/
def nilli (L : V → ℕ) (q k : ℕ) (x : V) : ℝ := if L x ≤ k then (Real.sqrt q)⁻¹ ^ L x else 0

variable {G}

lemma nilli_sq (L : V → ℕ) {q : ℕ} (k : ℕ) (x : V) :
    nilli L q k x ^ 2 = if L x ≤ k then ((q : ℝ)⁻¹) ^ L x else 0 := by
  unfold nilli
  split_ifs
  · rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_pow]
  · simp

/-- Sum over ordered adjacent pairs. -/
def adjSum (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then g x y else 0

lemma dotProduct_adjMatrix_mulVec (f : V → ℝ) :
    f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = adjSum G fun x y => f x * f y := by
  simp only [dotProduct, adjMatrix_mulVec_apply, adjSum, neighborFinset_eq_filter, sum_filter,
    mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma adjSum_comm (g : V → V → ℝ) : adjSum G g = adjSum G fun x y => g y x := by
  unfold adjSum
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm]

lemma adjSum_add (g h : V → V → ℝ) : adjSum G (fun x y => g x y + h x y) = adjSum G g + adjSum G h := by
  unfold adjSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma adjSum_le {g h : V → V → ℝ} (hgh : ∀ x y, G.Adj x y → g x y ≤ h x y) : adjSum G g ≤ adjSum G h :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => by split_ifs with hxy <;> simp [hgh x y, hxy]

lemma adjSum_left {d : ℕ} (hreg : G.IsRegularOfDegree d) (g : V → ℝ) :
    adjSum G (fun x _ => g x) = d * ∑ x, g x := by
  unfold adjSum
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree,
    hreg.degree_eq, nsmul_eq_mul]

/-- For a `d`-regular graph, `∑_{x ~ y} (f x − f y)² = 2 (d ‖f‖² − ⟨f, A f⟩)` (ordered pairs). -/
lemma adjSum_sq_sub {d : ℕ} (hreg : G.IsRegularOfDegree d) (f : V → ℝ) :
    adjSum G (fun x y => (f x - f y) ^ 2) =
      2 * (d * ∑ x, f x ^ 2 - adjSum G fun x y => f x * f y) := by
  have e : (fun x y => (f x - f y) ^ 2) =
      fun x y => f x ^ 2 + (f y ^ 2 + (-2) * (f x * f y)) := by funext x y; ring
  have hneg : adjSum G (fun x y => (-2) * (f x * f y)) = (-2) * adjSum G fun x y => f x * f y := by
    unfold adjSum; rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [e, adjSum_add, adjSum_add, hneg, adjSum_left hreg, adjSum_comm (fun x y => f y ^ 2),
    adjSum_left hreg]
  ring

variable {L : V → ℕ} {k : ℕ}

/-- A vertex at a level `≤ k` has at most `q` neighbours one level up. -/
lemma card_up_le {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) {x : V}
    (hx : L x ≤ k) : #({y | G.Adj x y ∧ L y = L x + 1} : Finset V) ≤ q := by
  obtain ⟨z, hz, hzL⟩ : ∃ z, G.Adj x z ∧ L z ≠ L x + 1 := by
    rcases Nat.eq_zero_or_pos (L x) with h0 | hpos
    · obtain ⟨y, hy, hyL⟩ := hL.zero x h0
      exact ⟨y, hy, by omega⟩
    · obtain ⟨y, hy, hyL⟩ := hL.down x hpos hx
      exact ⟨y, hy.symm, by omega⟩
  have hsub : ({y | G.Adj x y ∧ L y = L x + 1} : Finset V) ⊂ G.neighborFinset x := by
    rw [neighborFinset_eq_filter]
    refine ⟨fun y hy => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.1
    · have := h (show z ∈ ({w | G.Adj x w} : Finset V) by simp [hz])
      simp only [mem_filter, mem_univ, true_and] at this
      exact hzL this.2
  have := card_lt_card hsub
  rw [card_neighborFinset_eq_degree, hreg.degree_eq] at this
  omega

/-- The level sets. -/
def level (L : V → ℕ) (i : ℕ) : Finset V := {x | L x = i}

/-- `#S_{i+1} ≤ q · #S_i` for `i < k`. -/
lemma card_level_succ_le {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k)
    {i : ℕ} (hi : i < k) : #(level L (i + 1)) ≤ q * #(level L i) := by
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := level L i)
    (t := level L (i + 1)) (r := G.Adj)
  have h1 : #(level L (i + 1)) ≤ ∑ y ∈ level L (i + 1), #((level L i).bipartiteBelow G.Adj y) := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun y hy => ?_
    simp only [level, mem_filter, mem_univ, true_and] at hy
    obtain ⟨x, hx, hxL⟩ := hL.down y (by omega) (by omega)
    exact card_pos.mpr ⟨x, by simp [bipartiteBelow, level, hx]; omega⟩
  have h2 : ∑ x ∈ level L i, #((level L (i + 1)).bipartiteAbove G.Adj x) ≤ q * #(level L i) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    simp only [level, mem_filter, mem_univ, true_and] at hx
    refine le_trans (card_le_card fun y hy => ?_) (card_up_le hreg hL (x := x) (by omega))
    simp only [bipartiteAbove, level, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy.2, by omega⟩
  omega

/-- Level weights `T_i = #S_i · q^{-i}`. -/
def T (L : V → ℕ) (q i : ℕ) : ℝ := #(level L i) * ((q : ℝ)⁻¹) ^ i

lemma T_succ_le {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k)
    {i : ℕ} (hi : i < k) : T L q (i + 1) ≤ T L q i := by
  have h := card_level_succ_le hreg hL hi
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold T
  have : (#(level L (i + 1)) : ℝ) ≤ q * #(level L i) := by exact_mod_cast h
  calc (#(level L (i + 1)) : ℝ) * (q : ℝ)⁻¹ ^ (i + 1)
      ≤ (q * #(level L i)) * (q : ℝ)⁻¹ ^ (i + 1) := by gcongr
    _ = #(level L i) * (q : ℝ)⁻¹ ^ i := by rw [pow_succ]; field_simp

lemma T_le {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k)
    {i : ℕ} (hi : i ≤ k) : T L q k ≤ T L q i := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact ih.trans (T_succ_le hq hreg hL hj)

/-- `‖f‖² = ∑_{i ≤ k} T_i`. -/
lemma T_eq (q i : ℕ) : T L q i = ∑ x, if L x = i then ((q : ℝ)⁻¹) ^ i else 0 := by
  unfold T level
  rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma sum_nilli_sq (q : ℕ) : ∑ x, nilli L q k x ^ 2 = ∑ i ∈ range (k + 1), T L q i := by
  simp only [nilli_sq, T_eq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun i => if L x = i then ((q : ℝ)⁻¹) ^ L x else 0)
    (fun i _ => by split_ifs with h <;> simp [h]), sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

lemma card_mul_T_le {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) :
    (k + 1) * T L q k ≤ ∑ x, nilli L q k x ^ 2 := by
  rw [sum_nilli_sq]
  have := sum_le_sum (s := range (k + 1)) fun i hi => T_le hq hreg hL (i := i) (by
    simp only [mem_range] at hi; omega)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  push_cast at this
  exact this

/-- Each up-edge from a vertex at level `L x` contributes at most `c (L x)`; summed over the at most `q`
up-neighbours, `q · c (L x) = (√q − 1)² f(x)² + (2√q − 1) [L x = k] q^{-k}`. -/
lemma up_sum_le {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k)
    (x : V) :
    ∑ y, (if G.Adj x y ∧ L y = L x + 1 then (nilli L q k x - nilli L q k y) ^ 2 else 0) ≤
      (q - 2 * Real.sqrt q + 1) * nilli L q k x ^ 2 +
        (2 * Real.sqrt q - 1) * (if L x = k then ((q : ℝ)⁻¹) ^ k else 0) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  rw [← sum_filter]
  rcases lt_trichotomy (L x) k with hlt | heq | hgt
  · -- every up-term equals q^{-i}(1 − q^{-1/2})²
    have hterm : ∀ y ∈ ({y | G.Adj x y ∧ L y = L x + 1} : Finset V),
        (nilli L q k x - nilli L q k y) ^ 2 = ((q : ℝ)⁻¹) ^ L x * (1 - (Real.sqrt q)⁻¹) ^ 2 := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      unfold nilli
      rw [if_pos hlt.le, if_pos (by omega), hy.2, pow_succ (Real.sqrt q)⁻¹ (L x)]
      rw [show ((Real.sqrt q)⁻¹ ^ L x - (Real.sqrt q)⁻¹ ^ L x * (Real.sqrt q)⁻¹) ^ 2 =
        ((Real.sqrt q)⁻¹ ^ 2) ^ L x * (1 - (Real.sqrt q)⁻¹) ^ 2 by ring]
      rw [inv_pow, hs]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, nilli_sq, if_pos hlt.le, if_neg hlt.ne, mul_zero,
      add_zero]
    have hc := card_up_le hreg hL (x := x) hlt.le
    have hc' : (#({y | G.Adj x y ∧ L y = L x + 1} : Finset V) : ℝ) ≤ q := by exact_mod_cast hc
    have hid : (q : ℝ) * (1 - (Real.sqrt q)⁻¹) ^ 2 = q - 2 * Real.sqrt q + 1 := by
      field_simp; nlinarith [hs]
    calc (#({y | G.Adj x y ∧ L y = L x + 1} : Finset V) : ℝ) * (((q : ℝ)⁻¹) ^ L x *
          (1 - (Real.sqrt q)⁻¹) ^ 2)
        ≤ q * (((q : ℝ)⁻¹) ^ L x * (1 - (Real.sqrt q)⁻¹) ^ 2) := by gcongr
      _ = _ := by rw [← hid]; ring
  · have hterm : ∀ y ∈ ({y | G.Adj x y ∧ L y = L x + 1} : Finset V),
        (nilli L q k x - nilli L q k y) ^ 2 = ((q : ℝ)⁻¹) ^ k := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      unfold nilli
      rw [if_pos heq.le, if_neg (by omega), sub_zero, ← pow_mul, mul_comm, pow_mul, inv_pow, hs, heq,
        inv_pow]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, nilli_sq, if_pos heq.le, if_pos heq]
    have hc := card_up_le hreg hL (x := x) heq.le
    have hc' : (#({y | G.Adj x y ∧ L y = L x + 1} : Finset V) : ℝ) ≤ q := by exact_mod_cast hc
    have hp : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ k := by positivity
    have := mul_le_mul_of_nonneg_right hc' hp
    rw [heq] at this ⊢
    linarith
  · have hterm : ∀ y ∈ ({y | G.Adj x y ∧ L y = L x + 1} : Finset V),
        (nilli L q k x - nilli L q k y) ^ 2 = 0 := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      unfold nilli
      rw [if_neg (by omega), if_neg (by omega)]; ring
    rw [sum_congr rfl hterm, sum_const_zero, nilli_sq, if_neg (by omega), if_neg hgt.ne']
    simp

/-- Adjacent vertices at the same level have the same value; so the ordered-pair sum of squared differences
is twice the sum over up-edges. -/
lemma adjSum_sq_sub_eq (hL : IsLayering G L k) (q : ℕ) :
    adjSum G (fun x y => (nilli L q k x - nilli L q k y) ^ 2) =
      2 * ∑ x, ∑ y, (if G.Adj x y ∧ L y = L x + 1 then (nilli L q k x - nilli L q k y) ^ 2 else 0) := by
  set f := nilli L q k
  let up : V → V → ℝ := fun x y => if L y = L x + 1 then (f x - f y) ^ 2 else 0
  have hsplit : ∀ x y, G.Adj x y → (f x - f y) ^ 2 = up x y + up y x := by
    intro x y hxy
    have h1 := hL.adj_le x y hxy
    have h2 := hL.adj_le y x hxy.symm
    simp only [up]
    rcases lt_trichotomy (L x) (L y) with h | h | h
    · rw [if_pos (by omega), if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      simp only [f, nilli, h]; ring
    · rw [if_neg (by omega), if_pos (by omega), zero_add]; ring
  have hcongr : adjSum G (fun x y => (f x - f y) ^ 2) = adjSum G (fun x y => up x y + up y x) := by
    unfold adjSum
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs with hxy
    · exact hsplit x y hxy
    · rfl
  rw [hcongr, adjSum_add, adjSum_comm (fun x y => up y x), ← two_mul]
  congr 1
  unfold adjSum
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hxy : G.Adj x y <;> by_cases hl : L y = L x + 1 <;> simp [up, hxy, hl]

/-- **Nilli's bound.** For a `(q+1)`-regular graph, `q ≥ 1`, and a layering `L` up to depth `k`,
`⟨f, A f⟩ ≥ (2√q − (2√q − 1)/(k + 1)) ‖f‖²` for Nilli's test function `f`. -/
theorem nilli_bound {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) :
    (2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1)) * ∑ x, nilli L q k x ^ 2 ≤
      nilli L q k ⬝ᵥ (G.adjMatrix ℝ *ᵥ nilli L q k) := by
  set f := nilli L q k with hf
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs1 : 1 ≤ Real.sqrt q := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq0
  have hform := adjSum_sq_sub hreg f
  rw [adjSum_sq_sub_eq hL] at hform
  have hup : ∑ x, ∑ y, (if G.Adj x y ∧ L y = L x + 1 then (f x - f y) ^ 2 else 0) ≤
      (q - 2 * Real.sqrt q + 1) * ∑ x, f x ^ 2 + (2 * Real.sqrt q - 1) * T L q k := by
    refine (sum_le_sum fun x _ => up_sum_le hq hreg hL x).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    congr 2
    unfold T level
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hT := card_mul_T_le hq hreg hL
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hTk : T L q k ≤ (∑ x, f x ^ 2) / (k + 1) := by
    rw [le_div_iff₀ hk]; linarith
  rw [dotProduct_adjMatrix_mulVec]
  push_cast at hform
  have hdiv : (2 * Real.sqrt q - 1) / (k + 1) * ∑ x, f x ^ 2 =
      (2 * Real.sqrt q - 1) * ((∑ x, f x ^ 2) / (k + 1)) := by ring
  nlinarith [mul_le_mul_of_nonneg_left hTk (show (0 : ℝ) ≤ 2 * Real.sqrt q - 1 by linarith)]

lemma nilli_ne_zero (q : ℕ) {x : V} (hx : L x = 0) : nilli L q k ≠ 0 := by
  intro h
  have := congrFun h x
  simp [nilli, hx] at this

end LeanClassics.AlonBoppanaNilli
