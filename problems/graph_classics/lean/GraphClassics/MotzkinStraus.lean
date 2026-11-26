import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Motzkin–Straus theorem

**Motzkin–Straus (1965)**: for a finite simple graph `G` with clique number `ω ≥ 1`, the maximum of
the Lagrangian `∑_{(i, j) : i ~ j} x_i x_j` (over ordered pairs, i.e. twice the edge sum) over the
standard simplex `x ≥ 0, ∑ x_i = 1` is `1 − 1/ω`.

* `GraphClassics.MotzkinStraus.lagrangian_le`: `f(x) ≤ 1 − 1/ω` on the simplex, for any `ω` bounding
  the clique sizes.
* `GraphClassics.MotzkinStraus.lagrangian_clique`: the uniform weighting of an `m`-clique gives
  `1 − 1/m`.
* `GraphClassics.MotzkinStraus.isGreatest`: the maximum is `1 − 1/ω`.
* `GraphClassics.MotzkinStraus.card_edgeFinset_le`: Turán's bound `e(G) ≤ (1 − 1/ω) n²/2`, from the
  uniform weighting.

Values are in any linearly ordered field.

## Proof

If the support of `x` is a clique, then `f(x) = (∑ x)^2 − ∑ x_i^2 ≤ 1 − 1/s` by Cauchy–Schwarz, with
`s ≤ ω` the support size. Otherwise pick non-adjacent `i ≠ j` in the support, with
`d_i = ∑_{k ~ i} x_k ≥ d_j`. Moving the weight of `j` onto `i` changes `f` by `2 x_j (d_i − d_j) ≥ 0`
(the form has no `x_i x_j`, `x_i²` or `x_j²` terms) and shrinks the support; induct on its size.
-/

open Finset

namespace GraphClassics.MotzkinStraus

set_option linter.unusedSectionVars false

variable {V K : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The adjacency indicator. -/
def adj (k l : V) : K := if G.Adj k l then 1 else 0

/-- The bilinear form `B(x, y) = ∑_{k ~ l} x_k y_l`. -/
def B (x y : V → K) : K := ∑ k, ∑ l, adj G k l * x k * y l

/-- The Lagrangian `f(x) = B(x, x)`, twice the edge sum `∑_{kl ∈ E} x_k x_l`. -/
def f (x : V → K) : K := B G x x

/-- The support of `x`. -/
def supp (x : V → K) : Finset V := univ.filter fun k => x k ≠ 0

variable {G}

lemma adj_comm (k l : V) : adj (K := K) G k l = adj G l k := by
  simp only [adj, G.adj_comm]

lemma B_add_left (x y z : V → K) : B G (x + y) z = B G x z + B G y z := by
  simp only [B, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma B_add_right (x y z : V → K) : B G x (y + z) = B G x y + B G x z := by
  simp only [B, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma B_smul_left (t : K) (x y : V → K) : B G (t • x) y = t * B G x y := by
  simp only [B, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma B_smul_right (t : K) (x y : V → K) : B G x (t • y) = t * B G x y := by
  simp only [B, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma B_comm (x y : V → K) : B G x y = B G y x := by
  rw [B, B, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [adj_comm]; ring

lemma B_sub_left (x y z : V → K) : B G (x - y) z = B G x z - B G y z := by
  simp only [B, ← sum_sub_distrib, Pi.sub_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma B_sub_right (x y z : V → K) : B G x (y - z) = B G x y - B G x z := by
  simp only [B, ← sum_sub_distrib, Pi.sub_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma B_single_right (x : V → K) (i : V) : B G x (Pi.single i 1) = ∑ k, adj G k i * x k := by
  rw [B]
  refine sum_congr rfl fun k _ => ?_
  simp [Pi.single_apply]

lemma B_single_single (i j : V) : B G (Pi.single i (1 : K)) (Pi.single j 1) = adj G i j := by
  rw [B_single_right]
  simp [Pi.single_apply]

/-- The weighted degree `d_i = ∑_{k ~ i} x_k`. -/
def d (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → K) (i : V) : K := ∑ k, adj G k i * x k

/-- **The shift**: for non-adjacent `i, j`, moving the weight `t` along `e_i − e_j` changes the
Lagrangian by `2 t (d_i − d_j)`. -/
lemma f_shift (x : V → K) {i j : V} (hadj : ¬ G.Adj i j) (t : K) :
    f G (x + t • (Pi.single i (1 : K) - Pi.single j 1)) = f G x + 2 * t * (d G x i - d G x j) := by
  have hv : B (K := K) G (Pi.single i (1 : K) - Pi.single j 1) (Pi.single i (1 : K) - Pi.single j 1) = 0 := by
    simp only [B_sub_left, B_sub_right, B_single_single, adj, hadj, G.adj_comm j i,
      SimpleGraph.irrefl, ↓reduceIte]
    ring
  have hx : B G x (Pi.single i (1 : K) - Pi.single j 1) = d G x i - d G x j := by
    rw [B_sub_right, B_single_right, B_single_right, d, d]
  have hx' : B G (Pi.single i (1 : K) - Pi.single j 1) x = d G x i - d G x j := by
    rw [B_comm]; exact hx
  simp only [f, B_add_left, B_add_right, B_smul_left, B_smul_right, hv, hx, hx']
  ring

/-- The Lagrangian of a vector supported on a clique is `(∑ x)^2 − ∑ x_k^2`. -/
lemma f_of_isClique (x : V → K) (h : G.IsClique (supp x : Set V)) :
    f G x = (∑ k, x k) ^ 2 - ∑ k, x k ^ 2 := by
  have hterm : ∀ k l, adj G k l * x k * x l = x k * x l - if k = l then x k * x l else 0 := by
    intro k l
    by_cases hk : x k = 0
    · simp [hk]
    by_cases hl : x l = 0
    · simp [hl]
    by_cases hkl : k = l
    · subst hkl; simp [adj]
    · have : G.Adj k l := h (by simp [supp, hk]) (by simp [supp, hl]) hkl
      simp [adj, this, hkl]
  rw [f, B]
  simp_rw [hterm, sum_sub_distrib, sum_ite_eq]
  simp [sq, sum_mul_sum]

lemma sum_supp (x : V → K) : ∑ k ∈ supp x, x k = ∑ k, x k := by
  rw [supp, sum_filter_ne_zero]

lemma sum_sq_supp (x : V → K) : ∑ k ∈ supp x, x k ^ 2 = ∑ k, x k ^ 2 := by
  rw [supp, sum_filter]
  exact sum_congr rfl fun k _ => by split_ifs with h <;> simp_all

/-- **Motzkin–Straus, the upper bound**: on the simplex, `f(x) ≤ 1 − 1/ω` whenever every clique
has at most `ω` vertices. -/
theorem lagrangian_le {ω : ℕ} (hω : ∀ s : Finset V, G.IsClique (s : Set V) → #s ≤ ω) :
    ∀ x : V → K, (∀ k, 0 ≤ x k) → ∑ k, x k = 1 → f G x ≤ 1 - 1 / ω := by
  intro x
  induction hm : #(supp x) using Nat.strong_induction_on generalizing x with
  | _ m ih =>
  intro hx0 hx1
  by_cases hcl : G.IsClique (supp x : Set V)
  · -- the clique case
    rw [f_of_isClique x hcl, hx1]
    have hs := hω _ hcl
    have hpos : 0 < #(supp x) := by
      rw [card_pos]
      by_contra he
      rw [not_nonempty_iff_eq_empty] at he
      have := sum_supp x
      rw [he, sum_empty, hx1] at this
      exact zero_ne_one this
    have hcs := sq_sum_le_card_mul_sum_sq (s := supp x) (f := x)
    rw [sum_supp, sum_sq_supp, hx1] at hcs
    have hsK : (0 : K) < #(supp x) := by exact_mod_cast hpos
    have hωK : ((#(supp x) : ℕ) : K) ≤ ω := by exact_mod_cast hs
    have h1 : 1 / (ω : K) ≤ 1 / (#(supp x) : K) := one_div_le_one_div_of_le hsK hωK
    have h2 : 1 / (#(supp x) : K) ≤ ∑ k, x k ^ 2 := by
      rw [div_le_iff₀ hsK]; linarith
    linarith
  · -- the shift case
    obtain ⟨a, ha, b, hb, hab, hnadj⟩ : ∃ a ∈ (supp x : Set V), ∃ b ∈ (supp x : Set V), a ≠ b ∧
        ¬ G.Adj a b := by
      by_contra hc
      push Not at hc
      exact hcl fun a ha b hb hab => hc a ha b hb hab
    -- orient so that `d_i ≥ d_j`
    obtain ⟨i, j, hi, hj, hij, hadj, hd⟩ : ∃ i j, i ∈ supp x ∧ j ∈ supp x ∧ i ≠ j ∧ ¬ G.Adj i j ∧
        d G x j ≤ d G x i := by
      rcases le_total (d G x b) (d G x a) with h | h
      · exact ⟨a, b, ha, hb, hab, hnadj, h⟩
      · exact ⟨b, a, hb, ha, hab.symm, fun h' => hnadj (G.adj_symm h'), h⟩
    set y := x + x j • (Pi.single i (1 : K) - Pi.single j 1) with hy
    have hyk : ∀ k, y k = if k = i then x i + x j else if k = j then 0 else x k := by
      intro k
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      split_ifs with h1 h2 <;> subst_vars <;> simp_all
    have hy0 : ∀ k, 0 ≤ y k := by
      intro k; rw [hyk]
      split_ifs
      · exact add_nonneg (hx0 i) (hx0 j)
      · exact le_refl 0
      · exact hx0 k
    have hy1 : ∑ k, y k = 1 := by
      rw [← hx1, hy, sum_add, sum_smul]
      simp [sum_sub_distrib, Pi.single_apply]
    have hsub : supp y ⊆ (supp x).erase j := by
      intro k hk
      simp only [supp, mem_filter, mem_univ, true_and] at hk
      rw [hyk] at hk
      rw [mem_erase]
      split_ifs at hk with h1 h2
      · subst h1; exact ⟨hij, hi⟩
      · exact absurd rfl hk
      · exact ⟨h2, by simp [supp, hk]⟩
    have hlt : #(supp y) < m := by
      rw [← hm]
      exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hj)
    have hfy : f G x ≤ f G y := by
      rw [hy, f_shift x hadj]
      have := hx0 j
      nlinarith
    exact hfy.trans (ih _ hlt y rfl hy0 hy1)
  where
    sum_add (u v : V → K) : ∑ k, (u + v) k = ∑ k, u k + ∑ k, v k := by
      simp [sum_add_distrib]
    sum_smul (t : K) (u : V → K) : ∑ k, (t • u) k = t * ∑ k, u k := by
      simp [mul_sum]

/-- **The lower bound**: the uniform weighting of an `m`-clique, `m ≥ 1`, has Lagrangian
`1 − 1/m`. -/
theorem lagrangian_clique (s : Finset V) (hs : G.IsClique (s : Set V)) (hm : 0 < #s) :
    f G (fun k => if k ∈ s then 1 / (#s : K) else 0) = 1 - 1 / #s := by
  set x : V → K := fun k => if k ∈ s then 1 / (#s : K) else 0
  have hsK : (#s : K) ≠ 0 := by exact_mod_cast hm.ne'
  have hsupp : supp x = s := by
    ext k; by_cases hk : k ∈ s <;> simp [supp, x, hk, hsK]
  rw [f_of_isClique x (hsupp ▸ hs)]
  have hc : ∀ c : K, ∑ k, (if k ∈ s then c else 0) = #s * c := by
    intro c; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have h2 : ∑ k, x k ^ 2 = #s * (1 / (#s : K)) ^ 2 := by
    rw [← hc]; exact sum_congr rfl fun k _ => by by_cases hk : k ∈ s <;> simp [x, hk]
  rw [h2, hc]
  field_simp

/-- **The Motzkin–Straus theorem** (1965): if the largest clique of `G` has `ω ≥ 1` vertices, the
maximum of the Lagrangian over the simplex is `1 − 1/ω`. -/
theorem isGreatest (s : Finset V) (hs : G.IsClique (s : Set V)) (hm : 0 < #s)
    (hω : ∀ t : Finset V, G.IsClique (t : Set V) → #t ≤ #s) :
    IsGreatest {v : K | ∃ x : V → K, (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1 ∧ v = f G x} (1 - 1 / #s) := by
  refine ⟨⟨fun k => if k ∈ s then 1 / (#s : K) else 0, fun k => ?_, ?_,
    (lagrangian_clique s hs hm).symm⟩, ?_⟩
  · dsimp only
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_refl 0
  · have hsK : (#s : K) ≠ 0 := by exact_mod_cast hm.ne'
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  · rintro v ⟨x, hx0, hx1, rfl⟩
    exact lagrangian_le hω x hx0 hx1

/-- **Turán's bound from Motzkin–Straus**: `e(G) ≤ (1 − 1/ω) n² / 2`. -/
theorem card_edgeFinset_le {ω : ℕ} (hω : ∀ s : Finset V, G.IsClique (s : Set V) → #s ≤ ω)
    [Nonempty V] :
    (#G.edgeFinset : K) ≤ (1 - 1 / ω) * (Fintype.card V : K) ^ 2 / 2 := by
  have hn : (0 : K) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set x : V → K := fun _ => 1 / (Fintype.card V : K)
  have h := lagrangian_le hω x (fun _ => div_nonneg zero_le_one hn.le) (by
    simp only [x, sum_const, card_univ, nsmul_eq_mul]; field_simp)
  have hf : f G x = 2 * #G.edgeFinset / (Fintype.card V : K) ^ 2 := by
    have hdeg : ∀ k, ∑ l, adj (K := K) G k l = G.degree k := by
      intro k
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
      simp [adj, sum_boole]
    have h2 : (∑ k, (G.degree k : K)) = 2 * #G.edgeFinset := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [f, B, ← h2, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [← hdeg, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    simp only [x]
    field_simp
  rw [hf, div_le_iff₀ (by positivity)] at h
  linarith

/-- Two disjoint edges `{0, 1}` and `{2, 3}` on `Fin 4`. -/
def twoEdges : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a.val / 2 = b.val / 2

instance : DecidableRel twoEdges.Adj := by
  unfold twoEdges SimpleGraph.fromRel; infer_instance

/-- Control: nonnegativity cannot be dropped. For two disjoint edges (`ω = 2`), the weights
`(1, 1, −1/2, −1/2)` sum to 1 but give Lagrangian `5/2 > 1 − 1/2`. -/
theorem nonneg_control :
    (∀ s : Finset (Fin 4), twoEdges.IsClique (s : Set (Fin 4)) → #s ≤ 2) ∧
    ∑ k, (![1, 1, -1/2, -1/2] : Fin 4 → ℚ) k = 1 ∧
    f twoEdges (![1, 1, -1/2, -1/2] : Fin 4 → ℚ) = 5 / 2 := by
  refine ⟨by decide, by simp [Fin.sum_univ_four]; norm_num, ?_⟩
  simp [f, B, adj, Fin.sum_univ_four, twoEdges, SimpleGraph.fromRel_adj]
  norm_num

end GraphClassics.MotzkinStraus
