import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Larman–Rogers–Seidel bound on two-distance sets

Over any field `F`, write `‖x - y‖² = ∑_k (x_k - y_k)²` for `x, y ∈ F^n`. If every two distinct
points of `S ⊆ F^n` have `‖x - y‖² ∈ {d₁, d₂}` with `d₁, d₂ ≠ 0`, then
`|S| ≤ C(n + 1, 2) + 2n + 2 = (n + 1)(n + 4) / 2` (Larman, Rogers and Seidel 1977, for `ℝ^n`).

* `GraphClassics.TwoDistance.card_le`: the bound, as `|S| ≤ C(n + 1, 2) + 2n + 2`.
* `GraphClassics.TwoDistance.two_mul_card_le`: the same as `2|S| ≤ (n + 1)(n + 4)`.
* `GraphClassics.TwoDistance.f_mem_span`: the polynomial `(‖x - p‖² - d₁)(‖x - p‖² - d₂)` lies in
  the span of `‖x‖⁴`, `‖x‖² x_j`, `x_j x_k`, `x_j` and `1`.

Over `ℝ` the bound is not attained (Blokhuis improved it to `(n + 1)(n + 2) / 2`); over `F_3` it
is: all nine points of `F_3²` form a two-distance set (checked below).

## Proof (the polynomial method)

For `p ∈ S` let `f_p(x) = (‖x - p‖² - d₁)(‖x - p‖² - d₂)`. Then `f_p(p) = d₁ d₂ ≠ 0` and
`f_p(q) = 0` for `q ≠ p` in `S`, so the `f_p` are linearly independent. Expanding
`‖x - p‖² = ‖x‖² - 2⟨p, x⟩ + ‖p‖²` puts every `f_p` in the span of the
`1 + n + C(n + 1, 2) + n + 1` functions `‖x‖⁴`, `‖x‖² x_j`, `x_j x_k` (`j ≤ k`), `x_j`, `1`.
-/

open Finset

namespace GraphClassics.TwoDistance

variable {F : Type*} [Field F] {n : ℕ}

/-- The squared distance `∑_k (x_k - y_k)²`. -/
def sqd (x y : Fin n → F) : F := ∑ k, (x k - y k) ^ 2

/-- `‖x‖² = ∑_k x_k²`. -/
def nrm (x : Fin n → F) : F := ∑ k, x k ^ 2

/-- The quadratic monomial `x_j x_k` indexed by the unordered pair `{j, k}`. -/
def quad (e : Sym2 (Fin n)) : (Fin n → F) → F :=
  fun x => Sym2.lift ⟨fun j k => x j * x k, fun _ _ => mul_comm _ _⟩ e

/-- The polynomial attached to the point `p`. -/
def f (d₁ d₂ : F) (p : Fin n → F) : (Fin n → F) → F :=
  fun x => (sqd x p - d₁) * (sqd x p - d₂)

lemma sqd_self (x : Fin n → F) : sqd x x = 0 := by simp [sqd]

open Classical in
/-- The spanning functions `‖x‖⁴`, `‖x‖² x_j`, `x_j x_k`, `x_j`, `1`. -/
noncomputable def w (F : Type*) [Field F] (n : ℕ) : Finset ((Fin n → F) → F) :=
  ({fun x => nrm x ^ 2} ∪ univ.image (fun j x => nrm x * x j)) ∪
    ((univ : Finset (Fin n)).sym2.image quad ∪ (univ.image (fun j (x : Fin n → F) => x j) ∪
      {fun _ => 1}))

lemma card_w : #(w F n) ≤ (n + 1).choose 2 + 2 * n + 2 := by
  classical
  unfold w
  refine (card_union_le _ _).trans ?_
  have h1 := (card_union_le ({fun x : Fin n → F => nrm x ^ 2} : Finset _)
    (univ.image (fun j (x : Fin n → F) => nrm x * x j)))
  have h2 := card_union_le ((univ : Finset (Fin n)).sym2.image (quad (F := F)))
    (univ.image (fun j (x : Fin n → F) => x j) ∪ {fun _ => 1})
  have h3 := card_union_le (univ.image (fun j (x : Fin n → F) => x j)) {fun _ => (1 : F)}
  have h4 := card_image_le (s := (univ : Finset (Fin n))) (f := fun j (x : Fin n → F) => nrm x * x j)
  have h5 := card_image_le (s := (univ : Finset (Fin n)).sym2) (f := quad (F := F))
  have h6 := card_image_le (s := (univ : Finset (Fin n))) (f := fun j (x : Fin n → F) => x j)
  rw [card_sym2, card_univ, Fintype.card_fin] at h5
  rw [card_univ, Fintype.card_fin] at h4 h6
  simp only [card_singleton] at h1 h3
  omega

/-- **The expansion**: `f_p` is a combination of the spanning functions. -/
theorem f_mem_span (d₁ d₂ : F) (p : Fin n → F) :
    f d₁ d₂ p ∈ Submodule.span F (w F n : Set ((Fin n → F) → F)) := by
  classical
  set c := nrm p
  set e := c - d₁
  set e' := c - d₂
  have key : f d₁ d₂ p = (fun x => nrm x ^ 2) + ∑ j, (-4 * p j) • (fun x => nrm x * x j) +
      ∑ j, ∑ k, (4 * p j * p k) • quad s(j, k) + ∑ j, (e + e') • quad s(j, j) +
      ∑ j, (-2 * (e + e') * p j) • (fun (x : Fin n → F) => x j) + (e * e') • (fun _ => 1) := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, quad, Sym2.lift_mk,
      f, mul_one]
    set L := ∑ j, p j * x j
    have h1 : sqd x p = nrm x - 2 * L + c := by
      simp only [sqd, nrm, c, L, sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum]
      congr 1
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, -4 * p j * (nrm x * x j) = -4 * nrm x * L := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    have h3 : ∑ j, ∑ k, 4 * p j * p k * (x j * x k) = 4 * L * L := by
      rw [mul_assoc, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    have h4 : ∑ j, (e + e') * (x j * x j) = (e + e') * nrm x := by
      rw [nrm, mul_sum]; exact sum_congr rfl fun j _ => by ring
    have h5 : ∑ j, -2 * (e + e') * p j * x j = -2 * (e + e') * L := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [h2, h3, h4, h5, h1]
    simp only [e, e']
    ring
  rw [key]
  have hmem : ∀ g ∈ w F n, g ∈ Submodule.span F (w F n : Set ((Fin n → F) → F)) :=
    fun g hg => Submodule.subset_span (mem_coe.2 hg)
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact hmem _ (by simp [w])
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (hmem _ (by simp [w]))
  · refine sum_mem fun j _ => sum_mem fun k _ => Submodule.smul_mem _ _ (hmem _ ?_)
    simp only [w, mem_union]
    exact Or.inr (Or.inl (mem_image_of_mem _ (mk_mem_sym2_iff.2 ⟨mem_univ _, mem_univ _⟩)))
  · refine sum_mem fun j _ => Submodule.smul_mem _ _ (hmem _ ?_)
    simp only [w, mem_union]
    exact Or.inr (Or.inl (mem_image_of_mem _ (mk_mem_sym2_iff.2 ⟨mem_univ _, mem_univ _⟩)))
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (hmem _ (by simp [w]))
  · exact Submodule.smul_mem _ _ (hmem _ (by simp [w]))

/-- **Larman–Rogers–Seidel** (1977): a two-distance set in `F^n` (squared distances `d₁, d₂`,
both nonzero) has at most `C(n + 1, 2) + 2n + 2` points. -/
theorem card_le (S : Finset (Fin n → F)) (d₁ d₂ : F) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → sqd x y = d₁ ∨ sqd x y = d₂) :
    #S ≤ (n + 1).choose 2 + 2 * n + 2 := by
  classical
  have hli : LinearIndependent F (fun p : S => f d₁ d₂ p.1) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hev := congrFun hg i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [← add_sum_erase s _ hi, sum_eq_zero fun j hj => ?_, add_zero] at hev
    · have hd : f d₁ d₂ i.1 i.1 ≠ 0 := by
        simp only [f, sqd_self, zero_sub]
        exact mul_ne_zero (neg_ne_zero.2 h₁) (neg_ne_zero.2 h₂)
      exact (mul_eq_zero.1 hev).resolve_right hd
    · have hji : j ≠ i := ne_of_mem_erase hj
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
      rcases hS i.1 i.2 j.1 j.2 hne with h | h <;> simp [f, h]
  have hspan : Set.range (fun p : S => f d₁ d₂ p.1) ≤
      Submodule.span F (w F n : Set ((Fin n → F) → F)) := by
    rintro _ ⟨p, rfl⟩
    exact f_mem_span d₁ d₂ p.1
  have hle := linearIndependent_le_span_aux' _ hli (w F n : Set ((Fin n → F) → F)) hspan
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
  exact hle.trans card_w

/-- **Larman–Rogers–Seidel**, closed form: `2|S| ≤ (n + 1)(n + 4)`. -/
theorem two_mul_card_le (S : Finset (Fin n → F)) (d₁ d₂ : F) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → sqd x y = d₁ ∨ sqd x y = d₂) :
    2 * #S ≤ (n + 1) * (n + 4) := by
  have h := card_le S d₁ d₂ h₁ h₂ hS
  have hc : 2 * (n + 1).choose 2 = (n + 1) * n := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd)
  nlinarith [hc, h]

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Non-vacuity, attaining the bound: all `9` points of `F_3²` have pairwise squared distances in
`{1, 2}`, and `9 = C(3, 2) + 2·2 + 2`. -/
theorem f3_example : (∀ x ∈ (univ : Finset (Fin 2 → ZMod 3)), ∀ y ∈ (univ : Finset (Fin 2 → ZMod 3)),
    x ≠ y → sqd x y = 1 ∨ sqd x y = 2) ∧
    #(univ : Finset (Fin 2 → ZMod 3)) = (2 + 1).choose 2 + 2 * 2 + 2 := by
  decide

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Control: the distances must be nonzero. In `F_2⁵` every squared distance is `0` or `1`, and
the `32` points exceed `C(6, 2) + 2·5 + 2 = 27`. -/
theorem nonzero_control : (∀ x ∈ (univ : Finset (Fin 5 → ZMod 2)), ∀ y ∈ (univ : Finset (Fin 5 → ZMod 2)),
    x ≠ y → sqd x y = 0 ∨ sqd x y = 1) ∧
    ¬ #(univ : Finset (Fin 5 → ZMod 2)) ≤ (5 + 1).choose 2 + 2 * 5 + 2 := by
  decide

end GraphClassics.TwoDistance
