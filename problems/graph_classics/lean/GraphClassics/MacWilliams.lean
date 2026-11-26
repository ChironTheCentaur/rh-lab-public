import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The MacWilliams identity

**MacWilliams (1963)**: for a linear code `C ⊆ F^n` over a finite field `F` with `q` elements,
the Hamming weight enumerators of `C` and of its dual `C^⊥ = {v | ∀ c ∈ C, c · v = 0}` satisfy
`|C| · W_{C^⊥}(x, y) = W_C(x + (q − 1) y, x − y)`, where `W_C(x, y) = ∑_{c ∈ C} x^(n − wt c) y^(wt c)`.

* `GraphClassics.MacWilliams.macWilliams`: the identity, with values in any field `K` that carries
  a nontrivial additive character `ψ : F → K` (for example `ℚ` when `F = ZMod 2`, or `ℂ` for any
  finite field). The code is a `Finset` closed under addition and scalar multiplication.
* `GraphClassics.MacWilliams.sum_char`: `∑_{c ∈ C} ψ(c · v)` is `|C|` on `C^⊥` and `0` off it.
* `GraphClassics.MacWilliams.repetition_example`: the binary repetition code of length 3, whose
  dual is the even-weight code: `2 (x³ + 3 x y²) = (x + y)³ + (x − y)³`.

## Proof

With `g(0) = x` and `g(b) = y` for `b ≠ 0`, the character sum `∑_b ψ(a b) g(b)` is `x + (q − 1) y`
if `a = 0` and `x − y` otherwise. Expanding the product over coordinates,
`∏_i ∑_b ψ(c_i b) g(b) = ∑_v ψ(c · v) ∏_i g(v_i)`; summing over `c ∈ C` and exchanging the sums
leaves `|C| ∑_{v ∈ C^⊥} ∏_i g(v_i)` by `sum_char`.
-/

open Finset

namespace GraphClassics.MacWilliams

set_option linter.unusedSectionVars false

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {n : ℕ}

/-- The standard bilinear form on `F^n`. -/
def dot (u v : Fin n → F) : F := ∑ i, u i * v i

/-- The Hamming weight: the number of nonzero coordinates. -/
def wt (v : Fin n → F) : ℕ := #(univ.filter fun i => v i ≠ 0)

/-- The dual code. -/
def dual (C : Finset (Fin n → F)) : Finset (Fin n → F) :=
  univ.filter fun v => ∀ c ∈ C, dot c v = 0

/-- The weight enumerator of `C`, evaluated at `(x, y)`. -/
def W (C : Finset (Fin n → F)) (x y : K) : K := ∑ c ∈ C, x ^ (n - wt c) * y ^ wt c

lemma dot_add (u w v : Fin n → F) : dot (u + w) v = dot u v + dot w v := by
  simp [dot, add_mul, sum_add_distrib]

lemma dot_smul (t : F) (u v : Fin n → F) : dot (t • u) v = t * dot u v := by
  simp [dot, mul_sum, mul_assoc]

lemma map_sum {ι : Type*} (ψ : AddChar F K) (s : Finset ι) (f : ι → F) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma exists_ne_one {ψ : AddChar F K} (hψ : ψ ≠ 1) : ∃ b, ψ b ≠ 1 := by
  by_contra h
  push Not at h
  exact hψ (AddChar.eq_one_iff.2 h)

/-- **The character sum over a linear code**: `∑_{c ∈ C} ψ(c · v)` is `|C|` if `v ∈ C^⊥` and `0`
otherwise. -/
theorem sum_char (ψ : AddChar F K) (hψ : ψ ≠ 1) (C : Finset (Fin n → F))
    (hadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C) (hsmul : ∀ t : F, ∀ a ∈ C, t • a ∈ C)
    (v : Fin n → F) : ∑ c ∈ C, ψ (dot c v) = if v ∈ dual C then (#C : K) else 0 := by
  split_ifs with hv
  · simp only [dual, mem_filter, mem_univ, true_and] at hv
    rw [sum_congr rfl fun c hc => by rw [hv c hc, AddChar.map_zero_eq_one]]
    simp
  · simp only [dual, mem_filter, mem_univ, true_and, not_forall] at hv
    obtain ⟨c0, hc0, ha⟩ := hv
    obtain ⟨b, hb⟩ := exists_ne_one hψ
    set c1 := (b / dot c0 v) • c0
    have hc1 : c1 ∈ C := hsmul _ _ hc0
    have hd1 : dot c1 v = b := by rw [dot_smul]; exact div_mul_cancel₀ b ha
    have hS : ∑ c ∈ C, ψ (dot c v) = ψ b * ∑ c ∈ C, ψ (dot c v) := by
      rw [mul_sum]
      refine sum_nbij' (fun c => c + (-1 : F) • c1) (fun c => c + c1)
        (fun a ha => hadd _ ha _ (hsmul _ _ hc1)) (fun a ha => hadd _ ha _ hc1)
        (fun a _ => by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        (fun a _ => by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        (fun a _ => ?_)
      rw [← AddChar.map_add_eq_mul, dot_add, dot_smul, hd1]
      congr 1
      ring
    have h0 : (1 - ψ b) * ∑ c ∈ C, ψ (dot c v) = 0 := by linear_combination hS
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h).symm hb
    · exact h

/-- `∏_i (if v_i = 0 then a else b) = a^(n − wt v) b^(wt v)`. -/
lemma prod_ite_eq (v : Fin n → F) (a b : K) :
    ∏ i, (if v i = 0 then a else b) = a ^ (n - wt v) * b ^ wt v := by
  rw [prod_ite, prod_const, prod_const]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => v i = 0)
  rw [card_univ, Fintype.card_fin] at h
  simp only [wt, ne_eq]
  congr 2
  omega

/-- The one-coordinate character sum. -/
lemma sum_mul_char (ψ : AddChar F K) (hψ : ψ ≠ 1) (x y : K) (a : F) :
    ∑ b, ψ (a * b) * (if b = 0 then x else y) =
      if a = 0 then x + ((Fintype.card F : K) - 1) * y else x - y := by
  have hsplit : ∀ b : F, ψ (a * b) * (if b = 0 then x else y) =
      ψ (a * b) * y + (if b = 0 then x - y else 0) := by
    intro b
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb]
  rw [sum_congr rfl fun b _ => hsplit b, sum_add_distrib, ← sum_mul, sum_ite_eq' univ (0 : F)]
  simp only [mem_univ, ↓reduceIte]
  by_cases ha : a = 0
  · simp [ha]
    ring
  · simp only [ha, ↓reduceIte]
    have hsum : ∑ b, ψ (a * b) = 0 := by
      rw [show (∑ b, ψ (a * b)) = ∑ b, ψ b from Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun b => ψ b)]
      obtain ⟨b0, hb0⟩ := exists_ne_one hψ
      have h1 : ∑ b, ψ b = ψ b0 * ∑ b, ψ b := by
        rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft b0) (fun b => ψ b)]
        exact sum_congr rfl fun b _ => by simp [AddChar.map_add_eq_mul]
      have h0 : (1 - ψ b0) * ∑ b, ψ b = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h).symm hb0
      · exact h
    rw [hsum]
    ring

/-- **The MacWilliams identity** (MacWilliams 1963): for a linear code `C ⊆ F^n`,
`|C| · W_{C^⊥}(x, y) = W_C(x + (q − 1) y, x − y)`. -/
theorem macWilliams (ψ : AddChar F K) (hψ : ψ ≠ 1) (C : Finset (Fin n → F))
    (hadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C) (hsmul : ∀ t : F, ∀ a ∈ C, t • a ∈ C) (x y : K) :
    (#C : K) * W (dual C) x y = W C (x + ((Fintype.card F : K) - 1) * y) (x - y) := by
  set g : F → K := fun b => if b = 0 then x else y
  have hrow : ∀ c : Fin n → F, (x + ((Fintype.card F : K) - 1) * y) ^ (n - wt c) * (x - y) ^ wt c =
      ∑ v : Fin n → F, ψ (dot c v) * ∏ i, g (v i) := by
    intro c
    rw [← prod_ite_eq]
    simp_rw [← sum_mul_char ψ hψ x y]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun v _ => ?_
    rw [prod_mul_distrib, dot, map_sum]
  conv_rhs => rw [W]
  rw [sum_congr rfl fun c _ => hrow c, sum_comm]
  simp_rw [mul_comm (ψ _), ← mul_sum]
  simp_rw [sum_char ψ hψ C hadd hsmul, mul_ite, mul_zero, ← sum_filter, W, mul_sum]
  refine sum_congr ?_ fun v _ => ?_
  · ext v; simp [dual]
  · rw [show ∏ i, g (v i) = x ^ (n - wt v) * y ^ wt v from prod_ite_eq v x y]
    ring

/-- The sign character of `ZMod 2` with values in `ℚ`. -/
def sign : AddChar (ZMod 2) ℚ where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by fin_cases a <;> fin_cases b <;> norm_num <;> rfl

lemma sign_ne_one : sign ≠ 1 := by
  intro h
  have := DFunLike.congr_fun h 1
  simp [sign] at this
  norm_num at this

/-- The binary repetition code of length 3. -/
def rep : Finset (Fin 3 → ZMod 2) := {![0, 0, 0], ![1, 1, 1]}

/-- Non-vacuity: the dual of the repetition code is the even-weight code, and the identity reads
`2 (x³ + 3 x y²) = (x + y)³ + (x − y)³`. -/
theorem repetition_example (x y : ℚ) :
    dual rep = {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} ∧
    2 * W (dual rep) x y = (x + y) ^ 3 + (x - y) ^ 3 := by
  have hdual : dual rep = {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by decide
  refine ⟨hdual, ?_⟩
  have h := macWilliams sign sign_ne_one rep (by decide) (by decide) x y
  have hc : #rep = 2 := by decide
  rw [hc] at h
  push_cast at h
  rw [h, W, rep, sum_pair (by decide)]
  have h0 : wt (n := 3) (![0, 0, 0] : Fin 3 → ZMod 2) = 0 := by decide
  have h1 : wt (n := 3) (![1, 1, 1] : Fin 3 → ZMod 2) = 3 := by decide
  rw [h0, h1, ZMod.card]
  norm_num

/-- Control: linearity cannot be dropped. For the one-word code `{(1)} ⊆ F_2^1` (not closed under
scalar multiplication) the identity fails at `x = y = 1`. -/
theorem linear_control :
    ¬ (∀ t : ZMod 2, ∀ a ∈ ({![1]} : Finset (Fin 1 → ZMod 2)), t • a ∈ ({![1]} : Finset _)) ∧
    ((#({![1]} : Finset (Fin 1 → ZMod 2)) : ℚ) * W (dual ({![1]} : Finset (Fin 1 → ZMod 2))) (1 : ℚ) 1 ≠
      W ({![1]} : Finset (Fin 1 → ZMod 2)) ((1 : ℚ) + ((Fintype.card (ZMod 2) : ℚ) - 1) * 1)
        (1 - 1)) := by
  refine ⟨by decide, ?_⟩
  have hd : dual ({![1]} : Finset (Fin 1 → ZMod 2)) = {![0]} := by decide
  have h0 : wt (n := 1) (![0] : Fin 1 → ZMod 2) = 0 := by decide
  have h1 : wt (n := 1) (![1] : Fin 1 → ZMod 2) = 1 := by decide
  rw [hd, W, W, sum_singleton, sum_singleton, h0, h1, card_singleton]
  norm_num

end GraphClassics.MacWilliams
