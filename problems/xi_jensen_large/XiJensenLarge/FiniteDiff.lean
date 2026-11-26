import Mathlib

/-!
# Signed finite differences

`fdv m f i = ∑_{l=0}^{m} (m choose l) (−1)^l f(i + l)` is `(−1)^m Δ^m f (i)`.

Main results:
* `XiJensenLarge.fdX_eq_zero_of_lt`, `fdX_self`: on monomials, `fdv` of `x ↦ (x0 + x)^D` vanishes
  for `D < m` and is `(−1)^m m!` for `D = m`.
* `XiJensenLarge.fdv_eval`: `fdv` of a polynomial is the coefficient-weighted sum of the monomial
  values.
* `XiJensenLarge.binomial_swap`: `∑_j (d choose j) r(j) (u − 1)^j = ∑_i (d choose i) u^i fdv (d−i) r i`,
  the identity behind the GORZ renormalisation of Jensen polynomials.
-/

open Polynomial Finset

namespace XiJensenLarge

/-- Signed `m`-th finite difference of `f` at `i`. -/
noncomputable def fdv (m : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ l ∈ range (m + 1), (m.choose l : ℝ) * (-1) ^ l * f (i + l)

/-- `fdv` of a monomial `(x + l)^D`, at a real base point `x`. -/
noncomputable def fdX (m D : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ range (m + 1), (m.choose l : ℝ) * (-1) ^ l * (x + l) ^ D

/-- Pascal step for signed differences. -/
theorem alt_choose_succ (f : ℕ → ℝ) (m : ℕ) :
    ∑ l ∈ range (m + 2), ((m + 1).choose l : ℝ) * (-1) ^ l * f l =
      ∑ l ∈ range (m + 1), (m.choose l : ℝ) * (-1) ^ l * (f l - f (l + 1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one, one_mul, add_mul, sum_add_distrib]
  have h2 : ∑ l ∈ range (m + 1), (m.choose (l + 1) : ℝ) * (-1) ^ (l + 1) * f (l + 1) + f 0 =
      ∑ l ∈ range (m + 1), (m.choose l : ℝ) * (-1) ^ l * f l := by
    have := sum_range_succ' (fun l => (m.choose l : ℝ) * (-1) ^ l * f l) (m + 1)
    rw [sum_range_succ, Nat.choose_succ_self] at this
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, one_mul] at this
    rw [← this]
  have h3 : ∑ l ∈ range (m + 1), (m.choose l : ℝ) * (-1) ^ (l + 1) * f (l + 1) =
      -∑ l ∈ range (m + 1), (m.choose l : ℝ) * (-1) ^ l * f (l + 1) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun l _ => by ring
  simp only [mul_sub, sum_sub_distrib]
  linear_combination h2 + h3

theorem fdX_succ (m D : ℕ) (x : ℝ) :
    fdX (m + 1) D x = -∑ e ∈ range D, (D.choose e : ℝ) * fdX m e x := by
  unfold fdX
  rw [alt_choose_succ (fun l => (x + l) ^ D) m]
  have key : ∀ l : ℕ, (x + (l : ℝ)) ^ D - (x + ((l + 1 : ℕ) : ℝ)) ^ D =
      -∑ e ∈ range D, (D.choose e : ℝ) * (x + l) ^ e := by
    intro l
    have h := add_pow (x + (l : ℝ)) 1 D
    simp only [one_pow, mul_one] at h
    rw [sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at h
    push_cast
    rw [show x + ((l : ℝ) + 1) = x + l + 1 by ring, h]
    have : ∑ e ∈ range D, (x + (l : ℝ)) ^ e * (D.choose e : ℝ) =
        ∑ e ∈ range D, (D.choose e : ℝ) * (x + l) ^ e := sum_congr rfl fun e _ => mul_comm _ _
    rw [this]; ring
  simp only [key, mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  refine sum_congr rfl fun l _ => by ring

theorem fdX_zero (D : ℕ) (x : ℝ) : fdX 0 D x = x ^ D := by
  simp [fdX]

/-- `Δ^m` kills monomials of degree `< m` and sends `x^m` to `m!`. -/
theorem fdX_eq (m : ℕ) : ∀ D x, (D < m → fdX m D x = 0) ∧
    (D = m → fdX m D x = (-1) ^ m * (m.factorial : ℝ)) := by
  induction m with
  | zero =>
    intro D x
    refine ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => ?_⟩
    subst h; simp [fdX_zero]
  | succ m ih =>
    intro D x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [fdX_succ, sum_eq_zero, neg_zero]
      intro e he
      rw [(ih e x).1 (by rw [mem_range] at he; omega), mul_zero]
    · subst h
      rw [fdX_succ, sum_range_succ, sum_eq_zero, (ih m x).2 rfl, Nat.factorial_succ]
      · push_cast
        rw [Nat.choose_succ_self_right]
        push_cast
        ring
      · intro e he
        rw [(ih e x).1 (mem_range.1 he), mul_zero]

theorem fdX_eq_zero_of_lt {m D : ℕ} (h : D < m) (x : ℝ) : fdX m D x = 0 := (fdX_eq m D x).1 h

theorem fdX_self (m : ℕ) (x : ℝ) : fdX m m x = (-1) ^ m * (m.factorial : ℝ) := (fdX_eq m m x).2 rfl

theorem fdv_add (m : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    fdv m (fun j => f j + g j) i = fdv m f i + fdv m g i := by
  simp only [fdv, mul_add, sum_add_distrib]

theorem fdv_eval (m : ℕ) (P : ℝ[X]) {L : ℕ} (hL : P.natDegree < L) (i : ℕ) :
    fdv m (fun j => P.eval (j : ℝ)) i = ∑ D ∈ range L, P.coeff D * fdX m D i := by
  unfold fdv fdX
  simp only [eval_eq_sum_range' hL, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => sum_congr rfl fun l _ => ?_
  push_cast
  ring

/-- The binomial swap behind the GORZ renormalisation. -/
theorem binomial_swap (r : ℕ → ℝ) (d : ℕ) (u : ℝ) :
    ∑ j ∈ range (d + 1), (d.choose j : ℝ) * r j * (u - 1) ^ j =
      ∑ i ∈ range (d + 1), (d.choose i : ℝ) * u ^ i * fdv (d - i) r i := by
  have hexp : ∀ j, (u - 1) ^ j = ∑ i ∈ range (j + 1), u ^ i * (-1) ^ (j - i) * (j.choose i : ℝ) := by
    intro j; rw [sub_eq_add_neg, add_pow]
  simp only [hexp, mul_sum]
  rw [range_eq_Ico]
  have h := sum_Ico_Ico_comm 0 (d + 1)
    (fun i j => (d.choose j : ℝ) * r j * (u ^ i * (-1) ^ (j - i) * (j.choose i : ℝ)))
  simp only [range_eq_Ico] at h ⊢
  rw [← h]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Ico] at hi
  unfold fdv
  rw [sum_Ico_eq_sum_range, mul_sum]
  rw [show d + 1 - i = d - i + 1 by omega]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  have hc := Nat.choose_mul (n := d) (k := i + l) (s := i) (by omega)
  rw [show i + l - i = l by omega] at hc
  have hc' : (d.choose (i + l) : ℝ) * ((i + l).choose i : ℝ) = (d.choose i : ℝ) * ((d - i).choose l : ℝ) := by
    exact_mod_cast hc
  rw [show i + l - i = l by omega]
  linear_combination (r (i + l) * u ^ i * (-1) ^ l) * hc'

end XiJensenLarge
