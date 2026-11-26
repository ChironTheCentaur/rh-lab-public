import Mathlib

/-!
# Jensen polynomials and hyperbolicity

For a real sequence `α`, the Jensen polynomial of degree `d` and shift `n` is
`J^{d,n}_α(X) = ∑_{j=0}^{d} (d choose j) α(n+j) X^j` (Griffin–Ono–Rolen–Zagier,
arXiv:1902.07321v2, eq. (2)). A real polynomial is *hyperbolic* if all of its zeros are real;
here this is read literally over `ℂ`: every complex `z` with `p(z) = 0` has `z.im = 0`
(so the zero polynomial is not hyperbolic).

Main results:
* `JensenPolya.derivative_jensenPoly`: `(J^{d+1,n}_α)' = (d+1) J^{d,n+1}_α`.
* `JensenPolya.IsHyperbolic.derivative`: the derivative of a hyperbolic polynomial is hyperbolic
  unless it is zero (from Mathlib's Gauss–Lucas theorem).
* `JensenPolya.isHyperbolic_jensenPoly_of_shift`: if `J^{d+n,0}_α` is hyperbolic and `J^{d,n}_α ≠ 0`
  then `J^{d,n}_α` is hyperbolic; `isHyperbolic_jensenPoly_of_forall_zero` is the corollary that
  for a sequence with no zero term, hyperbolicity of all `J^{d,0}` gives it for all `J^{d,n}`.
* `JensenPolya.isHyperbolic_jensenPoly_two_iff`: for `α(n+2) ≠ 0`, `J^{2,n}_α` is hyperbolic iff the
  Turán inequality `α(n) α(n+2) ≤ α(n+1)^2` holds.
-/

open Polynomial

namespace JensenPolya

/-- The Jensen polynomial `J^{d,n}_α(X) = ∑_{j=0}^{d} (d choose j) α(n+j) X^j`. -/
noncomputable def jensenPoly (α : ℕ → ℝ) (d n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) * α (n + j)) * X ^ j

/-- A real polynomial is hyperbolic if all of its complex zeros are real. -/
def IsHyperbolic (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, aeval z p = 0 → z.im = 0

theorem coeff_jensenPoly (α : ℕ → ℝ) (d n j : ℕ) :
    (jensenPoly α d n).coeff j = (d.choose j : ℝ) * α (n + j) := by
  simp only [jensenPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem aeval_jensenPoly (α : ℕ → ℝ) (d n : ℕ) (z : ℂ) :
    aeval z (jensenPoly α d n) =
      ∑ j ∈ Finset.range (d + 1), ((d.choose j : ℝ) * α (n + j) : ℝ) * z ^ j := by
  simp [jensenPoly, map_sum]

theorem jensenPoly_ne_zero {α : ℕ → ℝ} {d n : ℕ} (h : α (n + d) ≠ 0) : jensenPoly α d n ≠ 0 := by
  intro h0
  have := coeff_jensenPoly α d n d
  rw [h0, coeff_zero, Nat.choose_self, Nat.cast_one, one_mul] at this
  exact h this.symm

/-- `(J^{d+1,n}_α)' = (d+1) J^{d,n+1}_α`. -/
theorem derivative_jensenPoly (α : ℕ → ℝ) (d n : ℕ) :
    derivative (jensenPoly α (d + 1) n) = C ((d : ℝ) + 1) * jensenPoly α d (n + 1) := by
  ext j
  rw [coeff_derivative, coeff_C_mul, coeff_jensenPoly, coeff_jensenPoly]
  have h := Nat.add_one_mul_choose_eq d j
  have h' : ((d + 1 : ℕ) : ℝ) * (d.choose j : ℝ) = ((d + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  have e : n + (j + 1) = n + 1 + j := by omega
  rw [e]
  push_cast at h'
  linear_combination (α (n + 1 + j)) * h'.symm

/-- Iterating: `(d/dX)^k J^{d+k,n}_α = c · J^{d,n+k}_α` for a nonzero constant `c`. -/
theorem iterate_derivative_jensenPoly (α : ℕ → ℝ) (d n k : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ derivative^[k] (jensenPoly α (d + k) n) = C c * jensenPoly α d (n + k) := by
  induction k generalizing n with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih (n + 1)
    refine ⟨(((d + k : ℕ) : ℝ) + 1) * c, mul_ne_zero (by positivity) hc, ?_⟩
    rw [show d + (k + 1) = (d + k) + 1 by omega, Function.iterate_succ_apply,
      derivative_jensenPoly, iterate_derivative_C_mul, h, show n + 1 + k = n + (k + 1) by omega,
      ← mul_assoc, ← C_mul]

theorem aeval_map_complex (p : ℝ[X]) (z : ℂ) :
    aeval z (p.map (algebraMap ℝ ℂ)) = aeval z p := by
  rw [aeval_map_algebraMap]

/-- The derivative of a hyperbolic polynomial is hyperbolic, unless it is zero (Gauss–Lucas). -/
theorem IsHyperbolic.derivative {p : ℝ[X]} (hp : IsHyperbolic p) (h : derivative p ≠ 0) :
    IsHyperbolic (derivative p) := by
  intro z hz
  set P : ℂ[X] := p.map (algebraMap ℝ ℂ) with hP
  have hdeg : 0 < P.degree := by
    rw [hP, degree_map]
    by_contra hle
    exact h (derivative_of_natDegree_zero (natDegree_eq_zero_iff_degree_le_zero.mpr (not_lt.mp hle)))
  have hPd : Polynomial.derivative P ≠ 0 := by
    rw [hP, derivative_map]
    exact (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr h
  have hz' : z ∈ (Polynomial.derivative P).rootSet ℂ := by
    rw [mem_rootSet]
    refine ⟨hPd, ?_⟩
    rw [hP, derivative_map, aeval_map_complex]
    exact hz
  have hsub : P.rootSet ℂ ⊆ {w : ℂ | w.im = 0} := by
    intro w hw
    rw [mem_rootSet] at hw
    have := hw.2
    rw [hP, aeval_map_complex] at this
    exact hp w this
  have hconv : Convex ℝ {w : ℂ | w.im = 0} := by
    intro x hx y hy a b _ _ _
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  exact convexHull_min hsub hconv (rootSet_derivative_subset_convexHull_rootSet hdeg hz')

theorem IsHyperbolic.iterate_derivative {p : ℝ[X]} (hp : IsHyperbolic p) (k : ℕ)
    (h : (Polynomial.derivative)^[k] p ≠ 0) :
    IsHyperbolic ((Polynomial.derivative)^[k] p) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    have hk : (Polynomial.derivative)^[k] p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.derivative_zero] at h
      exact h rfl
    exact (ih hk).derivative h

theorem isHyperbolic_C_mul_iff {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    IsHyperbolic (C c * p) ↔ IsHyperbolic p := by
  have key : ∀ z : ℂ, aeval z (C c * p) = 0 ↔ aeval z p = 0 := by
    intro z
    rw [map_mul, aeval_C, mul_eq_zero]
    simp [hc]
  exact forall_congr' fun z => by rw [key z]

/-- If `J^{d+n,0}_α` is hyperbolic and `J^{d,n}_α ≠ 0`, then `J^{d,n}_α` is hyperbolic: it is a
nonzero constant times the `n`-th derivative of `J^{d+n,0}_α`. -/
theorem isHyperbolic_jensenPoly_of_shift {α : ℕ → ℝ} {d n : ℕ}
    (h : IsHyperbolic (jensenPoly α (d + n) 0)) (hne : jensenPoly α d n ≠ 0) :
    IsHyperbolic (jensenPoly α d n) := by
  obtain ⟨c, hc, hd⟩ := iterate_derivative_jensenPoly α d 0 n
  rw [zero_add] at hd
  have hne' : derivative^[n] (jensenPoly α (d + n) 0) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (by simpa using hc) hne
  have := h.iterate_derivative n hne'
  rwa [hd, isHyperbolic_C_mul_iff hc] at this

/-- For a sequence with no zero term, hyperbolicity of every `J^{d,0}_α` gives hyperbolicity of
every `J^{d,n}_α` (the reduction to shift `0` in Pólya's criterion). -/
theorem isHyperbolic_jensenPoly_of_forall_zero {α : ℕ → ℝ} (hα : ∀ m, α m ≠ 0)
    (h : ∀ d, IsHyperbolic (jensenPoly α d 0)) (d n : ℕ) : IsHyperbolic (jensenPoly α d n) :=
  isHyperbolic_jensenPoly_of_shift (h (d + n)) (jensenPoly_ne_zero (hα _))

theorem aeval_jensenPoly_two (α : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    aeval z (jensenPoly α 2 n) = α n + 2 * α (n + 1) * z + α (n + 2) * z ^ 2 := by
  rw [aeval_jensenPoly]
  simp [Finset.sum_range_succ, Nat.choose]

/-- Degree two: for `α(n+2) ≠ 0`, `J^{2,n}_α` is hyperbolic iff the Turán inequality
`α(n) α(n+2) ≤ α(n+1)^2` holds. -/
theorem isHyperbolic_jensenPoly_two_iff {α : ℕ → ℝ} {n : ℕ} (ha : α (n + 2) ≠ 0) :
    IsHyperbolic (jensenPoly α 2 n) ↔ α n * α (n + 2) ≤ α (n + 1) ^ 2 := by
  set a := α (n + 2)
  set b := α (n + 1)
  set c := α n
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hq : ∀ z : ℂ, aeval z (jensenPoly α 2 n) = (a : ℂ) * (z * z) + (2 * b : ℂ) * z + c := by
    intro z
    rw [aeval_jensenPoly_two]
    ring
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    set D := a * c - b ^ 2
    have hD : 0 < D := by simp only [D]; nlinarith
    set s : ℂ := 2 * Complex.I * (Real.sqrt D : ℂ)
    have hs : discrim (a : ℂ) (2 * b) c = s * s := by
      have h1 : (Real.sqrt D : ℂ) * Real.sqrt D = D := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD.le]
      simp only [discrim, s, D] at h1 ⊢
      have h2 : (2 * Complex.I * (Real.sqrt (a * c - b ^ 2) : ℂ)) *
          (2 * Complex.I * (Real.sqrt (a * c - b ^ 2) : ℂ)) =
          4 * (Complex.I * Complex.I) * ((Real.sqrt (a * c - b ^ 2) : ℂ) *
            (Real.sqrt (a * c - b ^ 2) : ℂ)) := by ring
      rw [h2, h1, Complex.I_mul_I]
      push_cast
      ring
    set z : ℂ := (-(2 * b) + s) / (2 * a)
    have hz : aeval z (jensenPoly α 2 n) = 0 := by
      rw [hq]
      exact (quadratic_eq_zero_iff ha' hs z).mpr (Or.inl rfl)
    have him := h z hz
    have : z.im = Real.sqrt D / a := by
      simp only [z, s]
      rw [show (2 * (a : ℂ)) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
      simp
      field_simp
    rw [this] at him
    have : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
    rcases div_eq_zero_iff.mp him with h0 | h0
    · linarith
    · exact ha h0
  · intro hle z hz
    set D := b ^ 2 - a * c
    have hD : 0 ≤ D := by simp only [D]; linarith
    set s : ℂ := 2 * (Real.sqrt D : ℂ)
    have hs : discrim (a : ℂ) (2 * b) c = s * s := by
      have h1 : (Real.sqrt D : ℂ) * Real.sqrt D = D := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD]
      simp only [discrim, s, D] at h1 ⊢
      have h2 : (2 * (Real.sqrt (b ^ 2 - a * c) : ℂ)) * (2 * (Real.sqrt (b ^ 2 - a * c) : ℂ)) =
          4 * ((Real.sqrt (b ^ 2 - a * c) : ℂ) * (Real.sqrt (b ^ 2 - a * c) : ℂ)) := by ring
      rw [h2, h1]
      push_cast
      ring
    rw [hq] at hz
    rcases (quadratic_eq_zero_iff ha' hs z).mp hz with h | h <;>
    · rw [h, show (2 * (a : ℂ)) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
      simp [s]

end JensenPolya
