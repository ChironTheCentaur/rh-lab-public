import Mathlib

/-!
# The Davenport–Heilbronn function

`dh s = c L(s, χ) + c̄ L(s, χ̄)`, with `χ` the Dirichlet character mod 5 with `χ(2) = i`, `ε = ε(χ)` its root
number, `w` a square root of `ε` and `c = w̄`. This is the Davenport–Heilbronn function (Titchmarsh §10.25) up to a
nonzero real factor: the functional equation pins `c / c̄` (`c ε = c̄`), so any two admissible `c` differ by a real
factor, and the zeros are the same. Identifying the factor (`c ∝ (1 − iκ)/2`) is left to B1, which needs the
explicit Gauss sum.

* `chi`: the character, explicit table; `chi_isPrimitive`, `chi_odd`, `chi_ne_one`.
* `normSq_rootNumber_chi : |ε(χ)|² = 1`, `rootNumber_chi_inv_eq_conj : ε(χ̄) = conj ε(χ)` (from Mathlib's Gauss
  sum identities, no numerics).
* `xiDH_one_sub`: **functional equation** `ξ_f(1 − s) = ξ_f(s)` for `ξ_f(s) = 5^{s/2}(c Λ(s,χ) + c̄ Λ(s,χ̄))`.
* `differentiable_dh`, `differentiable_xiDH`: both entire.
* `dh_eq_LSeries`: for `Re s > 1`, `dh` is the Dirichlet series with the periodic coefficients `coeff`.

No Euler product: `dh` is not a product over primes (it is a combination of two), which is the whole point of the
barrier (`DHBarrier`).
-/

open Complex DirichletCharacter

noncomputable section

namespace LeanClassics.DavenportHeilbronn

/-- Values of the order-4 character mod 5 with `χ 2 = I`. -/
def chiFun : ZMod 5 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => I
  | 3 => -I
  | 4 => -1

lemma chiFun_mul (a b : ZMod 5) : chiFun (a * b) = chiFun a * chiFun b := by
  fin_cases a <;> fin_cases b <;> simp [chiFun] <;> rfl

def chi : DirichletCharacter ℂ 5 where
  toFun := chiFun
  map_one' := rfl
  map_mul' := chiFun_mul
  map_nonunit' := by
    intro a ha
    fin_cases a
    · rfl
    · exact absurd (IsUnit.of_mul_eq_one (a := (1 : ZMod 5)) 1 (by decide)) ha
    · exact absurd (IsUnit.of_mul_eq_one (a := (2 : ZMod 5)) 3 (by decide)) ha
    · exact absurd (IsUnit.of_mul_eq_one (a := (3 : ZMod 5)) 2 (by decide)) ha
    · exact absurd (IsUnit.of_mul_eq_one (a := (4 : ZMod 5)) 4 (by decide)) ha

@[simp] lemma chi_apply (a : ZMod 5) : chi a = chiFun a := rfl

lemma chi_two : chi 2 = I := rfl

lemma chi_odd : chi.Odd := by
  show chi (-1) = -1
  rfl

lemma chi_ne_one : chi ≠ 1 := by
  intro h
  have := congrArg (fun χ : DirichletCharacter ℂ 5 => χ 2) h
  simp only [chi_apply, MulChar.one_apply (IsUnit.of_mul_eq_one (a := (2 : ZMod 5)) 3 (by decide))] at this
  have h2 : chiFun 2 = I := rfl
  rw [h2] at this
  exact absurd this (by simp [Complex.ext_iff])

lemma chi_isPrimitive : chi.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hd := chi.conductor_dvd_level
  have h1 : chi.conductor ≠ 1 := fun h => chi_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h)
  have hp : Nat.Prime 5 := by norm_num
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · exact absurd h h1
  · exact h

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The Gauss sum of `chi`. -/
abbrev tau : ℂ := gaussSum chi (ZMod.stdAddChar (N := 5))

lemma chi_inv_neg_one : chi⁻¹ (-1 : ZMod 5) = -1 := by
  rw [MulChar.inv_apply']
  rw [inv_neg, inv_one]
  rfl

/-- `star τ(χ) = - τ(χ⁻¹)` for the odd character `chi`. -/
lemma star_tau : star tau = - gaussSum chi⁻¹ (ZMod.stdAddChar (N := 5)) := by
  rw [tau, star_gaussSum_eq, AddChar.inv_mulShift]
  have h := gaussSum_mulShift chi⁻¹ (ZMod.stdAddChar (N := 5)) (-1 : (ZMod 5)ˣ)
  simp only [Units.val_neg, Units.val_one, chi_inv_neg_one] at h
  linear_combination -h

lemma tau_mul_star : tau * star tau = 5 := by
  rw [tau, star_gaussSum_eq]
  have := gaussSum_mul_gaussSum_eq_card (R := ZMod 5) chi_ne_one
    (ψ := ZMod.stdAddChar (N := 5)) (ZMod.isPrimitive_stdAddChar 5)
  rw [this]
  simp

lemma normSq_tau : Complex.normSq tau = 5 := by
  have h : tau * (starRingEnd ℂ) tau = 5 := tau_mul_star
  rw [Complex.mul_conj] at h
  exact_mod_cast h

lemma rootNumber_chi : rootNumber chi = tau / I / (5 : ℂ) ^ (1 / 2 : ℂ) := by
  have : ¬ chi.Even := chi_odd.not_even
  simp [rootNumber, this, tau]

lemma rootNumber_chi_inv : rootNumber chi⁻¹ = gaussSum chi⁻¹ (ZMod.stdAddChar (N := 5)) / I / (5 : ℂ) ^ (1 / 2 : ℂ) := by
  have hodd : chi⁻¹.Odd := by
    show chi⁻¹ (-1) = -1
    exact chi_inv_neg_one
  have : ¬ chi⁻¹.Even := hodd.not_even
  simp [rootNumber, this]

lemma five_cpow_half : (5 : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
  simp

lemma rootNumber_chi_inv_eq_conj : rootNumber chi⁻¹ = (starRingEnd ℂ) (rootNumber chi) := by
  rw [rootNumber_chi, rootNumber_chi_inv, five_cpow_half, map_div₀, map_div₀, Complex.conj_ofReal,
    Complex.conj_I]
  have h : (starRingEnd ℂ) tau = - gaussSum chi⁻¹ (ZMod.stdAddChar (N := 5)) := star_tau
  rw [h]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp

lemma normSq_rootNumber_chi : Complex.normSq (rootNumber chi) = 1 := by
  rw [rootNumber_chi, five_cpow_half, map_div₀, map_div₀, normSq_tau, Complex.normSq_I,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The root number `ε(χ)` of `chi`; `|ε| = 1`. -/
abbrev eps : ℂ := rootNumber chi

/-- A square root of `ε(χ)`. -/
def w : ℂ := eps ^ (2⁻¹ : ℂ)

lemma w_sq : w ^ 2 = eps := by
  simp [w]

lemma normSq_w : Complex.normSq w = 1 := by
  have h : Complex.normSq w ^ 2 = 1 := by
    rw [← map_pow, w_sq, normSq_rootNumber_chi]
  have h0 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
  nlinarith [sq_nonneg (Complex.normSq w - 1), sq_nonneg (Complex.normSq w + 1)]

lemma w_mul_conj : w * (starRingEnd ℂ) w = 1 := by
  rw [Complex.mul_conj, normSq_w]; simp

/-- The coefficient of `L(s, χ)`. -/
def c : ℂ := (starRingEnd ℂ) w

lemma c_mul_eps : c * eps = (starRingEnd ℂ) c := by
  rw [c, Complex.conj_conj, ← w_sq]
  linear_combination w * w_mul_conj

lemma conj_c_mul_eps_inv : (starRingEnd ℂ) c * rootNumber chi⁻¹ = c := by
  rw [rootNumber_chi_inv_eq_conj, c, Complex.conj_conj, show rootNumber chi = w ^ 2 from w_sq.symm, map_pow]
  linear_combination (starRingEnd ℂ) w * w_mul_conj

/-- **The Davenport–Heilbronn function** (up to a nonzero real factor):
`f(s) = c L(s, χ) + c̄ L(s, χ̄)`, with `χ` the character mod 5 with `χ(2) = i` and `c = w̄`,
`w² = ε(χ)`. Entire, real on the real axis, satisfies `ξ_f(1 - s) = ξ_f(s)` (`xiDH_one_sub`), and has
no Euler product. -/
def dh (s : ℂ) : ℂ := c * LFunction chi s + (starRingEnd ℂ) c * LFunction chi⁻¹ s

/-- The completed function `ξ_f(s) = 5^{s/2} (c Λ(s, χ) + c̄ Λ(s, χ̄))`. -/
def xiDH (s : ℂ) : ℂ :=
  (5 : ℂ) ^ (s / 2) * (c * completedLFunction chi s + (starRingEnd ℂ) c * completedLFunction chi⁻¹ s)

lemma chi_inv_isPrimitive : chi⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
  exact chi_isPrimitive

/-- **Functional equation** of the Davenport–Heilbronn function. -/
theorem xiDH_one_sub (s : ℂ) : xiDH (1 - s) = xiDH s := by
  have h1 := chi_isPrimitive.completedLFunction_one_sub s
  have h2 := chi_inv_isPrimitive.completedLFunction_one_sub s
  rw [inv_inv] at h2
  have hpow : (5 : ℂ) ^ ((1 - s) / 2) * (5 : ℂ) ^ (s - 1 / 2) = (5 : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (by norm_num)]
    congr 1
    ring
  simp only [xiDH, h1, h2]
  have e1 := c_mul_eps
  have e2 := conj_c_mul_eps_inv
  simp only [Nat.cast_ofNat] at *
  linear_combination
    ((5 : ℂ) ^ ((1 - s) / 2) * (5 : ℂ) ^ (s - 1 / 2)) *
      (completedLFunction chi⁻¹ s * e1 + completedLFunction chi s * e2) +
    ((c * completedLFunction chi s + (starRingEnd ℂ) c * completedLFunction chi⁻¹ s)) * hpow

lemma differentiable_dh : Differentiable ℂ dh := by
  have h1 := differentiable_LFunction chi_ne_one
  have h2 := differentiable_LFunction (χ := chi⁻¹) (inv_ne_one.2 chi_ne_one)
  exact (h1.const_mul _).add (h2.const_mul _)

lemma differentiable_xiDH : Differentiable ℂ xiDH := by
  have h1 := differentiable_completedLFunction chi_ne_one
  have h2 := differentiable_completedLFunction (χ := chi⁻¹) (inv_ne_one.2 chi_ne_one)
  have h5 : Differentiable ℂ fun s : ℂ => (5 : ℂ) ^ (s / 2) := by
    intro s
    exact ((differentiableAt_id.div_const 2).const_cpow (Or.inl (by norm_num)))
  exact h5.mul ((h1.const_mul _).add (h2.const_mul _))

/-! ## Dirichlet series shape -/

/-- The Dirichlet coefficients of `dh`: `a n = c χ(n) + c̄ χ̄(n)`, periodic mod 5. -/
def coeff (n : ℕ) : ℂ := c * chi n + (starRingEnd ℂ) c * chi⁻¹ n

lemma coeff_periodic (n : ℕ) : coeff (n + 5) = coeff n := by
  have h : ((n + 5 : ℕ) : ZMod 5) = (n : ZMod 5) := by
    rw [Nat.cast_add, show ((5 : ℕ) : ZMod 5) = 0 from rfl, add_zero]
  rw [coeff, coeff, h]

/-- For `Re s > 1`, `dh` is the Dirichlet series with the periodic coefficients `coeff`. -/
theorem dh_eq_LSeries {s : ℂ} (hs : 1 < s.re) : dh s = LSeries coeff s := by
  have h1 := DirichletCharacter.LSeriesSummable_of_one_lt_re chi hs
  have h2 := DirichletCharacter.LSeriesSummable_of_one_lt_re chi⁻¹ hs
  have e : coeff = c • (fun n : ℕ => chi n) + (starRingEnd ℂ) c • (fun n : ℕ => chi⁻¹ n) := by
    funext n; simp [coeff]
  rw [dh, LFunction_eq_LSeries chi hs, LFunction_eq_LSeries chi⁻¹ hs, e,
    LSeries_add (h1.smul c) (h2.smul _), LSeries_smul, LSeries_smul]

end LeanClassics.DavenportHeilbronn
