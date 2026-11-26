import LeanClassics.LiSymmetric

/-
Li's derivative formula (X.-J. Li, J. Number Theory 65 (1997) 325–333, the definition of λ_n there):

  λ_n = 1/(n − 1)! · dⁿ/dsⁿ [s^{n−1} log ξ(s)] at s = 1,   n ≥ 1,

with ξ(s) = s(s − 1)/2 · Λ₀(s) + 1/2 (`LeanClassics.Lagarias.ξ`, the Riemann ξ-function), log the
principal branch (ξ(1) = 1/2, so log ξ is holomorphic near 1), and λ_n = `liCoeff n`, the absolutely
convergent sum ∑_ρ m_ρ Re(1 − (1 − 1/ρ)ⁿ) of `LiCriterion.lean`.

Proof. Write n = m + 1 and L = log ξ. Near s = 1, L′ = ξ′/ξ = G − B with
G(s) = ∑_ρ m_ρ (1/(s − ρ) + 1/ρ) and B = 1 + γ/2 − ½ log 4π (Hadamard's partial fractions,
`hasSum_logDeriv_ξ`). On a disc around 1 that keeps a uniform distance from the zeros, the j-th
derivatives (j ≥ 1) of the terms are m_ρ (−1)^j j! (s − ρ)^{−1−j}, bounded by a constant times
m_ρ/(1 + |γ_ρ|²), so G may be differentiated termwise any number of times (`iteratedDerivWithin_tsum`).
Leibniz's rule for s^m · L(s) at s = 1 and the binomial theorem give, with a = 1/(1 − ρ),

  dⁿ/dsⁿ[s^m L](1) / m! = ∑_ρ m_ρ (1 − (1 − a)ⁿ + n/ρ) − n·B.

The sum on the right is real (ρ ↦ ρ̄ preserves the zeros and their multiplicities), its real part splits
into ∑ m_ρ Re(1 − (1 − a)ⁿ), which is λ_n after the change of variables ρ ↦ 1 − ρ̄, and
n ∑ m_ρ Re(1/ρ) = n·B (`hasSum_re_inv_zeros`).
-/

open Complex Filter Topology Metric

noncomputable section

namespace LeanClassics.Li

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.ZeroSum

/-- m_ρ as a complex number. -/
abbrev multC (ρ : StripZero) : ℂ := ((analyticOrderAt riemannZeta ρ.1).toNat : ℂ)

lemma multC_eq (ρ : StripZero) : multC ρ = ((mult ρ : ℝ) : ℂ) := by simp [multC, mult]

/-- The Hadamard term m_ρ (1/(s − ρ) + 1/ρ). -/
def hadamardTerm (ρ : StripZero) (s : ℂ) : ℂ := multC ρ * (1 / (s - ρ.1) + 1 / ρ.1)

/-- Its (j+1)-th derivative, m_ρ (−1)^{j+1} (j+1)! (s − ρ)^{−2−j}. -/
def hadamardTermDeriv (ρ : StripZero) (j : ℕ) (s : ℂ) : ℂ :=
  multC ρ * ((-1) ^ (j + 1) * ((j + 1).factorial : ℂ) * (s - ρ.1) ^ (-1 - ((j + 1 : ℕ) : ℤ)))

/-! ### Derivatives of one term -/

lemma iterate_deriv_const_mul (c : ℂ) (g : ℂ → ℂ) (k : ℕ) :
    deriv^[k] (fun s => c * g s) = fun s => c * deriv^[k] g s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, deriv_const_mul_field', Function.iterate_succ_apply']

lemma iterate_deriv_add_const (g : ℂ → ℂ) (d : ℂ) (k : ℕ) :
    deriv^[k + 1] (fun s => g s + d) = deriv^[k + 1] g := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, deriv_add_const']

lemma iterate_deriv_hadamardTerm (ρ : StripZero) (j : ℕ) : deriv^[j + 1] (hadamardTerm ρ) = hadamardTermDeriv ρ j := by
  have e : hadamardTerm ρ = fun s => multC ρ * ((fun s => (1 * s - ρ.1)⁻¹) s + ρ.1⁻¹) := by
    funext s; simp [hadamardTerm, one_div]
  rw [e, iterate_deriv_const_mul, iterate_deriv_add_const, iter_deriv_inv_linear_sub]
  funext s
  simp [hadamardTermDeriv]

/-! ### A disc around 1 at uniform distance from the zeros -/

lemma xi_one_ne : xi 1 ≠ 0 := by rw [xi_one]; norm_num

lemma exists_disc : ∃ c : ℝ, 0 < c ∧ ∀ ρ : StripZero, ∀ s ∈ ball (1 : ℂ) (Real.sqrt c / 2),
    Real.sqrt c / 2 ≤ ‖s - ρ.1‖ ∧
      c * (1 + Complex.normSq (gammaOf ρ.1)) / 4 ≤ ‖s - ρ.1‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := exists_normSq_sub_ge xi_one_ne
  refine ⟨c, hc, fun ρ s hs => ?_⟩
  have hA := h ρ.1 ρ.2
  rw [Complex.normSq_eq_norm_sq (1 - ρ.1)] at hA
  set N : ℝ := 1 + Complex.normSq (gammaOf ρ.1) with hN
  have hN1 : 1 ≤ N := by have := Complex.normSq_nonneg (gammaOf ρ.1); linarith
  have hsq : Real.sqrt (c * N) ≤ ‖1 - ρ.1‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, hA⟩
  have hcN : Real.sqrt c ≤ Real.sqrt (c * N) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hc.le hN1)
  have hs' : ‖s - 1‖ < Real.sqrt c / 2 := by rw [← dist_eq_norm]; exact hs
  have htri : ‖1 - ρ.1‖ - ‖s - 1‖ ≤ ‖s - ρ.1‖ := by
    have := norm_sub_norm_le (1 - ρ.1) (1 - s)
    rw [show 1 - ρ.1 - (1 - s) = s - ρ.1 by ring, norm_sub_rev 1 s] at this
    exact this
  have hhalf : Real.sqrt (c * N) / 2 ≤ ‖s - ρ.1‖ := by linarith
  refine ⟨by linarith, ?_⟩
  have h2 : (Real.sqrt (c * N) / 2) ^ 2 ≤ ‖s - ρ.1‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hhalf 2
  rw [div_pow, Real.sq_sqrt (by positivity)] at h2
  linarith

/-- The summable majorant m_ρ/(1 + |γ_ρ|²). -/
lemma summable_majorant :
    Summable (fun ρ : StripZero => mult ρ / (1 + Complex.normSq (gammaOf ρ.1))) := by
  have := Zeta23.WeilEF.zero_sum_inv_sq zetaSeam
  exact this

lemma norm_hadamardTermDeriv_le {c : ℝ} (hc : 0 < c) (ρ : StripZero) (j : ℕ) {s : ℂ}
    (h1 : Real.sqrt c / 2 ≤ ‖s - ρ.1‖)
    (h2 : c * (1 + Complex.normSq (gammaOf ρ.1)) / 4 ≤ ‖s - ρ.1‖ ^ 2) :
    ‖hadamardTermDeriv ρ j s‖ ≤ ((j + 1).factorial * (4 / (c * (Real.sqrt c / 2) ^ j))) *
      (mult ρ / (1 + Complex.normSq (gammaOf ρ.1))) := by
  set N : ℝ := 1 + Complex.normSq (gammaOf ρ.1) with hN
  have hN0 : 0 < N := by have := Complex.normSq_nonneg (gammaOf ρ.1); linarith
  set x : ℝ := ‖s - ρ.1‖ with hx
  have hr : 0 < Real.sqrt c / 2 := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le hr h1
  have hpow : (-1 - ((j + 1 : ℕ) : ℤ)) = -((j + 2 : ℕ) : ℤ) := by push_cast; ring
  have hm := mult_nonneg ρ
  have hnorm : ‖hadamardTermDeriv ρ j s‖ = mult ρ * ((j + 1).factorial * (x ^ (j + 2))⁻¹) := by
    simp only [hadamardTermDeriv, multC, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
      hpow, zpow_neg, zpow_natCast, norm_inv]
    simp [mult, hx]
  rw [hnorm]
  have hlow : c * N / 4 * (Real.sqrt c / 2) ^ j ≤ x ^ (j + 2) := by
    rw [pow_add, mul_comm (x ^ j)]
    exact mul_le_mul h2 (pow_le_pow_left₀ hr.le h1 j) (by positivity) (by positivity)
  have hpos : 0 < c * N / 4 * (Real.sqrt c / 2) ^ j := by positivity
  have hinv : (x ^ (j + 2))⁻¹ ≤ (c * N / 4 * (Real.sqrt c / 2) ^ j)⁻¹ := inv_anti₀ hpos hlow
  calc mult ρ * ((j + 1).factorial * (x ^ (j + 2))⁻¹)
      ≤ mult ρ * ((j + 1).factorial * (c * N / 4 * (Real.sqrt c / 2) ^ j)⁻¹) := by gcongr
    _ = ((j + 1).factorial * (4 / (c * (Real.sqrt c / 2) ^ j))) * (mult ρ / N) := by
        field_simp

/-! ### Termwise differentiation of G -/

/-- G(s) = ∑_ρ m_ρ (1/(s − ρ) + 1/ρ). -/
def hadamardSum (s : ℂ) : ℂ := ∑' ρ : StripZero, hadamardTerm ρ s

lemma iteratedDeriv_hadamardSum (j : ℕ) :
    iteratedDeriv (j + 1) hadamardSum 1 = ∑' ρ : StripZero, hadamardTermDeriv ρ j 1 := by
  obtain ⟨c, hc, hdisc⟩ := exists_disc
  set B : Set ℂ := ball (1 : ℂ) (Real.sqrt c / 2) with hB
  have hBo : IsOpen B := isOpen_ball
  have h1B : (1 : ℂ) ∈ B := mem_ball_self (by positivity)
  have hne : ∀ ρ : StripZero, ∀ s ∈ B, s - ρ.1 ≠ 0 := by
    intro ρ s hs
    have := (hdisc ρ s hs).1
    have hr : 0 < Real.sqrt c / 2 := by positivity
    exact norm_pos_iff.1 (lt_of_lt_of_le hr this)
  -- on B, the iterated derivatives of a term are the closed forms
  have heq : ∀ ρ : StripZero, ∀ k : ℕ, Set.EqOn (iteratedDerivWithin (k + 1) (hadamardTerm ρ) B) (hadamardTermDeriv ρ k) B := by
    intro ρ k s hs
    rw [iteratedDerivWithin_of_isOpen_eq_iterate hBo hs, iterate_deriv_hadamardTerm]
  have hdiff_hd : ∀ ρ : StripZero, ∀ k : ℕ, ∀ s ∈ B, DifferentiableAt ℂ (hadamardTermDeriv ρ k) s := by
    intro ρ k s hs
    unfold hadamardTermDeriv
    have := hne ρ s hs
    fun_prop (disch := exact Or.inl this)
  have hsum : ∀ t ∈ B, Summable (fun ρ : StripZero => hadamardTerm ρ t) := by
    intro t ht
    have hxi : Lagarias.ξ t ≠ 0 := by
      intro h0
      have hmem : t ∈ zetaZeroConfig.carrier := by
        have := (xi_ne_zero_iff_not_mem t).not
        push Not at this
        exact this.1 h0
      exact hne ⟨t, hmem⟩ t ht (sub_self t)
    exact (hasSum_logDeriv_ξ hxi).summable
  have h := iteratedDerivWithin_tsum (j + 1) hBo h1B hsum
    (fun k hk1 _ => by
      obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      refine SummableLocallyUniformlyOn_congr (f := fun ρ => hadamardTermDeriv ρ k) ?_ ?_
      · intro ρ s hs; exact (heq ρ k hs).symm
      · refine SummableLocallyUniformlyOn_of_locally_bounded hBo fun K hK _ => ?_
        refine ⟨_, summable_majorant.mul_left
          ((k + 1).factorial * (4 / (c * (Real.sqrt c / 2) ^ k))), fun ρ s hs => ?_⟩
        exact norm_hadamardTermDeriv_le hc ρ k (hdisc ρ s (hK hs)).1 (hdisc ρ s (hK hs)).2)
    (fun ρ k r _ hr => by
      rcases k with _ | k
      · rw [iteratedDerivWithin_zero]
        unfold hadamardTerm
        have := hne ρ r hr
        fun_prop (disch := exact this)
      · refine (hdiff_hd ρ k r hr).congr_of_eventuallyEq ?_
        filter_upwards [hBo.mem_nhds hr] with s hs
        exact heq ρ k hs)
  rw [iteratedDerivWithin_of_isOpen hBo h1B] at h
  rw [show hadamardSum = fun z => ∑' ρ : StripZero, hadamardTerm ρ z from rfl, h]
  exact tsum_congr fun ρ => heq ρ j h1B

/-! ### log ξ near 1 -/

lemma differentiable_ξ : Differentiable ℂ Lagarias.ξ := by
  unfold Lagarias.ξ
  have := differentiable_completedZeta₀
  fun_prop

lemma ξ_one : Lagarias.ξ 1 = 1 / 2 := by simp [Lagarias.ξ]

lemma ξ_one_mem : Lagarias.ξ 1 ∈ slitPlane := by
  rw [ξ_one, Complex.mem_slitPlane_iff]; left; norm_num

/-- L(s) = log ξ(s) (principal branch). -/
def logXi (s : ℂ) : ℂ := Complex.log (Lagarias.ξ s)

lemma analyticAt_logXi : AnalyticAt ℂ logXi 1 :=
  (differentiable_ξ.analyticAt 1).clog ξ_one_mem

/-- Near 1, (log ξ)′ = ξ′/ξ = G − B. -/
lemma deriv_logXi_eventually : deriv logXi =ᶠ[𝓝 1] fun s => hadamardSum s - (dav : ℂ) := by
  have hopen : IsOpen {s : ℂ | Lagarias.ξ s ∈ slitPlane} :=
    isOpen_slitPlane.preimage differentiable_ξ.continuous
  filter_upwards [hopen.mem_nhds ξ_one_mem] with s hs
  have hder := (differentiable_ξ s).hasDerivAt.clog hs
  have hne : Lagarias.ξ s ≠ 0 := slitPlane_ne_zero hs
  have hG : hadamardSum s = logDeriv Lagarias.ξ s + (dav : ℂ) := (hasSum_logDeriv_ξ hne).tsum_eq
  rw [show logXi = fun s => Complex.log (Lagarias.ξ s) from rfl, hder.deriv, hG, logDeriv_apply]
  ring

/-- The derivatives of log ξ at 1: (log ξ)^{(j+1)}(1). -/
def logXiDeriv (j : ℕ) : ℂ := iteratedDeriv (j + 1) logXi 1

lemma logXiDeriv_zero : logXiDeriv 0 = hadamardSum 1 - (dav : ℂ) := by
  rw [logXiDeriv, iteratedDeriv_succ', deriv_logXi_eventually.iteratedDeriv_eq, iteratedDeriv_zero]

lemma logXiDeriv_succ (i : ℕ) : logXiDeriv (i + 1) = ∑' ρ : StripZero, hadamardTermDeriv ρ i 1 := by
  rw [logXiDeriv, iteratedDeriv_succ', deriv_logXi_eventually.iteratedDeriv_eq, iteratedDeriv_succ',
    ← iteratedDeriv_hadamardSum, iteratedDeriv_succ']
  congr 1
  funext x
  exact deriv_sub_const _

/-! ### The per-zero algebra -/

/-- (−1)^j j! a^{j+1}, plus b when j = 0. -/
def binomTerm (a b : ℂ) (j : ℕ) : ℂ := (-1) ^ j * (j.factorial : ℂ) * a ^ (j + 1) + if j = 0 then b else 0

lemma sum_binom (a : ℂ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℂ) * ((-1) ^ (m - i) * a ^ (m - i + 1))
      = 1 - (1 - a) ^ (m + 1) := by
  have h := add_pow (1 : ℂ) (-a) (m + 1)
  rw [Finset.sum_range_succ] at h
  simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at h
  rw [show (1 : ℂ) - a = 1 + -a by ring, h]
  have : ∀ i ∈ Finset.range (m + 1), (-a) ^ (m + 1 - i) * ((m + 1).choose i : ℂ)
      = -(((m + 1).choose i : ℂ) * ((-1) ^ (m - i) * a ^ (m - i + 1))) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show m + 1 - i = m - i + 1 by omega, neg_pow, pow_succ]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  ring

lemma sum_binomTerm (a b : ℂ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) * binomTerm a b (m - i)
      = (m.factorial : ℂ) * (1 - (1 - a) ^ (m + 1) + (m + 1) * b) := by
  simp only [binomTerm, mul_add, Finset.sum_add_distrib]
  have h1 : ∀ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) *
      ((-1) ^ (m - i) * ((m - i).factorial : ℂ) * a ^ (m - i + 1))
      = (m.factorial : ℂ) * (((m + 1).choose i : ℂ) * ((-1) ^ (m - i) * a ^ (m - i + 1))) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hfac : ((m - i).factorial : ℂ) * (m.descFactorial i : ℂ) = (m.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hi'
    rw [← hfac]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_binom]
  have h2 : ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) *
      (if m - i = 0 then b else 0) = ((m + 1).choose m : ℂ) * (m.descFactorial m : ℂ) * b := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi him
      have : m - i ≠ 0 := by
        have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi); omega
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) h
  rw [h2, Nat.choose_succ_self_right, Nat.descFactorial_self]
  push_cast
  ring

/-! ### Summability of the derivative series at 1 -/

lemma summable_hadamardTerm_one : Summable (fun ρ : StripZero => hadamardTerm ρ 1) := by
  have hne : Lagarias.ξ 1 ≠ 0 := by rw [ξ_one]; norm_num
  exact (hasSum_logDeriv_ξ hne).summable

lemma summable_hadamardTermDeriv_one (j : ℕ) : Summable (fun ρ : StripZero => hadamardTermDeriv ρ j 1) := by
  obtain ⟨c, hc, hdisc⟩ := exists_disc
  have h1 : (1 : ℂ) ∈ ball (1 : ℂ) (Real.sqrt c / 2) := mem_ball_self (by positivity)
  refine Summable.of_norm_bounded (summable_majorant.mul_left
    ((j + 1).factorial * (4 / (c * (Real.sqrt c / 2) ^ j)))) fun ρ => ?_
  exact norm_hadamardTermDeriv_le hc ρ j (hdisc ρ 1 h1).1 (hdisc ρ 1 h1).2

/-- The j-th derivative term of G at 1. -/
def hadamardDerivAtOne (ρ : StripZero) (j : ℕ) : ℂ := if j = 0 then hadamardTerm ρ 1 else hadamardTermDeriv ρ (j - 1) 1

lemma summable_hadamardDerivAtOne (j : ℕ) : Summable (fun ρ : StripZero => hadamardDerivAtOne ρ j) := by
  rcases j with _ | j
  · simpa [hadamardDerivAtOne] using summable_hadamardTerm_one
  · simpa [hadamardDerivAtOne] using summable_hadamardTermDeriv_one j

lemma logXiDeriv_eq (j : ℕ) : logXiDeriv j = ∑' ρ : StripZero, hadamardDerivAtOne ρ j - if j = 0 then (dav : ℂ) else 0 := by
  rcases j with _ | j
  · simp [logXiDeriv_zero, hadamardDerivAtOne, hadamardSum]
  · simp [logXiDeriv_succ, hadamardDerivAtOne]

lemma hadamardDerivAtOne_eq (ρ : StripZero) (j : ℕ) : hadamardDerivAtOne ρ j = multC ρ * binomTerm (1 / (1 - ρ.1)) (1 / ρ.1) j := by
  rcases j with _ | j
  · simp [hadamardDerivAtOne, hadamardTerm, binomTerm]
  · simp only [hadamardDerivAtOne, hadamardTermDeriv, binomTerm, Nat.add_one_ne_zero, if_false, add_zero, Nat.add_sub_cancel]
    have hpow : (-1 - ((j + 1 : ℕ) : ℤ)) = -((j + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hpow, zpow_neg, zpow_natCast, one_div, inv_pow]

/-! ### Leibniz -/

/-- The summand of the identity: m_ρ (1 − (1 − 1/(1 − ρ))ⁿ + n/ρ). -/
def liFormulaSummand (n : ℕ) (ρ : StripZero) : ℂ := multC ρ * (1 - (1 - 1 / (1 - ρ.1)) ^ n + n * (1 / ρ.1))

lemma iteratedDeriv_main (m : ℕ) :
    iteratedDeriv (m + 1) (fun s => s ^ m * logXi s) 1
      = ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) * logXiDeriv (m - i) := by
  have hp : ContDiffAt ℂ (m + 1 : ℕ) (fun s : ℂ => s ^ m) 1 := by fun_prop
  have hL : ContDiffAt ℂ (m + 1 : ℕ) logXi 1 := analyticAt_logXi.contDiffAt
  rw [iteratedDeriv_fun_mul hp hL, Finset.sum_range_succ]
  have hlast : (m.descFactorial (m + 1) : ℂ) = 0 := by
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (Nat.lt_succ_self m)]; simp
  simp only [iteratedDeriv_pow, hlast, zero_mul, mul_zero, add_zero, one_pow, mul_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show m + 1 - i = m - i + 1 by omega, logXiDeriv]

lemma summable_liFormulaSummand (m : ℕ) : Summable (liFormulaSummand (m + 1)) := by
  have hs : Summable (fun ρ : StripZero => ∑ i ∈ Finset.range (m + 1),
      ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) * hadamardDerivAtOne ρ (m - i)) :=
    summable_sum fun i _ => (summable_hadamardDerivAtOne (m - i)).mul_left _
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  refine (hs.mul_left (1 / (m.factorial : ℂ))).congr fun ρ => ?_
  simp only [hadamardDerivAtOne_eq]
  rw [show (fun i => ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) * (multC ρ *
      binomTerm (1 / (1 - ρ.1)) (1 / ρ.1) (m - i))) = fun i => multC ρ * (((m + 1).choose i : ℂ) *
      (m.descFactorial i : ℂ) * binomTerm (1 / (1 - ρ.1)) (1 / ρ.1) (m - i)) by funext i; ring]
  rw [← Finset.mul_sum, sum_binomTerm, liFormulaSummand]
  field_simp
  push_cast
  ring

/-- dⁿ/dsⁿ[s^m log ξ(s)] at 1 = m! (∑_ρ m_ρ (1 − (1 − 1/(1 − ρ))ⁿ + n/ρ) − n B), n = m + 1. -/
lemma iteratedDeriv_eq_tsum_liFormulaSummand (m : ℕ) :
    iteratedDeriv (m + 1) (fun s => s ^ m * logXi s) 1
      = (m.factorial : ℂ) * (∑' ρ : StripZero, liFormulaSummand (m + 1) ρ - (m + 1) * (dav : ℂ)) := by
  rw [iteratedDeriv_main]
  simp only [logXiDeriv_eq, mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) *
      ∑' ρ : StripZero, hadamardDerivAtOne ρ (m - i) = (m.factorial : ℂ) * ∑' ρ : StripZero, liFormulaSummand (m + 1) ρ := by
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun i _ => (summable_hadamardDerivAtOne (m - i)).mul_left _]
    refine tsum_congr fun ρ => ?_
    simp only [hadamardDerivAtOne_eq, liFormulaSummand]
    rw [show (fun i => ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) * (multC ρ *
        binomTerm (1 / (1 - ρ.1)) (1 / ρ.1) (m - i))) = fun i => multC ρ * (((m + 1).choose i : ℂ) *
        (m.descFactorial i : ℂ) * binomTerm (1 / (1 - ρ.1)) (1 / ρ.1) (m - i)) by funext i; ring]
    rw [← Finset.mul_sum, sum_binomTerm]
    push_cast
    ring
  have h2 : ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℂ) * (m.descFactorial i : ℂ) *
      (if m - i = 0 then (dav : ℂ) else 0) = (m.factorial : ℂ) * ((m + 1) * (dav : ℂ)) := by
    rw [Finset.sum_eq_single m]
    · simp only [Nat.sub_self, if_true, Nat.choose_succ_self_right, Nat.descFactorial_self]
      push_cast; ring
    · intro i hi him
      have : m - i ≠ 0 := by
        have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi); omega
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) h
  rw [h1, h2]

/-! ### The sum is λ_n + n B -/

/-- The reflection ρ ↦ 1 − ρ̄ of the nontrivial zeros. -/
def reflZ (ρ : StripZero) : StripZero := ⟨1 - (starRingEnd ℂ) ρ.1, Zeta23.zeta_reflect_zero ρ.1 ρ.2⟩

lemma reflZ_reflZ (ρ : StripZero) : reflZ (reflZ ρ) = ρ := Subtype.ext (by simp [reflZ])

lemma mult_reflZ (ρ : StripZero) : mult (reflZ ρ) = mult ρ := by
  have := Zeta23.zeta_mult_reflect ρ.1 ρ.2
  simp only [mult]
  exact_mod_cast this

lemma multC_conjZ (ρ : StripZero) : multC (conjZ ρ) = multC ρ := by
  rw [multC_eq, multC_eq, mult_conjZ]

lemma liFormulaSummand_conjZ (n : ℕ) (ρ : StripZero) : liFormulaSummand n (conjZ ρ) = (starRingEnd ℂ) (liFormulaSummand n ρ) := by
  simp only [liFormulaSummand, multC_conjZ, conjZ_val, map_mul, map_add, map_sub, map_pow, map_div₀, map_one,
    map_natCast]

lemma hasSum_liFormulaSummand_re (n : ℕ) :
    HasSum (fun ρ : StripZero => (liFormulaSummand n ρ).re) (liCoeff n + n * dav) := by
  have h1 : HasSum (fun ρ : StripZero => mult (reflZ ρ) * term n (reflZ ρ).1) (liCoeff n) :=
    (Equiv.hasSum_iff (Function.Involutive.toPerm reflZ reflZ_reflZ)).2 (hasSum_li n)
  have h2 := hasSum_re_inv_zeros.mul_left (n : ℝ)
  refine (h1.add h2).congr_fun fun ρ => ?_
  have hm : ((analyticOrderAt riemannZeta (1 - (starRingEnd ℂ) ρ.1)).toNat : ℝ)
      = ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) := by
    have := Zeta23.zeta_mult_reflect ρ.1 ρ.2
    exact_mod_cast this
  have hc : ((1 - (1 - (starRingEnd ℂ) ρ.1)⁻¹) ^ n).re = ((1 - (1 - ρ.1)⁻¹) ^ n).re := by
    rw [← Complex.conj_re ((1 - (1 - ρ.1)⁻¹) ^ n)]
    simp [map_pow, map_sub, map_inv₀]
  simp only [liFormulaSummand, multC_eq, Complex.re_ofReal_mul, term, reflZ]
  simp [Complex.mul_re, mult]
  rw [hm, hc]
  ring

lemma tsum_liFormulaSummand (n : ℕ) (hs : Summable (liFormulaSummand n)) :
    ∑' ρ : StripZero, liFormulaSummand n ρ = ((liCoeff n + n * dav : ℝ) : ℂ) := by
  set Λ := ∑' ρ : StripZero, liFormulaSummand n ρ with hΛ
  have hX : HasSum (liFormulaSummand n) Λ := hs.hasSum
  have hre : Λ.re = liCoeff n + n * dav := (Complex.hasSum_re hX).unique (hasSum_liFormulaSummand_re n)
  have hconj : HasSum (fun ρ => (starRingEnd ℂ) (liFormulaSummand n ρ)) Λ := by
    have := (Equiv.hasSum_iff (Function.Involutive.toPerm conjZ conjZ_conjZ)).2 hX
    refine this.congr_fun fun ρ => ?_
    change _ = liFormulaSummand n (conjZ ρ)
    exact (liFormulaSummand_conjZ n ρ).symm
  have hc : (starRingEnd ℂ) Λ = Λ := (Complex.hasSum_conj'.2 hX).unique hconj
  have him : Λ.im = 0 := Complex.conj_eq_iff_im.1 hc
  apply Complex.ext
  · rw [hre, Complex.ofReal_re]
  · rw [him, Complex.ofReal_im]

/-! ### Li's formula -/

/-- dⁿ/dsⁿ[s^{n−1} log ξ(s)] at s = 1 equals (n − 1)! λ_n (written with n = m + 1). -/
theorem iteratedDeriv_pow_mul_log_ξ (m : ℕ) :
    iteratedDeriv (m + 1) (fun s => s ^ m * Complex.log (Lagarias.ξ s)) 1
      = (m.factorial : ℂ) * (liCoeff (m + 1) : ℂ) := by
  have := iteratedDeriv_eq_tsum_liFormulaSummand m
  rw [show (fun s => s ^ m * logXi s) = fun s => s ^ m * Complex.log (Lagarias.ξ s) from rfl] at this
  rw [this, tsum_liFormulaSummand _ (summable_liFormulaSummand m)]
  push_cast
  ring

/-- **Li's formula** (Li 1997): for n ≥ 1,
  λ_n = 1/(n − 1)! · dⁿ/dsⁿ [s^{n−1} log ξ(s)] at s = 1,
where λ_n = `liCoeff n` = ∑_ρ m_ρ Re(1 − (1 − 1/ρ)ⁿ) and ξ = `Lagarias.ξ`. -/
theorem liCoeff_eq_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) :
    (liCoeff n : ℂ) = 1 / ((n - 1).factorial : ℂ) *
      iteratedDeriv n (fun s => s ^ (n - 1) * Complex.log (Lagarias.ξ s)) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, iteratedDeriv_pow_mul_log_ξ]
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp

end LeanClassics.Li

namespace LeanClassics.Li

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.ZeroSum

/-- Cross-check at n = 1 by a route that does not use Hadamard's partial fractions: (log ξ)′(1) =
ξ′(1)/ξ(1) = Λ₀(1) (zeta23 `logDeriv_xi_one`), and λ₁ = 1 + γ/2 − ½ log 4π (`liCoeff_one`). -/
theorem li_formula_one_check :
    iteratedDeriv 1 (fun s => s ^ 0 * Complex.log (Lagarias.ξ s)) 1 = (liCoeff 1 : ℂ) := by
  rw [iteratedDeriv_one]
  simp only [pow_zero, one_mul]
  rw [((differentiable_ξ 1).hasDerivAt.clog ξ_one_mem).deriv, liCoeff_one]
  have h := logDeriv_xi_one
  rw [completedRiemannZeta₀_one_eq, logDeriv_apply] at h
  rw [show Lagarias.ξ = xi from rfl, h, dav]

end LeanClassics.Li
