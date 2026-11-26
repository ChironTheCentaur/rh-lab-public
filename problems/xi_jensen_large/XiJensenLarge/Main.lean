import XiJensenLarge.Asymptotic
import JensenPolya.Basic

/-!
# GORZ Theorem 3: renormalised Jensen polynomials tend to Hermite polynomials

Griffin–Ono–Rolen–Zagier (arXiv:1902.07321v2, Theorem 3). Let `α` be a positive sequence, and
suppose there are real sequences `A(n)`, `δ(n)` with `δ(n) → 0`, `δ(n) ≠ 0`, such that for each
`0 ≤ j ≤ d`
`log(α(n+j)/α(n)) = A(n) j − δ(n)² j² + ∑_{i=3}^{d} g_i(n) j^i + o(δ(n)^d)` with `g_i(n) = o(δ(n)^i)`.
Then the renormalised Jensen polynomials
`Ĵ^{d,n}_α(X) = δ(n)^{−d}/α(n) · J^{d,n}_α((δ(n) X − 1)/exp A(n))`
converge (coefficientwise) to the Hermite polynomial `H_d` (`herm d`, GORZ's normalisation
`exp(−t² + X t) = ∑ H_d(X) t^d/d!`), and consequently `J^{d,n}_α` is hyperbolic for all large `n`
(GORZ Corollary 4 / the deduction in the proof of their Theorem 1).

Main results:
* `XiJensenLarge.tendsto_coeff_renormJensen` (general form, `g_i` for `1 ≤ i ≤ d`) and
  `XiJensenLarge.gorz_theorem3` (the `3 ≤ i ≤ d` form of the paper).
* `XiJensenLarge.eventually_isHyperbolic_jensenPoly` and `gorz_eventually_isHyperbolic`.
-/

open Polynomial Finset Filter Topology Asymptotics JensenPolya

namespace XiJensenLarge

/-- The GORZ renormalisation `Ĵ^{d,n}_α(X) = δ^{−d}/α(n) · J^{d,n}_α((δ X − 1)/exp A)`. -/
noncomputable def renormJensen (α A δ : ℕ → ℝ) (d n : ℕ) : ℝ[X] :=
  C (1 / (α n * δ n ^ d)) *
    (jensenPoly α d n).comp (C (δ n / Real.exp (A n)) * X - C (1 / Real.exp (A n)))

/-- The shift ratios `α(n+j) / (α(n) exp(A(n) j))`. -/
noncomputable def ratio (α A : ℕ → ℝ) (n j : ℕ) : ℝ := α (n + j) / (α n * Real.exp (A n * j))

/-- Coefficients of the renormalised Jensen polynomial as finite differences. -/
noncomputable def qcoeff (α A δ : ℕ → ℝ) (d n i : ℕ) : ℝ :=
  (d.choose i : ℝ) * δ n ^ i * fdv (d - i) (ratio α A n) i / δ n ^ d

noncomputable def qpoly (α A δ : ℕ → ℝ) (d n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (d + 1), C (qcoeff α A δ d n i) * X ^ i

theorem eval_jensenPoly (α : ℕ → ℝ) (d n : ℕ) (y : ℝ) :
    (jensenPoly α d n).eval y = ∑ j ∈ range (d + 1), (d.choose j : ℝ) * α (n + j) * y ^ j := by
  simp [jensenPoly, eval_finsetSum]

theorem coeff_qpoly (α A δ : ℕ → ℝ) (d n i : ℕ) :
    (qpoly α A δ d n).coeff i = if i < d + 1 then qcoeff α A δ d n i else 0 := by
  simp only [qpoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp only [mem_range]

theorem natDegree_qpoly (α A δ : ℕ → ℝ) (d n : ℕ) : (qpoly α A δ d n).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by rw [mem_range] at hi; omega)

/-- The renormalised Jensen polynomial in finite-difference form. -/
theorem renormJensen_eq (α A δ : ℕ → ℝ) (d n : ℕ) (hα : α n ≠ 0) (hδ : δ n ≠ 0) :
    renormJensen α A δ d n = qpoly α A δ d n := by
  apply Polynomial.funext
  intro y
  have hE : Real.exp (A n) ≠ 0 := (Real.exp_pos _).ne'
  have hsw := binomial_swap (ratio α A n) d (δ n * y)
  simp only [renormJensen, qpoly, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
    eval_jensenPoly, eval_finsetSum, eval_pow]
  have key : δ n / Real.exp (A n) * y - 1 / Real.exp (A n) = (δ n * y - 1) / Real.exp (A n) := by
    ring
  simp only [key, div_pow]
  have hrhs : ∑ i ∈ range (d + 1), qcoeff α A δ d n i * y ^ i =
      1 / δ n ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℝ) * (δ n * y) ^ i *
        fdv (d - i) (ratio α A n) i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [qcoeff, mul_pow]
    field_simp
  rw [hrhs, ← hsw, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [ratio]
  rw [mul_comm (A n) (j : ℝ), Real.exp_nat_mul]
  field_simp

/-! ### Coefficient limits -/

/-- The perturbation polynomial `∑_{i ∈ s} g_i X^i`. -/
noncomputable def gpoly (g : ℕ → ℕ → ℝ) (s : Finset ℕ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ s, C (g i n) * X ^ i

theorem coeff_gpoly (g : ℕ → ℕ → ℝ) (s : Finset ℕ) (n D : ℕ) :
    (gpoly g s n).coeff D = if D ∈ s then g D n else 0 := by
  simp only [gpoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]

/-- **GORZ Theorem 3 (general form).** Under the expansion hypothesis, the coefficients of the
renormalised Jensen polynomials converge to those of `H_d`. -/
theorem tendsto_coeff_renormJensen {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (d : ℕ) {A δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, δ n ≠ 0) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i ∈ Icc 1 d, (fun n => g i n) =o[atTop] (fun n => δ n ^ i))
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) -
      (A n * j - δ n ^ 2 * j ^ 2 + ∑ i ∈ Icc 1 d, g i n * (j : ℝ) ^ i)) =o[atTop]
        (fun n => δ n ^ d)) (i : ℕ) :
    Tendsto (fun n => (renormJensen α A δ d n).coeff i) atTop (𝓝 ((herm d).coeff i)) := by
  have hG : IsN δ (gpoly g (Icc 1 d)) := by
    intro D
    simp only [coeff_gpoly]
    split_ifs with h
    · exact hg D h
    · exact isLittleO_zero _ _
  have hG0 : ∀ n, (gpoly g (Icc 1 d) n).coeff 0 = 0 := fun n => by
    rw [coeff_gpoly, ite_eq_right (by simp)]
  have hGdeg : ∀ n, (gpoly g (Icc 1 d) n).natDegree ≤ d := fun n =>
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (mem_Icc.1 hi).2
  set e : ℕ → ℕ → ℝ := fun n j => Real.log (α (n + j) / α n) -
    (A n * j - δ n ^ 2 * j ^ 2 + ∑ i ∈ Icc 1 d, g i n * (j : ℝ) ^ i) with he_def
  have hr : ∀ n, ∀ j ≤ d, ratio α A n j =
      Real.exp ((C (-(δ n) ^ 2) * X ^ 2 + gpoly g (Icc 1 d) n).eval (j : ℝ) + e n j) := by
    intro n j _
    have hpos : 0 < α (n + j) / α n := div_pos (hα _) (hα _)
    have : (C (-(δ n) ^ 2) * X ^ 2 + gpoly g (Icc 1 d) n).eval (j : ℝ) + e n j =
        Real.log (α (n + j) / α n) - A n * j := by
      simp only [he_def, gpoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
      ring
    rw [this, Real.exp_sub, Real.exp_log hpos, ratio, div_div]
  have he : ∀ j ≤ d, (fun n => e n j) =o[atTop] (fun n => δ n ^ d) := hexp
  have hq : ∀ n, (renormJensen α A δ d n).coeff i = (qpoly α A δ d n).coeff i := fun n => by
    rw [renormJensen_eq α A δ d n (hα n).ne' (hδ0 n)]
  simp only [hq, coeff_qpoly]
  by_cases hi : i < d + 1
  · simp only [ite_eq_left hi]
    have hlim := tendsto_fdv_div hδ hδ0 d hG hG0 hGdeg hr he (m := d - i) (i := i) (by omega)
    rw [coeff_herm]
    refine (hlim.const_mul (d.choose i : ℝ)).congr fun n => ?_
    simp only [qcoeff]
    have h1 : δ n ^ d = δ n ^ i * δ n ^ (d - i) := by rw [← pow_add]; congr 1; omega
    have h2 : δ n ^ i ≠ 0 := pow_ne_zero _ (hδ0 n)
    have h3 : δ n ^ (d - i) ≠ 0 := pow_ne_zero _ (hδ0 n)
    rw [h1]
    field_simp
  · simp only [ite_eq_right hi]
    rw [coeff_herm_of_lt (by omega)]
    exact tendsto_const_nhds

/-- Coefficientwise convergence to `H_d` (with bounded degree) gives eventual hyperbolicity. -/
theorem eventually_isHyperbolic_of_tendsto {Q : ℕ → ℝ[X]} {d : ℕ}
    (hdeg : ∀ n, (Q n).natDegree ≤ d)
    (hlim : ∀ i ≤ d, Tendsto (fun n => (Q n).coeff i) atTop (𝓝 ((herm d).coeff i))) :
    ∀ᶠ n in atTop, IsHyperbolic (Q n) := by
  obtain ⟨t, ht, hs⟩ := herm_sign_points d
  have hev : ∀ k ∈ range (d + 1), ∀ᶠ n in atTop, 0 < (-1) ^ (d - k) * (Q n).eval (t k) := by
    intro k hk
    have hk' : k ≤ d := by rw [mem_range] at hk; omega
    have hconv : Tendsto (fun n => (Q n).eval (t k)) atTop (𝓝 ((herm d).eval (t k))) := by
      have e1 : ∀ n, (Q n).eval (t k) = ∑ i ∈ range (d + 1), (Q n).coeff i * t k ^ i :=
        fun n => eval_eq_sum_range' (by have := hdeg n; omega) _
      have e2 : (herm d).eval (t k) = ∑ i ∈ range (d + 1), (herm d).coeff i * t k ^ i :=
        eval_eq_sum_range' (by rw [natDegree_herm]; omega) _
      simp only [e1, e2]
      exact tendsto_finsetSum _ fun i hi =>
        (hlim i (by rw [mem_range] at hi; omega)).mul_const _
    exact (hconv.const_mul _).eventually (lt_mem_nhds (hs k hk'))
  filter_upwards [(eventually_all_finset _).2 hev] with n hn
  exact isHyperbolic_of_sign_changes (hdeg n) ht
    (fun k hk => hn k (mem_range.2 (by omega)))

/-- Hyperbolicity of `Ĵ` transfers to `J` (the substitution is real affine). -/
theorem isHyperbolic_jensenPoly_of_renorm {α A δ : ℕ → ℝ} {d n : ℕ} (hδ : δ n ≠ 0)
    (h : IsHyperbolic (renormJensen α A δ d n)) : IsHyperbolic (jensenPoly α d n) := by
  intro z hz
  set E := Real.exp (A n) with hEdef
  have hE : (E : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hδc : (δ n : ℂ) ≠ 0 := by exact_mod_cast hδ
  set w : ℂ := ((E : ℂ) * z + 1) / (δ n : ℂ) with hw
  have hsub : aeval w (C (δ n / E) * X - C (1 / E)) = z := by
    simp only [map_sub, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, hw]
    push_cast
    field_simp
    ring
  have hroot : aeval w (renormJensen α A δ d n) = 0 := by
    rw [renormJensen, map_mul, aeval_comp, hsub, hz, mul_zero]
  have him := h w hroot
  have : w.im = (E / δ n) * z.im := by
    rw [hw, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.one_im]
    ring
  rw [this] at him
  rcases mul_eq_zero.1 him with h1 | h1
  · exact absurd h1 (div_ne_zero (Real.exp_pos _).ne' hδ)
  · exact h1

/-- **GORZ, eventual hyperbolicity (general form).** -/
theorem eventually_isHyperbolic_jensenPoly {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (d : ℕ)
    {A δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, δ n ≠ 0) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i ∈ Icc 1 d, (fun n => g i n) =o[atTop] (fun n => δ n ^ i))
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) -
      (A n * j - δ n ^ 2 * j ^ 2 + ∑ i ∈ Icc 1 d, g i n * (j : ℝ) ^ i)) =o[atTop]
        (fun n => δ n ^ d)) :
    ∀ᶠ n in atTop, IsHyperbolic (jensenPoly α d n) := by
  have hdeg : ∀ n, (renormJensen α A δ d n).natDegree ≤ d := fun n => by
    rw [renormJensen_eq α A δ d n (hα n).ne' (hδ0 n)]; exact natDegree_qpoly _ _ _ _ _
  filter_upwards [eventually_isHyperbolic_of_tendsto hdeg
    (fun i _ => tendsto_coeff_renormJensen hα d hδ hδ0 hg hexp i)] with n hn
  exact isHyperbolic_jensenPoly_of_renorm (hδ0 n) hn

/-! ### The form stated in the paper (`g_i` for `3 ≤ i ≤ d`) -/

theorem sum_Icc_three (g : ℕ → ℕ → ℝ) (d n : ℕ) (x : ℝ) :
    ∑ i ∈ Icc 1 d, (if 3 ≤ i then g i n else 0) * x ^ i = ∑ i ∈ Icc 3 d, g i n * x ^ i := by
  have : Icc 3 d = (Icc 1 d).filter (fun i => 3 ≤ i) := by
    ext i; simp only [mem_Icc, mem_filter]; omega
  rw [this, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **GORZ Theorem 3**, as stated (hypothesis (4) of arXiv:1902.07321v2): if
`log(α(n+j)/α(n)) = A(n) j − δ(n)² j² + o(δ(n)^d)` for `0 ≤ j ≤ d`, then
`δ(n)^{−d}/α(n) · J^{d,n}_α((δ(n) X − 1)/exp A(n)) → H_d(X)` coefficientwise. -/
theorem gorz_theorem3 {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (d : ℕ) {A δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, δ n ≠ 0)
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) - (A n * j - δ n ^ 2 * j ^ 2)) =o[atTop]
        (fun n => δ n ^ d)) (i : ℕ) :
    Tendsto (fun n => (renormJensen α A δ d n).coeff i) atTop (𝓝 ((herm d).coeff i)) := by
  refine tendsto_coeff_renormJensen hα d hδ hδ0 (g := fun _ _ => 0)
    (fun i _ => isLittleO_zero _ _) (fun j hj => ?_) i
  simpa only [zero_mul, sum_const_zero, add_zero] using hexp j hj

/-- **GORZ, Section 5.1**: under the expansion (15) of arXiv:1902.07321v2
(`log(α(n+j)/α(n)) = A(n) j − δ(n)² j² + ∑_{i=3}^{d} g_i(n) j^i + o(δ(n)^d)`, `g_i(n) = o(δ(n)^i)`),
`J^{d,n}_α` is hyperbolic for all large `n`. -/
theorem gorz_eventually_isHyperbolic {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (d : ℕ) {A δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, δ n ≠ 0) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i ∈ Icc 3 d, (fun n => g i n) =o[atTop] (fun n => δ n ^ i))
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) -
      (A n * j - δ n ^ 2 * j ^ 2 + ∑ i ∈ Icc 3 d, g i n * (j : ℝ) ^ i)) =o[atTop]
        (fun n => δ n ^ d)) :
    ∀ᶠ n in atTop, IsHyperbolic (jensenPoly α d n) := by
  refine eventually_isHyperbolic_jensenPoly hα d (A := A) hδ hδ0
    (g := fun i n => if 3 ≤ i then g i n else 0) (fun i hi => ?_) (fun j hj => ?_)
  · by_cases h : 3 ≤ i
    · simp only [ite_eq_left h]; exact hg i (mem_Icc.2 ⟨h, (mem_Icc.1 hi).2⟩)
    · simp only [ite_eq_right h]; exact isLittleO_zero _ _
  · simpa only [sum_Icc_three] using hexp j hj

/-- The expansion (15) of GORZ for a sequence `α` and degree `d`, as a proposition. -/
def HasGORZExpansion (α : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ (A δ : ℕ → ℝ) (g : ℕ → ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧ (∀ n, δ n ≠ 0) ∧
    (∀ i ∈ Icc 3 d, (fun n => g i n) =o[atTop] (fun n => δ n ^ i)) ∧
    ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) -
      (A n * j - δ n ^ 2 * j ^ 2 + ∑ i ∈ Icc 3 d, g i n * (j : ℝ) ^ i)) =o[atTop]
        (fun n => δ n ^ d)

theorem HasGORZExpansion.eventually_isHyperbolic {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) {d : ℕ}
    (h : HasGORZExpansion α d) : ∀ᶠ n in atTop, IsHyperbolic (jensenPoly α d n) := by
  obtain ⟨A, δ, g, hδ, hδ0, hg, hexp⟩ := h
  exact gorz_eventually_isHyperbolic hα d (A := A) hδ hδ0 hg hexp

end XiJensenLarge
