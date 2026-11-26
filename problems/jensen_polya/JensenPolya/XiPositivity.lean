import JensenPolya.XiConverse

/-!
# Pólya's criterion: RH ⇔ every `J^{d,n}_γ` is hyperbolic

`exists_gt_xiGamma_ne_zero` (unconditional): `F = ∑ γ(j) x^j / j!` is not a polynomial, because
`|ξ(2k+2)| ≥ k!/π^{k+1}/8` beats every polynomial bound along the reals.

Under RH every zero `a` of `F` is real and negative (`a = w²` with `w` purely imaginary), so the
partial products are `γ(0) ∏ (1 + b_p X)` with `b_p = −1/a_p > 0`. Their coefficients are positive
up to the number of factors and increase with the index set. `F` has infinitely many zeros
(otherwise `F` would be a polynomial), so `γ(0) γ(m) ≥ m! γ(0)² e_m(b_{s₀}) > 0` for every `m`
(`xiGamma_zero_mul_xiGamma_pos_of_RH`). This removes the zero case of the real-rooted converse:
`isHyperbolic_jensenPoly_xiGamma_of_RH`, and with the forward direction of `JensenPolya.Xi`,
`riemannHypothesis_iff_jensen`.
-/

open Complex Polynomial Filter Topology Complex.Hadamard Set
open scoped Nat

namespace JensenPolya

theorem norm_riemannZeta_nat_ge_one {k : ℕ} (hk : 1 < k) : 1 ≤ ‖riemannZeta k‖ := by
  rw [zeta_nat_eq_tsum_of_gt_one hk]
  have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ k := Real.summable_one_div_nat_pow.mpr hk
  have : (∑' n : ℕ, 1 / (n : ℂ) ^ k) = ((∑' n : ℕ, 1 / (n : ℝ) ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; push_cast; rfl
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ k := by
    have := hs.le_tsum 1 (fun j _ => by positivity)
    simpa using this
  exact h1.trans (le_abs_self _)

theorem norm_Gammaℝ_nat (k : ℕ) :
    ‖Gammaℝ ((2 * k + 2 : ℕ) : ℂ)‖ = k ! / Real.pi ^ (k + 1) := by
  rw [Gammaℝ_def]
  have h : -((2 * k + 2 : ℕ) : ℂ) / 2 = -((k + 1 : ℕ) : ℂ) := by push_cast; ring
  have h2 : ((2 * k + 2 : ℕ) : ℂ) / 2 = (k : ℂ) + 1 := by push_cast; ring
  rw [h, h2, Complex.Gamma_nat_eq_factorial, Complex.cpow_neg, Complex.cpow_natCast, norm_mul,
    norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  simp [div_eq_inv_mul]

theorem norm_xiShift_ge (k : ℕ) :
    (k ! : ℝ) / Real.pi ^ (k + 1) ≤ ‖xiShift ((2 * k + 3 / 2 : ℝ) : ℂ)‖ := by
  set s : ℂ := ((2 * k + 2 : ℕ) : ℂ)
  have hs : 1 / 2 + ((2 * k + 3 / 2 : ℝ) : ℂ) = s := by simp only [s]; push_cast; ring
  have hs0 : s ≠ 0 := by simp only [s]; exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
  have hs1 : s ≠ 1 := by simp only [s]; exact_mod_cast (by omega : 2 * k + 2 ≠ 1)
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp only [s]; norm_num; positivity)
  have hΛ : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hG]
  rw [xiShift, hs, riemannXi_eq_mul_completedRiemannZeta hs0 hs1, hΛ]
  have hz : 1 ≤ ‖riemannZeta s‖ := by
    simp only [s]; exact norm_riemannZeta_nat_ge_one (by omega)
  have hss : 1 ≤ ‖s * (s - 1)‖ := by
    simp only [s]
    have : ((2 * k + 2 : ℕ) : ℂ) * (((2 * k + 2 : ℕ) : ℂ) - 1) = (((2 * k + 2) * (2 * k + 1) : ℕ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hGn := norm_Gammaℝ_nat k
  have hpos : 0 ≤ (k ! : ℝ) / Real.pi ^ (k + 1) := by positivity
  rw [show 8 * (s * (s - 1) * (riemannZeta s * Gammaℝ s) / 2) =
    4 * (s * (s - 1)) * riemannZeta s * Gammaℝ s by ring]
  generalize s * (s - 1) = u at hss ⊢
  generalize riemannZeta s = z at hz ⊢
  rw [norm_mul, norm_mul, norm_mul, hGn, show ‖(4 : ℂ)‖ = 4 by norm_num]
  nlinarith [mul_le_mul hss hz zero_le_one (by positivity)]

theorem two_mul_add_le_two_pow (k : ℕ) : (2 * k + 3 / 2 : ℝ) ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have : (2 : ℝ) ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num)]
    linarith

/-- `F` is not a polynomial: infinitely many `γ(j)` are nonzero. -/
theorem exists_gt_xiGamma_ne_zero (N : ℕ) : ∃ j, N < j ∧ xiGamma j ≠ 0 := by
  by_contra h
  push Not at h
  set M := ∑ j ∈ Finset.range (N + 1), |xiGamma j / j !|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hup : ∀ t : ℝ, 1 ≤ t → ‖egfXi t‖ ≤ M * t ^ N := by
    intro t ht
    rw [egfXi, egf, tsum_eq_sum (s := Finset.range (N + 1)) (fun j hj => by
      simp only [Finset.mem_range, not_lt] at hj
      simp [h j (by omega)])]
    calc ‖∑ j ∈ Finset.range (N + 1), ((xiGamma j / j ! : ℝ) : ℂ) * (t : ℂ) ^ j‖
        ≤ ∑ j ∈ Finset.range (N + 1), ‖((xiGamma j / j ! : ℝ) : ℂ) * (t : ℂ) ^ j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), |xiGamma j / j !| * t ^ N := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < t)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ ht (by simpa [Nat.lt_succ_iff] using hj)) (abs_nonneg _)
      _ = M * t ^ N := (Finset.sum_mul _ _ _).symm
  set A : ℝ := Real.pi * 4 ^ N
  have hA : 0 < A := by positivity
  have hbound : ∀ k : ℕ, (k ! : ℝ) ≤ M * A * A ^ k := by
    intro k
    have h1 := norm_xiShift_ge k
    set z : ℝ := 2 * k + 3 / 2
    have hz0 : (3 / 2 : ℝ) ≤ z := by simp only [z]; linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]
    have hz1 : 1 ≤ z ^ 2 := by nlinarith
    have h2 : ‖xiShift (z : ℂ)‖ ≤ M * (z ^ 2) ^ N := by
      rw [← egf_xiGamma_sq, ← Complex.ofReal_pow]
      exact hup _ hz1
    have hz2 : (z ^ 2) ^ N ≤ (4 ^ N) ^ (k + 1) := by
      calc (z ^ 2) ^ N ≤ (((2 : ℝ) ^ (k + 1)) ^ 2) ^ N := by
            gcongr
            exact two_mul_add_le_two_pow k
        _ = (4 ^ N) ^ (k + 1) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
            ring_nf
    have hpi : 0 < Real.pi ^ (k + 1) := by positivity
    have h3 : (k ! : ℝ) / Real.pi ^ (k + 1) ≤ M * (4 ^ N) ^ (k + 1) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left hz2 hM))
    rw [div_le_iff₀ hpi] at h3
    calc (k ! : ℝ) ≤ M * (4 ^ N) ^ (k + 1) * Real.pi ^ (k + 1) := h3
      _ = M * A * A ^ k := by simp only [A]; ring
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop A
  have hev : ∀ᶠ k in atTop, A ^ k / k ! < 1 / (M * A + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk⟩ := hev.exists
  have hfac : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  rw [div_lt_div_iff₀ hfac (by positivity), one_mul] at hk
  have := hbound k
  have hAk : 0 < A ^ k := pow_pos hA k
  nlinarith

/-! ### Coefficients of `∏ (1 + b X)` with `b > 0` -/

section ProdCoeff

variable {ι : Type*}

theorem coeff_one_add_C_mul_X_mul_zero (b : ℝ) (P : ℝ[X]) :
    ((1 + C b * X) * P).coeff 0 = P.coeff 0 := by
  rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]

theorem coeff_one_add_C_mul_X_mul_succ (b : ℝ) (P : ℝ[X]) (j : ℕ) :
    ((1 + C b * X) * P).coeff (j + 1) = P.coeff (j + 1) + b * P.coeff j := by
  rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem coeff_prod_one_add_nonneg (b : ι → ℝ) (hb : ∀ p, 0 ≤ b p) (s : Finset ι) (j : ℕ) :
    0 ≤ (∏ p ∈ s, (1 + C (b p) * X)).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => rw [Finset.prod_empty, coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    cases j with
    | zero => rw [coeff_one_add_C_mul_X_mul_zero]; exact ih 0
    | succ j =>
      rw [coeff_one_add_C_mul_X_mul_succ]
      exact add_nonneg (ih _) (mul_nonneg (hb a) (ih j))

theorem coeff_prod_one_add_pos (b : ι → ℝ) (hb : ∀ p, 0 < b p) (s : Finset ι) {j : ℕ}
    (hj : j ≤ s.card) : 0 < (∏ p ∈ s, (1 + C (b p) * X)).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.card_empty, Nat.le_zero] at hj
    subst hj
    rw [Finset.prod_empty, coeff_one_zero]; exact one_pos
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha] at hj
    cases j with
    | zero => rw [coeff_one_add_C_mul_X_mul_zero]; exact ih (Nat.zero_le _)
    | succ j =>
      rw [coeff_one_add_C_mul_X_mul_succ]
      exact add_pos_of_nonneg_of_pos (coeff_prod_one_add_nonneg b (fun p => (hb p).le) s _)
        (mul_pos (hb a) (ih (by omega)))

theorem coeff_prod_one_add_eq_zero (b : ι → ℝ) (s : Finset ι) {j : ℕ} (hj : s.card < j) :
    (∏ p ∈ s, (1 + C (b p) * X)).coeff j = 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    rw [Finset.card_empty] at hj
    simp [Nat.pos_iff_ne_zero.mp hj]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha] at hj
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [coeff_one_add_C_mul_X_mul_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

theorem coeff_prod_one_add_zero (b : ι → ℝ) (s : Finset ι) :
    (∏ p ∈ s, (1 + C (b p) * X)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp

theorem coeff_prod_one_add_mono (b : ι → ℝ) (hb : ∀ p, 0 ≤ b p) {s t : Finset ι} (hst : s ⊆ t)
    (j : ℕ) : (∏ p ∈ s, (1 + C (b p) * X)).coeff j ≤ (∏ p ∈ t, (1 + C (b p) * X)).coeff j := by
  classical
  rw [← Finset.prod_sdiff hst, coeff_mul]
  have hmem : ((0, j) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal j := by simp
  have := Finset.single_le_sum (f := fun x : ℕ × ℕ =>
      (∏ p ∈ t \ s, (1 + C (b p) * X)).coeff x.1 * (∏ p ∈ s, (1 + C (b p) * X)).coeff x.2)
    (fun x _ => mul_nonneg (coeff_prod_one_add_nonneg b hb _ _)
      (coeff_prod_one_add_nonneg b hb _ _)) hmem
  simpa [coeff_prod_one_add_zero] using this

end ProdCoeff

/-! ### Under RH, every `γ(m)` is nonzero and has the sign of `γ(0)` -/

theorem egfXi_zero_eq : egfXi 0 = ((xiGamma 0 : ℝ) : ℂ) := by
  rw [egfXi, egf, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

theorem xiGamma_zero_ne_zero : xiGamma 0 ≠ 0 := by
  have := egfXi_zero_ne_zero
  rw [egfXi_zero_eq] at this
  exact_mod_cast this

/-- Under RH every zero `a` of `F` is real and negative. -/
theorem egfXi_zero_re_neg_of_RH (hRH : RiemannHypothesis)
    (p : divisorZeroIndex₀ egfXi (univ : Set ℂ)) : (divisorZeroIndex₀_val p).re < 0 := by
  refine lt_of_le_of_ne ?_ (divisorZeroIndex₀_val_re_ne_zero_of_RH hRH p)
  have ha := egfXi_divisorZeroIndex₀_val p
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (divisorZeroIndex₀_val p) two_pos
  rw [← hw, egfXi, egf_xiGamma_sq, xiShift, mul_eq_zero] at ha
  have hxi := ha.resolve_left (by norm_num)
  obtain ⟨hz, htriv, h1⟩ := riemannZeta_eq_zero_of_riemannXi hxi
  have hre := hRH _ hz htriv h1
  have hw0 : w.re = 0 := by simpa using hre
  rw [← hw, sq, Complex.mul_re, hw0]
  nlinarith [sq_nonneg w.im]

/-- `b_p = −1/a_p > 0`. -/
noncomputable def zeroWeight (p : divisorZeroIndex₀ egfXi (univ : Set ℂ)) : ℝ :=
  -((divisorZeroIndex₀_val p).re)⁻¹

theorem zeroWeight_pos_of_RH (hRH : RiemannHypothesis)
    (p : divisorZeroIndex₀ egfXi (univ : Set ℂ)) : 0 < zeroWeight p :=
  neg_pos.mpr (inv_lt_zero.mpr (egfXi_zero_re_neg_of_RH hRH p))

theorem partialPoly_eq_prod_one_add (s : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ))) :
    partialPoly s = C (xiGamma 0) * ∏ p ∈ s, (1 + C (zeroWeight p) * X) := by
  rw [partialPoly, egfXi_zero_eq, Complex.ofReal_re]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [zeroWeight, C_neg, neg_mul, ← sub_eq_add_neg]

theorem partialSeq_eq (s : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ))) (j : ℕ) :
    partialSeq s j = j ! * xiGamma 0 * (∏ p ∈ s, (1 + C (zeroWeight p) * X)).coeff j := by
  rw [partialSeq, partialPoly_eq_prod_one_add, coeff_C_mul, mul_assoc]

/-- Under RH, `F` has infinitely many zeros. -/
theorem infinite_divisorZeroIndex₀_of_RH (hRH : RiemannHypothesis) :
    Infinite (divisorZeroIndex₀ egfXi (univ : Set ℂ)) := by
  by_contra hinf
  rw [not_infinite_iff_finite] at hinf
  have : Fintype (divisorZeroIndex₀ egfXi (univ : Set ℂ)) := Fintype.ofFinite _
  have hconst : ∀ j, partialSeq Finset.univ j = xiGamma j := by
    intro j
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (tendsto_partialSeq_of_RH hRH j)
    filter_upwards [eventually_ge_atTop Finset.univ] with s hs
    rw [Finset.univ_subset_iff.mp hs]
  obtain ⟨j, hj, hne⟩ := exists_gt_xiGamma_ne_zero (Finset.univ : Finset
    (divisorZeroIndex₀ egfXi (univ : Set ℂ))).card
  apply hne
  rw [← hconst, partialSeq_eq, coeff_prod_one_add_eq_zero _ _ hj, mul_zero]

/-- **Under RH every `γ(m)` has the sign of `γ(0)`**; in particular `γ(m) ≠ 0`. -/
theorem xiGamma_zero_mul_xiGamma_pos_of_RH (hRH : RiemannHypothesis) (m : ℕ) :
    0 < xiGamma 0 * xiGamma m := by
  have := infinite_divisorZeroIndex₀_of_RH hRH
  obtain ⟨s0, hs0⟩ := Infinite.exists_subset_card_eq (divisorZeroIndex₀ egfXi (univ : Set ℂ)) m
  set Q : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ)) → ℝ :=
    fun s => (∏ p ∈ s, (1 + C (zeroWeight p) * X)).coeff m
  have hQ0 : 0 < Q s0 := coeff_prod_one_add_pos _ (zeroWeight_pos_of_RH hRH) s0 hs0.ge
  have hK : 0 < xiGamma 0 ^ 2 := by positivity [xiGamma_zero_ne_zero]
  have hfac : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  set δ := m ! * xiGamma 0 ^ 2 * Q s0
  have hδ : 0 < δ := by positivity
  have hlim := (tendsto_partialSeq_of_RH hRH m).const_mul (xiGamma 0)
  have hev : ∀ᶠ s in atTop, δ ≤ xiGamma 0 * partialSeq s m := by
    filter_upwards [eventually_ge_atTop s0] with s hs
    rw [partialSeq_eq]
    have hmono : Q s0 ≤ Q s :=
      coeff_prod_one_add_mono _ (fun p => (zeroWeight_pos_of_RH hRH p).le) hs m
    calc δ ≤ m ! * xiGamma 0 ^ 2 * Q s := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by simp only [Q]; ring
  exact hδ.trans_le (ge_of_tendsto hlim hev)

theorem xiGamma_ne_zero_of_RH (hRH : RiemannHypothesis) (m : ℕ) : xiGamma m ≠ 0 := by
  intro h
  have := xiGamma_zero_mul_xiGamma_pos_of_RH hRH m
  rw [h, mul_zero] at this
  exact lt_irrefl _ this

/-- **Pólya's criterion, the direction "RH ⇒ Jensen"**: under RH every Jensen polynomial
`J^{d,n}_γ` is hyperbolic. -/
theorem isHyperbolic_jensenPoly_xiGamma_of_RH (hRH : RiemannHypothesis) (d n : ℕ) :
    IsHyperbolic (jensenPoly xiGamma d n) :=
  (realRooted_jensenPoly_xiGamma_of_RH hRH d n).resolve_left
    (jensenPoly_ne_zero (xiGamma_ne_zero_of_RH hRH _))

/-- **Pólya's criterion** (Pólya 1927; GORZ 2019, Theorem 1 context): RH holds if and only if every
Jensen polynomial `J^{d,n}_γ` of the Taylor coefficients of `ξ` is hyperbolic. -/
theorem riemannHypothesis_iff_jensen :
    RiemannHypothesis ↔ ∀ d n, IsHyperbolic (jensenPoly xiGamma d n) :=
  ⟨isHyperbolic_jensenPoly_xiGamma_of_RH, riemannHypothesis_of_jensen_all⟩

end JensenPolya
