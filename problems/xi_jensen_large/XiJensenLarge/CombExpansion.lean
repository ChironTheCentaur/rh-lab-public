import XiJensenLarge.Asymptotic

/-!
# The combinatorial factor of `γ(n+j)/γ(n)`

`γ(n) = 64·4ⁿ n!/(2n)! μ(2n)`, and `c(m) = 4^m m!/(2m)!` satisfies `c(m+1) = c(m)/(m+1/2)`, so

  `c(n+j)/c(n) = ∏_{i<j} (n+i+1/2)⁻¹`        (`combFactor_add`).

Its logarithm is `−j log n − j²/(2n) + Gc_n(j) + o(δ^d)` for `j ≤ d` (`log_comb_expansion`), with
`δ(n)² = 1/(2n)` (`δX`) and `Gc_n = ∑_{m=2}^{d+1} (−1)^m/(m nᵐ) Q_m`, `Q_m(j) = ∑_{i<j}(i+1/2)^m`
a polynomial of degree `≤ m+1` (Faulhaber, via Mathlib's Bernoulli polynomials). Since
`n^{−m} ≍ δ^{2m}` and `p ≤ m+1 < 2m`, `Gc` is negligible coefficientwise (`isN_Gc`).
-/

open Real Polynomial Finset Filter Asymptotics Topology
open scoped Nat

noncomputable section

namespace XiJensenLarge

/-! ### The scale `δ(n) = (2n)^{−1/2}` -/

/-- `δ(n) = (2 max(n,1))^{−1/2}`. -/
def δX (n : ℕ) : ℝ := (Real.sqrt (2 * max (n : ℝ) 1))⁻¹

lemma δX_pos (n : ℕ) : 0 < δX n := by
  unfold δX
  have : (0 : ℝ) < 2 * max (n : ℝ) 1 := by have := le_max_right (n : ℝ) 1; linarith
  positivity

lemma δX_sq {n : ℕ} (hn : 1 ≤ n) : δX n ^ 2 = 1 / (2 * n) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [δX, max_eq_left h1, inv_pow, Real.sq_sqrt (by positivity), one_div]

lemma tendsto_δX : Tendsto δX atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * max (n : ℝ) 1) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_atTop_mono (fun n => le_max_left _ _)
      tendsto_natCast_atTop_atTop)
  have h2 := (Real.tendsto_sqrt_atTop.comp h).inv_tendsto_atTop
  exact h2

/-- `n^{−m} = O(δ^{2m})`. -/
lemma natPow_inv_isBigO (m : ℕ) :
    (fun n : ℕ => ((n : ℝ) ^ m)⁻¹) =O[atTop] (fun n => δX n ^ (2 * m)) := by
  refine IsBigO.of_bound (2 ^ m) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_mul, δX_sq hn, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (by positivity), div_pow, one_pow, mul_pow]
  apply le_of_eq
  field_simp

/-! ### Faulhaber polynomials -/

lemma exists_powSum_poly (a : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ a + 1 ∧ ∀ j : ℕ, P.eval (j : ℝ) = ∑ i ∈ range j, (i : ℝ) ^ a := by
  set B : ℝ[X] := (Polynomial.bernoulli (a + 1)).map (algebraMap ℚ ℝ) with hB
  refine ⟨C (1 / ((a : ℝ) + 1)) * (B - C ((_root_.bernoulli (a + 1) : ℚ) : ℝ)), ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ (by simp)))
    refine natDegree_map_le.trans ?_
    rw [Polynomial.bernoulli_def]
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans (by rw [mem_range] at hi; omega)
  · intro j
    have h := Polynomial.sum_range_pow_eq_bernoulli_sub j a
    have hB' : B.eval (j : ℝ) = (((Polynomial.bernoulli (a + 1)).eval (j : ℚ) : ℚ) : ℝ) := by
      rw [hB, eval_natCast_map]; rfl
    simp only [eval_mul, eval_C, eval_sub, hB']
    have h' : (((a : ℝ) + 1) * ∑ k ∈ range j, (k : ℝ) ^ a) =
        (((Polynomial.bernoulli a.succ).eval (j : ℚ) : ℚ) : ℝ) - ((_root_.bernoulli a.succ : ℚ) : ℝ) := by
      exact_mod_cast h
    rw [← h']
    field_simp

lemma exists_Q (m : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ m + 1 ∧ ∀ j : ℕ, Q.eval (j : ℝ) = ∑ i ∈ range j, ((i : ℝ) + 1 / 2) ^ m := by
  choose P hPdeg hP using exists_powSum_poly
  refine ⟨∑ a ∈ range (m + 1), C ((1 / 2 : ℝ) ^ (m - a) * (m.choose a : ℝ)) * P a, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun a ha =>
      (natDegree_C_mul_le _ _).trans ((hPdeg a).trans (by rw [mem_range] at ha; omega))
  · intro j
    simp only [eval_finsetSum, eval_mul, eval_C, hP, add_pow, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring

/-- `Q_m(j) = ∑_{i<j} (i+1/2)^m`. -/
def Qm (m : ℕ) : ℝ[X] := Classical.choose (exists_Q m)

lemma natDegree_Qm (m : ℕ) : (Qm m).natDegree ≤ m + 1 := (Classical.choose_spec (exists_Q m)).1

lemma eval_Qm (m j : ℕ) : (Qm m).eval (j : ℝ) = ∑ i ∈ range j, ((i : ℝ) + 1 / 2) ^ m :=
  (Classical.choose_spec (exists_Q m)).2 j

lemma coeff_zero_Qm (m : ℕ) : (Qm m).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  have := eval_Qm m 0
  simpa using this

/-! ### The combinatorial polynomial -/

/-- `Gc_n = ∑_{m=2}^{d+2} (−1)^m/(m nᵐ) Q_m` (indexed by `l = m − 2`). -/
def Gc (d n : ℕ) : ℝ[X] :=
  ∑ l ∈ range (d + 1), C ((-1) ^ (l + 2) / (((l + 2 : ℕ) : ℝ) * (n : ℝ) ^ (l + 2))) * Qm (l + 2)

lemma coeff_zero_Gc (d n : ℕ) : (Gc d n).coeff 0 = 0 := by
  simp [Gc, finsetSum_coeff, coeff_C_mul, coeff_zero_Qm]

lemma natDegree_Gc (d n : ℕ) : (Gc d n).natDegree ≤ d + 3 :=
  natDegree_sum_le_of_forall_le _ _ fun l hl =>
    (natDegree_C_mul_le _ _).trans ((natDegree_Qm _).trans (by rw [mem_range] at hl; omega))

lemma isN_Gc (d : ℕ) : IsN δX (Gc d) := by
  intro p
  simp only [Gc, finsetSum_coeff, coeff_C_mul]
  refine IsLittleO.fun_sum fun l _ => ?_
  set m := l + 2 with hmdef
  have hm : 2 ≤ m := by omega
  by_cases hp : p ≤ m + 1
  · -- `(−1)^m/(m nᵐ) = O(δ^{2m})` and `δ^{2m} = o(δ^p)` as `p < 2m`
    have h1 : (fun n : ℕ => (-1 : ℝ) ^ m / (m * (n : ℝ) ^ m)) =O[atTop] (fun n => δX n ^ (2 * m)) := by
      refine IsBigO.trans ?_ (natPow_inv_isBigO m)
      refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_inv, one_mul, one_div,
        mul_inv]
      have hmn : ‖(m : ℝ)‖⁻¹ ≤ 1 := by rw [Real.norm_natCast]; exact inv_le_one_of_one_le₀ hm1
      exact mul_le_of_le_one_left (by positivity) hmn
    have h2 := h1.trans_isLittleO (pow_isLittleO_pow tendsto_δX (by omega : p < 2 * m))
    exact h2.mul_isBigO (isBigO_const_const _ one_ne_zero _) |>.congr_right (fun n => by ring)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_Qm m).trans_lt (by omega))]
    simp only [mul_zero]
    exact isLittleO_zero _ _

/-! ### The product formula -/

/-- `c(m) = 4^m m!/(2m)!`. -/
def combFactor (m : ℕ) : ℝ := 4 ^ m * m ! / (2 * m) !

lemma combFactor_pos (m : ℕ) : 0 < combFactor m := by
  unfold combFactor; positivity

lemma combFactor_succ (m : ℕ) : combFactor (m + 1) = combFactor m / ((m : ℝ) + 1 / 2) := by
  unfold combFactor
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  have : (0 : ℝ) < (2 * m) ! := by exact_mod_cast Nat.factorial_pos _
  have : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos _
  field_simp
  ring

lemma combFactor_add (n j : ℕ) :
    combFactor (n + j) / combFactor n = (∏ i ∈ range j, ((n : ℝ) + i + 1 / 2))⁻¹ := by
  induction j with
  | zero => simp [(combFactor_pos n).ne']
  | succ j ih =>
    rw [← add_assoc, combFactor_succ, prod_range_succ, mul_inv, ← ih]
    push_cast
    ring

/-! ### The expansion -/

lemma sum_range_half (j : ℕ) : ∑ i ∈ range j, ((i : ℝ) + 1 / 2) = (j : ℝ) ^ 2 / 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `log ∏_{i<j}(n+i+1/2)⁻¹ = −j log n − δ² j² + Gc_n(j) + o(δ^d)` for `j ≤ d`. -/
theorem log_comb_expansion (d : ℕ) {j : ℕ} (hj : j ≤ d) :
    (fun n : ℕ => Real.log (combFactor (n + j) / combFactor n) -
      (-(j : ℝ) * Real.log n - δX n ^ 2 * (j : ℝ) ^ 2 + (Gc d n).eval (j : ℝ))) =o[atTop]
        (fun n => δX n ^ d) := by
  -- remainder of the logarithm series, termwise
  set x : ℕ → ℕ → ℝ := fun n i => ((i : ℝ) + 1 / 2) / n with hx
  set r : ℕ → ℕ → ℝ := fun n i => (∑ l ∈ range (d + 2), (-x n i) ^ (l + 1) / (l + 1)) +
    Real.log (1 + x n i) with hr
  have key : ∀ᶠ n : ℕ in atTop, Real.log (combFactor (n + j) / combFactor n) -
      (-(j : ℝ) * Real.log n - δX n ^ 2 * (j : ℝ) ^ 2 + (Gc d n).eval (j : ℝ)) =
        -∑ i ∈ range j, r n i := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    rw [combFactor_add, Real.log_inv, Real.log_prod (fun i _ => by positivity)]
    have hlog : ∀ i ∈ range j, Real.log ((n : ℝ) + i + 1 / 2) = Real.log n + Real.log (1 + x n i) :=
      fun i _ => by
        rw [← Real.log_mul hn0.ne' (by simp only [hx]; positivity)]
        congr 1; simp only [hx]; field_simp; ring
    rw [sum_congr rfl hlog, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, δX_sq hn]
    -- the series part
    have hser : ∀ i ∈ range j, Real.log (1 + x n i) =
        r n i - ∑ l ∈ range (d + 2), (-x n i) ^ (l + 1) / (l + 1) := fun i _ => by
      simp only [hr]; ring
    rw [sum_congr rfl hser, sum_sub_distrib]
    -- `∑_i ∑_l (−x_i)^{l+1}/(l+1) = −j²/(2n) − Gc_n(j)`
    have hGc : ∑ i ∈ range j, ∑ l ∈ range (d + 2), (-x n i) ^ (l + 1) / (l + 1) =
        -((j : ℝ) ^ 2 / (2 * n)) + (Gc d n).eval (j : ℝ) := by
      have h0 : ∑ i ∈ range j, (-x n i) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) = -((j : ℝ) ^ 2 / (2 * n)) := by
        simp only [hx, zero_add, pow_one, Nat.cast_zero, div_one, sum_neg_distrib, ← sum_div,
          sum_range_half]
        ring
      rw [sum_comm, sum_range_succ', h0, add_comm]
      congr 1
      simp only [Gc, eval_finsetSum, eval_mul, eval_C, eval_Qm, mul_sum]
      refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
      simp only [hx]
      push_cast
      rw [neg_pow, div_pow, show l + 1 + 1 = l + 2 by ring]
      field_simp
      ring
    rw [hGc]
    ring
  -- each `r n i = O(n^{−(d+3)})`
  have hri : ∀ i ∈ range j, (fun n => r n i) =o[atTop] (fun n => δX n ^ d) := by
    intro i hi
    have hb : (fun n => r n i) =O[atTop] (fun n : ℕ => ((n : ℝ) ^ (d + 3))⁻¹) := by
      refine IsBigO.of_bound (2 * ((i : ℝ) + 1 / 2) ^ (d + 3)) ?_
      filter_upwards [eventually_ge_atTop (2 * i + 2)] with n hn
      have hn1 : ((2 * i + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at hn1
      have hn0 : (0 : ℝ) < n := by linarith
      have hx0 : 0 ≤ x n i := by simp only [hx]; positivity
      have hx1 : x n i ≤ 1 / 2 := by
        simp only [hx]; rw [div_le_iff₀ hn0]; linarith
      have habs : |-x n i| < 1 := by rw [abs_neg, abs_of_nonneg hx0]; linarith
      have h := Real.abs_log_sub_add_sum_range_le habs (d + 2)
      rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hx0] at h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hn0 _))]
      refine h.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have e : x n i ^ (d + 2 + 1) = ((i : ℝ) + 1 / 2) ^ (d + 3) * ((n : ℝ) ^ (d + 3))⁻¹ := by
        simp only [hx]; rw [div_pow]; ring
      rw [e]
      have : 0 ≤ ((i : ℝ) + 1 / 2) ^ (d + 3) * ((n : ℝ) ^ (d + 3))⁻¹ := by positivity
      nlinarith
    exact hb.trans_isLittleO ((natPow_inv_isBigO (d + 3)).trans_isLittleO
      (pow_isLittleO_pow tendsto_δX (by omega)))
  have hsum := (IsLittleO.fun_sum hri).neg_left
  exact hsum.congr' (key.mono fun n hn => hn.symm) (Eventually.of_forall fun _ => rfl)

end XiJensenLarge
