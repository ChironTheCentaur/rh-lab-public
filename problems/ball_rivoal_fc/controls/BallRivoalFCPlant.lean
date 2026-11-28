import BallRivoalFC
/-! PLANTED CONTROL: lines 8, 12, 15, 18, 22, 28 (R1–R2), 48, 54, 58, 62, 68, 72, 77 (R3), 93, 100, 107, 112, 119 (R4), 140, 144, 148, 152 (R5), 168, 172, 176, 180 (R6) 199, 205, 212, 219 (R7a), 231, 236, 241, 247, 252, 256 (R7b) and 260, 264, 268, 272, 277, 283 (R7c) and 287, 291, 294 (R8) must fail to compile; the rest (true restatements) must pass. -/
open BallRivoalFC Finset

-- the conclusion negated
theorem plant1 (h : ∀ m, SprangForms m) :
    { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Finite :=
  RiemannZetaValues.infinite_irrational_at_odd_of_sprangForms h

-- the hypothesis dropped
theorem plant2 : { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite :=
  RiemannZetaValues.infinite_irrational_at_odd_of_sprangForms (fun m => trivial)

-- 8 = 2^3 is a root of the m = 1 elimination polynomial, so this is false
theorem plant3 : (elimPolyR 1).eval 8 ≠ 0 := eval_elimPolyR_two_ne_zero 1

-- the zeta bridge needs k ≥ 2
theorem plant4 : riemannZeta (1 : ℕ) = ((zetaR 1 : ℝ) : ℂ) := riemannZeta_natCast_eq 1 (by norm_num)

-- R2, wrong exponent d_n^{s−i−1} on the worked example (false: true5 below proves its negation)
theorem plant5 : IsZ ((dn 2 : ℚ) ^ (3 - 1 - 1) * exB 1 0) :=
  zudilin_lemma1 (n := 2) (r := 1) ![0, 2] ![2, 1] (by decide) (by decide) exB exB_expansion 1 (by decide) 0 (by simp)

-- R2, wrong exponent d_n^{s−i−1} in general (false: instance above)
theorem plant6 {n r : ℕ} (k s : Fin (r + 1) → ℕ) (hk : ∀ j, k j ≤ n) (hs : ∀ j, 1 ≤ s j)
    (b : ℕ → ℕ → ℚ) (hb : ∀ t, Good n t → pfEval n (∑ j, s j) b t = ∏ j, 1 / (t + k j) ^ (s j)) :
    ∀ i ∈ Icc 1 (∑ j, s j), ∀ k' ∈ range (n + 1), IsZ ((dn n : ℚ) ^ ((∑ j, s j) - i - 1) * b i k') :=
  zudilin_lemma1 k s hk hs b hb

theorem true1 (h : ∀ m, SprangForms m) :
    { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite :=
  RiemannZetaValues.infinite_irrational_at_odd_of_sprangForms h

theorem true2 : (elimPolyR 1).eval 8 = 0 := by
  have h : (8 : ℝ) = 2 ^ 3 := by norm_num
  rw [h]
  exact eval_elimPolyR_of_mem 1 (by decide)

theorem true3 : (elimPolyR 1).eval 2 ≠ 0 := eval_elimPolyR_two_ne_zero 1

theorem true4 : IsZ ((dn 2 : ℚ) ^ (3 - 1) * exB 1 0) :=
  zudilin_lemma1 (n := 2) (r := 1) ![0, 2] ![2, 1] (by decide) (by decide) exB exB_expansion 1 (by decide) 0 (by simp)

theorem true5 : ¬ IsZ ((dn 2 : ℚ) ^ (3 - 1 - 1) * exB 1 0) := exB_wrong_exponent

-- R3, wrong exponent d_n^{s−i−1} on the worked example R_2^{(1)}, s = 3 (false: true6 below)
theorem plant7 : IsZ ((dn 2 : ℚ) ^ (3 - 2 - 1) * exR 2 0) :=
  sprang_lemma13_integral (D := 1) (n := 2) (s := 3) le_rfl (by norm_num) exR_expansion 2 (by decide) 0 (by simp)

-- R3, wrong exponent in general (false: instance above)
theorem plant8 {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) :
    ∀ i ∈ Icc 1 s, ∀ k ∈ range (n + 1), IsZ ((dn n : ℚ) ^ (s - i - 1) * a i k) :=
  sprang_lemma13_integral hD hs ha

-- R3, opposite symmetry sign on the worked example (false: true7 below)
theorem plant9 : exR 1 0 = -((-1) ^ sprangSign 1 2 3 * (-1) ^ 1 * exR 1 (2 - 0)) :=
  sprang_lemma13_symm (D := 1) (n := 2) (s := 3) le_rfl exR_expansion 1 (by decide) 0 (by simp)

-- R3, opposite symmetry sign on the twisted example D = 2 (false: true8 below)
theorem plant10 : exR2 2 0 = -((-1) ^ sprangSign 2 1 6 * (-1) ^ 2 * exR2 2 (1 - 0)) :=
  sprang_lemma13_symm (D := 2) (n := 1) (s := 6) (by norm_num) exR2_expansion 2 (by decide) 0 (by simp)

-- R3, Sprang's printed sign without `s` odd (false at D = 3, n = 2, s = 10)
theorem plant11 {D n s : ℕ} (hD : 1 ≤ D) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) :
    ∀ i ∈ Icc 1 s, ∀ k ∈ range (n + 1), a i k = (-1) ^ (i - 1) * (-1) ^ (n * D) * a i (n - k) :=
  sprang_lemma13_symm_odd hD (by decide) ha

-- R3, level s − 1 instead of s (false: the top coefficients a_{s,k} are not all zero)
theorem plant12 {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) : IsPF n (s - 1) (sprangR D n s) :=
  isPF_sprangR hD hs

-- R3, Lemma 1.2 with n! instead of n!/gcd(Dⁿ, n!) (false at D = 2, n = 2, k = 0, i = 1: 2 ∤ 1·3)
theorem plant13 (D n : ℕ) (k i : ℤ) :
    ((Nat.factorial n : ℕ) : ℤ) ∣ ∏ m ∈ range n, ((D : ℤ) * (k + m) + i) :=
  sprang_lemma12 D n k i

theorem true6 : ¬ IsZ ((dn 2 : ℚ) ^ (3 - 2 - 1) * exR 2 0) := exR_wrong_exponent

theorem true7 : exR 1 0 ≠ -((-1) ^ sprangSign 1 2 3 * (-1) ^ 1 * exR 1 (2 - 0)) := exR_wrong_sign

theorem true8 : exR2 2 0 ≠ -((-1) ^ sprangSign 2 1 6 * (-1) ^ 2 * exR2 2 (1 - 0)) := exR2_wrong_sign

theorem true9 : ¬ (((Nat.factorial 2 : ℕ) : ℤ) ∣ ∏ m ∈ range 2, ((2 : ℤ) * (0 + m) + 1)) := by decide

theorem true10 : IsZ ((dn 2 : ℚ) ^ (3 - 2) * exR 2 0) := exR_integral

-- R4, Lemma 1.4 as printed (l = n > k = 0) on the example (false: true12 below)
theorem plant14 :
    IsZ ((dn 2 : ℚ) ^ 3 * ∑ i ∈ Icc 1 3, exR i 0 / (((2 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) ^ i) :=
  sprang_lemma14 (D := 1) (n := 2) (s := 3) le_rfl (by norm_num) (by norm_num) exR_expansion
    (k := 0) (l := 2) (j := 1) (by norm_num) (by norm_num) le_rfl le_rfl

-- R4, Lemma 1.4 with the printed range l ≤ n in general (false: instance above)
theorem plant15 {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) (hn : 1 ≤ n) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) {k l j : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    (hj : 1 ≤ j) (hjD : j ≤ D) :
    IsZ ((dn n : ℚ) ^ s * ∑ i ∈ Icc 1 s, a i k / ((l : ℚ) + j / D) ^ i) :=
  sprang_lemma14 hD hs hn ha hk hl hj hjD

-- R4, Lemma 1.4 without n ≥ 1 (false at n = 0, D = 3, j = 2: the value is (3/2)^s)
theorem plant16 {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) {k l j : ℕ} (hk : k ≤ n) (hl : l ≤ k)
    (hj : 1 ≤ j) (hjD : j ≤ D) :
    IsZ ((dn n : ℚ) ^ s * ∑ i ∈ Icc 1 s, a i k / ((l : ℚ) + j / D) ^ i) :=
  sprang_lemma14 hD hs (by omega) ha hk hl hj hjD

-- R4, Lemma 1.5 with the sign of a_0 flipped on the example (false: true13 below)
theorem plant17 :
    HasSum (fun m : ℕ => sprangR 1 2 3 ((m : ℝ) + 1 + 1)) (-60 * hurwitzR 3 1 - 1731 / 24) :=
  exR_lemma15

-- R4, Lemma 1.5 without `s` odd (false for s even, n even: then the even a_i survive and the odd ones vanish)
theorem plant18 {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) (hnD : Even (n * D))
    {a : ℕ → ℕ → ℚ} (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun m : ℕ => sprangR D n s ((m : ℝ) + 1 + j / D))
      (∑ i ∈ oddIdx s, (coefSum n a i : ℝ) * hurwitzR i (j / D) + (sprangA0 D n s j a : ℝ)) :=
  sprang_lemma15 hD hs (by decide) hnD ha hj

theorem true11 :
    IsZ ((dn 2 : ℚ) ^ 3 * ∑ i ∈ Icc 1 3, exR i 2 / (((2 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) ^ i) :=
  exR_lemma14

theorem true12 :
    ¬ IsZ ((dn 2 : ℚ) ^ 3 * ∑ i ∈ Icc 1 3, exR i 0 / (((2 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) ^ i) :=
  exR_lemma14_printed_false

theorem true13 :
    ¬ HasSum (fun m : ℕ => sprangR 1 2 3 ((m : ℝ) + 1 + 1)) (-60 * hurwitzR 3 1 - 1731 / 24) :=
  exR_lemma15_wrong_a0

theorem true14 : IsZ ((dn 2 : ℚ) ^ 3 * sprangA0 1 2 3 1 exR) := exR_isZ_sprangA0

theorem true15 : HasSum (fun m : ℕ => sprangR 1 2 3 ((m : ℝ) + 1 + 1)) (-60 * hurwitzR 3 1 + 1731 / 24) :=
  exR_lemma15

-- R5, d_n growth with a constant below e (false: d_n^{1/n} → e; the hypothesis `exp 1 < 2` cannot be proved)
theorem plant19 : ∀ᶠ n : ℕ in Filter.atTop, (dn n : ℝ) ≤ 2 ^ n :=
  eventually_dn_le_pow (lt_trans Real.exp_one_lt_d9 (by norm_num))

-- R5, d_n ≤ e^{(1+ε)n} with ε = 0 (the hypothesis 0 < ε dropped)
theorem plant20 : ∀ᶠ n : ℕ in Filter.atTop, (dn n : ℝ) ≤ Real.exp ((1 + 0) * n) :=
  eventually_dn_le_exp (by norm_num)

-- R5, Hurwitz sum with u^i in place of u^i − 1 on u = 2, i = 3 (false: true18 below)
theorem plant21 : ∑ j ∈ Ico (1 : ℕ) 2, hurwitzR 3 ((j : ℝ) / (2 : ℕ)) = ((2 : ℕ) : ℝ) ^ 3 * zetaR 3 :=
  sum_hurwitzR_Ico (by norm_num) (by norm_num)

-- R5, Hurwitz sum at i = 1 (the hypothesis 2 ≤ i dropped; both sides are then tsums of non-summable series)
theorem plant22 : ∑ j ∈ Icc (1 : ℕ) 2, hurwitzR 1 ((j : ℝ) / (2 : ℕ)) = ((2 : ℕ) : ℝ) ^ 1 * zetaR 1 :=
  sum_hurwitzR_Icc (by norm_num) (by norm_num)

theorem true16 : ∀ᶠ n : ℕ in Filter.atTop, (dn n : ℝ) ≤ 3 ^ n :=
  eventually_dn_le_pow (lt_trans Real.exp_one_lt_d9 (by norm_num))

theorem true17 : ∑ j ∈ Ico (1 : ℕ) 2, hurwitzR 3 ((j : ℝ) / (2 : ℕ)) = (((2 : ℕ) : ℝ) ^ 3 - 1) * zetaR 3 :=
  sum_hurwitzR_Ico (by norm_num) (by norm_num)

theorem true18 : ¬ (∑ j ∈ Ico (1 : ℕ) 2, hurwitzR 3 ((j : ℝ) / (2 : ℕ)) = ((2 : ℕ) : ℝ) ^ 3 * zetaR 3) := by
  rw [true17]
  have hz : 0 < zetaR 3 :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).tsum_pos (fun n => by positivity) 1 (by norm_num)
  intro h
  nlinarith

-- R6, s too small: the rate condition fails at D = 1, s = 30 (it first holds at s = 31, true20)
theorem plant23 : UpperRate 1 30 := by norm_num [UpperRate]

-- R6, the upper bound at s = 4 (D = 1): its rate hypothesis cannot be discharged
theorem plant24 : Filter.Tendsto (fun n => (dn n : ℝ) ^ 4 * sprangRn 1 n 4 1) Filter.atTop (nhds 0) :=
  tendsto_dn_pow_mul_sprangRn le_rfl le_rfl (by norm_num) (by norm_num [UpperRate])

-- R6, wrong rate constant 5ⁿ in n!/∏(n+j) ≤ 3/4ⁿ, at n = 7 (false: true21)
theorem plant25 : ((Nat.factorial 7 : ℕ) : ℝ) / ∏ j ∈ range (7 + 1), ((7 : ℕ) + (j : ℝ)) ≤ 3 / 5 ^ 7 :=
  factorial_div_piN_le (n := 7) (by norm_num)

-- R6, vanishing claimed already at m + 1 = n (D = 1, n = 1, m = 0: R(2) > 0)
theorem plant26 : sprangR 1 1 4 ((0 : ℕ) + 1 + (1 : ℕ) / (1 : ℕ)) = 0 :=
  sprangR_eq_zero_lattice le_rfl le_rfl (by norm_num)

theorem true20 : UpperRate 1 31 := by norm_num [UpperRate]

theorem true21 : ¬ (((Nat.factorial 7 : ℕ) : ℝ) / ∏ j ∈ range (7 + 1), ((7 : ℕ) + (j : ℝ)) ≤ 3 / 5 ^ 7) := by
  simp only [prod_range_succ, prod_range_zero, Nat.factorial]
  norm_num

theorem true22 : Filter.Tendsto (fun n => (dn n : ℝ) ^ 31 * sprangRn 1 n 31 1) Filter.atTop (nhds 0) :=
  tendsto_dn_pow_mul_sprangRn le_rfl le_rfl (by norm_num) true20

theorem true23 : 0 < sprangR 1 1 4 ((0 : ℕ) + 1 + (1 : ℕ) / (1 : ℕ)) := by
  norm_num [sprangR, prod_range_succ]

-- R7a, the ratio limit with a wrong value (2 instead of 1), at D = 2, j = 1
theorem plant27 (p : ℕ → ℝ) (huni : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ≤ p n ∧
      MonotoneOn (sprangR 2 n 7) (Set.Icc (n : ℝ) (p n)) ∧ AntitoneOn (sprangR 2 n 7) (Set.Ici (p n)))
    (hsmall : Filter.Tendsto (fun n => sprangR 2 n 7 (p n) / sprangRn 2 n 7 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => sprangRn 2 n 7 1 / sprangRn 2 n 7 2) Filter.atTop (nhds 2) :=
  tendsto_sprangRn_ratio_of_peak (j := 1) (by norm_num) (by norm_num) le_rfl p huni hsmall

-- R7a, the sandwich with the decreasing-half hypothesis dropped (D = 2, j = 1, n = 1; false at p = 1, where
-- R(1) = 0 but r^(2,1) ≠ r^(2,2))
theorem plant28 {p : ℝ} (hnp : ((1 : ℕ) : ℝ) ≤ p) (hinc : MonotoneOn (sprangR 2 1 7) (Set.Icc ((1 : ℕ) : ℝ) p)) :
    |sprangRn 2 1 7 1 - sprangRn 2 1 7 2| ≤ sprangR 2 1 7 p :=
  abs_sprangRn_sub_le (j := 1) (by norm_num) (by norm_num) le_rfl le_rfl hnp hinc

-- R7a, abstract sandwich with the shift gap too wide (β ≤ α + 2)
theorem plant29 {g : ℝ → ℝ} {p M α β : ℝ} (hM : ∀ t, g t ≤ M) (hinc : MonotoneOn g (Set.Iic p))
    (hdec : AntitoneOn g (Set.Ici p)) (hab : α ≤ β) (hba : β ≤ α + 2)
    (hu : Summable fun k : ℕ => g (k + α)) (hv : Summable fun k : ℕ => g (k + β)) :
    ∑' k : ℕ, g (k + α) ≤ ∑' k : ℕ, g (k + β) + M :=
  tsum_shift_le_add hM hinc hdec hab hba hu hv

-- R7a, abstract sandwich with the error term M dropped
theorem plant30 {g : ℝ → ℝ} {p M α β : ℝ} (hM : ∀ t, g t ≤ M) (hinc : MonotoneOn g (Set.Iic p))
    (hdec : AntitoneOn g (Set.Ici p)) (hab : α ≤ β) (hba : β ≤ α + 1)
    (hu : Summable fun k : ℕ => g (k + α)) (hv : Summable fun k : ℕ => g (k + β)) :
    ∑' k : ℕ, g (k + α) ≤ ∑' k : ℕ, g (k + β) :=
  tsum_shift_le_add hM hinc hdec hab hba hu hv

theorem true24 : 0 < sprangRn 1 1 4 1 := sprangRn_pos le_rfl le_rfl le_rfl

theorem true25 (p : ℕ → ℝ) (huni : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ≤ p n ∧
      MonotoneOn (sprangR 2 n 7) (Set.Icc (n : ℝ) (p n)) ∧ AntitoneOn (sprangR 2 n 7) (Set.Ici (p n)))
    (hsmall : Filter.Tendsto (fun n => sprangR 2 n 7 (p n) / sprangRn 2 n 7 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => sprangRn 2 n 7 1 / sprangRn 2 n 7 2) Filter.atTop (nhds 1) :=
  tendsto_sprangRn_ratio_of_peak (j := 1) (by norm_num) (by norm_num) le_rfl p huni hsmall

-- R7b, sinh-ratio monotonicity with q ≤ p dropped (false at p = 1, q = 2)
theorem plant31 {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) : sh 1 μ₁ * sh 2 μ₂ ≤ sh 1 μ₂ * sh 2 μ₁ :=
  sh_mul_le (by norm_num) (by norm_num) hμ₁ hμ

-- R7b, single sign change run backwards (φ ≤ 0 at the larger point does not pass to the smaller one)
theorem plant32 {t₁ t₂ : ℝ} (ht₁ : ((1 : ℕ) : ℝ) < t₁) (h12 : t₁ ≤ t₂) (hφ : sprangPhi 2 1 7 t₂ ≤ 0) :
    sprangPhi 2 1 7 t₁ ≤ 0 :=
  sprangPhi_nonpos_mono (by norm_num) le_rfl ht₁ h12 hφ

-- R7b, unimodality with 3D+1 ≤ s violated (s = 0)
theorem plant33 : ∃ p : ℝ, ((1 : ℕ) : ℝ) < p ∧ MonotoneOn (sprangR 2 1 0) (Set.Icc ((1 : ℕ) : ℝ) p) ∧
    AntitoneOn (sprangR 2 1 0) (Set.Ici p) := by
  obtain ⟨p, h1, -, -, -, h5, h6⟩ := sprangR_unimodal (D := 2) (n := 1) (s := 0) (by norm_num) le_rfl (by norm_num)
  exact ⟨p, h1, h5, h6⟩

-- R7b, the peak equation with a wrong value (φ(p) = 1 at the chosen peak; review 2026-11-27: the earlier
-- `∃ p > 1, φ p = 1` form was true by the intermediate value theorem)
theorem plant34 : sprangPhi 2 1 7 (sprangPeak 2 1 7) = 1 :=
  (sprangPeak_spec (D := 2) (n := 1) (s := 7) (by norm_num) le_rfl (by norm_num)).2.2.2.1

-- R7b, the M/N comparison reversed
theorem plant35 {μ₁ μ₂ : ℝ} (h₂ : 0 < μ₂) (h : μ₂ ≤ μ₁) :
    sumM 2 1 μ₁ * sumN 2 1 μ₂ ≤ sumM 2 1 μ₂ * sumN 2 1 μ₁ :=
  sumN_mul_sumM_le (by norm_num) le_rfl h₂ h

-- R7b, monotone past the peak
theorem plant36 : MonotoneOn (sprangR 2 1 7) (Set.Icc ((1 : ℕ) : ℝ) (sprangPeak 2 1 7 + 1)) :=
  (sprangPeak_spec (D := 2) (n := 1) (s := 7) (by norm_num) le_rfl (by norm_num)).2.2.2.2.1

-- R7c, the ratio limit with a wrong value (the limit is 1)
theorem plant37 : Filter.Tendsto (fun n => sprangRn 2 n 7 1 / sprangRn 2 n 7 2) Filter.atTop (nhds 2) :=
  tendsto_sprangRn_ratio (D := 2) (s := 7) (j := 1) (by norm_num) (by norm_num) le_rfl

-- R7c, peak-smallness with a wrong limit (it is 0; review 2026-11-27: the earlier s = 0 form was true, R ≡ 0 there)
theorem plant38 : Filter.Tendsto (fun n => sprangR 2 n 7 (sprangPeak 2 n 7) / sprangRn 2 n 7 2) Filter.atTop (nhds 1) :=
  tendsto_sprangPeak_div (D := 2) (s := 7) (by norm_num) (by norm_num)

-- R7c, φ(n + c n) with the sign flipped
theorem plant39 : sprangPhi 2 1 7 ((1 : ℕ) + peakC 2 7 * (1 : ℕ)) < 0 :=
  sprangPhi_pos_lin (D := 2) (s := 7) (by norm_num) le_rfl

-- R7c, the peak lower bound with width 1 (false: the peak is ≈ 1.154; review 2026-11-27: `2c` was still true)
theorem plant40 : ((1 : ℕ) : ℝ) + 1 * (1 : ℕ) ≤ sprangPeak 2 1 7 :=
  sprangPeak_ge (D := 2) (s := 7) (by norm_num) le_rfl (by norm_num)

-- R7c, the φ' bound at t = n + 10⁻⁵ (hypothesis t ≥ n + c n/2 dropped; false: the i = 0 term alone is 1e10 > K ≈ 2.3e8;
-- review 2026-11-27: at t = n Lean's 1/0 = 0 made it true)
theorem plant41 : |sprangDPhi 2 1 7 (1 + 1 / 100000)| ≤ peakK 2 7 / (1 : ℕ) :=
  abs_sprangDPhi_le (by norm_num) le_rfl (by norm_num)

-- R7c, the near-peak bound with e^{+K} instead of e^{−K}
theorem plant42 {M k : ℝ} (hM0 : 0 ≤ M) (hMn : M ^ 2 ≤ (4 : ℕ)) (hMc : M ≤ peakC 2 7 * (4 : ℕ) / 2)
    (hk1 : sprangPeak 2 4 7 - M ≤ k) (hk2 : k ≤ sprangPeak 2 4 7) :
    Real.exp (peakK 2 7) * sprangR 2 4 7 (sprangPeak 2 4 7) ≤ sprangR 2 4 7 k :=
  sprangR_ge_peak (D := 2) (n := 4) (s := 7) (by norm_num) (by norm_num) (by norm_num) hM0 hMn hMc hk1 hk2

-- R8, FC's conclusion negated from the unconditional theorem (false: it is the theorem)
theorem plant43 : { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Finite :=
  RiemannZetaValues.infinite_irrational_at_odd

-- R8, the shift d·l bounded by 2^m instead of 2^{m+1} (false at m = β = 1, l = 3: 3 ≤ 2)
theorem plant44 : 1 ≤ 2 ^ (1 - 1) * 3 ∧ 2 ^ (1 - 1) * 3 ≤ 2 ^ 1 :=
  two_pow_mul_mem (m := 1) (β := 1) (l := 3) le_rfl (by decide)

-- R8, the ratio term count u for u − 1 (false at β = 0: 1 = 2; tests the count sprangForms uses, not its proof)
theorem plant45 : ∑ _l ∈ Ico 1 (2 ^ (0 + 1)), (1 : ℝ) = (2 : ℝ) ^ (0 + 1) := by
  rw [sum_const, Nat.card_Ico]; push_cast; ring

theorem true26 : ∃ p : ℝ, ((1 : ℕ) : ℝ) < p ∧ sprangPhi 2 1 7 p = 0 ∧
    MonotoneOn (sprangR 2 1 7) (Set.Icc ((1 : ℕ) : ℝ) p) ∧ AntitoneOn (sprangR 2 1 7) (Set.Ici p) := by
  obtain ⟨p, h1, -, -, h4, h5, h6⟩ := sprangR_unimodal (D := 2) (n := 1) (s := 7) (by norm_num) le_rfl (by norm_num)
  exact ⟨p, h1, h4, h5, h6⟩

theorem true27 (hsmall : Filter.Tendsto (fun n => sprangR 2 n 7 (sprangPeak 2 n 7) / sprangRn 2 n 7 2)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => sprangRn 2 n 7 1 / sprangRn 2 n 7 2) Filter.atTop (nhds 1) :=
  tendsto_sprangRn_ratio_of_peak_small (j := 1) (by norm_num) (by norm_num) le_rfl hsmall

theorem true28 {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) : sh 2 μ₁ * sh 1 μ₂ ≤ sh 2 μ₂ * sh 1 μ₁ :=
  sh_mul_le (by norm_num) (by norm_num) hμ₁ hμ

theorem true29 : ((1 : ℕ) : ℝ) < sprangPeak 2 1 7 ∧
    (∀ t, ((1 : ℕ) : ℝ) < t → t < sprangPeak 2 1 7 → 0 < sprangPhi 2 1 7 t) ∧
    (∀ t, sprangPeak 2 1 7 < t → sprangPhi 2 1 7 t ≤ 0) ∧ sprangPhi 2 1 7 (sprangPeak 2 1 7) = 0 ∧
    MonotoneOn (sprangR 2 1 7) (Set.Icc ((1 : ℕ) : ℝ) (sprangPeak 2 1 7)) ∧
    AntitoneOn (sprangR 2 1 7) (Set.Ici (sprangPeak 2 1 7)) :=
  sprangPeak_spec (by norm_num) le_rfl (by norm_num)

theorem true30 : Filter.Tendsto (fun n => sprangRn 2 n 7 1 / sprangRn 2 n 7 2) Filter.atTop (nhds 1) :=
  tendsto_sprangRn_ratio (D := 2) (s := 7) (j := 1) (by norm_num) (by norm_num) le_rfl

theorem true31 : Filter.Tendsto (fun n => sprangR 2 n 7 (sprangPeak 2 n 7) / sprangRn 2 n 7 2) Filter.atTop (nhds 0) :=
  tendsto_sprangPeak_div (by norm_num) (by norm_num)

theorem true32 : ((1 : ℕ) : ℝ) + peakC 2 7 * (1 : ℕ) ≤ sprangPeak 2 1 7 :=
  sprangPeak_ge (by norm_num) le_rfl (by norm_num)

theorem true33 {M k : ℝ} (hM0 : 0 ≤ M) (hMn : M ^ 2 ≤ (4 : ℕ)) (hMc : M ≤ peakC 2 7 * (4 : ℕ) / 2)
    (hk1 : sprangPeak 2 4 7 - M ≤ k) (hk2 : k ≤ sprangPeak 2 4 7) :
    Real.exp (-peakK 2 7) * sprangR 2 4 7 (sprangPeak 2 4 7) ≤ sprangR 2 4 7 k :=
  sprangR_ge_peak (by norm_num) (by norm_num) (by norm_num) hM0 hMn hMc hk1 hk2

theorem true34 : { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite :=
  RiemannZetaValues.infinite_irrational_at_odd

theorem true35 : SprangForms 3 := sprangForms 3

theorem true36 : 1 ≤ 2 ^ (1 - 1) * 3 ∧ 2 ^ (1 - 1) * 3 ≤ 2 ^ (1 + 1) :=
  two_pow_mul_mem (m := 1) (β := 1) (l := 3) le_rfl (by decide)

theorem true37 : ∑ _l ∈ Ico 1 (2 ^ (0 + 1)), (1 : ℝ) = (2 : ℝ) ^ (0 + 1) - 1 := by
  rw [sum_const, Nat.card_Ico]; norm_num
