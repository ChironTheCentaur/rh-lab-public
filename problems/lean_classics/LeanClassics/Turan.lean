import LeanClassics.Polya

/-!
# `∑_{n ≤ N} λ(n)/n` of one sign for all large `N` implies RH

`riemannHypothesis_of_turan`: if `T(N) = ∑_{n ≤ N} λ(n)/n ≥ 0` for all large `N` (Turán's
conjecture asks this for all `N ≥ 1`), the Riemann hypothesis holds.
`riemannHypothesis_of_turan_eventually_sign`: the same from `ε T(N) ≥ 0` for large `N`, `ε ≠ 0`.

Proof, with Landau's theorem as in `Polya`. `|T(n)| ≤ H_n ≤ 1 + log n ≤ 5 n^{1/4}`. Abel summation
gives, for `Re s > 1`,
  `ζ(2s + 2)/ζ(s + 1) = ∑ λ(n) n^{−s−1} = s ∑ T(n) n^{−s−1} + E(s)`,
with `E(s) = ∑ T(n)(n^{−s} − (n+1)^{−s} − s n^{−s−1})` holomorphic on `Re s > −1/2` and `E(0) = 0`.
With `h = riemannZeta₁ = (s − 1)ζ(s)`,
  `Φ(w) = ((w − 1) L(T, w) + E(w − 1)) h(w) − (w − 1) ζ(2w)`
vanishes on `Re w > 2` and is holomorphic where `L(b, ·)` converges absolutely (`b = ε T` from `N₀`
on) and `Re w > 1/2`. If that abscissa `w_c` exceeded `1/2`, then near `w_c`, `h ≠ 0` (ζ has no
zeros in `(1/2, 1)`, `h(1) = 1`) and `L(b, w) = ε N(w)/((w − 1)h(w))` continues holomorphically:
`N(w) = (w − 1)ζ(2w) − E(w − 1)h(w) − (w − 1)L(P, w)h(w)` vanishes at `w = 1` (`E(0) = 0`), so
`N(w)/(w − 1)` is the holomorphic `dslope N 1`. Landau's theorem
(`LandauNonneg`) forbids this, so `Φ = 0` on `Re w > 1/2`, and at a zero `ρ ≠ 1` of ζ there,
`(ρ − 1)ζ(2ρ) = 0`, impossible as `Re 2ρ > 1`.
-/

open Complex Filter Topology LSeries
open ArithmeticFunction (liouville)

noncomputable section

namespace LeanClassics.Turan

/-- `λ(n)/n` as a complex sequence. -/
def a (n : ℕ) : ℂ := (liouville n : ℂ) / n

/-- `T(n) = ∑_{1 ≤ k ≤ n} λ(k)/k`. -/
def A (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, a k

/-- `T(n)` as a real number. -/
def Ar (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) / k

lemma A_eq (n : ℕ) : A n = (Ar n : ℂ) := by simp [A, Ar, a]

/-- `K = 5`, so that `|T(n)| ≤ K n^{1/4}`. -/
def K : ℝ := 5

lemma K_pos : 0 < K := by unfold K; norm_num

lemma abs_Ar_le (n : ℕ) : |Ar n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Ar]
  unfold Ar K
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ k ∈ Finset.Icc 1 n, |(liouville k : ℝ) / k| ≤ (k : ℝ)⁻¹ := fun k hk => by
    have hk0 : k ≠ 0 := by simp at hk; omega
    rw [abs_div, ArithmeticFunction.liouville_apply hk0, Nat.abs_cast]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow, one_div]
  refine (Finset.sum_le_sum h).trans ?_
  have hH : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ = (harmonic n : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [hH]
  refine (harmonic_le_one_add_log n).trans ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_rpow_div (x := n) (by linarith) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hp : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hn1 (by norm_num)
  linarith

lemma norm_A_le (n : ℕ) : ‖A n‖ ≤ K * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  rw [A_eq, Complex.norm_real, Real.norm_eq_abs]; exact abs_Ar_le n

lemma A_zero : A 0 = 0 := by simp [A]

/-! ### Abel summation -/

/-- `T(n, s) = T(n)(n^{−s} − (n+1)^{−s})`. -/
def T (n : ℕ) (s : ℂ) : ℂ := A n * ((n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s))

lemma abel_T (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, T n s + A N * (N : ℂ) ^ (-s) =
      ∑ k ∈ Finset.Icc 1 N, a k * (k : ℂ) ^ (-s) := by
  induction N with
  | zero => simp [A_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ← ih,
      show A (N + 1) = A N + a (N + 1) from Finset.sum_Icc_succ_top (by omega) _]
    simp only [T]
    push_cast; ring

lemma norm_T_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖T n s‖ ≤ K * ‖s‖ * (n : ℝ) ^ ((1 : ℝ) / 4 - s.re - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [T, A_zero, zero_mul, norm_zero]
    have := K_pos; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h := Polya.cpow_neg_sub_le' hn0 (show (n : ℝ) ≤ n + 1 by linarith) hs0 (by linarith)
  rw [show (n : ℝ) + 1 - n = 1 by ring, mul_one] at h
  rw [T, norm_mul]
  calc ‖A n‖ * ‖(n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)‖
      ≤ (K * (n : ℝ) ^ ((1 : ℝ) / 4)) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
        refine mul_le_mul (norm_A_le n) ?_ (norm_nonneg _) (by have := K_pos; positivity)
        simpa using h
    _ = K * ‖s‖ * (n : ℝ) ^ ((1 : ℝ) / 4 - s.re - 1) := by
        rw [show (1 : ℝ) / 4 - s.re - 1 = 1 / 4 + (-s.re - 1) by ring, Real.rpow_add hn0]; ring

lemma summable_T {s : ℂ} (hs : 1 < s.re) : Summable fun n => T n s :=
  Summable.of_norm_bounded (g := fun n : ℕ => K * ‖s‖ * (n : ℝ) ^ ((1 : ℝ) / 4 - s.re - 1))
    ((Real.summable_nat_rpow.2 (by linarith)).mul_left (K * ‖s‖))
    fun n => norm_T_le n (by linarith)

lemma sum_term_eq (s : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), term a s k = ∑ k ∈ Finset.Icc 1 N, a k * (k : ℂ) ^ (-s) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), term_zero, zero_add]
  refine Finset.sum_congr (by ext k; simp) fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.1 hk).1; omega
  rw [term_of_ne_zero hk0, Complex.cpow_neg, div_eq_mul_inv]

lemma term_a (s : ℂ) (n : ℕ) : term a s n = term (fun n => (liouville n : ℂ)) (s + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [term_of_ne_zero hn, term_of_ne_zero hn, a, Complex.cpow_add _ _ hn', Complex.cpow_one]
  field_simp

lemma LSeries_a {s : ℂ} (hs : 0 < s.re) :
    LSeries a s = riemannZeta (2 * (s + 1)) / riemannZeta (s + 1) := by
  rw [← LiouvilleLSeries.LSeries_liouville (by simp; linarith), LSeries, LSeries]
  congr 1; funext n; exact term_a s n

lemma LSeriesSummable_a {s : ℂ} (hs : 0 < s.re) : LSeriesSummable a s := by
  have h : LSeriesSummable (fun n => (liouville n : ℂ)) (s + 1) :=
    LiouvilleLSeries.lseriesSummable_of_abs_le_one (f := liouville)
      (fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        rw [ArithmeticFunction.liouville_apply hn, abs_pow, abs_neg, abs_one, one_pow])
      (by simp; linarith)
  unfold LSeriesSummable at h ⊢
  exact h.congr fun n => (term_a s n).symm

lemma tsum_T {s : ℂ} (hs : 1 < s.re) : ∑' n, T n s = LSeries a s := by
  have hS : LSeriesSummable a s := LSeriesSummable_a (by linarith)
  have hlim1 : Tendsto (fun N : ℕ => A N * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-(s.re - 1 / 4))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (show 0 < s.re - 1 / 4 by linarith)).comp
        tendsto_natCast_atTop_atTop).const_mul K
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    calc ‖A n‖ * (n : ℝ) ^ (-s.re) ≤ K * (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (norm_A_le n) (by positivity)
      _ = K * (n : ℝ) ^ (-(s.re - 1 / 4)) := by
          rw [show -(s.re - 1 / 4) = 1 / 4 + -s.re by ring, Real.rpow_add hn0]; ring
  have hpart : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, a k * (k : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have := hS.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp only [Function.comp]; exact sum_term_eq s N
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range N, T n s) atTop (𝓝 (LSeries a s)) := by
    have := hpart.sub hlim1
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [← abel_T]; ring
  exact tendsto_nhds_unique (summable_T hs).hasSum.tendsto_sum_nat h2

/-! ### The second-order remainder -/

/-- `|x^{-s} − (x+1)^{-s} − s x^{-s-1}| ≤ |s||s+1| x^{-Re s-2}` for `x > 0`, `Re s > −1`. -/
lemma rem_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s) - s * (x : ℂ) ^ (-s - 1)‖ ≤
      ‖s‖ * ‖s + 1‖ * x ^ (-s.re - 2) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  set C : ℝ := ‖s‖ * ‖s + 1‖ * x ^ (-s.re - 2) with hC
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => (t : ℂ) ^ (-s) + s * (x : ℂ) ^ (-s - 1) * t)
    (f' := fun t : ℝ => -s * (t : ℂ) ^ (-s - 1) + s * (x : ℂ) ^ (-s - 1)) (a := x) (b := x + 1)
    (C := C)
    (fun t ht => by
      have h1 := hasDerivAt_ofReal_cpow_const
        (show (0 : ℝ) < t by linarith [ht.1]).ne' (neg_ne_zero.2 hs0)
      have h2 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (s * (x : ℂ) ^ (-s - 1))
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h2
      exact (h1.add h2).hasDerivWithinAt)
    (fun t ht => ?_) (x + 1) ⟨by linarith, le_rfl⟩
  · have e : (fun t : ℝ => (t : ℂ) ^ (-s) + s * (x : ℂ) ^ (-s - 1) * t) (x + 1) -
        (fun t : ℝ => (t : ℂ) ^ (-s) + s * (x : ℂ) ^ (-s - 1) * t) x =
        -((x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s) - s * (x : ℂ) ^ (-s - 1)) := by
      simp only; push_cast; ring
    rw [e, norm_neg, show x + 1 - x = 1 by ring, mul_one] at key
    exact key
  · have ht0 : 0 < t := by linarith [ht.1]
    have e : -s * (t : ℂ) ^ (-s - 1) + s * (x : ℂ) ^ (-s - 1) =
        s * ((x : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-(s + 1))) := by
      rw [show -(s + 1) = -s - 1 by ring]; ring
    rw [e, norm_mul]
    have h := Polya.cpow_neg_sub_le' hx ht.1 hs1 (by simp; linarith)
    rw [show -(s + 1).re - 1 = -s.re - 2 by simp; ring] at h
    have hd : t - x ≤ 1 := by linarith [ht.2]
    calc ‖s‖ * ‖(x : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2) * (t - x)) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ ‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2) * 1) := by
          gcongr
      _ = C := by rw [hC]; ring

/-- `R(n, s) = T(n)(n^{−s} − (n+1)^{−s} − s n^{−s−1})`. -/
def R (n : ℕ) (s : ℂ) : ℂ := T n s - s * A n * (n : ℂ) ^ (-s - 1)

/-- `E(s) = ∑ R(n, s)`. -/
def E (s : ℂ) : ℂ := ∑' n : ℕ, R n s

lemma R_zero : R 0 = fun _ => 0 := by
  funext s; simp [R, T, A_zero]

lemma R_at_zero (n : ℕ) : R n 0 = 0 := by simp [R, T]

lemma E_zero : E 0 = 0 := by simp [E, R_at_zero]

lemma norm_R_le (n : ℕ) {s : ℂ} (hs : -1 < s.re) :
    ‖R n s‖ ≤ K * (‖s‖ * ‖s + 1‖) * (n : ℝ) ^ ((1 : ℝ) / 4 - s.re - 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [R_zero]; simp only [norm_zero]; have := K_pos; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := rem_le hn0 hs
  have e : R n s = A n * ((n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) -
      s * (n : ℂ) ^ (-s - 1)) := by
    simp only [R, T]; ring
  rw [e, norm_mul]
  calc ‖A n‖ * ‖(n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - s * (n : ℂ) ^ (-s - 1)‖
      ≤ (K * (n : ℝ) ^ ((1 : ℝ) / 4)) * (‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) := by
        refine mul_le_mul (norm_A_le n) ?_ (norm_nonneg _) (by have := K_pos; positivity)
        simpa using h
    _ = K * (‖s‖ * ‖s + 1‖) * (n : ℝ) ^ ((1 : ℝ) / 4 - s.re - 2) := by
        rw [show (1 : ℝ) / 4 - s.re - 2 = 1 / 4 + (-s.re - 2) by ring, Real.rpow_add hn0]; ring

lemma R_bound {σ₀ ρ : ℝ} (hσ₀ : -1 < σ₀) (n : ℕ) {s : ℂ}
    (hs : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ρ}) :
    ‖R n s‖ ≤ K * (ρ * (ρ + 1)) * (n : ℝ) ^ ((1 : ℝ) / 4 - σ₀ - 2) := by
  obtain ⟨hre, hρ⟩ := hs
  refine (norm_R_le n (by linarith)).trans ?_
  have hK := K_pos
  have h1 : ‖s + 1‖ ≤ ρ + 1 := (norm_add_le _ _).trans (by simp; linarith)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (0 : ℝ) ^ ((1 : ℝ) / 4 - σ₀ - 2) = (0 : ℝ) ^ ((1 : ℝ) / 4 - s.re - 2) := by
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp only [Nat.cast_zero, this]
    gcongr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ ((1 : ℝ) / 4 - s.re - 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - σ₀ - 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  gcongr

lemma R_differentiable (n : ℕ) : Differentiable ℂ (R n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [R_zero]; exact differentiable_const _
  intro s
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hT : DifferentiableAt ℂ (T n) s :=
    (((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl h2))).const_mul _
  exact hT.sub ((differentiableAt_id.mul (differentiableAt_const _)).mul
    ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl h1)))

lemma E_differentiableOn : DifferentiableOn ℂ E {s : ℂ | -1 / 2 < s.re} := by
  intro s hs
  have hs' : -1 / 2 < s.re := hs
  set σ₀ : ℝ := (s.re - 1 / 2) / 2
  have hσ₀ : -1 / 2 < σ₀ := by simp only [σ₀]; linarith
  have hV : IsOpen {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsV : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} := ⟨by simp [σ₀]; linarith, by linarith⟩
  have hsum : Summable fun n : ℕ =>
      K * ((‖s‖ + 1) * (‖s‖ + 1 + 1)) * (n : ℝ) ^ ((1 : ℝ) / 4 - σ₀ - 2) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, R n w)
      {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    differentiableOn_tsum_of_summable_norm hsum
      (fun n => (R_differentiable n).differentiableOn) hV
      (fun n z hz => R_bound (by linarith) n hz)
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

lemma LSeriesSummable_A {w : ℂ} (hw : 2 < w.re) : LSeriesSummable A w := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 5 / 4) (by linarith) ⟨K, fun n _ => ?_⟩
  rw [show (5 : ℝ) / 4 - 1 = 1 / 4 by norm_num]
  exact norm_A_le n

lemma term_A (s : ℂ) (n : ℕ) : term A (s + 1) n = A n * (n : ℂ) ^ (-s - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [A_zero]
  rw [term_of_ne_zero hn, show -s - 1 = -(s + 1) by ring, Complex.cpow_neg, div_eq_mul_inv]

lemma E_eq {s : ℂ} (hs : 1 < s.re) : E s = LSeries a s - s * LSeries A (s + 1) := by
  have hL : LSeriesSummable A (s + 1) := LSeriesSummable_A (by simp; linarith)
  have hL' : Summable fun n => s * A n * (n : ℂ) ^ (-s - 1) := by
    refine (Summable.mul_left s hL).congr fun n => ?_
    rw [term_A]; ring
  rw [E, show (fun n => R n s) = fun n => T n s - s * A n * (n : ℂ) ^ (-s - 1) from rfl,
    (summable_T hs).tsum_sub hL', tsum_T hs]
  congr 1
  rw [LSeries, ← tsum_mul_left]
  congr 1; funext n; rw [term_A]; ring

/-! ### The coefficients -/

variable (N₀ : ℕ) (ε : ℝ)

/-- `b(n) = ε T(n)` for `n ≥ N₀`, else 0. -/
def b (n : ℕ) : ℝ := if n < N₀ then 0 else ε * Ar n

/-- The first `N₀` terms of `T`. -/
def P (n : ℕ) : ℂ := if n < N₀ then A n else 0

/-- `b` as a complex sequence. -/
def B (n : ℕ) : ℂ := (b N₀ ε n : ℂ)

lemma A_split (hε : ε ≠ 0) : A = P N₀ + (ε⁻¹ : ℂ) • B N₀ ε := by
  funext n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, P, B, b]
  split_ifs
  · simp
  · have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    rw [A_eq, zero_add, ofReal_mul]; field_simp

lemma LSeriesSummable_P (w : ℂ) : LSeriesSummable (P N₀) w := by
  refine summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [term_of_ne_zero hn0]
  simp [P, not_lt.mpr hn]

lemma abscissa_P : abscissaOfAbsConv (P N₀) = ⊥ := by
  refine le_bot_iff.mp (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y _ => ?_)
  exact LSeriesSummable_P N₀ y

lemma P_differentiable : Differentiable ℂ (LSeries (P N₀)) := fun w =>
  (LSeries_hasDerivAt (by rw [abscissa_P]; exact EReal.bot_lt_coe _)).differentiableAt

lemma LSeriesSummable_B {w : ℂ} (hw : 2 < w.re) : LSeriesSummable (B N₀ ε) w :=
  LSeriesSummable_of_le_const_mul_rpow (x := 5 / 4) (by linarith)
    ⟨|ε| * K, fun n _ => by
      rw [show (5 : ℝ) / 4 - 1 = 1 / 4 by norm_num]
      simp only [B, b, Complex.norm_real, Real.norm_eq_abs]
      split_ifs
      · simp only [abs_zero]; have := K_pos; positivity
      · rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_Ar_le n) (abs_nonneg _)⟩

lemma abscissa_B_le : abscissaOfAbsConv (B N₀ ε) ≤ ((2 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_B N₀ ε (by simpa using hy)

lemma LSeries_A (hε : ε ≠ 0) {w : ℂ} (hw : 2 < w.re) :
    LSeries A w = LSeries (P N₀) w + (ε : ℂ)⁻¹ * LSeries (B N₀ ε) w := by
  rw [A_split N₀ ε hε, LSeries_add (LSeriesSummable_P N₀ w)
    ((LSeriesSummable_B N₀ ε hw).smul _), LSeries_smul]

/-! ### The function Φ -/

/-- `Φ(w) = ((w − 1) L(T, w) + E(w − 1)) h(w) − (w − 1) ζ(2w)`, with `L(T, w)` written as
`L(P, w) + ε⁻¹ L(B, w)`. -/
def Φ (w : ℂ) : ℂ :=
  ((w - 1) * (LSeries (P N₀) w + (ε : ℂ)⁻¹ * LSeries (B N₀ ε) w) + E (w - 1)) *
    riemannZeta₁ w - (w - 1) * riemannZeta (2 * w)

lemma Φ_eq_zero (hε : ε ≠ 0) {w : ℂ} (hw : 2 < w.re) : Φ N₀ ε w = 0 := by
  set s := w - 1 with hs
  have hs1 : 1 < s.re := by simp [hs]; linarith
  have hw' : w = s + 1 := by rw [hs]; ring
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  have hζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  have hE := E_eq hs1
  rw [LSeries_a (by linarith), ← hw'] at hE
  rw [Φ, ← LSeries_A N₀ ε hε hw, ← hs, ZetaContinuation.riemannZeta₁_eq hw1, hE]
  field_simp
  rw [hs]
  ring

lemma hE_at {w : ℂ} (hw : 1 / 2 < w.re) : DifferentiableAt ℂ (fun w : ℂ => E (w - 1)) w := by
  have : DifferentiableAt ℂ E (w - 1) :=
    E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show -1 / 2 < (w - 1).re by simp; linarith))
  exact this.comp w (differentiableAt_id.sub_const 1)

lemma hζ2_at {w : ℂ} (hw : 1 / 2 < w.re) :
    DifferentiableAt ℂ (fun w : ℂ => riemannZeta (2 * w)) w := by
  have hne : 2 * w ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact (differentiableAt_riemannZeta hne).comp w (differentiableAt_id.const_mul 2)

lemma Φ_analyticOn {t : ℝ} (ht : 1 / 2 ≤ t) (habs : abscissaOfAbsConv (B N₀ ε) ≤ t) :
    AnalyticOnNhd ℂ (Φ N₀ ε) {w : ℂ | t < w.re} := by
  have hU : IsOpen {w : ℂ | t < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU
  have hw : t < w.re := hw
  have hB : DifferentiableAt ℂ (LSeries (B N₀ ε)) w :=
    (LSeries_hasDerivAt (habs.trans_lt (by exact_mod_cast hw))).differentiableAt
  exact (((differentiableAt_id.sub_const 1).mul ((P_differentiable N₀ w).add
    (hB.const_mul _))).add (hE_at (by linarith))).mul (differentiable_riemannZeta₁ w) |>.sub
      ((differentiableAt_id.sub_const 1).mul (hζ2_at (by linarith))) |>.differentiableWithinAt

lemma Φ_eqOn_zero (hε : ε ≠ 0) {t : ℝ} (ht : 1 / 2 ≤ t)
    (habs : abscissaOfAbsConv (B N₀ ε) ≤ t) :
    Set.EqOn (Φ N₀ ε) 0 {w : ℂ | t < w.re} := by
  set z₀ : ℂ := ((max t 2 + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ {w : ℂ | t < w.re} := by
    simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_left t 2]
  refine (Φ_analyticOn N₀ ε ht habs).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt _).isPreconnected hz₀ ?_
  have : {w : ℂ | 2 < w.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_right t 2])
  filter_upwards [this] with w hw using Φ_eq_zero N₀ ε hε hw

/-! ### Landau's theorem forces the abscissa down to 1/2 -/

lemma riemannZeta₁_ne_zero_of_real {x : ℝ} (h0 : 1 / 2 < x) : riemannZeta₁ x ≠ 0 := by
  rcases le_or_gt x 1 with h1 | h1
  · exact Polya.riemannZeta₁_ne_zero_of_real h0 h1
  have hx1 : (x : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [ZetaContinuation.riemannZeta₁_eq hx1]
  exact mul_ne_zero (sub_ne_zero.mpr hx1) (riemannZeta_ne_zero_of_one_lt_re (by simpa using h1))

/-- `N(w) = (w − 1)ζ(2w) − E(w − 1)h(w) − (w − 1)L(P, w)h(w)`. -/
def Nf (w : ℂ) : ℂ :=
  (w - 1) * riemannZeta (2 * w) - E (w - 1) * riemannZeta₁ w -
    (w - 1) * LSeries (P N₀) w * riemannZeta₁ w

lemma Nf_one : Nf N₀ 1 = 0 := by simp [Nf, E_zero]

lemma Nf_differentiableOn : DifferentiableOn ℂ (Nf N₀) {w : ℂ | 1 / 2 < w.re} := fun w hw =>
  ((((differentiableAt_id.sub_const 1).mul (hζ2_at hw)).sub ((hE_at hw).mul
    (differentiable_riemannZeta₁ w))).sub (((differentiableAt_id.sub_const 1).mul
      (P_differentiable N₀ w)).mul (differentiable_riemannZeta₁ w))).differentiableWithinAt

lemma abscissa_B_le_half (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b N₀ ε n) :
    abscissaOfAbsConv (B N₀ ε) ≤ (1 / 2 : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hle := abscissa_B_le N₀ ε
  obtain ⟨wc, hwc⟩ : ∃ wc : ℝ, abscissaOfAbsConv (B N₀ ε) = wc := by
    induction h : abscissaOfAbsConv (B N₀ ε) with
    | coe x => exact ⟨x, rfl⟩
    | bot => rw [h] at hlt; exact absurd hlt (not_lt.mpr bot_le)
    | top => rw [h] at hle; exact absurd hle (by simp)
  rw [hwc] at hlt hle
  have hwc1 : 1 / 2 < wc := by exact_mod_cast hlt
  have hΦ := Φ_eqOn_zero N₀ ε hε hwc1.le (le_of_eq hwc)
  have hh0 : riemannZeta₁ (wc : ℂ) ≠ 0 := riemannZeta₁_ne_zero_of_real hwc1
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((differentiable_riemannZeta₁.continuous.continuousAt (x := (wc : ℂ))).eventually_ne hh0)
  set r : ℝ := min r₁ (wc - 1 / 2) with hr
  have hr0 : 0 < r := lt_min hr₁ (by linarith)
  have hball : ∀ w ∈ Metric.ball (wc : ℂ) r, riemannZeta₁ w ≠ 0 ∧ 1 / 2 < w.re := by
    intro w hw
    rw [Metric.mem_ball] at hw
    refine ⟨hball₁ (lt_of_lt_of_le hw (min_le_left _ _)), ?_⟩
    have h1 := Complex.abs_re_le_norm (w - wc)
    rw [← dist_eq] at h1
    simp only [sub_re, ofReal_re] at h1
    have h2 := neg_abs_le (w.re - wc)
    have h3 : dist w wc < wc - 1 / 2 := lt_of_lt_of_le hw (min_le_right _ _)
    linarith
  have hU : {w : ℂ | 1 / 2 < w.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hD : DifferentiableOn ℂ (dslope (Nf N₀) 1) {w : ℂ | 1 / 2 < w.re} :=
    (Complex.differentiableOn_dslope hU).mpr (Nf_differentiableOn N₀)
  set H : ℂ → ℂ := fun w => ε * (dslope (Nf N₀) 1 w / riemannZeta₁ w) with hH
  have hHdiff : ∀ w ∈ Metric.ball (wc : ℂ) r, DifferentiableAt ℂ H w := by
    intro w hw
    obtain ⟨hhw, hre⟩ := hball w hw
    have hDw : DifferentiableAt ℂ (dslope (Nf N₀) 1) w :=
      hD.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
    exact (hDw.div (differentiable_riemannZeta₁ w) hhw).const_mul _
  -- agreement off `w = 1`
  have hagree' : ∀ w ∈ Metric.ball (wc : ℂ) r, wc < w.re → w ≠ 1 →
      LSeries (B N₀ ε) w = H w := by
    intro w hw hre hw1
    obtain ⟨hhw, hre'⟩ := hball w hw
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have h0 := hΦ (show w ∈ {w : ℂ | wc < w.re} from hre)
    simp only [Φ, Pi.zero_apply] at h0
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    rw [hH]
    simp only
    rw [dslope_of_ne _ hw1, slope_def_module, Nf_one, sub_zero, smul_eq_mul, Nf]
    linear_combination (norm := skip) ((ε : ℂ) / ((w - 1) * riemannZeta₁ w)) * h0
    field_simp
    ring
  have hV : IsOpen ({w : ℂ | wc < w.re} ∩ Metric.ball (wc : ℂ) r) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hagree : ∀ w ∈ Metric.ball (wc : ℂ) r, wc < w.re → LSeries (B N₀ ε) w = H w := by
    intro w hw hre
    rcases ne_or_eq w 1 with hw1 | rfl
    · exact hagree' w hw hre hw1
    have hLc : ContinuousAt (LSeries (B N₀ ε)) 1 :=
      (LSeries_hasDerivAt (by rw [hwc]; exact_mod_cast hre)).differentiableAt.continuousAt
    have hHc : ContinuousAt H 1 := (hHdiff 1 hw).continuousAt
    have hev : LSeries (B N₀ ε) =ᶠ[𝓝[≠] (1 : ℂ)] H := by
      filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds ⟨hre, hw⟩), self_mem_nhdsWithin]
        with z hz hz1
      exact hagree' z hz.2 hz.1 hz1
    exact ((hLc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hHc).mp hev).eq_of_nhds
  set G : ℂ → ℂ := fun w => if wc < w.re then LSeries (B N₀ ε) w else H w with hG
  have hHalf : IsOpen {w : ℂ | wc < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGdiff : DifferentiableOn ℂ G ({w : ℂ | wc < w.re} ∪ Metric.ball (wc : ℂ) r) := by
    rintro w (hw | hw)
    · have hev : G =ᶠ[𝓝 w] LSeries (B N₀ ε) := by
        filter_upwards [hHalf.mem_nhds hw] with z hz
        simp only [hG, if_pos (show wc < z.re from hz)]
      have hL : DifferentiableAt ℂ (LSeries (B N₀ ε)) w :=
        (LSeries_hasDerivAt (by rw [hwc]; exact_mod_cast (show wc < w.re from hw))).differentiableAt
      exact (hL.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : G =ᶠ[𝓝 w] H := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        simp only [hG]
        split_ifs with hre
        · exact hagree z hz hre
        · rfl
      exact ((hHdiff w hw).congr_of_eventuallyEq hev).differentiableWithinAt
  have hGL : Set.EqOn G (LSeries (B N₀ ε)) {w : ℂ | wc < w.re} := fun w hw => by
    simp only [hG, if_pos (show wc < w.re from hw)]
  exact LandauNonneg.landau_nonneg (a := b N₀ ε) hb hwc hr0 hGdiff hGL

/-! ### The theorems -/

/-- **`ε T(N) ≥ 0` for all large `N` implies RH**, `T(N) = ∑_{n ≤ N} λ(n)/n`, `ε ≠ 0`. -/
theorem riemannHypothesis_of_turan_eventually_sign {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (h : ∀ n, N₀ ≤ n → 0 ≤ ε * ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) / k) :
    RiemannHypothesis := by
  have hb : ∀ n, 0 ≤ b N₀ ε n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  have habs := abscissa_B_le_half N₀ ε hε hb
  have hΦ := Φ_eqOn_zero N₀ ε hε le_rfl habs
  refine Psi.rh_of_no_zeros fun s hs hs1 hz => ?_
  have h0 := hΦ (show s ∈ {w : ℂ | 1 / 2 < w.re} from hs)
  have hz₁ : riemannZeta₁ s = 0 := by
    rw [ZetaContinuation.riemannZeta₁_eq hs1, hz, mul_zero]
  simp only [Φ, hz₁, mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at h0
  have h2 : riemannZeta (2 * s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  exact h2 ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hs1))

/-- **Turán's conjecture implies RH**: if `∑_{n ≤ N} λ(n)/n ≥ 0` for all large `N`, RH holds. -/
theorem riemannHypothesis_of_turan {N₀ : ℕ}
    (h : ∀ n, N₀ ≤ n → 0 ≤ ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) / k) :
    RiemannHypothesis :=
  riemannHypothesis_of_turan_eventually_sign one_ne_zero fun n hn => by
    rw [one_mul]; exact h n hn

end LeanClassics.Turan
