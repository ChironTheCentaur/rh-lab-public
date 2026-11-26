import LeanClassics.ZetaMeanSquare

/-!
# For `σ > 1`, `(1/T) ∫_0^T |1/ζ(σ + it)|² dt → ζ(2σ)/ζ(4σ)`

`tendsto_mean_sq_inv_zeta`: for `σ > 1`,
`(1/T) ∫_0^T |1/ζ(σ + it)|² dt → ∑_{n ≥ 1} μ(n)² n^{−2σ}` as `T → ∞`, and
`tendsto_mean_sq_inv_zeta'`: the limit is `|ζ(2σ)|/|ζ(4σ)|`, by
`tsum_moebius_sq`: `∑ μ(n)² n^{−s} = ζ(s)/ζ(2s)` for `Re s > 1`.

Proof. `1/ζ(s) = ∑ μ(n) n^{−s}` for `Re s > 1` (Mathlib's `LSeries_zeta_mul_Lseries_moebius`),
then `ZetaMeanSquare.tendsto_mean_sq` with `a_n = μ(n + 1)(n + 1)^{−σ}`, `λ_n = −log(n + 1)`.
For `tsum_moebius_sq`, Mathlib's `EulerProduct.eulerProduct` gives the Euler factors
`1 + p^{−s} = (1 − p^{−2s})/(1 − p^{−s})`, compared with `riemannZeta_eulerProduct` at `s` and `2s`.
-/

open Complex Real Set Filter Topology ArithmeticFunction LSeries
open scoped LSeries.notation

noncomputable section

namespace LeanClassics.ZetaInvMeanSquare

open LeanClassics.ZetaMeanSquare (term_eq tendsto_mean_sq)

/-- `1/ζ(s) = ∑_{n ≥ 0} μ(n + 1)/(n + 1)^s` for `Re s > 1`. -/
lemma inv_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = ∑' n : ℕ, (moebius (n + 1) : ℂ) * (1 / ((n : ℂ) + 1) ^ s) := by
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs] at h
  rw [inv_eq_of_mul_eq_one_right h, LSeries,
    (LSeriesSummable_moebius_iff.mpr hs).tsum_eq_zero_add, term_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [term_of_ne_zero (Nat.succ_ne_zero n)]
  push_cast
  ring

/-- **For `σ > 1`, `(1/T) ∫_0^T |1/ζ(σ + it)|² dt → ∑_{n ≥ 1} μ(n)² n^{−2σ}`.** -/
theorem tendsto_mean_sq_inv_zeta {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, ‖(riemannZeta ((σ : ℂ) + t * I))⁻¹‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, ((moebius (n + 1) : ℝ)) ^ 2 * (((n : ℝ) + 1) ^ (-σ)) ^ 2)) := by
  set a : ℕ → ℂ := fun n => (((moebius (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
  set lam : ℕ → ℝ := fun n => -Real.log ((n : ℝ) + 1)
  have hinj : Function.Injective lam := by
    intro m n h
    have h' : Real.log ((m : ℝ) + 1) = Real.log ((n : ℝ) + 1) := by
      simpa [lam] using h
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) h'
    exact_mod_cast add_right_cancel this
  have hna : ∀ n, ‖a n‖ = |(moebius (n + 1) : ℝ)| * ((n : ℝ) + 1) ^ (-σ) := fun n => by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have hμ : ∀ n : ℕ, |(moebius n : ℝ)| ≤ 1 := fun n => by
    have := abs_moebius_le_one (n := n)
    exact_mod_cast this
  have hb : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-σ) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
    simpa using this
  have ha : Summable fun n => ‖a n‖ := by
    refine hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [hna]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (hμ _)
  have hne : ∀ t : ℝ, (σ : ℂ) + t * I ≠ 1 := fun t h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hFc : Continuous fun t : ℝ => (riemannZeta ((σ : ℂ) + t * I))⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro t
    refine ((differentiableAt_riemannZeta (hne t)).continuousAt.comp
      (f := fun t : ℝ => (σ : ℂ) + t * I) (by fun_prop)).inv₀ ?_
    exact riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ)
  have hF : ∀ t : ℝ, (riemannZeta ((σ : ℂ) + t * I))⁻¹ =
      ∑' n, a n * cexp ((lam n : ℂ) * t * I) := fun t => by
    rw [inv_zeta_eq (by simpa using hσ)]
    refine tsum_congr fun n => ?_
    rw [term_eq n σ t]
    simp only [a, lam]
    push_cast
    ring
  have h := tendsto_mean_sq hinj ha hFc hF
  convert h using 2
  refine tsum_congr fun n => ?_
  rw [hna, mul_pow, sq_abs]

/-- `∑ μ(n)² n^{−s} = ζ(s)/ζ(2s)` for `Re s > 1`. -/
lemma tsum_moebius_sq {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (moebius n : ℂ) ^ 2 * (n : ℂ) ^ (-s) = riemannZeta s / riemannZeta (2 * s) := by
  set f : ℕ → ℂ := fun n => (moebius n : ℂ) ^ 2 * (n : ℂ) ^ (-s)
  have hf₁ : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := fun {m n} h => by
    simp only [f]
    rw [isMultiplicative_moebius.map_mul_of_coprime h, Nat.cast_mul, natCast_mul_natCast_cpow]
    push_cast; ring
  have hf₀ : f 0 = 0 := by simp [f]
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ (n : ℝ) ^ (-s.re) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hf₀, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    simp only [f, norm_mul, norm_pow, Complex.norm_intCast,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re]
    have h1 : |(moebius n : ℝ)| ^ 2 ≤ 1 := by
      have := abs_moebius_le_one (n := n)
      have h' : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast this
      nlinarith [abs_nonneg (moebius n : ℝ)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1
  have hsum : Summable fun n => ‖f n‖ :=
    (Real.summable_nat_rpow.mpr (by linarith)).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have hE := EulerProduct.eulerProduct hf₁ hmul hsum hf₀
  have hfac : ∀ p : ℕ, p.Prime → ∑' e : ℕ, f (p ^ e) = 1 + (p : ℂ) ^ (-s) := fun p hp => by
    rw [tsum_eq_sum (s := Finset.range 2) fun e he => ?_]
    · simp [Finset.sum_range_succ, f, moebius_apply_prime hp]
    · have he2 : 2 ≤ e := by simp at he; omega
      simp only [f]
      rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
      simp
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hz2 : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs2
  have hA := riemannZeta_eulerProduct hs
  have hB := (riemannZeta_eulerProduct hs2).inv₀ hz2
  have hAB := hA.mul hB
  refine tendsto_nhds_unique (hE.congr fun n => ?_) (by simpa [div_eq_mul_inv] using hAB)
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := (Nat.mem_primesBelow.mp hp).2
  rw [hfac p hpp]
  have hx : (p : ℂ) ^ (-s) ≠ 1 := by
    intro h
    have := congrArg norm h
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos, norm_one] at this
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have : (p : ℝ) ^ (-s).re < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by simp; linarith)
    linarith
  have e2 : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
    rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, cpow_nat_mul]
  rw [e2]
  have h1 : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp
  ring

/-- **For `σ > 1`, `(1/T) ∫_0^T |1/ζ(σ + it)|² dt → |ζ(2σ)|/|ζ(4σ)|`.** -/
theorem tendsto_mean_sq_inv_zeta' {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, ‖(riemannZeta ((σ : ℂ) + t * I))⁻¹‖ ^ 2)
      atTop (𝓝 (‖riemannZeta ((2 * σ : ℝ) : ℂ)‖ / ‖riemannZeta ((4 * σ : ℝ) : ℂ)‖)) := by
  convert tendsto_mean_sq_inv_zeta hσ using 2
  set Q := ∑' n : ℕ, ((moebius (n + 1) : ℝ)) ^ 2 * (((n : ℝ) + 1) ^ (-σ)) ^ 2
  have hQ0 : 0 ≤ Q := tsum_nonneg fun _ => by positivity
  have key : (Q : ℂ) = riemannZeta ((2 * σ : ℝ) : ℂ) / riemannZeta (2 * ((2 * σ : ℝ) : ℂ)) := by
    rw [← tsum_moebius_sq (by simp; linarith), Complex.ofReal_tsum]
    have hsupp : Function.support (fun n : ℕ => (moebius n : ℂ) ^ 2 *
        (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ))) ⊆ Set.range Nat.succ := by
      intro n hn
      rcases n with _ | n
      · simp at hn
      · exact ⟨n, rfl⟩
    rw [← (Nat.succ_injective).tsum_eq hsupp]
    refine tsum_congr fun n => ?_
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : (((n : ℝ) + 1) ^ (-σ)) ^ 2 = ((n : ℝ) + 1) ^ (-(2 * σ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
    rw [e, Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Nat.succ_eq_add_one]
    push_cast
    ring
  rw [show (2 : ℂ) * ((2 * σ : ℝ) : ℂ) = ((4 * σ : ℝ) : ℂ) by push_cast; ring] at key
  rw [← norm_div, ← key, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ0]

end LeanClassics.ZetaInvMeanSquare
