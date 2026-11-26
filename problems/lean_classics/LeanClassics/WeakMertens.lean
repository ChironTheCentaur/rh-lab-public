import LeanClassics.MoebiusLSeries
import LeanClassics.Nyman
import LeanClassics.LiouvilleRH
import LeanClassics.MoebiusDivN

open Complex Filter Topology Asymptotics Finset
open scoped ArithmeticFunction.Moebius

/-!
# The weak Mertens hypothesis implies RH (Titchmarsh §14.29)

`riemannHypothesis_of_weak_mertens`: if `∑_{n ≤ N} (M(n)/n)² = O(log N)`, where
`M(n) = ∑_{k ≤ n} μ(k)`, then RH holds. (Titchmarsh states the hypothesis as
`∫₁^X (M(x)/x)² dx = O(log X)`; since M is constant on `[n, n+1)` the two are equivalent.)

* `summable_sq_mul`: Abel summation against `n^{−δ}` turns the hypothesis into
  `∑ (M(n)/n)² n^{−δ} < ∞` for every δ > 0.
* `summable_abs_mul`: with `δ = σ − 1/2`, `2ab ≤ a² + b²` gives `∑ |M(n)| n^{−σ−1} < ∞` for σ > 1/2.
* Then `F(s) = ∑ M(n)(n^{−s} − (n+1)^{−s})` (from `MoebiusLSeries`) is holomorphic on Re s > 1/2
  and equals 1/ζ(s) on Re s > 1, so `ζ₁(s)F(s) = s − 1` there by the identity theorem
  (`ζ₁(s) = (s − 1)ζ(s)`), which fails at a zero of ζ with 1/2 < Re s < 1.
-/

noncomputable section

namespace LeanClassics.WeakMertens

open LeanClassics.MoebiusSeries (M)
open LeanClassics.MoebiusLSeries (T F Sc Mc)

lemma M_eq_icc (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) = M n :=
  MoebiusSeries.icc_eq_range (fun k => (μ k : ℝ)) (by simp) n

lemma M_zero : M 0 = 0 := by simp [M]

lemma abs_M_le (n : ℕ) : |M n| ≤ n := by
  rw [← M_eq_icc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.Icc 1 n, |(μ k : ℝ)| ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    _ = n := by simp

/-- `A(N) = ∑_{n ≤ N} (M(n)/n)²`. -/
def A (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), (M n / n) ^ 2

lemma A_eq_icc (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) / n) ^ 2 = A N := by
  simp only [M_eq_icc]
  exact MoebiusSeries.icc_eq_range (fun n => (M n / n) ^ 2) (by simp) N

lemma A_nonneg (N : ℕ) : 0 ≤ A N := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- From `A(N) = O(log N)`: `∑ (M(n)/n)² n^{−δ} < ∞` for δ > 0. -/
lemma summable_sq_mul (h : (fun N : ℕ => A N) =O[atTop] fun N : ℕ => Real.log N) {δ : ℝ}
    (hδ : 0 < δ) : Summable fun n : ℕ => (M n / n) ^ 2 * (n : ℝ) ^ (-δ) := by
  obtain ⟨C, hC⟩ := h.bound
  have hev : ∀ᶠ N : ℕ in atTop, |A N| ≤ (max C 0 * (2 / δ)) * (N : ℝ) ^ (δ / 2) := by
    filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0] at hN
    have hN' : |A N| ≤ max C 0 * Real.log N :=
      hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0)
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ N) (by linarith : 0 < δ / 2)
    calc |A N| ≤ max C 0 * Real.log N := hN'
      _ ≤ max C 0 * ((N : ℝ) ^ (δ / 2) / (δ / 2)) :=
          mul_le_mul_of_nonneg_left this (le_max_right _ _)
      _ = (max C 0 * (2 / δ)) * (N : ℝ) ^ (δ / 2) := by field_simp
  obtain ⟨K, hK0, hK⟩ := LiouvilleRH.global_bound (G := A) (by positivity) (by simp [A]) hev
  set b : ℕ → ℝ := fun n => (n : ℝ) ^ (-δ) with hb
  set u : ℕ → ℝ := fun n => K * δ * (n : ℝ) ^ (-(δ / 2) - 1) with hu
  have hus : Summable u := (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have hu0 : ∀ n, 0 ≤ u n := fun n =>
    mul_nonneg (mul_nonneg hK0 hδ.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (M n / n) ^ 2 * b n ≤ K + ∑' n, u n := by
    intro N
    rw [LeanClassics.MoebiusDivN.abel (fun n => (M n / n) ^ 2) b N]
    have hA : ∀ n, ∑ k ∈ Finset.range (n + 1), (M k / k) ^ 2 = A n := fun n => rfl
    simp only [hA]
    have hbd : A N * b N ≤ K := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [A, M_zero]; exact hK0
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < N := by linarith
      have h1 := hK N
      rw [abs_of_nonneg (A_nonneg N)] at h1
      calc A N * b N ≤ K * (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = K * (N : ℝ) ^ (-(δ / 2)) := by
            rw [mul_assoc, ← Real.rpow_add hN0]; ring_nf
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)) hK0
        _ = K := mul_one K
    have hterm : ∀ n ∈ Finset.range N, -(A n * (b (n + 1) - b n)) ≤ u n := by
      intro n _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [A, M_zero]; exact hu0 0
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hd := MoebiusSeries.rpow_neg_sub_le hn0 hδ.le
      have hd0 : 0 ≤ (n : ℝ) ^ (-δ) - ((n : ℝ) + 1) ^ (-δ) := by
        have := Real.rpow_le_rpow_of_nonpos hn0 (by linarith : (n : ℝ) ≤ n + 1)
          (by linarith : -δ ≤ 0)
        linarith
      have h1 := hK n
      rw [abs_of_nonneg (A_nonneg n)] at h1
      have e : -(A n * (b (n + 1) - b n)) = A n * ((n : ℝ) ^ (-δ) - ((n : ℝ) + 1) ^ (-δ)) := by
        simp only [hb]; push_cast; ring
      rw [e]
      calc A n * ((n : ℝ) ^ (-δ) - ((n : ℝ) + 1) ^ (-δ))
          ≤ K * (n : ℝ) ^ (δ / 2) * (δ * (n : ℝ) ^ (-δ - 1)) :=
            mul_le_mul h1 hd hd0 (by positivity)
        _ = u n := by
            simp only [hu]
            rw [show K * (n : ℝ) ^ (δ / 2) * (δ * (n : ℝ) ^ (-δ - 1)) =
              K * δ * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ - 1)) by ring, ← Real.rpow_add hn0]
            ring_nf
    have hsum : -∑ n ∈ Finset.range N, A n * (b (n + 1) - b n) ≤ ∑' n, u n := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_le_sum hterm).trans (hus.sum_le_tsum _ fun n _ => hu0 n)
    linarith
  refine summable_of_sum_range_le (c := K + ∑' n, u n) (fun n => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    fun N => ?_
  refine le_trans ?_ (hpart N)
  rw [Finset.sum_range_succ]
  have : 0 ≤ (M N / N) ^ 2 * b N :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

/-- With `∑ (M(n)/n)² n^{−δ} < ∞` for every δ > 0, `∑ |M(n)| n^{−σ−1} < ∞` for σ > 1/2. -/
lemma summable_abs_mul (h : (fun N : ℕ => A N) =O[atTop] fun N : ℕ => Real.log N) {σ : ℝ}
    (hσ : 1 / 2 < σ) : Summable fun n : ℕ => |M n| * (n : ℝ) ^ (-σ - 1) := by
  set δ := σ - 1 / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h1 := summable_sq_mul h hδ0
  have h2 : Summable fun n : ℕ => (n : ℝ) ^ (-σ - 1 / 2) := Real.summable_nat_rpow.2 (by linarith)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((h1.add h2).div_const 2)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [M_zero]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set p := -1 - δ / 2 with hp
  set q := -σ + δ / 2 with hq
  have e1 : |M n| * (n : ℝ) ^ (-σ - 1) = (|M n| * (n : ℝ) ^ p) * (n : ℝ) ^ q := by
    rw [mul_assoc, ← Real.rpow_add hn0, hp, hq]; ring_nf
  have e2 : (|M n| * (n : ℝ) ^ p) ^ 2 = (M n / n) ^ 2 * (n : ℝ) ^ (-δ) := by
    have hpp : ((n : ℝ) ^ p) ^ 2 = (n : ℝ) ^ (p + p) := by rw [sq, ← Real.rpow_add hn0]
    rw [mul_pow, sq_abs, hpp, show p + p = -2 + -δ by rw [hp]; ring, Real.rpow_add hn0,
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, div_pow, zpow_neg,
      zpow_ofNat]
    field_simp
  have e3 : ((n : ℝ) ^ q) ^ 2 = (n : ℝ) ^ (-σ - 1 / 2) := by
    rw [sq, ← Real.rpow_add hn0, hq, hδ]; ring_nf
  rw [e1]
  have := two_mul_le_add_sq (|M n| * (n : ℝ) ^ p) ((n : ℝ) ^ q)
  rw [e2, e3] at this
  show _ ≤ ((M n / n) ^ 2 * (n : ℝ) ^ (-δ) + (n : ℝ) ^ (-σ - 1 / 2)) / 2
  linarith

lemma summable_u (h : (fun N : ℕ => A N) =O[atTop] fun N : ℕ => Real.log N) {σ₀ : ℝ}
    (hσ₀ : 1 / 2 < σ₀) (R : ℝ) :
    Summable (fun n : ℕ => |M n| * (R * (n : ℝ) ^ (-σ₀ - 1))) :=
  ((summable_abs_mul h hσ₀).mul_left R).congr fun n => by ring

lemma F_differentiableOn (h : (fun N : ℕ => A N) =O[atTop] fun N : ℕ => Real.log N) :
    DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs' : 1 / 2 < s.re := hs
  obtain ⟨σ₀, hσ₀1, hσ₀2⟩ : ∃ σ₀ : ℝ, 1 / 2 < σ₀ ∧ σ₀ < s.re :=
    ⟨(1 / 2 + s.re) / 2, by linarith, by linarith⟩
  have hV : IsOpen {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsV : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} := ⟨hσ₀2, by linarith⟩
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, T n w)
      {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    differentiableOn_tsum_of_summable_norm (summable_u h hσ₀1 (‖s‖ + 1))
      (fun n => (MoebiusLSeries.T_differentiable n).differentiableOn) hV
      (fun n z hz => MoebiusLSeries.T_bound (by linarith) n hz)
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

lemma F_eq_inv (h : (fun N : ℕ => A N) =O[atTop] fun N : ℕ => Real.log N) {s : ℂ}
    (hs : 1 < s.re) : F s = (riemannZeta s)⁻¹ := by
  have hsum : Summable (fun n => T n s) :=
    Summable.of_norm_bounded (summable_u h (σ₀ := (s.re + 1 / 2) / 2) (by linarith) (‖s‖ + 1))
      fun n => MoebiusLSeries.T_bound (by linarith) n ⟨by linarith, by linarith⟩
  have hlim1 : Tendsto (fun N : ℕ => Mc N * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, MoebiusLSeries.norm_Mc, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    calc |M n| * (n : ℝ) ^ (-s.re) ≤ (n : ℝ) * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (abs_M_le n) (by positivity)
      _ = (n : ℝ) ^ (-(s.re - 1)) := by
          rw [show -(s.re - 1) = 1 + -s.re by ring, Real.rpow_add hn0, Real.rpow_one]
  have hSc : Tendsto (Sc s) atTop (𝓝 (F s)) := by
    have := hlim1.add hsum.hasSum.tendsto_sum_nat
    rw [zero_add] at this
    exact this.congr fun N => (MoebiusLSeries.Sc_eq s N).symm
  exact tendsto_nhds_unique hSc (MoebiusLSeries.tendsto_Sc_inv_zeta hs)

/-- **The weak Mertens hypothesis implies RH** (Titchmarsh §14.29): if
`∑_{n ≤ N} (M(n)/n)² = O(log N)`, `M(n) = ∑_{k ≤ n} μ(k)`, then RH holds. -/
theorem riemannHypothesis_of_weak_mertens
    (h : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) / n) ^ 2)
      =O[atTop] fun N : ℕ => Real.log N) : RiemannHypothesis := by
  simp only [A_eq_icc] at h
  refine LeanClassics.Nyman.riemannHypothesis_of_strip fun ρ hρ1 hρ2 hz => ?_
  set U : Set ℂ := {s | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  set Φ : ℂ → ℂ := fun s => riemannZeta₁ s * F s - (s - 1) with hΦ
  have hΦd : DifferentiableOn ℂ Φ U := fun s hs =>
    (((differentiable_riemannZeta₁ s).differentiableWithinAt.mul (F_differentiableOn h s hs)).sub
      (differentiableAt_id.sub_const 1).differentiableWithinAt)
  have hV : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hΦ0 : Φ =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [hV] with s hs
    have hs1 : 1 < s.re := hs
    have hs1' : s ≠ 1 := by rintro rfl; simp at hs1
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
    have hζ := riemannZeta_ne_zero_of_one_lt_re hs1
    have hF := F_eq_inv h hs1
    have hζ1 := riemannZeta_eq_inv_sub_mul hs1'
    have key : riemannZeta s * F s = 1 := by rw [hF, mul_inv_cancel₀ hζ]
    rw [hζ1] at key
    simp only [hΦ, Pi.zero_apply]
    field_simp at key
    linear_combination key
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    (show (2 : ℂ) ∈ U by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) hΦ0
  have hval := hEq (show ρ ∈ U from hρ1)
  have hρ1' : ρ ≠ 1 := by intro h; rw [h] at hρ2; simp at hρ2
  have hz₁ : riemannZeta₁ ρ = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hρ1'] at hz
    simpa [sub_ne_zero.mpr hρ1'] using hz
  simp only [hΦ, Pi.zero_apply, hz₁, zero_mul, zero_sub, neg_eq_zero] at hval
  exact hρ1' (sub_eq_zero.mp hval)

end LeanClassics.WeakMertens
