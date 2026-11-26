import LeanClassics.WeakMertensSimple
import LeanClassics.LiouvilleLSeries

/-!
# The weak Liouville hypothesis implies RH and that the zeros of ζ are simple

`riemannHypothesis_of_weak_liouville`: if `∑_{n ≤ N} (L(n)/n)² = O(log N)`, where
`L(n) = ∑_{k ≤ n} λ(k)`, then RH holds. `analyticOrderAt_eq_one_of_weak_liouville`: under the same
hypothesis every zero `ρ` of ζ with `Re ρ > 0` is simple.
`analyticOrderAt_eq_one_of_liouville_sqrt`: the same from `|L(N)| ≤ C √N`. This is the Liouville
form of `WeakMertens` and `WeakMertensSimple`.

Proof. `WeakMertensSimple.sum_abs_le` with `G = L` gives `∑ |L(n)| n^{−σ−1} ≤ K/(σ − 1/2)` for
`1/2 < σ ≤ 3/2`, so `F(s) = ∑ L(n)(n^{−s} − (n+1)^{−s})` (from `LiouvilleLSeries`) is holomorphic on
`Re s > 1/2` with `|F(s)| ≤ |s| K/(σ − 1/2)`. On `Re s > 1`, `F(s) = ζ(2s)/ζ(s)`, so
`ζ(s)F(s) = ζ(2s)` on `Re s > 1/2`, `s ≠ 1`, by the identity theorem. A zero `ρ` with
`1/2 < Re ρ < 1` would give `ζ(2ρ) = 0` with `Re 2ρ > 1`. On the critical line `ζ(2ρ) ≠ 0`
(`Re 2ρ = 1`), so `WeakMertensSimple.analyticOrderAt_eq_one_of_mul` applies with `Z(s) = ζ(2s)`.
-/

open Complex Filter Topology Asymptotics
open ArithmeticFunction (liouville)

noncomputable section

namespace LeanClassics.WeakLiouville

open LeanClassics.LiouvilleLSeries (Lr Lc T F Sc Lr_eq_icc norm_Lc abs_Lr_le)
open LeanClassics.WeakMertensSimple (SG sum_abs_le analyticOrderAt_eq_one_of_mul)

lemma SG_eq_icc (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) / n) ^ 2 = SG Lr N := by
  simp only [Lr_eq_icc]
  exact MoebiusSeries.icc_eq_range (fun n => (Lr n / n) ^ 2) (by simp) N

variable (h : (fun N : ℕ => SG Lr N) =O[atTop] fun N : ℕ => Real.log N)
include h

lemma summable_u {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ ≤ 3 / 2) (R : ℝ) :
    Summable (fun n : ℕ => |Lr n| * (R * (n : ℝ) ^ (-σ₀ - 1))) := by
  obtain ⟨K, -, hK⟩ := sum_abs_le Lr h
  exact ((hK σ₀ h1 h2).1.mul_left R).congr fun n => by ring

lemma F_differentiableOn : DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs' : 1 / 2 < s.re := hs
  set σ₀ : ℝ := min ((1 / 2 + s.re) / 2) 1 with hσ₀
  have hσ₀1 : 1 / 2 < σ₀ := lt_min (by linarith) (by norm_num)
  have hσ₀2 : σ₀ < s.re := (min_le_left _ _).trans_lt (by linarith)
  have hσ₀3 : σ₀ ≤ 3 / 2 := (min_le_right _ _).trans (by norm_num)
  have hV : IsOpen {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsV : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} := ⟨hσ₀2, by linarith⟩
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, T n w)
      {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    differentiableOn_tsum_of_summable_norm (summable_u h hσ₀1 hσ₀3 (‖s‖ + 1))
      (fun n => (LiouvilleLSeries.T_differentiable n).differentiableOn) hV
      (fun n z hz => LiouvilleLSeries.T_bound (by linarith) n hz)
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

lemma F_eq {s : ℂ} (hs : 1 < s.re) : F s = riemannZeta (2 * s) / riemannZeta s := by
  have hsum : Summable (fun n => T n s) :=
    Summable.of_norm_bounded (summable_u h (σ₀ := 1) (by norm_num) (by norm_num) (‖s‖ + 1))
      fun n => LiouvilleLSeries.T_bound (by norm_num) n ⟨hs, by linarith⟩
  have hlim1 : Tendsto (fun N : ℕ => Lc N * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, norm_Lc, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    calc |Lr n| * (n : ℝ) ^ (-s.re) ≤ (n : ℝ) * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (abs_Lr_le n) (by positivity)
      _ = (n : ℝ) ^ (-(s.re - 1)) := by
          rw [show -(s.re - 1) = 1 + -s.re by ring, Real.rpow_add hn0, Real.rpow_one]
  have hSc : Tendsto (Sc s) atTop (𝓝 (F s)) := by
    have := hlim1.add hsum.hasSum.tendsto_sum_nat
    rw [zero_add] at this
    exact this.congr fun N => (LiouvilleLSeries.Sc_eq s N).symm
  exact tendsto_nhds_unique hSc (LiouvilleLSeries.tendsto_Sc_of_one_lt hs)

/-- `|F(s)| ≤ |s| K/(σ − 1/2)` for `1/2 < σ ≤ 3/2`. -/
lemma norm_F_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 3 / 2 →
    ‖F s‖ ≤ ‖s‖ * K / (s.re - 1 / 2) := by
  obtain ⟨K, hK0, hK⟩ := sum_abs_le Lr h
  refine ⟨K, hK0, fun s hs hs3 => ?_⟩
  obtain ⟨hS, hsum⟩ := hK s.re hs hs3
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hT : ∀ n, ‖T n s‖ ≤ ‖s‖ * (|Lr n| * (n : ℝ) ^ (-s.re - 1)) := fun n => by
    have := LiouvilleLSeries.norm_T_le n hs0 (by linarith)
    linarith [show |Lr n| * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) =
      ‖s‖ * (|Lr n| * (n : ℝ) ^ (-s.re - 1)) by ring]
  have hTs : Summable fun n => ‖T n s‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hT (hS.mul_left _)
  calc ‖F s‖ ≤ ∑' n, ‖T n s‖ := norm_tsum_le_tsum_norm hTs
    _ ≤ ∑' n : ℕ, ‖s‖ * (|Lr n| * (n : ℝ) ^ (-s.re - 1)) :=
        Summable.tsum_le_tsum hT hTs (hS.mul_left _)
    _ = ‖s‖ * ∑' n : ℕ, |Lr n| * (n : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * (K / (s.re - 1 / 2)) := by gcongr
    _ = ‖s‖ * K / (s.re - 1 / 2) := by ring

/-- `ζ(s) F(s) = ζ(2s)` on `Re s > 1/2`, `s ≠ 1`. -/
lemma zeta_mul_F {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * F s = riemannZeta (2 * s) := by
  set U : Set ℂ := {s | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have h2 : ∀ z : ℂ, 1 / 2 < z.re → 2 * z ≠ 1 := fun z hz h2 => by
    have := congrArg Complex.re h2; simp at this; linarith
  set Φ : ℂ → ℂ := fun s => riemannZeta₁ s * F s - (s - 1) * riemannZeta (2 * s) with hΦ
  have hΦd : DifferentiableOn ℂ Φ U := fun s hs =>
    (((differentiable_riemannZeta₁ s).differentiableWithinAt.mul (F_differentiableOn h s hs)).sub
      (((differentiableAt_id.sub_const 1).mul ((differentiableAt_riemannZeta (h2 s hs)).comp s
        (differentiableAt_id.const_mul 2))).differentiableWithinAt))
  have hV : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hΦ0 : Φ =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [hV] with s hs
    have hs1 : 1 < s.re := hs
    have hs1' : s ≠ 1 := by rintro rfl; simp at hs1
    have hζ := riemannZeta_ne_zero_of_one_lt_re hs1
    have key : riemannZeta s * F s = riemannZeta (2 * s) := by
      rw [F_eq h hs1, mul_div_cancel₀ _ hζ]
    simp only [hΦ, Pi.zero_apply, ZetaContinuation.riemannZeta₁_eq hs1']
    linear_combination (s - 1) * key
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    (show (2 : ℂ) ∈ U by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) hΦ0
  have hval := hEq (show s ∈ U from hs)
  simp only [hΦ, Pi.zero_apply, ZetaContinuation.riemannZeta₁_eq hs1] at hval
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have : (s - 1) * (riemannZeta s * F s - riemannZeta (2 * s)) = 0 := by linear_combination hval
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)

omit h

/-- **The weak Liouville hypothesis implies RH**: if `∑_{n ≤ N} (L(n)/n)² = O(log N)`,
`L(n) = ∑_{k ≤ n} λ(k)`, then RH holds. -/
theorem riemannHypothesis_of_weak_liouville
    (h : (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) / n) ^ 2)
      =O[atTop] fun N : ℕ => Real.log N) : RiemannHypothesis := by
  simp only [SG_eq_icc] at h
  refine LeanClassics.Nyman.riemannHypothesis_of_strip fun ρ hρ1 hρ2 hz => ?_
  have hρ1' : ρ ≠ 1 := by rintro rfl; simp at hρ2
  have key := zeta_mul_F h hρ1 hρ1'
  rw [hz, zero_mul] at key
  exact riemannZeta_ne_zero_of_one_lt_re (by simp; linarith) key.symm

/-- **The weak Liouville hypothesis implies that every zero of ζ with `Re ρ > 0` is simple**:
if `∑_{n ≤ N} (L(n)/n)² = O(log N)`, `L(n) = ∑_{k ≤ n} λ(k)`. -/
theorem analyticOrderAt_eq_one_of_weak_liouville
    (h : (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) / n) ^ 2)
      =O[atTop] fun N : ℕ => Real.log N) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) :
    analyticOrderAt riemannZeta ρ = 1 := by
  have hRH := riemannHypothesis_of_weak_liouville h
  simp only [SG_eq_icc] at h
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) hρ
  have hre := hRH ρ hρ (by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; linarith
    linarith) hρ1
  have hρh : ρ ≠ 1 / 2 := by
    rintro rfl
    have := RealZeros.riemannZeta_ne_zero_of_mem_Ioo (σ := 1 / 2) (by norm_num) (by norm_num)
    exact this (by simpa using hρ)
  have h2ρ : 2 * ρ ≠ 1 := fun h2 => hρh (by linear_combination h2 / 2)
  have hZ : ContinuousAt (fun s : ℂ => riemannZeta (2 * s)) ρ :=
    (differentiableAt_riemannZeta h2ρ).continuousAt.comp (f := fun s : ℂ => 2 * s)
      (by fun_prop)
  have hZ0 : riemannZeta (2 * ρ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [hre])
  obtain ⟨K, hK0, hK⟩ := norm_F_le h
  exact analyticOrderAt_eq_one_of_mul hK0 hK (fun s hs hs1 => zeta_mul_F h hs hs1) hZ hZ0 hρ hre

/-- **`|L(N)| ≤ C √N` implies that every zero of ζ with `Re ρ > 0` is simple**:
it gives `∑_{n ≤ N} (L(n)/n)² ≤ C² H_N = O(log N)`. -/
theorem analyticOrderAt_eq_one_of_liouville_sqrt {C : ℝ}
    (hC : ∀ N : ℕ, |∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ)| ≤ C * Real.sqrt N) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) : analyticOrderAt riemannZeta ρ = 1 := by
  refine analyticOrderAt_eq_one_of_weak_liouville ?_ hρ hρ0
  refine Asymptotics.IsBigO.of_bound (2 * C ^ 2) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hN3
  have hsum : ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) / n) ^ 2 ≤
      C ^ 2 * harmonic N := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    have hsq : (∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) ^ 2 ≤ C ^ 2 * n := by
      have h1 := abs_le.mp ((hC n).trans_eq rfl)
      have := sq_le_sq' h1.1 h1.2
      rwa [mul_pow, Real.sq_sqrt hn0.le] at this
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ C ^ 2 * n := hsq
      _ = C ^ 2 * (n : ℝ)⁻¹ * n ^ 2 := by field_simp
  have hH := harmonic_le_one_add_log N
  have h0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) / n) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_pos (by linarith)]
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  calc _ ≤ C ^ 2 * harmonic N := hsum
    _ ≤ C ^ 2 * (1 + Real.log N) := by gcongr
    _ ≤ 2 * C ^ 2 * Real.log N := by nlinarith

end LeanClassics.WeakLiouville
