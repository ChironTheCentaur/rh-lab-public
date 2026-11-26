import LeanClassics.WeakLiouville
import LeanClassics.Polya

/-!
# Pólya's conjecture implies that the zeros of ζ are simple

`analyticOrderAt_eq_one_of_eventually_sign`: if `ε · L(N) ≥ 0` for all `N ≥ N₀` (some `ε ≠ 0`),
where `L(N) = ∑_{n ≤ N} λ(n)`, every zero `ρ` of ζ with `Re ρ > 0` is simple.
`analyticOrderAt_eq_one_of_polya` (`L(N) ≤ 0` for large `N`, Pólya's conjecture, false by
Haselgrove 1958) and `analyticOrderAt_eq_one_of_liouville_nonneg` (`L(N) ≥ 0`) are the two cases.

Proof. `Polya` shows that with `b(n) = ε L(n)` for `n ≥ N₀` (0 before), `b ≥ 0`, the L-series
`L(b, w)` converges absolutely for `Re w > 3/2` and, for real `σ > 1/2`,
  `L(b, σ + 1) = ε (ζ(2σ)(σ − 1)/(σ h(σ)) − E(σ)/σ − L(P, σ + 1))`
with `h(σ) = (σ − 1)ζ(σ)` (`riemannZeta₁`), `E` holomorphic on `Re s > 0` and `P` the first `N₀`
values of `L`. Since `(σ − 1/2) ζ(2σ) = h(2σ)/2` and `h(σ) ≠ 0` for `σ > 0`, `(σ − 1/2) L(b, σ + 1)`
is bounded on `1/2 < σ ≤ 3/2` (compactness of `[1/2, 3/2]`), and as `b ≥ 0` this bounds
`∑ |L(n)| n^{−σ−1} ≤ K/(σ − 1/2)`. From there the argument is `WeakLiouville`'s, with that bound
in place of `WeakMertensSimple.sum_abs_le`: `F(s) = ∑ L(n)(n^{−s} − (n+1)^{−s})` is holomorphic on
`Re s > 1/2` with `|F(s)| ≤ |s| K/(σ − 1/2)` and `ζ(s)F(s) = ζ(2s)`, RH holds (`Polya`), and
`WeakMertensSimple.analyticOrderAt_eq_one_of_mul` applies with `Z(s) = ζ(2s)`.
-/

open Complex Filter Topology Asymptotics LSeries
open ArithmeticFunction (liouville)

noncomputable section

namespace LeanClassics.PolyaSimple

open LeanClassics.LiouvilleLSeries (Lr Lc T F Sc Lr_eq_icc norm_Lc abs_Lr_le)
open LeanClassics.WeakMertensSimple (analyticOrderAt_eq_one_of_mul)

/-! ### From the bound `∑ |L(n)| n^{−σ−1} ≤ K/(σ − 1/2)` (as in `WeakLiouville`) -/

section Bound

variable (hS : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 3 / 2 →
    Summable (fun n : ℕ => |Lr n| * (n : ℝ) ^ (-σ - 1)) ∧
      ∑' n : ℕ, |Lr n| * (n : ℝ) ^ (-σ - 1) ≤ K / (σ - 1 / 2))
include hS

lemma summable_u {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ ≤ 3 / 2) (R : ℝ) :
    Summable (fun n : ℕ => |Lr n| * (R * (n : ℝ) ^ (-σ₀ - 1))) := by
  obtain ⟨K, -, hK⟩ := hS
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
    differentiableOn_tsum_of_summable_norm (summable_u hS hσ₀1 hσ₀3 (‖s‖ + 1))
      (fun n => (LiouvilleLSeries.T_differentiable n).differentiableOn) hV
      (fun n z hz => LiouvilleLSeries.T_bound (by linarith) n hz)
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

lemma F_eq {s : ℂ} (hs : 1 < s.re) : F s = riemannZeta (2 * s) / riemannZeta s := by
  have hsum : Summable (fun n => T n s) :=
    Summable.of_norm_bounded (summable_u hS (σ₀ := 1) (by norm_num) (by norm_num) (‖s‖ + 1))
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
  obtain ⟨K, hK0, hK⟩ := hS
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
    (((differentiable_riemannZeta₁ s).differentiableWithinAt.mul (F_differentiableOn hS s hs)).sub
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
      rw [F_eq hS hs1, mul_div_cancel₀ _ hζ]
    simp only [hΦ, Pi.zero_apply, ZetaContinuation.riemannZeta₁_eq hs1']
    linear_combination (s - 1) * key
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    (show (2 : ℂ) ∈ U by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) hΦ0
  have hval := hEq (show s ∈ U from hs)
  simp only [hΦ, Pi.zero_apply, ZetaContinuation.riemannZeta₁_eq hs1] at hval
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have : (s - 1) * (riemannZeta s * F s - riemannZeta (2 * s)) = 0 := by linear_combination hval
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
/-- Every critical-line zero is simple, given the bound. -/
lemma analyticOrderAt_eq_one_of_re {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : ρ.re = 1 / 2) :
    analyticOrderAt riemannZeta ρ = 1 := by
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
  obtain ⟨K, hK0, hK⟩ := norm_F_le hS
  exact analyticOrderAt_eq_one_of_mul hK0 hK (fun s hs hs1 => zeta_mul_F hS hs hs1) hZ hZ0 hρ hre

end Bound

/-! ### The bound from an eventual sign of `L(N)` -/

lemma riemannZeta₁_ne_zero {σ : ℝ} (hσ : 0 < σ) : riemannZeta₁ σ ≠ 0 := by
  rcases lt_trichotomy σ 1 with h1 | rfl | h1
  · have hx1 : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [ZetaContinuation.riemannZeta₁_eq hx1]
    exact mul_ne_zero (sub_ne_zero.mpr hx1) (RealZeros.riemannZeta_ne_zero_of_mem_Ioo hσ h1)
  · simp
  · have hx1 : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [ZetaContinuation.riemannZeta₁_eq hx1]
    exact mul_ne_zero (sub_ne_zero.mpr hx1)
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using h1))

variable (N₀ : ℕ) (ε : ℝ)

/-- `Y(σ) = h(2σ)(σ − 1)/(2σ h(σ)) − (σ − 1/2)(E(σ)/σ + L(P, σ + 1))`, with
`(σ − 1/2) L(b, σ + 1) = ε Y(σ)`. -/
def Y (σ : ℝ) : ℂ :=
  riemannZeta₁ (2 * σ) * ((σ : ℂ) - 1) / (2 * σ * riemannZeta₁ σ) -
    ((σ : ℂ) - 1 / 2) * (Polya.E σ / σ + LSeries (Polya.P N₀) ((σ : ℂ) + 1))

lemma Y_continuousOn : ContinuousOn (Y N₀) (Set.Icc (1 / 2) (3 / 2)) := by
  have hE : ContinuousOn (fun σ : ℝ => Polya.E σ) (Set.Icc (1 / 2) (3 / 2)) :=
    Polya.E_differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun σ hσ => by show (0 : ℝ) < (σ : ℂ).re; simp; linarith [hσ.1]
  have hP : Continuous fun σ : ℝ => LSeries (Polya.P N₀) ((σ : ℂ) + 1) :=
    (Polya.P_differentiable N₀).continuous.comp (by fun_prop)
  have hh : Continuous fun σ : ℝ => riemannZeta₁ (σ : ℂ) :=
    differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal
  have hh2 : Continuous fun σ : ℝ => riemannZeta₁ (2 * (σ : ℂ)) :=
    differentiable_riemannZeta₁.continuous.comp (by fun_prop)
  refine ((hh2.mul (by fun_prop)).continuousOn.div ((continuous_const.mul
    Complex.continuous_ofReal).mul hh).continuousOn fun σ hσ => ?_).sub
    ((Continuous.continuousOn (by fun_prop)).mul ((hE.div Complex.continuous_ofReal.continuousOn
      fun σ hσ => ?_).add hP.continuousOn))
  · have h0 : (0 : ℝ) < σ := by linarith [hσ.1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast h0.ne'))
      (riemannZeta₁_ne_zero h0)
  · have h0 : (0 : ℝ) < σ := by linarith [hσ.1]
    exact_mod_cast h0.ne'

lemma Y_eq (hε : ε ≠ 0) (habs : abscissaOfAbsConv (Polya.B N₀ ε) ≤ ((3 / 2 : ℝ) : EReal))
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    ((σ : ℂ) - 1 / 2) * LSeries (Polya.B N₀ ε) ((σ : ℂ) + 1) = ε * Y N₀ σ := by
  have h0 := Polya.Φ_eqOn_zero N₀ ε hε le_rfl habs
    (show (σ : ℂ) + 1 ∈ {w : ℂ | (3 / 2 : ℝ) < w.re} by simp; linarith)
  simp only [Polya.Φ, Pi.zero_apply, add_sub_cancel_right] at h0
  have h2 : (2 * (σ : ℂ)) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hσ0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (show σ ≠ 0 by linarith)
  have hh := riemannZeta₁_ne_zero (show 0 < σ by linarith)
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hinv : (ε : ℂ) * (ε : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hε'
  have h0' : ((ε : ℂ) * LSeries (Polya.P N₀) ((σ : ℂ) + 1) + LSeries (Polya.B N₀ ε) ((σ : ℂ) + 1)) *
      σ * riemannZeta₁ σ + ε * Polya.E σ * riemannZeta₁ σ -
      ε * riemannZeta (2 * σ) * ((σ : ℂ) - 1) = 0 := by
    linear_combination (ε : ℂ) * h0 -
      (LSeries (Polya.B N₀ ε) ((σ : ℂ) + 1) * σ * riemannZeta₁ σ) * hinv
  rw [Y, ZetaContinuation.riemannZeta₁_eq h2]
  generalize riemannZeta (2 * (σ : ℂ)) = z at h0' ⊢
  field_simp
  linear_combination (2 * (σ : ℂ) - 1) * h0'

lemma b_zero : Polya.b N₀ ε 0 = 0 := by simp [Polya.b, Lr]

lemma term_B {σ : ℝ} (n : ℕ) :
    term (Polya.B N₀ ε) ((σ : ℂ) + 1) n = ((Polya.b N₀ ε n * (n : ℝ) ^ (-σ - 1) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [b_zero]
  rw [term_of_ne_zero hn, Polya.B, show (-σ - 1 : ℝ) = -(σ + 1) by ring,
    Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv, ofReal_div,
    ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  rfl

/-- If `b ≥ 0`, `∑ |L(n)| n^{−σ−1} ≤ K/(σ − 1/2)` for `1/2 < σ ≤ 3/2`. -/
lemma sum_abs_le (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ Polya.b N₀ ε n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 3 / 2 →
      Summable (fun n : ℕ => |Lr n| * (n : ℝ) ^ (-σ - 1)) ∧
        ∑' n : ℕ, |Lr n| * (n : ℝ) ^ (-σ - 1) ≤ K / (σ - 1 / 2) := by
  have habs := Polya.abscissa_B_le_three_halves N₀ ε hε hb
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (Y_continuousOn N₀)
  set C' := max C 0 with hC'
  refine ⟨N₀ + C', by positivity, fun σ hσ hσ3 => ?_⟩
  have hδ : 0 < σ - 1 / 2 := by linarith
  have hBs : LSeriesSummable (Polya.B N₀ ε) ((σ : ℂ) + 1) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs.trans_lt (by
      simp only [add_re, ofReal_re, one_re]; exact_mod_cast (show (3 / 2 : ℝ) < σ + 1 by linarith)))
  have hsr : Summable fun n : ℕ => Polya.b N₀ ε n * (n : ℝ) ^ (-σ - 1) := by
    have : Summable fun n : ℕ => ((Polya.b N₀ ε n * (n : ℝ) ^ (-σ - 1) : ℝ) : ℂ) :=
      hBs.congr fun n => term_B N₀ ε n
    exact Complex.summable_ofReal.mp this
  set S := ∑' n : ℕ, Polya.b N₀ ε n * (n : ℝ) ^ (-σ - 1) with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun n => mul_nonneg (hb n) (by positivity)
  have hLB : LSeries (Polya.B N₀ ε) ((σ : ℂ) + 1) = (S : ℂ) := by
    rw [LSeries, hSdef, Complex.ofReal_tsum]
    exact tsum_congr fun n => term_B N₀ ε n
  have hY := Y_eq N₀ ε hε habs hσ
  rw [hLB] at hY
  have hn := congrArg norm hY
  rw [norm_mul, norm_mul, show (σ : ℂ) - 1 / 2 = ((σ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hδ, abs_of_nonneg hS0] at hn
  have hYb : ‖Y N₀ σ‖ ≤ C' := (hC σ ⟨hσ.le, hσ3⟩).trans (le_max_left _ _)
  have hSle : S ≤ |ε| * C' / (σ - 1 / 2) := by
    rw [le_div_iff₀ hδ]
    calc S * (σ - 1 / 2) = |ε| * ‖Y N₀ σ‖ := by rw [← hn]; ring
      _ ≤ |ε| * C' := by gcongr
  have hε0 : 0 < |ε| := abs_pos.mpr hε
  set I : ℕ → ℝ := fun n => if n < N₀ then 1 else 0 with hI
  have hIs : Summable I := summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn => by
    simp only [Finset.mem_range] at hn; simp [hI, hn]
  have hIt : ∑' n, I n = N₀ := by
    rw [tsum_eq_sum (s := Finset.range N₀) fun n hn => by
      simp only [Finset.mem_range] at hn; simp [hI, hn]]
    rw [Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)]
    simp
  have hpt : ∀ n : ℕ, |Lr n| * (n : ℝ) ^ (-σ - 1) ≤
      I n + |ε|⁻¹ * (Polya.b N₀ ε n * (n : ℝ) ^ (-σ - 1)) := by
    intro n
    by_cases hn : n < N₀
    · have hb0 : Polya.b N₀ ε n = 0 := by simp [Polya.b, hn]
      simp only [hI, if_pos hn, hb0, zero_mul, mul_zero, add_zero]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [Real.zero_rpow (show (-σ - 1 : ℝ) ≠ 0 by linarith)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have hn0' : (0 : ℝ) < n := by linarith
      calc |Lr n| * (n : ℝ) ^ (-σ - 1) ≤ n * (n : ℝ) ^ (-σ - 1) :=
            mul_le_mul_of_nonneg_right (abs_Lr_le n) (by positivity)
        _ = (n : ℝ) ^ (1 + (-σ - 1)) := by rw [Real.rpow_add hn0', Real.rpow_one]
        _ = (n : ℝ) ^ (-σ) := by congr 1; ring
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    · have hbn : Polya.b N₀ ε n = ε * Lr n := by simp [Polya.b, hn]
      have hpos : 0 ≤ ε * Lr n := hbn ▸ hb n
      simp only [hI, if_neg hn, zero_add, hbn]
      rw [← abs_of_nonneg hpos, abs_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hε0.ne',
        one_mul]
  have hR : Summable fun n => I n + |ε|⁻¹ * (Polya.b N₀ ε n * (n : ℝ) ^ (-σ - 1)) :=
    hIs.add (hsr.mul_left _)
  have hL : Summable fun n : ℕ => |Lr n| * (n : ℝ) ^ (-σ - 1) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hpt hR
  refine ⟨hL, ?_⟩
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hN : (N₀ : ℝ) ≤ N₀ / (σ - 1 / 2) := by
    rw [le_div_iff₀ hδ]; nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  calc ∑' n : ℕ, |Lr n| * (n : ℝ) ^ (-σ - 1)
      ≤ ∑' n : ℕ, (I n + |ε|⁻¹ * (Polya.b N₀ ε n * (n : ℝ) ^ (-σ - 1))) :=
        hL.tsum_le_tsum hpt hR
    _ = N₀ + |ε|⁻¹ * S := by rw [hIs.tsum_add (hsr.mul_left _), hIt, tsum_mul_left]
    _ ≤ N₀ / (σ - 1 / 2) + |ε|⁻¹ * (|ε| * C' / (σ - 1 / 2)) := by gcongr
    _ = (N₀ + C') / (σ - 1 / 2) := by field_simp

/-! ### The theorems -/

/-- **If `ε · L(N) ≥ 0` for all `N ≥ N₀` (some `ε ≠ 0`), every zero `ρ` of ζ with `Re ρ > 0` is
simple**, `L(N) = ∑_{n ≤ N} λ(n)`. -/
theorem analyticOrderAt_eq_one_of_eventually_sign {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (h : ∀ N, N₀ ≤ N → 0 ≤ ε * ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ)) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) : analyticOrderAt riemannZeta ρ = 1 := by
  have hb : ∀ n, 0 ≤ Polya.b N₀ ε n := by
    intro n
    simp only [Polya.b]
    split_ifs with hn
    · exact le_rfl
    · rw [← Lr_eq_icc]; exact h n (not_lt.mp hn)
  have hRH := Polya.riemannHypothesis_of_eventually_sign hε h
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) hρ
  have hre := hRH ρ hρ (by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; linarith
    linarith) hρ1
  exact analyticOrderAt_eq_one_of_re (sum_abs_le N₀ ε hε hb) hρ hre

/-- **Pólya's conjecture implies that the zeros of ζ are simple**: if `L(N) ≤ 0` for all
`N ≥ N₀`, every zero `ρ` of ζ with `Re ρ > 0` is simple. -/
theorem analyticOrderAt_eq_one_of_polya {N₀ : ℕ}
    (h : ∀ N, N₀ ≤ N → ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ) ≤ 0) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) : analyticOrderAt riemannZeta ρ = 1 :=
  analyticOrderAt_eq_one_of_eventually_sign (ε := -1) (by norm_num)
    (fun N hN => by linarith [h N hN]) hρ hρ0

/-- If `L(N) ≥ 0` for all `N ≥ N₀`, every zero `ρ` of ζ with `Re ρ > 0` is simple. -/
theorem analyticOrderAt_eq_one_of_liouville_nonneg {N₀ : ℕ}
    (h : ∀ N, N₀ ≤ N → 0 ≤ ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ)) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) : analyticOrderAt riemannZeta ρ = 1 :=
  analyticOrderAt_eq_one_of_eventually_sign (ε := 1) one_ne_zero
    (fun N hN => by linarith [h N hN]) hρ hρ0

end LeanClassics.PolyaSimple
