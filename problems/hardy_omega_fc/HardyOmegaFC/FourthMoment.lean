import Mathlib
import LeanClassics.DensityMeanSquare
import LeanClassics.ZetaMeanSquare

/-!
# Hardy Ω, rung D3: the fourth moment of `ζ` is large right of the critical line

For `5/8 ≤ σ ≤ 3/4` and `T ≥ 1`:

  `‖∫_T^{2T} ζ(σ + it) dt − T‖ ≤ 40 T^{3/4}`                         (`first_moment`),

and for `T ≥ 80⁴`:

  `T / 16 ≤ ∫_T^{2T} ‖ζ(σ + it)‖⁴ dt`  and  `T / 16 ≤ ∫_T^{2T} ‖ζ(σ − it)‖⁴ dt`
                                         (`fourth_moment_ge`, `fourth_moment_ge_neg`).

Proof of the first moment. Euler–Maclaurin at `N = ⌈T²⌉` (`LeanClassics.Density.zeta_split`):
`ζ(s) = ∑_{n ≤ N} n^{−s} − N^{1−s}/(1−s) − N^{−s}/2 + s·R_N(s)` with
`‖R_N(s)‖ ≤ N^{−σ}/(2σ)` (`norm_tailFn_le`, from `|⌊x⌋ + 1/2 − x| ≤ 1/2`). Integrated over `[T, 2T]`: the term
`n = 1` gives `T`; each `n ≥ 2` gives at most `4 n^{−σ}/log 2` (`norm_integral_exp_Icc_le`), and
`∑_{2 ≤ n ≤ N} n^{−5/8} ≤ (8/3) N^{3/8}` (`sum_rpow_le`); the other three terms are `O(T^{3/4})` because
`T² ≤ N ≤ 2T²` and `σ ≥ 5/8`. Then `∫‖ζ‖ ≥ ‖∫ζ‖ ≥ T/2` and Cauchy–Schwarz twice
(`sq_integral_le`: `(∫f)² ≤ (b − a) ∫f²`) give `∫‖ζ‖⁴ ≥ (T/2)⁴ / T³`.

Negative `t` by `riemannZeta_conj`. Constants are not sharp. No hypotheses beyond the stated ranges.
-/

open Complex MeasureTheory Set
open scoped Real Interval

noncomputable section

namespace DirichletDivisorProblem.HardyD3

open LeanClassics.Density (zeta_split tailFn line_ne_one)
open LeanClassics.ZetaMeanSquare (norm_integral_exp_le term_eq)

/-- The Euler–Maclaurin remainder is at most `N^{−σ}/(2σ)` pointwise. -/
lemma norm_tailFn_le {σ N : ℝ} (hσ : 0 < σ) (hN : 0 < N) (t : ℝ) :
    ‖tailFn N σ t‖ ≤ N ^ (-σ) / (2 * σ) := by
  unfold tailFn
  have hint : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * x ^ (-σ - 1)) (Ioi N) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN).const_mul _
  calc _ ≤ ∫ x in Ioi N, (1 / 2 : ℝ) * x ^ (-σ - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans hN hx
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hre : ((σ : ℂ) + t * I + 1).re = σ + 1 := by simp
        rw [hre]
        have hfl : ‖((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))‖ ≤ 1 / 2 := by
          have e : ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) = (((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ) := by
            push_cast; ring
          rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
          have h1 := Int.floor_le x
          have h2 := Int.lt_floor_add_one x
          constructor <;> linarith
        have hpos : 0 < x ^ (σ + 1) := Real.rpow_pos_of_pos hx0 _
        rw [show x ^ (-σ - 1) = (x ^ (σ + 1))⁻¹ by rw [← Real.rpow_neg hx0.le, neg_add'] ]
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hfl (inv_nonneg.mpr hpos.le)
    _ = N ^ (-σ) / (2 * σ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hN]
        have : -σ - 1 + 1 = -σ := by ring
        rw [this]
        field_simp

/-- `‖∫_a^b e^{ict} dt‖ ≤ 4/|c|`. -/
lemma norm_integral_exp_Icc_le {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, cexp ((c : ℂ) * t * I)‖ ≤ 4 / |c| := by
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun t : ℝ => cexp ((c : ℂ) * t * I)) volume x y :=
    fun x y => (by fun_prop : Continuous fun t : ℝ => cexp ((c : ℂ) * t * I)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)]
  calc _ ≤ ‖∫ t in (0 : ℝ)..b, cexp ((c : ℂ) * t * I)‖ +
          ‖∫ t in (0 : ℝ)..a, cexp ((c : ℂ) * t * I)‖ := norm_sub_le _ _
    _ ≤ 2 / |c| + 2 / |c| := add_le_add (norm_integral_exp_le hc b) (norm_integral_exp_le hc a)
    _ = 4 / |c| := by ring

/-- `∑_{1 ≤ i < N} (i + 1)^{−a} ≤ N^{1−a}/(1 − a)` for `0 < a < 1`. -/
lemma sum_rpow_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Ico 1 N, ((i : ℝ) + 1) ^ (-a) ≤ (N : ℝ) ^ (1 - a) / (1 - a) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-a)) (Icc ((1 : ℕ) : ℝ) ((N : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    simp only [Set.mem_Icc, Nat.cast_one] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)
  have hint := AntitoneOn.sum_le_integral_Ico hN hanti
  push_cast at hint
  refine hint.trans ?_
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, show -a + 1 = 1 - a by ring]
  have : 0 < 1 - a := by linarith
  exact div_le_div_of_nonneg_right (by linarith) this.le

/-- Cauchy–Schwarz on an interval: `(∫_a^b f)² ≤ (b − a) ∫_a^b f²`. -/
lemma sq_integral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  set L := b - a with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set I1 := ∫ x in a..b, f x
  set I2 := ∫ x in a..b, f x ^ 2
  set m := I1 / L with hm
  have hnn : 0 ≤ ∫ x in a..b, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hexp : ∫ x in a..b, (f x - m) ^ 2 = I2 - 2 * m * I1 + m ^ 2 * L := by
    have e : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - (2 * m) * f x) + m ^ 2 := by
      funext x; ring
    rw [e, intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hmL : m * L = I1 := by rw [hm]; field_simp
  have e2 : I2 - 2 * m * I1 + m ^ 2 * L = I2 - m ^ 2 * L := by rw [← hmL]; ring
  have : m ^ 2 * L ≤ I2 := by linarith
  calc I1 ^ 2 = (m * L) ^ 2 := by rw [hmL]
    _ = L * (m ^ 2 * L) := by ring
    _ ≤ L * I2 := mul_le_mul_of_nonneg_left this hL0.le

/-- `N^e ≤ 2 T^{3/4}` for `1 ≤ N ≤ 2T²`, `e ≤ 3/8`. -/
lemma rpow_le_of_le_two_sq {T N e : ℝ} (hT : 1 ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2)
    (he : e ≤ 3 / 8) : N ^ e ≤ 2 * T ^ ((3 : ℝ) / 4) := by
  have hT0 : 0 ≤ T := by linarith
  calc N ^ e ≤ N ^ ((3 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hN1 he
    _ ≤ (2 * T ^ 2) ^ ((3 : ℝ) / 8) := Real.rpow_le_rpow (by linarith) hN (by norm_num)
    _ = 2 ^ ((3 : ℝ) / 8) * T ^ ((3 : ℝ) / 4) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast T 2,
          ← Real.rpow_mul hT0]
        norm_num
    _ ≤ 2 * T ^ ((3 : ℝ) / 4) := by
        gcongr
        calc (2 : ℝ) ^ ((3 : ℝ) / 8) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2

/-- `N^{−σ} ≤ T^{−5/4}` for `N ≥ T² ≥ 1`, `σ ≥ 5/8`. -/
lemma rpow_neg_le {T N σ : ℝ} (hT : 1 ≤ T) (hN : T ^ 2 ≤ N) (hσ : 5 / 8 ≤ σ) :
    N ^ (-σ) ≤ T ^ (-(5 : ℝ) / 4) := by
  have hT0 : 0 ≤ T := by linarith
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hN1 : 1 ≤ N := le_trans hT2 hN
  calc N ^ (-σ) ≤ N ^ (-(5 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    _ ≤ (T ^ 2) ^ (-(5 : ℝ) / 8) := Real.rpow_le_rpow_of_nonpos (by positivity) hN (by norm_num)
    _ = T ^ (-(5 : ℝ) / 4) := by
        rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT0]
        norm_num

lemma continuousOn_zeta_line (σ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => riemannZeta ((σ : ℂ) + t * I)) (uIcc a b) := by
  intro t ht
  rw [uIcc_of_le hab] at ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
  have h1 : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
  have h2 : ContinuousAt riemannZeta ((σ : ℂ) + t * I) :=
    (differentiableAt_riemannZeta (line_ne_one ht0)).continuousAt
  exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ : ℂ) + t * I) h2 h1).continuousWithinAt

/-- **First moment of `ζ` right of the critical line.** For `5/8 ≤ σ ≤ 3/4` and `T ≥ 1`,
`‖∫_T^{2T} ζ(σ + it) dt − T‖ ≤ 40 T^{3/4}`. -/
theorem first_moment {σ : ℝ} (hσ1 : 5 / 8 ≤ σ) (hσ2 : σ ≤ 3 / 4) {T : ℝ} (hT : 1 ≤ T) :
    ‖(∫ t in T..2 * T, riemannZeta ((σ : ℂ) + t * I)) - T‖ ≤ 40 * T ^ ((3 : ℝ) / 4) := by
  have hT0 : 0 < T := by linarith
  have hTT : T ≤ 2 * T := by linarith
  set θ := T ^ ((3 : ℝ) / 4) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set ρ := T ^ (-(5 : ℝ) / 4) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hTTρ : T * T * ρ = θ := by
    rw [hρ, hθ, show ((3 : ℝ) / 4) = 1 + 1 + (-(5 : ℝ) / 4) by norm_num, Real.rpow_add hT0,
      Real.rpow_add hT0, Real.rpow_one]
  -- the cut-off `N = ⌈T²⌉`
  set N : ℕ := ⌈T ^ 2⌉₊ with hNdef
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hNlo : T ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ 2 * T ^ 2 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ T ^ 2)
    linarith
  have hN1 : (1 : ℝ) ≤ N := le_trans hT2 hNlo
  have hNpos : 0 < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN1)
  have hNR : (0 : ℝ) < N := by linarith
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  -- the pieces
  set Z : ℝ → ℂ := fun t => riemannZeta ((σ : ℂ) + t * I) with hZ
  set A : ℝ → ℂ := fun t => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) with hA
  set B : ℝ → ℂ := fun t => (-((N : ℂ) ^ (1 - ((σ : ℂ) + t * I)))) / (1 - ((σ : ℂ) + t * I))
    with hB
  set C : ℝ → ℂ := fun t => (-((N : ℂ) ^ (-((σ : ℂ) + t * I)))) / 2 with hC
  have hmem : ∀ t ∈ uIcc T (2 * T), T ≤ t ∧ t ≤ 2 * T := fun t ht => by
    rw [uIcc_of_le hTT] at ht; exact ht
  have hmem' : ∀ t ∈ Ι T (2 * T), T ≤ t ∧ t ≤ 2 * T := fun t ht => by
    rw [uIoc_of_le hTT] at ht; exact ⟨ht.1.le, ht.2⟩
  have hsub1 : ∀ t : ℝ, t ≠ 0 → 1 - ((σ : ℂ) + t * I) ≠ 0 := fun t ht =>
    sub_ne_zero.mpr (line_ne_one ht).symm
  -- integrability
  have hZi : IntervalIntegrable Z volume T (2 * T) :=
    (continuousOn_zeta_line σ hT0 hTT).intervalIntegrable
  have hterm : ∀ n : ℕ, (fun t : ℝ => 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)) = fun t : ℝ =>
      ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) * cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) :=
    fun n => funext (term_eq n σ)
  have htermi : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ => 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I))
      volume T (2 * T) := fun n => by
    rw [hterm n]; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hAi : IntervalIntegrable A volume T (2 * T) := by
    have := IntervalIntegrable.sum (Finset.range N) fun n _ => htermi n
    convert this using 1
    funext t; simp [hA]
  have hBi : IntervalIntegrable B volume T (2 * T) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div ?_ (by fun_prop) fun t ht => hsub1 t (by linarith [(hmem t ht).1])
    exact (Continuous.const_cpow (by fun_prop) (Or.inl hNC)).neg.continuousOn
  have hCi : IntervalIntegrable C volume T (2 * T) :=
    ((Continuous.const_cpow (by fun_prop) (Or.inl hNC)).neg.div_const _).intervalIntegrable _ _
  -- split
  have hsplit : (∫ t in T..2 * T, Z t) - T = ((∫ t in T..2 * T, A t) - T) + (∫ t in T..2 * T, B t)
      + (∫ t in T..2 * T, C t) + ∫ t in T..2 * T, (Z t - A t - B t - C t) := by
    rw [intervalIntegral.integral_sub ((hZi.sub hAi).sub hBi) hCi,
      intervalIntegral.integral_sub (hZi.sub hAi) hBi, intervalIntegral.integral_sub hZi hAi]
    ring
  have hlen : |2 * T - T| = T := by rw [show 2 * T - T = T by ring, abs_of_pos hT0]
  -- the Dirichlet polynomial
  have hAb : ‖(∫ t in T..2 * T, A t) - T‖ ≤ 32 * θ := by
    have e1 : (∫ t in T..2 * T, A t) = ∑ n ∈ Finset.range N,
        ∫ t in T..2 * T, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) :=
      intervalIntegral.integral_finsetSum fun n _ => htermi n
    rw [e1, Finset.sum_range_eq_add_Ico _ hNpos]
    have e0 : (∫ t in T..2 * T, 1 / (((0 : ℕ) : ℂ) + 1) ^ ((σ : ℂ) + t * I)) = T := by
      simp only [Nat.cast_zero, zero_add, one_cpow, div_one, intervalIntegral.integral_const]
      rw [Complex.real_smul, mul_one]
      push_cast; ring
    rw [e0, add_sub_cancel_left]
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hb : ∀ n ∈ Finset.Ico 1 N,
        ‖∫ t in T..2 * T, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ≤
          (4 / Real.log 2) * ((n : ℝ) + 1) ^ (-(5 : ℝ) / 8) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hlogpos : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlog0 : 0 < Real.log 2 := by linarith
      have hc : -Real.log ((n : ℝ) + 1) ≠ 0 := by linarith
      rw [hterm n, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc ((n : ℝ) + 1) ^ (-σ) * ‖∫ t in T..2 * T,
              cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I)‖
          ≤ ((n : ℝ) + 1) ^ (-(5 : ℝ) / 8) * (4 / Real.log 2) := by
            have hn1' : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
            have hp : ((n : ℝ) + 1) ^ (-σ) ≤ ((n : ℝ) + 1) ^ (-(5 : ℝ) / 8) :=
              Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
            have hi : ‖∫ t in T..2 * T, cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I)‖ ≤
                4 / Real.log 2 := by
              refine (norm_integral_exp_Icc_le hc _ _).trans ?_
              rw [abs_neg, abs_of_pos (by linarith)]
              exact div_le_div_of_nonneg_left (by norm_num) hlog0 hlogpos
            exact mul_le_mul hp hi (norm_nonneg _) (by positivity)
        _ = (4 / Real.log 2) * ((n : ℝ) + 1) ^ (-(5 : ℝ) / 8) := by ring
    calc _ ≤ ∑ n ∈ Finset.Ico 1 N, ‖∫ t in T..2 * T, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 N, (4 / Real.log 2) * ((n : ℝ) + 1) ^ (-(5 : ℝ) / 8) :=
          Finset.sum_le_sum hb
      _ = (4 / Real.log 2) * ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) + 1) ^ (-(5 / 8 : ℝ)) := by
          rw [Finset.mul_sum]; norm_num
      _ ≤ (4 / Real.log 2) * ((N : ℝ) ^ (1 - 5 / 8 : ℝ) / (1 - 5 / 8)) := by
          gcongr
          exact sum_rpow_le (by norm_num) (by norm_num) (by exact_mod_cast hNpos)
      _ ≤ (4 / Real.log 2) * ((2 * θ) / (1 - 5 / 8)) := by
          gcongr
          exact rpow_le_of_le_two_sq hT hN1 hNhi (by norm_num)
      _ ≤ 32 * θ := by
          rw [div_mul_div_comm, div_le_iff₀ (by linarith)]
          nlinarith
  -- `N^{1−s}/(1−s)`
  have hBb : ‖∫ t in T..2 * T, B t‖ ≤ 2 * θ := by
    have hpt : ∀ t ∈ Ι T (2 * T), ‖B t‖ ≤ 2 * θ / T := by
      intro t ht
      obtain ⟨h1, -⟩ := hmem' t ht
      have hne := hsub1 t (by linarith)
      simp only [hB, norm_div, norm_neg]
      rw [Complex.norm_natCast_cpow_of_pos hNpos]
      have hre : (1 - ((σ : ℂ) + t * I)).re = 1 - σ := by simp
      have him : T ≤ ‖1 - ((σ : ℂ) + t * I)‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp; rw [abs_of_pos (by linarith)]; exact h1
      rw [hre]
      gcongr
      exact rpow_le_of_le_two_sq hT hN1 hNhi (by linarith)
    calc _ ≤ 2 * θ / T * |2 * T - T| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 2 * θ := by rw [hlen]; field_simp
  -- `N^{−s}/2`
  have hCb : ‖∫ t in T..2 * T, C t‖ ≤ θ := by
    have hpt : ∀ t ∈ Ι T (2 * T), ‖C t‖ ≤ ρ := by
      intro t _
      simp only [hC, norm_div, norm_neg]
      rw [Complex.norm_natCast_cpow_of_pos hNpos]
      have hre : (-((σ : ℂ) + t * I)).re = -σ := by simp
      rw [hre]
      have := rpow_neg_le hT hNlo hσ1
      have h0 : 0 ≤ (N : ℝ) ^ (-σ) := by positivity
      simp only [RCLike.norm_ofNat]
      linarith
    calc _ ≤ ρ * |2 * T - T| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = T * ρ := by rw [hlen]; ring
      _ ≤ T * T * ρ := by nlinarith
      _ = θ := hTTρ
  -- the remainder `s R_N(s)`
  have hDb : ‖∫ t in T..2 * T, (Z t - A t - B t - C t)‖ ≤ 3 * θ := by
    have hpt : ∀ t ∈ Ι T (2 * T), ‖Z t - A t - B t - C t‖ ≤ 3 * T * ρ := by
      intro t ht
      obtain ⟨h1, h2⟩ := hmem' t ht
      have ht0 : t ≠ 0 := by linarith
      have e : Z t - A t - B t - C t = ((σ : ℂ) + t * I) * tailFn N σ t := by
        simp only [hZ, hA, hB, hC]
        rw [zeta_split (by linarith) ht0 hNpos]
        ring
      rw [e, norm_mul]
      have hs : ‖(σ : ℂ) + t * I‖ ≤ 3 * T := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have hR : ‖tailFn N σ t‖ ≤ ρ := by
        refine (norm_tailFn_le (by linarith) hNR t).trans ?_
        have := rpow_neg_le hT hNlo hσ1
        have h0 : 0 ≤ (N : ℝ) ^ (-σ) := by positivity
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc _ ≤ (3 * T) * ρ := mul_le_mul hs hR (norm_nonneg _) (by linarith)
        _ = 3 * T * ρ := rfl
    calc _ ≤ 3 * T * ρ * |2 * T - T| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 3 * (T * T * ρ) := by rw [hlen]; ring
      _ = 3 * θ := by rw [hTTρ]
  rw [hsplit]
  calc _ ≤ ‖(∫ t in T..2 * T, A t) - T‖ + ‖∫ t in T..2 * T, B t‖ + ‖∫ t in T..2 * T, C t‖ +
        ‖∫ t in T..2 * T, (Z t - A t - B t - C t)‖ := norm_add₄_le
    _ ≤ 32 * θ + 2 * θ + θ + 3 * θ := by gcongr
    _ ≤ 40 * θ := by linarith

/-- **Fourth moment of `ζ` right of the critical line, lower bound.** For `5/8 ≤ σ ≤ 3/4` and
`T ≥ 80⁴`, `T/16 ≤ ∫_T^{2T} ‖ζ(σ + it)‖⁴ dt`. -/
theorem fourth_moment_ge {σ : ℝ} (hσ1 : 5 / 8 ≤ σ) (hσ2 : σ ≤ 3 / 4) {T : ℝ}
    (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 16 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 4 := by
  have hT1 : 1 ≤ T := le_trans (by norm_num) hT
  have hT0 : 0 < T := by linarith
  have hTT : T ≤ 2 * T := by linarith
  set θ := T ^ ((3 : ℝ) / 4) with hθ
  -- `80 θ ≤ T`
  have h80 : 80 * θ ≤ T := by
    have hq : (80 : ℝ) ≤ T ^ ((1 : ℝ) / 4) := by
      calc (80 : ℝ) = ((80 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ T ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have e : T = T ^ ((1 : ℝ) / 4) * θ := by
      rw [hθ, ← Real.rpow_add hT0]; norm_num
    have hθ0 : 0 ≤ θ := by positivity
    calc 80 * θ ≤ T ^ ((1 : ℝ) / 4) * θ := mul_le_mul_of_nonneg_right hq hθ0
      _ = T := e.symm
  set Z : ℝ → ℂ := fun t => riemannZeta ((σ : ℂ) + t * I) with hZ
  have hc := continuousOn_zeta_line σ hT0 hTT
  -- `∫ ‖ζ‖ ≥ T/2`
  have h1 := first_moment hσ1 hσ2 hT1
  have hI : T / 2 ≤ ∫ t in T..2 * T, ‖Z t‖ := by
    have hnorm : ‖(∫ t in T..2 * T, Z t)‖ ≤ ∫ t in T..2 * T, ‖Z t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hTT
    have hrev : ‖((T : ℝ) : ℂ)‖ - ‖(∫ t in T..2 * T, Z t)‖ ≤ ‖(∫ t in T..2 * T, Z t) - T‖ := by
      have := norm_sub_norm_le ((T : ℝ) : ℂ) (∫ t in T..2 * T, Z t)
      rwa [norm_sub_rev] at this
    rw [Complex.norm_real, Real.norm_of_nonneg hT0.le] at hrev
    linarith
  -- Cauchy–Schwarz twice
  have hg : IntervalIntegrable (fun t => ‖Z t‖) volume T (2 * T) := hc.norm.intervalIntegrable
  have hg2 : IntervalIntegrable (fun t => ‖Z t‖ ^ 2) volume T (2 * T) :=
    (hc.norm.pow 2).intervalIntegrable
  have hg4 : IntervalIntegrable (fun t => (‖Z t‖ ^ 2) ^ 2) volume T (2 * T) :=
    ((hc.norm.pow 2).pow 2).intervalIntegrable
  have cs1 := sq_integral_le hTT hg hg2
  have cs2 := sq_integral_le hTT hg2 hg4
  have e4 : (∫ t in T..2 * T, (‖Z t‖ ^ 2) ^ 2) = ∫ t in T..2 * T, ‖Z t‖ ^ 4 := by
    congr 1; funext t; ring
  rw [e4, show 2 * T - T = T by ring] at cs2
  rw [show 2 * T - T = T by ring] at cs1
  set J1 := ∫ t in T..2 * T, ‖Z t‖
  set J2 := ∫ t in T..2 * T, ‖Z t‖ ^ 2
  set J4 := ∫ t in T..2 * T, ‖Z t‖ ^ 4
  have hJ1 : 0 ≤ J1 := by linarith
  have hsq : (T / 2) ^ 2 ≤ J1 ^ 2 := pow_le_pow_left₀ (by linarith) hI 2
  have hJ2 : (T / 2) ^ 2 ≤ T * J2 := le_trans hsq cs1
  have hJ2' : T / 4 ≤ J2 := by nlinarith
  have hJ4 : (T / 4) ^ 2 ≤ T * J4 := le_trans (pow_le_pow_left₀ (by linarith) hJ2' 2) cs2
  nlinarith

/-- `ζ(σ − it)` has the same norm as `ζ(σ + it)` (`riemannZeta_conj`). -/
lemma norm_zeta_neg (σ t : ℝ) :
    ‖riemannZeta ((σ : ℂ) - t * I)‖ = ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  have e : (σ : ℂ) - t * I = (starRingEnd ℂ) ((σ : ℂ) + t * I) := by
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [e, riemannZeta_conj, Complex.norm_conj]

/-- **Fourth moment at negative height** (the shape `ζ(1 − s)`, `s = 1/4 + ε + it`, that D2 produces). -/
theorem fourth_moment_ge_neg {σ : ℝ} (hσ1 : 5 / 8 ≤ σ) (hσ2 : σ ≤ 3 / 4) {T : ℝ}
    (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 16 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) - t * I)‖ ^ 4 := by
  simp_rw [norm_zeta_neg]
  exact fourth_moment_ge hσ1 hσ2 hT

end DirichletDivisorProblem.HardyD3
