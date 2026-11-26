import LeanClassics.ChebyshevMod4Real
import LeanClassics.ChebyshevMod4Ingham
import LeanClassics.PiLiOmega

/-!
# Landau's method on `L(s, χ₄)`: the prime race modulo 4 changes sign infinitely often, with no hypothesis

Rung R1c of the mod-4 Chebyshev-bias ladder (`chebyshev-bias-mod4-2026-11-26/).

`LFunction_chi4_ne_zero_of_bound`: let `0 ≤ θ < 1`, `ε ≠ 0`, `c` real, and suppose
`c n^θ + ε PiChi(n) ≥ 0` for all `n ≥ N₀`, where `PiChi(n) = Σ_{k ≤ n} χ₄(k) Λ(k)/log k`. Then
`L(s, χ₄) ≠ 0` for `Re s > θ`. This is the port of `PiLiOmega.riemannZeta_ne_zero_of_bound` (Landau 1905)
from `ζ` to `L(s, χ₄)`, and it is simpler: `L(s, χ₄)` is entire, so the primitive `Kp` of `1 − ζ₀` disappears.

Proof. Let `d(n) = χ₄(n)Λ(n)/log n` and `A(n) = Σ_{k ≤ n} d(k) = PiChi(n)`, so `|A(n)| ≤ n`. Abel summation
gives `L(d, s) = s L(A, s + 1) + E(s)` on `Re s > 1`, `E` holomorphic on `Re s > 0`. `L(d, ·)' = L'/L(·, χ₄)`
(Mathlib `LSeries_twist_vonMangoldt_eq`), so `Ψ = exp(−F) L(·, χ₄)` is constant on `Re s > 1`, with
`F = L(d)`. Write `L(A, w) = L(P, w) + ε⁻¹ L(B, w) − ε⁻¹ c ζ(w − θ)` with `B = c n^θ + ε A(n) ≥ 0` (for `n ≥ N₀`)
and `P` finitely supported. If the abscissa `w_c` of `B` exceeded `1 + θ`, then on a ball about the real point
`s₀ = w_c − 1 > 0`, where `L(s₀, χ₄) ≠ 0` (`ChebyshevMod4Real`), a primitive of `L'/L` continues `L(B, ·)` past
`w_c`, against Landau's theorem (`LandauNonneg`). So `Ψ` is constant on `Re s > θ` and `L(s, χ₄) ≠ 0` there.

Then the race (`race n = π(n;4,1) − π(n;4,3)`), by cases on GRH for `L(s, χ₄)`:
* GRH holds: R1b, `frequently_race_gt_of_grh` / `frequently_race_lt_of_grh`.
* GRH fails: some zero has real part `β > 1/2` (reflect `ρ ↦ 1 − ρ̄`, `Zeta23.ThmE.L_reflect_zero`). If
  `race n ≤ K √n / log n` eventually, R1a's bridge `|race − PiChi| ≤ C √n / log n` gives
  `c n^θ − PiChi(n) ≥ 0` eventually for `θ = (1/2 + β)/2`, so `L(s, χ₄) ≠ 0` on `Re s > θ`, contradiction.
  The same with the other sign.

Final, NO hypothesis: `frequently_race_gt`, `frequently_race_lt` (`Ω±(√n / log n)` with every constant),
`race_sign_changes`, and `littlewood_mod_four_sign_changes` in formal-conjectures' wording.
-/

open Complex Filter Topology LSeries

noncomputable section

namespace LeanClassics.ChebyshevMod4Landau

open ArithmeticFunction (vonMangoldt)
open LeanClassics.ChebyshevMod4

/-- `L(s, χ₄)`, Mathlib's (entire) `DirichletCharacter.LFunction`. -/
abbrev Lχ : ℂ → ℂ := DirichletCharacter.LFunction chi4

lemma differentiable_Lχ : Differentiable ℂ Lχ := DirichletCharacter.differentiable_LFunction chi4_ne_one

lemma Lχ_ne_zero_of_one_le {s : ℂ} (hs : 1 ≤ s.re) : Lχ s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) hs

lemma Lχ_two_ne_zero : Lχ 2 ≠ 0 := Lχ_ne_zero_of_one_le (by norm_num)

/-- `d(n) = χ₄(n) Λ(n)/log n`; `d(0) = d(1) = 0`. -/
def d (n : ℕ) : ℂ := ((c4 n * vonMangoldt n / Real.log n : ℝ) : ℂ)

/-- `A(n) = Σ_{1 ≤ k ≤ n} d(k)`. -/
def A (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, d k

lemma A_eq (n : ℕ) : A n = (PiChi n : ℂ) := by
  rw [A, PiChi]; push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d]; push_cast; ring

lemma A_zero : A 0 = 0 := by simp [A]

lemma abs_d_le (n : ℕ) : |c4 n * vonMangoldt n / Real.log n| ≤ 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlpos : 0 < Real.log n := lt_of_lt_of_le (Real.log_pos (by norm_num)) hl
  have hΛ : (vonMangoldt n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hΛ0 : 0 ≤ (vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_div, abs_mul, abs_of_nonneg hΛ0, abs_of_pos hlpos, div_le_one hlpos]
  calc |c4 n| * vonMangoldt n ≤ 1 * vonMangoldt n := mul_le_mul_of_nonneg_right (abs_c4_le_one n) hΛ0
    _ ≤ Real.log n := by rw [one_mul]; exact hΛ

lemma norm_d_le (n : ℕ) : ‖d n‖ ≤ 3 := by
  rw [d, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_d_le n]

lemma norm_A_le (n : ℕ) : ‖A n‖ ≤ 3 * n := by
  calc ‖A n‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖d k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (3 : ℝ) := Finset.sum_le_sum fun k _ => norm_d_le k
    _ = 3 * n := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring

lemma abs_PiChi_le (n : ℕ) : |PiChi n| ≤ 3 * n := by
  have := norm_A_le n
  rwa [A_eq, Complex.norm_real, Real.norm_eq_abs] at this

lemma LSeriesSummable_d {s : ℂ} (hs : 1 < s.re) : LSeriesSummable d s :=
  LSeriesSummable_of_le_const_mul_rpow (x := 1) hs
    ⟨3, fun n _ => by rw [sub_self, Real.rpow_zero, mul_one]; exact norm_d_le n⟩

lemma abscissa_d_le : abscissaOfAbsConv d ≤ ((1 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_d (by simpa using hy)

/-! ### Abel summation (as in `PsiSign`, with `|A(n)| ≤ 3n`) -/

/-- `T(n, s) = A(n)(n^{−s} − (n+1)^{−s})`. -/
def T (n : ℕ) (s : ℂ) : ℂ := A n * ((n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s))

lemma abel_T (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, T n s + A N * (N : ℂ) ^ (-s) =
      ∑ k ∈ Finset.Icc 1 N, d k * (k : ℂ) ^ (-s) := by
  induction N with
  | zero => simp [A_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ← ih,
      show A (N + 1) = A N + d (N + 1) from Finset.sum_Icc_succ_top (by omega) _]
    simp only [T]
    push_cast; ring

lemma norm_T_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) : ‖T n s‖ ≤ 3 * ‖s‖ * (n : ℝ) ^ (-s.re) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [T, A_zero]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h := Polya.cpow_neg_sub_le' hn0 (show (n : ℝ) ≤ n + 1 by linarith) hs0 (by linarith)
  rw [show (n : ℝ) + 1 - n = 1 by ring, mul_one] at h
  rw [T, norm_mul]
  calc ‖A n‖ * ‖(n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)‖
      ≤ (3 * n) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
        refine mul_le_mul (norm_A_le n) ?_ (norm_nonneg _) (by positivity)
        simpa using h
    _ = 3 * ‖s‖ * (n : ℝ) ^ (-s.re) := by
        rw [Real.rpow_sub_one hn0.ne']; field_simp

lemma summable_T {s : ℂ} (hs : 1 < s.re) : Summable fun n => T n s :=
  Summable.of_norm_bounded (g := fun n : ℕ => 3 * ‖s‖ * (n : ℝ) ^ (-s.re))
    ((Real.summable_nat_rpow.2 (by linarith)).mul_left (3 * ‖s‖))
    fun n => norm_T_le n (by linarith)

lemma sum_term_eq (s : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), term d s k = ∑ k ∈ Finset.Icc 1 N, d k * (k : ℂ) ^ (-s) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), term_zero, zero_add]
  refine Finset.sum_congr (by ext k; simp) fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.1 hk).1; omega
  rw [term_of_ne_zero hk0, Complex.cpow_neg, div_eq_mul_inv]

lemma tsum_T {s : ℂ} (hs : 1 < s.re) : ∑' n, T n s = LSeries d s := by
  have hS : LSeriesSummable d s := LSeriesSummable_d hs
  have hlim1 : Tendsto (fun N : ℕ => A N * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => 3 * (n : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
        tendsto_natCast_atTop_atTop).const_mul 3
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    calc ‖A n‖ * (n : ℝ) ^ (-s.re) ≤ 3 * n * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (norm_A_le n) (by positivity)
      _ = 3 * (n : ℝ) ^ (-(s.re - 1)) := by
          rw [show -(s.re - 1) = 1 + -s.re by ring, Real.rpow_add hn0, Real.rpow_one]; ring
  have hpart : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, d k * (k : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries d s)) := by
    have := hS.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp only [Function.comp]; exact sum_term_eq s N
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range N, T n s) atTop (𝓝 (LSeries d s)) := by
    have := hpart.sub hlim1
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [← abel_T]; ring
  exact tendsto_nhds_unique (summable_T hs).hasSum.tendsto_sum_nat h2

/-- `R(n, s) = A(n)(n^{−s} − (n+1)^{−s} − s n^{−s−1})`. -/
def R (n : ℕ) (s : ℂ) : ℂ := T n s - s * A n * (n : ℂ) ^ (-s - 1)

/-- `E(s) = ∑ R(n, s)`. -/
def E (s : ℂ) : ℂ := ∑' n : ℕ, R n s

lemma R_zero : R 0 = fun _ => 0 := by
  funext s; simp [R, T, A_zero]

lemma norm_R_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖R n s‖ ≤ 3 * (‖s‖ * ‖s + 1‖) * (n : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [R_zero]; simp only [norm_zero]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Polya.rem_le hn0 hs
  have e : R n s = A n * ((n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) -
      s * (n : ℂ) ^ (-s - 1)) := by
    simp only [R, T]; ring
  rw [e, norm_mul]
  calc ‖A n‖ * ‖(n : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - s * (n : ℂ) ^ (-s - 1)‖
      ≤ (3 * n) * (‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) := by
        refine mul_le_mul (norm_A_le n) ?_ (norm_nonneg _) (by positivity)
        simpa using h
    _ = 3 * (‖s‖ * ‖s + 1‖) * (n : ℝ) ^ (-s.re - 1) := by
        rw [show -s.re - 1 = 1 + (-s.re - 2) by ring, Real.rpow_add hn0, Real.rpow_one]; ring

lemma R_bound {σ₀ ρ : ℝ} (hσ₀ : 0 < σ₀) (n : ℕ) {s : ℂ}
    (hs : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ρ}) :
    ‖R n s‖ ≤ 3 * (ρ * (ρ + 1)) * (n : ℝ) ^ (-σ₀ - 1) := by
  obtain ⟨hre, hρ⟩ := hs
  refine (norm_R_le n (by linarith)).trans ?_
  have h1 : ‖s + 1‖ ≤ ρ + 1 := (norm_add_le _ _).trans (by simp; linarith)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (0 : ℝ) ^ (-σ₀ - 1) = (0 : ℝ) ^ (-s.re - 1) := by
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp only [Nat.cast_zero, this]
    gcongr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ (-s.re - 1) ≤ (n : ℝ) ^ (-σ₀ - 1) :=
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

lemma E_differentiableOn : DifferentiableOn ℂ E {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set σ₀ : ℝ := s.re / 2
  have hσ₀ : 0 < σ₀ := by positivity
  have hV : IsOpen {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsV : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} := ⟨by simp [σ₀]; linarith, by linarith⟩
  have hsum : Summable fun n : ℕ => 3 * ((‖s‖ + 1) * (‖s‖ + 1 + 1)) * (n : ℝ) ^ (-σ₀ - 1) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, R n w)
      {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    differentiableOn_tsum_of_summable_norm hsum
      (fun n => (R_differentiable n).differentiableOn) hV (fun n z hz => R_bound hσ₀ n hz)
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

lemma E_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ E s :=
  E_differentiableOn.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

lemma LSeriesSummable_A {w : ℂ} (hw : 2 < w.re) : LSeriesSummable A w := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hw ⟨3, fun n _ => ?_⟩
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact norm_A_le n

lemma term_A (s : ℂ) (n : ℕ) : term A (s + 1) n = A n * (n : ℂ) ^ (-s - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [A_zero]
  rw [term_of_ne_zero hn, show -s - 1 = -(s + 1) by ring, Complex.cpow_neg, div_eq_mul_inv]

lemma E_eq {s : ℂ} (hs : 1 < s.re) : E s = LSeries d s - s * LSeries A (s + 1) := by
  have hL : LSeriesSummable A (s + 1) := LSeriesSummable_A (by simp; linarith)
  have hL' : Summable fun n => s * A n * (n : ℂ) ^ (-s - 1) := by
    refine (Summable.mul_left s hL).congr fun n => ?_
    rw [term_A]; ring
  rw [E, show (fun n => R n s) = fun n => T n s - s * A n * (n : ℂ) ^ (-s - 1) from rfl,
    (summable_T hs).tsum_sub hL', tsum_T hs]
  congr 1
  rw [LSeries, ← tsum_mul_left]
  congr 1; funext n; rw [term_A]; ring


/-! ### The derivative of `L(d, ·)` -/

lemma logMul_d {n : ℕ} (hn : n ≠ 0) : logMul d n = chi4 n * (vonMangoldt n : ℂ) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [logMul, d]
  have hn2 : 2 ≤ n := by omega
  have hl : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
  simp only [logMul, d]
  rw [chi4_natCast_eq_c4, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp

lemma LSeries_logMul_d {s : ℂ} (hs : 1 < s.re) :
    LSeries (logMul d) s = -deriv Lχ s / Lχ s := by
  rw [LSeries_congr (fun hn => logMul_d hn) s, Lχ,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi4 hs,
    DirichletCharacter.LFunction_eq_LSeries chi4 hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq chi4 hs

lemma hasDerivAt_LSeries_d {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries d) (deriv Lχ s / Lχ s) s := by
  have h := LSeries_hasDerivAt (f := d) (s := s)
    (abscissa_d_le.trans_lt (by exact_mod_cast hs))
  rw [LSeries_logMul_d hs] at h
  convert h using 1; ring

/-- `exp(−L(d)) · L(·, χ₄)` has derivative `0` on `Re s > 1`. -/
lemma hasDerivAt_Ψ₀ {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun z => Complex.exp (-(LSeries d z)) * Lχ z) 0 s := by
  have hL0 : Lχ s ≠ 0 := Lχ_ne_zero_of_one_le hs.le
  have h := ((hasDerivAt_LSeries_d hs).neg.cexp).mul (differentiable_Lχ s).hasDerivAt
  have key : deriv Lχ s / Lχ s * Lχ s = deriv Lχ s := div_mul_cancel₀ _ hL0
  convert h using 1
  linear_combination (Complex.exp (-(LSeries d s))) * key

/-! ### The coefficients -/

variable (θ c : ℝ) (N₀ : ℕ) (ε : ℝ)

/-- `Q(n) = n^θ`. -/
def Q (n : ℕ) : ℂ := (n : ℂ) ^ (θ : ℂ)

lemma LSeriesSummable_Q {w : ℂ} (hw : 1 + θ < w.re) : LSeriesSummable (Q θ) w :=
  PsiOmegaPM.LSeriesSummable_Q θ hw

lemma LSeries_Q {w : ℂ} (hw : 1 + θ < w.re) : LSeries (Q θ) w = riemannZeta (w - θ) :=
  PsiOmegaPM.LSeries_Q θ hw

/-- `b(n) = c n^θ + ε PiChi(n)` for `n ≥ N₀`, else 0. -/
def b (n : ℕ) : ℝ := if n < N₀ then 0 else c * (n : ℝ) ^ θ + ε * PiChi n

/-- The finitely supported correction. -/
def P (n : ℕ) : ℂ := if n < N₀ then A n + (ε : ℂ)⁻¹ * c * Q θ n else 0

/-- `b` as a complex sequence. -/
def B (n : ℕ) : ℂ := (b θ c N₀ ε n : ℂ)

lemma A_split (hε : ε ≠ 0) :
    A = P θ c N₀ ε + (ε⁻¹ : ℂ) • B θ c N₀ ε - ((ε : ℂ)⁻¹ * c) • Q θ := by
  funext n
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hQ : ((n : ℝ) ^ θ : ℝ) = Q θ n := by
    rw [Q, Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, P, B, b]
  split_ifs
  · push_cast; ring
  · rw [A_eq, zero_add]; push_cast; rw [hQ]; field_simp; ring

lemma LSeriesSummable_P (w : ℂ) : LSeriesSummable (P θ c N₀ ε) w := by
  refine summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [term_of_ne_zero hn0]
  simp [P, not_lt.mpr hn]

lemma abscissa_P : abscissaOfAbsConv (P θ c N₀ ε) = ⊥ := by
  refine le_bot_iff.mp (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y _ => ?_)
  exact LSeriesSummable_P θ c N₀ ε y

lemma P_differentiable : Differentiable ℂ (LSeries (P θ c N₀ ε)) := fun w =>
  (LSeries_hasDerivAt (by rw [abscissa_P]; exact EReal.bot_lt_coe _)).differentiableAt

lemma LSeriesSummable_B (hθ1 : θ ≤ 1) {w : ℂ} (hw : 2 < w.re) :
    LSeriesSummable (B θ c N₀ ε) w :=
  LSeriesSummable_of_le_const_mul_rpow (x := 2) hw
    ⟨|c| + |ε| * 3, fun n hn => by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simp only [B, b, Complex.norm_real, Real.norm_eq_abs]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      have hpow : (n : ℝ) ^ θ ≤ n := by
        calc (n : ℝ) ^ θ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hθ1
          _ = n := Real.rpow_one _
      have hp0 : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) _
      split_ifs
      · simp only [abs_zero]; positivity
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, add_mul, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_PiChi_le n) (abs_nonneg _))⟩

lemma abscissa_B_le (hθ1 : θ ≤ 1) : abscissaOfAbsConv (B θ c N₀ ε) ≤ ((2 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_B θ c N₀ ε hθ1 (by simpa using hy)

lemma LSeries_A (hε : ε ≠ 0) (hθ : θ < 1) {w : ℂ} (hw : 2 < w.re) :
    LSeries A w = LSeries (P θ c N₀ ε) w + (ε : ℂ)⁻¹ * LSeries (B θ c N₀ ε) w -
      (ε : ℂ)⁻¹ * c * riemannZeta (w - θ) := by
  have hQ := LSeriesSummable_Q θ (w := w) (by linarith)
  rw [A_split θ c N₀ ε hε, LSeries_sub ((LSeriesSummable_P θ c N₀ ε w).add
    ((LSeriesSummable_B θ c N₀ ε hθ.le hw).smul _)) (hQ.smul _),
    LSeries_add (LSeriesSummable_P θ c N₀ ε w) ((LSeriesSummable_B θ c N₀ ε hθ.le hw).smul _),
    LSeries_smul, LSeries_smul, LSeries_Q θ (by linarith)]

/-! ### `F` and the constant `Ψ = exp(−F) h` -/

/-- `F(s) = s L(A, s + 1) + E(s)`, with `L(A, s + 1)` written through `P` and `B`. -/
def F (s : ℂ) : ℂ :=
  s * (LSeries (P θ c N₀ ε) (s + 1) + (ε : ℂ)⁻¹ * LSeries (B θ c N₀ ε) (s + 1) -
    (ε : ℂ)⁻¹ * c * riemannZeta (s + 1 - θ)) + E s

lemma F_eq (hε : ε ≠ 0) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    F θ c N₀ ε s = LSeries d s := by
  rw [F, ← LSeries_A θ c N₀ ε hε hθ (by simp; linarith), E_eq hs]; ring

lemma hzθ_at {w : ℂ} (hw : 1 + θ < w.re) :
    DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - θ)) w :=
  PsiOmegaPM.hzθ_at θ hw

lemma F_differentiableAt (hθ0 : 0 ≤ θ) {t : ℝ}
    (habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ t) {s : ℂ} (hst : t < s.re + 1) (hs : θ < s.re) :
    DifferentiableAt ℂ (F θ c N₀ ε) s := by
  have hs1 : 1 + θ < (s + 1).re := by simp; linarith
  have hB : DifferentiableAt ℂ (LSeries (B θ c N₀ ε)) (s + 1) :=
    (LSeries_hasDerivAt (habs.trans_lt (by simp; exact_mod_cast hst))).differentiableAt
  have hB' : DifferentiableAt ℂ (fun s => LSeries (B θ c N₀ ε) (s + 1)) s :=
    hB.comp s (differentiableAt_id.add_const 1)
  have hP' : DifferentiableAt ℂ (fun s => LSeries (P θ c N₀ ε) (s + 1)) s :=
    (P_differentiable θ c N₀ ε (s + 1)).comp s (differentiableAt_id.add_const 1)
  have hZ : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + 1 - θ)) s :=
    (hzθ_at θ hs1).comp (f := fun s : ℂ => s + 1) s (differentiableAt_id.add_const (1 : ℂ))
  exact (differentiableAt_id.mul ((hP'.add (hB'.const_mul _)).sub (hZ.const_mul _))).add
    (E_differentiableAt (by linarith))

/-- `Ψ(s) = exp(−F(s)) h(s)`. -/
def Ψ (s : ℂ) : ℂ := Complex.exp (-F θ c N₀ ε s) * Lχ s

lemma Ψ_eq_two (hε : ε ≠ 0) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    Ψ θ c N₀ ε s = Ψ θ c N₀ ε 2 := by
  set U : Set ℂ := {z | 1 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set Ψ₀ : ℂ → ℂ := fun z => Complex.exp (-(LSeries d z)) * Lχ z
  have hEq : Set.EqOn (Ψ θ c N₀ ε) Ψ₀ U := fun z hz => by
    simp only [Ψ, Ψ₀, F_eq θ c N₀ ε hε hθ hz]
  have hc := hUo.is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    (f := Ψ₀) (fun z hz => (hasDerivAt_Ψ₀ hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hasDerivAt_Ψ₀ hz).deriv) hs (show (2 : ℂ) ∈ U by simp [U])
  rw [hEq hs, hEq (show (2 : ℂ) ∈ U by simp [U]), hc]

lemma Ψ_two_ne_zero : Ψ θ c N₀ ε 2 ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) Lχ_two_ne_zero

lemma Ψ_analyticOn (hθ0 : 0 ≤ θ) {t : ℝ} (ht : 1 + θ ≤ t)
    (habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ t) :
    AnalyticOnNhd ℂ (Ψ θ c N₀ ε) {s : ℂ | t - 1 < s.re} := by
  have hU : IsOpen {s : ℂ | t - 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hU
  have hs : t - 1 < s.re := hs
  have hF := F_differentiableAt θ c N₀ ε hθ0 habs (s := s) (by linarith) (by linarith)
  exact (hF.neg.cexp.mul (differentiable_Lχ s)).differentiableWithinAt

/-- Once `L(B, ·)` converges on `Re w > t` (`t ≥ 1 + θ`), `Ψ` is constant on `Re s > t − 1`. -/
lemma Ψ_eqOn (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1) {t : ℝ} (ht : 1 + θ ≤ t)
    (habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ t) {s : ℂ} (hs : t - 1 < s.re) :
    Ψ θ c N₀ ε s = Ψ θ c N₀ ε 2 := by
  set z₀ : ℂ := ((max t 2 + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ {s : ℂ | t - 1 < s.re} := by
    simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_left t 2]
  refine (Ψ_analyticOn θ c N₀ ε hθ0 ht habs).eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => Ψ θ c N₀ ε 2) analyticOnNhd_const
    (convex_halfSpace_re_gt _).isPreconnected hz₀ ?_ hs
  have : {w : ℂ | 1 < w.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_right t 2])
  filter_upwards [this] with w hw using Ψ_eq_two θ c N₀ ε hε hθ hw

/-- Where `Ψ` is locally constant, `F' h = h'`. -/
lemma deriv_F_mul (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1) {t : ℝ} (ht : 1 + θ ≤ t)
    (habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ t) {s : ℂ} (hs : t - 1 < s.re) :
    deriv (F θ c N₀ ε) s * Lχ s = deriv Lχ s := by
  have hU : IsOpen {s : ℂ | t - 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF := (F_differentiableAt θ c N₀ ε hθ0 habs (s := s) (by linarith)
    (by linarith)).hasDerivAt
  have h1 := (hF.neg.cexp).mul (differentiable_Lχ s).hasDerivAt
  have h0 : HasDerivAt (fun z => Complex.exp (-F θ c N₀ ε z) * Lχ z) 0 s := by
    refine (hasDerivAt_const s (Ψ θ c N₀ ε 2)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs] with z hz
    exact Ψ_eqOn θ c N₀ ε hε hθ0 hθ ht habs hz
  have := h1.unique h0
  have hex := Complex.exp_ne_zero (-F θ c N₀ ε s)
  have : Complex.exp (-F θ c N₀ ε s) *
      (deriv Lχ s - deriv (F θ c N₀ ε) s * Lχ s) = 0 := by
    linear_combination this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hex
  · linear_combination -h

/-! ### Landau's theorem forces the abscissa down to `1 + θ` -/

lemma abscissa_B_le_one_add (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hb : ∀ n, 0 ≤ b θ c N₀ ε n) :
    abscissaOfAbsConv (B θ c N₀ ε) ≤ ((1 + θ : ℝ) : EReal) := by
  by_contra hlt
  push Not at hlt
  have hle := abscissa_B_le θ c N₀ ε hθ.le
  obtain ⟨wc, hwc⟩ : ∃ wc : ℝ, abscissaOfAbsConv (B θ c N₀ ε) = wc := by
    induction h : abscissaOfAbsConv (B θ c N₀ ε) with
    | coe x => exact ⟨x, rfl⟩
    | bot => rw [h] at hlt; exact absurd hlt (not_lt.mpr bot_le)
    | top => rw [h] at hle; exact absurd hle (by simp)
  rw [hwc] at hlt hle
  have hwc1 : 1 + θ < wc := by exact_mod_cast hlt
  have hwc2 : wc ≤ 2 := EReal.coe_le_coe_iff.mp hle
  set s₀ : ℝ := wc - 1 with hs₀
  have habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ wc := le_of_eq hwc
  have hh0 : Lχ (s₀ : ℂ) ≠ 0 :=
    ChebyshevMod4.LFunction_chi4_ne_zero_of_pos (by linarith)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((differentiable_Lχ.continuous.continuousAt (x := (s₀ : ℂ))).eventually_ne hh0)
  set r : ℝ := min r₁ (s₀ - θ) with hr
  have hr0 : 0 < r := lt_min hr₁ (by linarith)
  -- points of the ball about `s₀`
  have hballre : ∀ z ∈ Metric.ball (s₀ : ℂ) r, θ < z.re := by
    intro z hz
    rw [Metric.mem_ball] at hz
    have h1 := Complex.abs_re_le_norm (z - s₀)
    rw [← dist_eq] at h1
    simp only [sub_re, ofReal_re] at h1
    have h2 := neg_abs_le (z.re - s₀)
    have h3 : dist z s₀ < s₀ - θ := lt_of_lt_of_le hz (min_le_right _ _)
    linarith
  have hballh : ∀ z ∈ Metric.ball (s₀ : ℂ) r, Lχ z ≠ 0 := fun z hz =>
    hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
  -- a primitive of `h'/h` on the ball, equal to `F` at a point to the right of `s₀`
  set p : ℂ := ((s₀ + r / 2 : ℝ) : ℂ) with hp
  have hpball : p ∈ Metric.ball (s₀ : ℂ) r := by
    rw [Metric.mem_ball, dist_eq, hp, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show s₀ + r / 2 - s₀ = r / 2 by ring, abs_of_pos (by positivity)]; linarith
  have hpre : wc - 1 < p.re := by simp [hp]; linarith
  have hdiff : DifferentiableOn ℂ (fun z => deriv Lχ z / Lχ z)
      (Metric.ball (s₀ : ℂ) r) := fun z hz =>
    ((differentiable_Lχ.analyticAt z).deriv.differentiableAt.div
      (differentiable_Lχ z) (hballh z hz)).differentiableWithinAt
  obtain ⟨ℓ, hℓp, hℓ⟩ := hdiff.isExactOn_ball.with_val_at p (F θ c N₀ ε p)
  -- `ℓ = F` on the part of the ball to the right of `s₀`
  set O : Set ℂ := Metric.ball (s₀ : ℂ) r ∩ {z | wc - 1 < z.re} with hO
  have hOo : IsOpen O := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hOc : Convex ℝ O := (convex_ball _ _).inter (convex_halfSpace_re_gt _)
  have hFO : ∀ z ∈ O, DifferentiableAt ℂ (F θ c N₀ ε) z := fun z hz =>
    F_differentiableAt θ c N₀ ε hθ0 habs (by have : wc - 1 < z.re := hz.2; linarith)
      (hballre z hz.1)
  have hℓF : ∀ z ∈ O, ℓ z = F θ c N₀ ε z := by
    have hpO : p ∈ O := ⟨hpball, hpre⟩
    obtain ⟨a, ha⟩ := hOo.exists_is_const_of_deriv_eq_zero hOc.isPreconnected
      (f := fun z => ℓ z - F θ c N₀ ε z)
      (fun z hz => ((hℓ z hz.1).differentiableAt.sub (hFO z hz)).differentiableWithinAt)
      (fun z hz => by
        have hd : HasDerivAt (fun z => ℓ z - F θ c N₀ ε z)
            (deriv Lχ z / Lχ z - deriv (F θ c N₀ ε) z) z :=
          (hℓ z hz.1).sub (hFO z hz).hasDerivAt
        have hm := deriv_F_mul θ c N₀ ε hε hθ0 hθ (show 1 + θ ≤ wc by linarith) habs
          (show wc - 1 < z.re from hz.2)
        rw [hd.deriv, Pi.zero_apply]
        field_simp [hballh z hz.1]
        linear_combination -hm)
    intro z hz
    have h1 := ha z hz
    have h2 := ha p hpO
    simp only [hℓp, sub_self] at h1 h2
    linear_combination h1 - h2
  -- the extension of `L(B, ·)` to a ball about `wc`
  set H : ℂ → ℂ := fun w => ε * ((ℓ (w - 1) - E (w - 1)) / (w - 1) -
    LSeries (P θ c N₀ ε) w) + c * riemannZeta (w - θ) with hH
  have hshift : ∀ w ∈ Metric.ball (wc : ℂ) r, w - 1 ∈ Metric.ball (s₀ : ℂ) r := by
    intro w hw
    rw [Metric.mem_ball, dist_eq] at hw ⊢
    rw [hs₀, ofReal_sub, ofReal_one, show w - 1 - (wc - 1) = w - wc by ring]; exact hw
  have hHdiff : ∀ w ∈ Metric.ball (wc : ℂ) r, DifferentiableAt ℂ H w := by
    intro w hw
    have hw1 := hshift w hw
    have hre := hballre _ hw1
    simp only [sub_re, one_re] at hre
    have hw1' : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hℓd : DifferentiableAt ℂ (fun w => ℓ (w - 1)) w :=
      (hℓ _ hw1).differentiableAt.comp w (differentiableAt_id.sub_const 1)
    have hEd : DifferentiableAt ℂ (fun w => E (w - 1)) w :=
      (E_differentiableAt (by simp; linarith)).comp w (differentiableAt_id.sub_const 1)
    exact ((((hℓd.sub hEd).div (differentiableAt_id.sub_const 1) hw1').sub
      (P_differentiable θ c N₀ ε w)).const_mul ε).add
        ((hzθ_at θ (by linarith)).const_mul c)
  have hagree : ∀ w ∈ Metric.ball (wc : ℂ) r, wc < w.re → LSeries (B θ c N₀ ε) w = H w := by
    intro w hw hre
    have hw1 := hshift w hw
    have hO' : w - 1 ∈ O := ⟨hw1, by simp; linarith⟩
    have hw1' : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    have h0 := hℓF _ hO'
    simp only [F, sub_add_cancel] at h0
    rw [hH]
    simp only
    rw [h0]
    field_simp
    ring
  set G : ℂ → ℂ := fun w => if wc < w.re then LSeries (B θ c N₀ ε) w else H w with hG
  have hHalf : IsOpen {w : ℂ | wc < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGdiff : DifferentiableOn ℂ G ({w : ℂ | wc < w.re} ∪ Metric.ball (wc : ℂ) r) := by
    rintro w (hw | hw)
    · have hev : G =ᶠ[𝓝 w] LSeries (B θ c N₀ ε) := by
        filter_upwards [hHalf.mem_nhds hw] with z hz
        simp only [hG, if_pos (show wc < z.re from hz)]
      have hL : DifferentiableAt ℂ (LSeries (B θ c N₀ ε)) w :=
        (LSeries_hasDerivAt (by rw [hwc]; exact_mod_cast (show wc < w.re from hw))).differentiableAt
      exact (hL.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : G =ᶠ[𝓝 w] H := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        simp only [hG]
        split_ifs with hre
        · exact hagree z hz hre
        · rfl
      exact ((hHdiff w hw).congr_of_eventuallyEq hev).differentiableWithinAt
  have hGL : Set.EqOn G (LSeries (B θ c N₀ ε)) {w : ℂ | wc < w.re} := fun w hw => by
    simp only [hG, if_pos (show wc < w.re from hw)]
  exact LandauNonneg.landau_nonneg (a := b θ c N₀ ε) hb hwc hr0 hGdiff hGL

/-! ### No zeros with `Re s > θ` -/

theorem Lχ_ne_zero (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hb : ∀ n, 0 ≤ b θ c N₀ ε n) {s : ℂ} (hs : θ < s.re) : Lχ s ≠ 0 := by
  have habs := abscissa_B_le_one_add θ c N₀ ε hε hθ0 hθ hb
  have h := Ψ_eqOn θ c N₀ ε hε hθ0 hθ le_rfl habs (s := s) (by simp; linarith)
  intro h0
  apply Ψ_two_ne_zero θ c N₀ ε
  rw [← h, Ψ, h0, mul_zero]

variable {θ c N₀ ε}

/-- **Landau's method for `L(s, χ₄)`.** If `c n^θ + ε PiChi(n) ≥ 0` for all `n ≥ N₀`
(`0 ≤ θ < 1`, `ε ≠ 0`), then `L(s, χ₄)` has no zeros with `Re s > θ`. -/
theorem LFunction_chi4_ne_zero_of_bound (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ θ + ε * PiChi n) {s : ℂ} (hs : θ < s.re) :
    DirichletCharacter.LFunction chi4 s ≠ 0 := by
  have hb : ∀ n, 0 ≤ b θ c N₀ ε n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  exact Lχ_ne_zero θ c N₀ ε hε hθ0 hθ hb hs

/-! ### A one-sided `O(√n / log n)` bound on `PiChi` forces GRH for `L(s, χ₄)` -/

lemma scale_le_rpow {θ : ℝ} (hθ : 1 / 2 ≤ θ) {n : ℕ} (hn : 3 ≤ n) :
    √(n : ℝ) / Real.log n ≤ (n : ℝ) ^ θ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  have h1 : √(n : ℝ) / Real.log n ≤ √(n : ℝ) := div_le_self (Real.sqrt_nonneg _) hlog
  have h2 : √(n : ℝ) ≤ (n : ℝ) ^ θ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθ
  linarith

/-- If `0 ≤ M √n / log n + ε PiChi(n)` for all large `n` (`ε = ±1`), every zero of `L(s, χ₄)` in the open
critical strip lies on `Re s = 1/2`. -/
theorem grh_of_eventually {ε : ℝ} (hε : ε ≠ 0) (M : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ M * √(n : ℝ) / Real.log n + ε * PiChi n) : GRHchi4 := by
  intro s hs0 hs1 hz
  by_contra hne
  -- a zero `ρ` with `1/2 < Re ρ < 1`
  obtain ⟨ρ, hρz, hρ1, hρ2⟩ : ∃ ρ : ℂ, DirichletCharacter.LFunction chi4 ρ = 0 ∧ 1 / 2 < ρ.re ∧
      ρ.re < 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr := Zeta23.ThmE.L_reflect_zero (show 1 < 4 by norm_num) chi4_isPrimitive s ⟨hz, hs0, hs1⟩
      refine ⟨Zeta23.reflect s, hr.1, ?_, hr.2.2⟩
      simp only [Zeta23.reflect, Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    · exact ⟨s, hz, hgt, hs1⟩
  set θ : ℝ := (1 / 2 + ρ.re) / 2 with hθ
  have hθ1 : 1 / 2 ≤ θ := by rw [hθ]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 3))
  refine LFunction_chi4_ne_zero_of_bound (c := |M|) (N₀ := N₀) hε (by linarith) (by rw [hθ]; linarith)
    (fun n hn => ?_) (show θ < ρ.re by rw [hθ]; linarith) hρz
  obtain ⟨h1, h3⟩ := hN₀ n hn
  have hsc := scale_le_rpow hθ1 h3
  have hs0 : 0 ≤ √(n : ℝ) / Real.log n := div_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg n)
  have : M * √(n : ℝ) / Real.log n ≤ |M| * (n : ℝ) ^ θ := by
    rw [mul_div_assoc]
    calc M * (√(n : ℝ) / Real.log n) ≤ |M| * (√(n : ℝ) / Real.log n) :=
          mul_le_mul_of_nonneg_right (le_abs_self M) hs0
      _ ≤ |M| * (n : ℝ) ^ θ := mul_le_mul_of_nonneg_left hsc (abs_nonneg M)
  linarith

end LeanClassics.ChebyshevMod4Landau

namespace LeanClassics.ChebyshevMod4

open LeanClassics.ChebyshevMod4Landau

/-! ### Littlewood modulo 4, unconditionally -/

/-- **`π(n; 4, 1) − π(n; 4, 3) > K √n / log n` for infinitely many `n`, for every `K`.** No hypothesis. -/
theorem frequently_race_gt (K : ℝ) : ∃ᶠ n : ℕ in atTop, K * √(n : ℝ) / Real.log n < race n := by
  by_cases hG : GRHchi4
  · exact frequently_race_gt_of_grh hG K
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  obtain ⟨C, -, hC⟩ := exists_abs_race_sub_PiChi_le
  refine hG (grh_of_eventually (ε := -1) (by norm_num) (K + C) ?_)
  filter_upwards [hcon, hC] with n hn hCn
  have hr : race n ≤ K * √(n : ℝ) / Real.log n := not_lt.mp hn
  have h1 := (abs_le.mp hCn).1
  have e : (K + C) * √(n : ℝ) / Real.log n =
      K * √(n : ℝ) / Real.log n + C * √(n : ℝ) / Real.log n := by ring
  rw [e]; linarith

/-- **`π(n; 4, 1) − π(n; 4, 3) < −K √n / log n` for infinitely many `n`, for every `K`.** No hypothesis. -/
theorem frequently_race_lt (K : ℝ) : ∃ᶠ n : ℕ in atTop, race n < -(K * √(n : ℝ) / Real.log n) := by
  by_cases hG : GRHchi4
  · exact frequently_race_lt_of_grh hG K
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  obtain ⟨C, -, hC⟩ := exists_abs_race_sub_PiChi_le
  refine hG (grh_of_eventually (ε := 1) (by norm_num) (K + C) ?_)
  filter_upwards [hcon, hC] with n hn hCn
  have hr : -(K * √(n : ℝ) / Real.log n) ≤ race n := not_lt.mp hn
  have h2 := (abs_le.mp hCn).2
  have e : (K + C) * √(n : ℝ) / Real.log n =
      K * √(n : ℝ) / Real.log n + C * √(n : ℝ) / Real.log n := by ring
  rw [e]; linarith

/-- **`π(n; 4, 1) − π(n; 4, 3) − a` changes sign infinitely often, for every constant `a`.** No hypothesis. -/
theorem race_sign_changes (a : ℝ) :
    (∃ᶠ n : ℕ in atTop, a < race n) ∧ ∃ᶠ n : ℕ in atTop, race n < a := by
  constructor
  · refine ((frequently_race_gt (2 * |a|)).and_eventually eventually_half_le_scale).mono
      fun n hn => ?_
    have : |a| ≤ 2 * |a| * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc]; nlinarith [abs_nonneg a, hn.2]
    linarith [le_abs_self a, hn.1]
  · refine ((frequently_race_lt (2 * |a|)).and_eventually eventually_half_le_scale).mono
      fun n hn => ?_
    have : |a| ≤ 2 * |a| * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc]; nlinarith [abs_nonneg a, hn.2]
    linarith [neg_abs_le a, hn.1]

/-- **Littlewood's theorem modulo 4** (Littlewood 1914), in formal-conjectures' wording
(`littlewood_mod_four_sign_changes`, ChebyshevBias.lean `9097e2f9`): both `π(n; 4, 3) > π(n; 4, 1)` and
`π(n; 4, 3) < π(n; 4, 1)` hold for infinitely many `n`. No hypothesis. -/
theorem littlewood_mod_four_sign_changes :
    chebyshevModFourLeadSet.Infinite ∧
      {n : ℕ | primeCountingMod n 4 3 < primeCountingMod n 4 1}.Infinite := by
  obtain ⟨h1, h2⟩ := race_sign_changes 0
  refine ⟨Nat.frequently_atTop_iff_infinite.mp (h2.mono fun n hn => ?_),
    Nat.frequently_atTop_iff_infinite.mp (h1.mono fun n hn => ?_)⟩
  · exact (mem_chebyshevModFourLeadSet_iff n).mpr hn
  · exact (race_pos_iff n).mpr hn

end LeanClassics.ChebyshevMod4
