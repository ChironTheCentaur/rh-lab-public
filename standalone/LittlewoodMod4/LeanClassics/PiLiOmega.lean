import LeanClassics.PsiOmegaPM

/-!
# A one-sided bound on `Π(n) − ∑_{k ≤ n} 1/log k` pushes the zeros of ζ to `Re s ≤ θ`

`riemannZeta_ne_zero_of_bound`: let `0 ≤ θ < 1`, `ε ≠ 0`, `c` real, and suppose
`c n^θ + ε (Π(n) − S(n)) ≥ 0` for all `n ≥ N₀`, where `Π(n) = ∑_{k ≤ n} Λ(k)/log k` is Riemann's
prime-power counting function and `S(n) = ∑_{2 ≤ k ≤ n} 1/log k`, a discrete `Li`. Then
`ζ(s) ≠ 0` for `Re s > θ`. This is Landau's (1905) method for `π(x) − li(x)` (Ingham, *The
distribution of prime numbers*, ch. V §§5-6), for the series `log ζ(s)` in place of `−ζ'/ζ(s)`; the
transfer to `π` and `Li` is in `PiLiOmegaPM`.

Proof. Let `d(n) = (Λ(n) − 1)/log n` and `A(n) = ∑_{k ≤ n} d(k) = Π(n) − S(n)`, so `|A(n)| ≤ 3n`.
Abel summation (as in `PsiSign`) gives `L(d, s) = s L(A, s + 1) + E(s)` on `Re s > 1`, `E`
holomorphic on `Re s > 0`. The logarithm is never formed: `L(d, ·)' = ζ'/ζ + ζ − 1`, so with `Kp` an
entire primitive of `1 − ζ₀` (Mathlib's `Differentiable.isExactOn_univ`) the function
`F = L(d) + Kp` has `F' = h'/h` for `h(s) = (s − 1)ζ(s) = riemannZeta₁ s`, and
`Ψ = exp(−F) h` is constant on `Re s > 1`. Write `L(A, w) = L(P, w) + ε⁻¹ L(B, w) − ε⁻¹ c ζ(w − θ)`
with `B = c n^θ + ε A(n) ≥ 0` (for `n ≥ N₀`) and `P` finitely supported, so that `F` continues to
wherever `L(B, ·)` converges. If the abscissa `w_c` of `B` exceeded `1 + θ`, then on a ball about
`s₀ = w_c − 1` (where `h(s₀) ≠ 0`, ζ having no zeros in `(0, 1)`) a primitive `ℓ` of `h'/h` agrees
with `F` to the right of `s₀` (both have derivative `h'/h`, because `Ψ` stays constant), and
`ℓ` continues `L(B, ·)` to a ball about `w_c`, against Landau's theorem (`LandauNonneg`). So `F` is
holomorphic on `Re s > θ`, `Ψ` is constant there, and `h = Ψ(2) exp(F) ≠ 0`.
-/

open Complex Filter Topology LSeries

noncomputable section

namespace LeanClassics.PiLiOmega

open ArithmeticFunction (vonMangoldt)

/-- `d(n) = (Λ(n) − 1)/log n`; `d(0) = d(1) = 0` since `log 1 = 0`. -/
def d (n : ℕ) : ℂ := (((vonMangoldt n : ℝ) - 1) / Real.log n : ℝ)

/-- `A(n) = ∑_{1 ≤ k ≤ n} d(k)`. -/
def A (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, d k

/-- Riemann's prime-power counting function at integers, `Π(n) = ∑_{k ≤ n} Λ(k)/log k`. -/
def Pi (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, vonMangoldt k / Real.log k

/-- `S(n) = ∑_{1 ≤ k ≤ n} 1/log k`; the `k = 1` term is `0`. -/
def S (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / Real.log k

lemma A_eq (n : ℕ) : A n = ((Pi n - S n : ℝ) : ℂ) := by
  rw [A, Pi, S, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d]; push_cast; ring

lemma A_zero : A 0 = 0 := by simp [A]

lemma abs_d_le (n : ℕ) : |((vonMangoldt n : ℝ) - 1) / Real.log n| ≤ 3 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlpos : 0 < Real.log n := by linarith
  have hΛ : (vonMangoldt n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hΛ0 : 0 ≤ (vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_div, abs_of_pos hlpos, div_le_iff₀ hlpos, abs_le]
  constructor <;> linarith

lemma norm_d_le (n : ℕ) : ‖d n‖ ≤ 3 := by
  rw [d, Complex.norm_real, Real.norm_eq_abs]; exact abs_d_le n

lemma norm_A_le (n : ℕ) : ‖A n‖ ≤ 3 * n := by
  calc ‖A n‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖d k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (3 : ℝ) := Finset.sum_le_sum fun k _ => norm_d_le k
    _ = 3 * n := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring

lemma abs_Pi_sub_S_le (n : ℕ) : |Pi n - S n| ≤ 3 * n := by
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

/-! ### The derivative of `L(d, ·)` and the primitive `Kp` -/

/-- `δ₁(n) = 1` at `n = 1`, else `0`. -/
def δ₁ (n : ℕ) : ℂ := if n = 1 then 1 else 0

lemma LSeries_δ₁ (s : ℂ) : LSeries δ₁ s = 1 := by
  rw [LSeries, tsum_eq_single 1 fun n hn => ?_]
  · simp [δ₁]
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [term_of_ne_zero hn0]; simp [δ₁, hn]

lemma LSeriesSummable_δ₁ (s : ℂ) : LSeriesSummable δ₁ s := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  rw [Finset.mem_singleton] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [term_of_ne_zero hn0]; simp [δ₁, hn]

lemma logMul_d {n : ℕ} (hn : n ≠ 0) : logMul d n = Psi.a n + δ₁ n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [logMul, d, Psi.a, δ₁]
  have hn2 : 2 ≤ n := by omega
  have hl : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
  simp only [logMul, d, Psi.a, δ₁, if_neg hn1, add_zero]
  have hl' : Complex.log (n : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]; exact_mod_cast hl
  push_cast
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hl']

lemma LSeries_logMul_d {s : ℂ} (hs : 1 < s.re) :
    LSeries (logMul d) s = -deriv riemannZeta s / riemannZeta s - riemannZeta s + 1 := by
  have ha : LSeriesSummable Psi.a s :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  rw [LSeries_congr (fun hn => logMul_d hn) s, show (fun n => Psi.a n + δ₁ n) = Psi.a + δ₁ from rfl,
    LSeries_add ha (LSeriesSummable_δ₁ s), LSeries_δ₁, Psi.LSeries_a hs]

lemma hasDerivAt_LSeries_d {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries d) (deriv riemannZeta s / riemannZeta s + riemannZeta s - 1) s := by
  have h := LSeries_hasDerivAt (f := d) (s := s)
    (abscissa_d_le.trans_lt (by exact_mod_cast hs))
  rw [LSeries_logMul_d hs] at h
  convert h using 1; ring

lemma exists_Kp : ∃ Kp : ℂ → ℂ, ∀ z, HasDerivAt Kp (1 - riemannZeta₀ z) z := by
  obtain ⟨g, hg⟩ := (differentiable_riemannZeta₀.const_sub (1 : ℂ)).isExactOn_univ
  exact ⟨g, fun z => hg z trivial⟩

/-- An entire primitive of `1 − ζ₀`. -/
def Kp : ℂ → ℂ := exists_Kp.choose

lemma hasDerivAt_Kp (z : ℂ) : HasDerivAt Kp (1 - riemannZeta₀ z) z := exists_Kp.choose_spec z

lemma riemannZeta₁_eq' {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs]; field_simp [sub_ne_zero.mpr hs]

lemma riemannZeta₁_two_ne_zero : riemannZeta₁ 2 ≠ 0 := by
  rw [riemannZeta₁_eq' (by norm_num)]
  exact mul_ne_zero (by norm_num) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

/-- `exp(−(L(d) + Kp)) · h` has derivative `0` on `Re s > 1`. -/
lemma hasDerivAt_Ψ₀ {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun z => Complex.exp (-(LSeries d z + Kp z)) * riemannZeta₁ z) 0 s := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  set D : ℂ := deriv riemannZeta s / riemannZeta s + riemannZeta s - 1 + (1 - riemannZeta₀ s)
    with hD
  have hF : HasDerivAt (fun z => LSeries d z + Kp z) D s :=
    (hasDerivAt_LSeries_d hs).add (hasDerivAt_Kp s)
  have hh : HasDerivAt riemannZeta₁ (deriv riemannZeta₁ s) s :=
    (differentiable_riemannZeta₁ s).hasDerivAt
  have h : HasDerivAt (fun z => Complex.exp (-(LSeries d z + Kp z)) * riemannZeta₁ z)
      (Complex.exp (-(LSeries d s + Kp s)) * -D * riemannZeta₁ s +
        Complex.exp (-(LSeries d s + Kp s)) * deriv riemannZeta₁ s) s :=
    (hF.neg.cexp).mul hh
  have hd := Psi.deriv_riemannZeta_eq hs1
  have hz : riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s := riemannZeta_eq_inv_sub_add hs1
  have hh1 := riemannZeta₁_eq' hs1
  have hd' : deriv riemannZeta s * (s - 1) ^ 2 =
      (s - 1) * deriv riemannZeta₁ s - (s - 1) * riemannZeta s := by
    rw [hd, ← hh1]; field_simp
  have hH : deriv riemannZeta₁ s = deriv riemannZeta s * (s - 1) + riemannZeta s := by
    apply mul_left_cancel₀ hs1'; linear_combination -hd'
  have e1 : riemannZeta₀ s = riemannZeta s - (s - 1)⁻¹ := by rw [hz]; ring
  have key : deriv riemannZeta₁ s = D * riemannZeta₁ s := by
    rw [hD, hH, e1, hh1]; field_simp; ring
  convert h using 1
  rw [key]; ring

/-! ### The coefficients -/

variable (θ c : ℝ) (N₀ : ℕ) (ε : ℝ)

/-- `Q(n) = n^θ`. -/
def Q (n : ℕ) : ℂ := (n : ℂ) ^ (θ : ℂ)

lemma LSeriesSummable_Q {w : ℂ} (hw : 1 + θ < w.re) : LSeriesSummable (Q θ) w :=
  PsiOmegaPM.LSeriesSummable_Q θ hw

lemma LSeries_Q {w : ℂ} (hw : 1 + θ < w.re) : LSeries (Q θ) w = riemannZeta (w - θ) :=
  PsiOmegaPM.LSeries_Q θ hw

/-- `b(n) = c n^θ + ε (Π(n) − S(n))` for `n ≥ N₀`, else 0. -/
def b (n : ℕ) : ℝ := if n < N₀ then 0 else c * (n : ℝ) ^ θ + ε * (Pi n - S n)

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
          (mul_le_mul_of_nonneg_left (abs_Pi_sub_S_le n) (abs_nonneg _))⟩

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

/-- `F(s) = s L(A, s + 1) + E(s) + Kp(s)`, with `L(A, s + 1)` written through `P` and `B`. -/
def F (s : ℂ) : ℂ :=
  s * (LSeries (P θ c N₀ ε) (s + 1) + (ε : ℂ)⁻¹ * LSeries (B θ c N₀ ε) (s + 1) -
    (ε : ℂ)⁻¹ * c * riemannZeta (s + 1 - θ)) + E s + Kp s

lemma F_eq (hε : ε ≠ 0) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    F θ c N₀ ε s = LSeries d s + Kp s := by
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
  exact ((differentiableAt_id.mul ((hP'.add (hB'.const_mul _)).sub (hZ.const_mul _))).add
    (E_differentiableAt (by linarith))).add (hasDerivAt_Kp s).differentiableAt

/-- `Ψ(s) = exp(−F(s)) h(s)`. -/
def Ψ (s : ℂ) : ℂ := Complex.exp (-F θ c N₀ ε s) * riemannZeta₁ s

lemma Ψ_eq_two (hε : ε ≠ 0) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    Ψ θ c N₀ ε s = Ψ θ c N₀ ε 2 := by
  set U : Set ℂ := {z | 1 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set Ψ₀ : ℂ → ℂ := fun z => Complex.exp (-(LSeries d z + Kp z)) * riemannZeta₁ z
  have hEq : Set.EqOn (Ψ θ c N₀ ε) Ψ₀ U := fun z hz => by
    simp only [Ψ, Ψ₀, F_eq θ c N₀ ε hε hθ hz]
  have hc := hUo.is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    (f := Ψ₀) (fun z hz => (hasDerivAt_Ψ₀ hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hasDerivAt_Ψ₀ hz).deriv) hs (show (2 : ℂ) ∈ U by simp [U])
  rw [hEq hs, hEq (show (2 : ℂ) ∈ U by simp [U]), hc]

lemma Ψ_two_ne_zero : Ψ θ c N₀ ε 2 ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) riemannZeta₁_two_ne_zero

lemma Ψ_analyticOn (hθ0 : 0 ≤ θ) {t : ℝ} (ht : 1 + θ ≤ t)
    (habs : abscissaOfAbsConv (B θ c N₀ ε) ≤ t) :
    AnalyticOnNhd ℂ (Ψ θ c N₀ ε) {s : ℂ | t - 1 < s.re} := by
  have hU : IsOpen {s : ℂ | t - 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hU
  have hs : t - 1 < s.re := hs
  have hF := F_differentiableAt θ c N₀ ε hθ0 habs (s := s) (by linarith) (by linarith)
  exact (hF.neg.cexp.mul (differentiable_riemannZeta₁ s)).differentiableWithinAt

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
    deriv (F θ c N₀ ε) s * riemannZeta₁ s = deriv riemannZeta₁ s := by
  have hU : IsOpen {s : ℂ | t - 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF := (F_differentiableAt θ c N₀ ε hθ0 habs (s := s) (by linarith)
    (by linarith)).hasDerivAt
  have h1 := (hF.neg.cexp).mul (differentiable_riemannZeta₁ s).hasDerivAt
  have h0 : HasDerivAt (fun z => Complex.exp (-F θ c N₀ ε z) * riemannZeta₁ z) 0 s := by
    refine (hasDerivAt_const s (Ψ θ c N₀ ε 2)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs] with z hz
    exact Ψ_eqOn θ c N₀ ε hε hθ0 hθ ht habs hz
  have := h1.unique h0
  have hex := Complex.exp_ne_zero (-F θ c N₀ ε s)
  have : Complex.exp (-F θ c N₀ ε s) *
      (deriv riemannZeta₁ s - deriv (F θ c N₀ ε) s * riemannZeta₁ s) = 0 := by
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
  have hh0 : riemannZeta₁ (s₀ : ℂ) ≠ 0 :=
    PsiSign.riemannZeta₁_ne_zero_of_real (by linarith) (by linarith)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((differentiable_riemannZeta₁.continuous.continuousAt (x := (s₀ : ℂ))).eventually_ne hh0)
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
  have hballh : ∀ z ∈ Metric.ball (s₀ : ℂ) r, riemannZeta₁ z ≠ 0 := fun z hz =>
    hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
  -- a primitive of `h'/h` on the ball, equal to `F` at a point to the right of `s₀`
  set p : ℂ := ((s₀ + r / 2 : ℝ) : ℂ) with hp
  have hpball : p ∈ Metric.ball (s₀ : ℂ) r := by
    rw [Metric.mem_ball, dist_eq, hp, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show s₀ + r / 2 - s₀ = r / 2 by ring, abs_of_pos (by positivity)]; linarith
  have hpre : wc - 1 < p.re := by simp [hp]; linarith
  have hdiff : DifferentiableOn ℂ (fun z => deriv riemannZeta₁ z / riemannZeta₁ z)
      (Metric.ball (s₀ : ℂ) r) := fun z hz =>
    ((differentiable_riemannZeta₁.analyticAt z).deriv.differentiableAt.div
      (differentiable_riemannZeta₁ z) (hballh z hz)).differentiableWithinAt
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
            (deriv riemannZeta₁ z / riemannZeta₁ z - deriv (F θ c N₀ ε) z) z :=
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
  set H : ℂ → ℂ := fun w => ε * ((ℓ (w - 1) - E (w - 1) - Kp (w - 1)) / (w - 1) -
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
    have hKd : DifferentiableAt ℂ (fun w => Kp (w - 1)) w :=
      (hasDerivAt_Kp (w - 1)).differentiableAt.comp w (differentiableAt_id.sub_const 1)
    exact (((((hℓd.sub hEd).sub hKd).div (differentiableAt_id.sub_const 1) hw1').sub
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

theorem riemannZeta₁_ne_zero (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hb : ∀ n, 0 ≤ b θ c N₀ ε n) {s : ℂ} (hs : θ < s.re) : riemannZeta₁ s ≠ 0 := by
  have habs := abscissa_B_le_one_add θ c N₀ ε hε hθ0 hθ hb
  have h := Ψ_eqOn θ c N₀ ε hε hθ0 hθ le_rfl habs (s := s) (by simp; linarith)
  intro h0
  apply Ψ_two_ne_zero θ c N₀ ε
  rw [← h, Ψ, h0, mul_zero]

variable {θ c N₀ ε}

/-- **Landau's method for `Π − Li`.** If `c n^θ + ε (Π(n) − S(n)) ≥ 0` for all `n ≥ N₀`
(`0 ≤ θ < 1`, `ε ≠ 0`), then ζ has no zeros with `Re s > θ`. -/
theorem riemannZeta_ne_zero_of_bound (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ θ + ε * (Pi n - S n)) {s : ℂ} (hs : θ < s.re) :
    riemannZeta s ≠ 0 := by
  have hb : ∀ n, 0 ≤ b θ c N₀ ε n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  rcases eq_or_ne s 1 with rfl | hs1
  · exact riemannZeta_one_ne_zero
  have := riemannZeta₁_ne_zero θ c N₀ ε hε hθ0 hθ hb hs
  rw [riemannZeta₁_eq' hs1] at this
  exact right_ne_zero_of_mul this

end LeanClassics.PiLiOmega
