/-
**Named constants for θ, π − Li and prime gaps from an explicit ψ bound.** The ∃-constants of
`ThetaPiSharpB.theta_sharp_global_b`, `ThetaPiSharpB.primeCounting_sharp_explicit_b` and
`PrimeGapsB.exists_prime_between_of_zeroFreeRight` written as numerals, fed by `PsiSharpConst.Cpsi2` (and, without
the `NoLowZeros` hypothesis, by `PsiExplicit.Cpsi`). With `g(t) = t^b (log t)²`:

* θ: `|θ(t) − t| ≤ Ctheta · g(t)` for all `t ≥ 2`, `Ctheta = Cpsi2 + 1 = 173098598405` (`theta_explicit_sharp`);
* π: `|π(x) − Li(x)| ≤ Kpi78 · x^b log x` for all `x ≥ 2` when `b ≥ 87/100`, `Kpi78 = 3·Ctheta = 519295795215`
  (`primeCounting_explicit_sharp`; at every `b ≥ 1/2`, `Kpi = 4·Ctheta`), with `Li(x) = ∫₂ˣ dt/log t`;
* gaps: for `b ≤ 7/8`, every `x ≥ X0gap = 10^150` has a prime in `(x, x + Cgap · g(x)]`,
  `Cgap = 5·Ctheta + 1 = 865492992026` (`prime_gap_explicit_sharp`).

Each comes with a general form taking the input constant as a hypothesis (`theta_le_of`, `primeCounting_le_of`,
`prime_gap_of`), so a better ψ constant plugs in directly.

Proofs. θ: Mathlib's explicit `ψ − θ ≤ 2√t log t` (`Chebyshev.psi_sub_theta_le`) is `≤ g(t)` for `t ≥ 16`; below 16,
`|θ(t) − t| ≤ 16 log 4 < 23 ≤ (A + 1) log² 2`. π: `ThetaPiSharpB.primeCounting_sharp_explicit_b`'s proof with the θ
constant as a parameter; then `C/(b log 2) ≤ (5/3)C` for `b ≥ 87/100` (`(29/10)C` for `b ≥ 1/2`). Gaps:
`PrimeGapsB.exists_prime_of_theta_bound`'s argument at one `x`, with the doubling factor `K = 4` (`g(y) ≤ (25/8)g(x)`
on `[x, 2x]`, `x ≥ 16`) and `C g(x) ≤ x` from `log x ≤ 512 x^{1/512}` (`Real.log_le_rpow_div`) and
`x^{31/256} ≥ x^{3/25} ≥ 10^18` for `x ≥ 10^150`.

`ThetaPiSharpB` and `PrimeGapsB` are left untouched (the qrh1 packages vendor them and build them on another Mathlib).
-/
import LeanClassics.ThetaPiSharpB
import LeanClassics.PsiSharpConst
import LeanClassics.PrimeGapsB

open Filter MeasureTheory Set
open LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.ThetaPiNamed

variable {b : ℝ}

lemma log_two_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
lemma log_two_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9

/-- `2 ≤ log t` for `t ≥ 16`. -/
lemma two_le_log {t : ℝ} (ht : 16 ≤ t) : 2 ≤ Real.log t := by
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have := Real.log_le_log (by norm_num) ht
  have := log_two_gt
  linarith

/-! ### θ from an explicit ψ bound -/

/-- **θ from ψ.** If `|ψ(x) − x| ≤ A x^b log²x` for `x ≥ 16` (`1/2 ≤ b ≤ 1`, `A ≥ 100`), then
`|θ(t) − t| ≤ (A + 1) t^b log²t` for every `t ≥ 2`. -/
theorem theta_le_of (h12 : 1 / 2 ≤ b) {A : ℝ} (hA : 100 ≤ A)
    (hψ : ∀ x : ℝ, 16 ≤ x → |Chebyshev.psi x - x| ≤ A * (x ^ b * Real.log x ^ 2)) :
    ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ (A + 1) * (t ^ b * Real.log t ^ 2) := by
  intro t ht
  have hb0 : 0 ≤ b := by linarith
  have ht0 : 0 < t := by linarith
  have htb : 1 ≤ t ^ b := Real.one_le_rpow (by linarith) hb0
  have hl2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hl20 := log_two_gt
  rcases le_or_gt 16 t with h16 | h16
  · have h1 := hψ t h16
    have h2 := Chebyshev.psi_sub_theta_le (x := t) (by linarith)
    have h3 := Chebyshev.theta_le_psi t
    have hlog := two_le_log h16
    have hsq : Real.sqrt t ≤ t ^ b := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) h12
    have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hg : 2 * Real.sqrt t * Real.log t ≤ t ^ b * Real.log t ^ 2 := by
      have : 2 * Real.log t ≤ Real.log t ^ 2 := by nlinarith
      calc 2 * Real.sqrt t * Real.log t = Real.sqrt t * (2 * Real.log t) := by ring
        _ ≤ t ^ b * Real.log t ^ 2 :=
          mul_le_mul hsq this (by positivity) (by positivity)
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith
  · have hθ0 := Chebyshev.theta_nonneg t
    have hθ4 := Chebyshev.theta_le_log4_mul_x (x := t) ht0.le
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlt := log_two_lt
    have hθ23 : Chebyshev.theta t ≤ 23 := by
      rw [hl4] at hθ4; nlinarith
    have hbound : |Chebyshev.theta t - t| ≤ 23 := by
      rw [abs_le]; constructor <;> linarith
    have hlsq : (0.48 : ℝ) ≤ Real.log t ^ 2 := by nlinarith
    have hg : (0.48 : ℝ) ≤ t ^ b * Real.log t ^ 2 := by nlinarith
    nlinarith

/-- The θ constant: `Ctheta = Cpsi2 + 1`. -/
def Ctheta : ℝ := PsiSharpConst.Cpsi2 + 1

lemma Ctheta_eq : Ctheta = 173098598405 := by
  rw [Ctheta, PsiSharpConst.Cpsi2_eq]; norm_num

/-- **Explicit θ bound.** If ζ has no zero with `Re s > b` (`b ≤ 1`) and none with `0 < Im ρ ≤ 12`, then
`|θ(t) − t| ≤ Ctheta · t^b (log t)²` for every `t ≥ 2`, `Ctheta = 173098598405`. -/
theorem theta_explicit_sharp (hb : ZeroFreeRight b) (hb1 : b ≤ 1) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ Ctheta * (t ^ b * Real.log t ^ 2) := by
  have h := theta_le_of (half_le_of_zeroFreeRight hb) (A := PsiSharpConst.Cpsi2)
    (by rw [PsiSharpConst.Cpsi2_eq]; norm_num) (PsiSharpConst.psi_explicit_sharp hb hb1 hlow)
  intro t ht; exact h t ht

/-- The θ constant without `NoLowZeros`: `Ctheta1 = Cpsi + 1`. -/
def Ctheta1 : ℝ := PsiExplicit.Cpsi + 1

lemma Ctheta1_eq : Ctheta1 = 6019743872817561605 := by
  rw [Ctheta1, PsiExplicit.Cpsi_eq]; norm_num

/-- **Explicit θ bound, no `NoLowZeros`**: `|θ(t) − t| ≤ Ctheta1 · t^b (log t)²` for `t ≥ 2`. -/
theorem theta_explicit (hb : ZeroFreeRight b) (hb1 : b ≤ 1) :
    ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ Ctheta1 * (t ^ b * Real.log t ^ 2) := by
  have h := theta_le_of (half_le_of_zeroFreeRight hb) (A := PsiExplicit.Cpsi)
    (by rw [PsiExplicit.Cpsi_eq]; norm_num) (PsiExplicit.psi_explicit hb hb1)
  intro t ht; exact h t ht

/-! ### π − Li from an explicit θ bound -/

/-- **π from θ** (`ThetaPiSharpB.primeCounting_sharp_explicit_b`'s proof with the θ constant as a parameter). -/
theorem primeCounting_le_of (hb0 : 0 < b) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C * (t ^ b * Real.log t ^ 2)) :
    ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
        ≤ (C + C / b / Real.log 2 + 2 / Real.log 2 ^ 2) * (x ^ b * Real.log x) := by
  intro x hx
  set l2 := Real.log 2 with hl2
  have hl20 : 0 < l2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := by linarith
  have hlx : l2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx0 : 0 < Real.log x := hl20.trans_le hlx
  have hxb : 1 ≤ x ^ b := Real.one_le_rpow (by linarith) hb0.le
  have hθi : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num)
    (by linarith)
  have hid : (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = (Chebyshev.theta x - x) / Real.log x
        + (∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2))
        + 2 / l2 := by
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, PiCriterion.Li_eq hx,
      intervalIntegral.integral_sub hθi hi2, sub_div]
    ring
  rw [hid]
  refine (PiCriterion.abs_add3_le _ _ _).trans ?_
  have hA : |(Chebyshev.theta x - x) / Real.log x| ≤ C * (x ^ b * Real.log x) := by
    rw [abs_div, abs_of_pos hlx0, div_le_iff₀ hlx0]
    calc |Chebyshev.theta x - x| ≤ C * (x ^ b * Real.log x ^ 2) := hC x hx
      _ = C * (x ^ b * Real.log x) * Real.log x := by ring
  have hB : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2)|
      ≤ C / b * x ^ b := by
    have := PiCriterion.integral_bound (C := C) (r := b - 1) (by linarith) hC0 hx
      (hθi.sub hi2) (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt0 : 0 < Real.log t := hl20.trans_le (Real.log_le_log (by norm_num) ht.1)
        have e : Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2
            = (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by field_simp
        have e2 : t ^ (b - 1) = t ^ b / t := Real.rpow_sub_one ht0.ne' b
        rw [e, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity), e2,
          div_le_iff₀ (by positivity)]
        calc |Chebyshev.theta t - t| ≤ C * (t ^ b * Real.log t ^ 2) := hC t ht.1
          _ = C * (t ^ b / t) * (t * Real.log t ^ 2) := by field_simp)
    rwa [sub_add_cancel] at this
  have hB' : C / b * x ^ b ≤ C / b / l2 * (x ^ b * Real.log x) := by
    rw [div_mul_eq_mul_div (C / b), le_div_iff₀ hl20]
    have : 0 ≤ C / b * x ^ b := by positivity
    calc C / b * x ^ b * l2 ≤ C / b * x ^ b * Real.log x := mul_le_mul_of_nonneg_left hlx this
      _ = C / b * (x ^ b * Real.log x) := by ring
  have hC2 : |2 / l2| ≤ 2 / l2 ^ 2 * (x ^ b * Real.log x) := by
    rw [abs_of_pos (by positivity)]
    have : l2 ≤ x ^ b * Real.log x := by nlinarith
    calc 2 / l2 = 2 / l2 ^ 2 * l2 := by field_simp
      _ ≤ 2 / l2 ^ 2 * (x ^ b * Real.log x) := mul_le_mul_of_nonneg_left this (by positivity)
  have e : (C + C / b / l2 + 2 / l2 ^ 2) * (x ^ b * Real.log x)
      = C * (x ^ b * Real.log x) + C / b / l2 * (x ^ b * Real.log x)
        + 2 / l2 ^ 2 * (x ^ b * Real.log x) := by ring
  rw [e]; linarith

/-- The π constant, folded to `k · C` for `C ≥ 42`, given `b · log 2 ≥ 1/m` with `1 + m + 1/10 ≤ k`. -/
lemma pi_const_le {C m k : ℝ} (hC : 42 ≤ C) (hb0 : 0 < b) (hm : 0 < m)
    (hbl : 1 / m ≤ b * Real.log 2) (hk : 1 + m + 1 / 10 ≤ k) :
    C + C / b / Real.log 2 + 2 / Real.log 2 ^ 2 ≤ k * C := by
  have hl2 := log_two_gt
  have hl0 : 0 < Real.log 2 := by linarith
  have hbl0 : 0 < b * Real.log 2 := by positivity
  have h1 : C / b / Real.log 2 ≤ m * C := by
    rw [div_div, div_le_iff₀ hbl0]
    have : 1 ≤ m * (b * Real.log 2) := by
      rw [div_le_iff₀ hm] at hbl; linarith
    nlinarith
  have h2 : 2 / Real.log 2 ^ 2 ≤ C / 10 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- `Kpi78 = 3 · Ctheta`, valid for `b ≥ 87/100` (so at 7/8 and at Liu's bLiu). -/
def Kpi78 : ℝ := 3 * Ctheta

lemma Kpi78_eq : Kpi78 = 519295795215 := by rw [Kpi78, Ctheta_eq]; norm_num

/-- `Kpi = 4 · Ctheta`, valid for every `b ≥ 1/2`. -/
def Kpi : ℝ := 4 * Ctheta

lemma Kpi_eq : Kpi = 692394393620 := by rw [Kpi, Ctheta_eq]; norm_num

lemma Ctheta_ge : (42 : ℝ) ≤ Ctheta := by rw [Ctheta_eq]; norm_num

/-- **Explicit π − Li bound.** If ζ has no zero with `Re s > b` (`b ≤ 1`) and none with `0 < Im ρ ≤ 12`, then
`|π(x) − Li(x)| ≤ Kpi · x^b log x` for every `x ≥ 2`, `Kpi = 692394393620`. -/
theorem primeCounting_explicit_sharp_half (hb : ZeroFreeRight b) (hb1 : b ≤ 1)
    (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤ Kpi * (x ^ b * Real.log x) := by
  have h12 := half_le_of_zeroFreeRight hb
  have hb0 : 0 < b := by linarith
  have hC0 : (0 : ℝ) ≤ Ctheta := by linarith [Ctheta_ge]
  have hk := pi_const_le (b := b) (C := Ctheta) (m := 29 / 10) (k := 4) Ctheta_ge hb0 (by norm_num)
    (by have := log_two_gt; nlinarith) (by norm_num)
  intro x hx
  have h := primeCounting_le_of hb0 hC0 (theta_explicit_sharp hb hb1 hlow) x hx
  have hg : 0 ≤ x ^ b * Real.log x :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
  calc _ ≤ _ := h
    _ ≤ (4 * Ctheta) * (x ^ b * Real.log x) := mul_le_mul_of_nonneg_right hk hg

/-- **Explicit π − Li bound for `b ≥ 87/100`**: `|π(x) − Li(x)| ≤ Kpi78 · x^b log x` for `x ≥ 2`,
`Kpi78 = 519295795215`. -/
theorem primeCounting_explicit_sharp (hb : ZeroFreeRight b) (hb87 : 87 / 100 ≤ b) (hb1 : b ≤ 1)
    (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤ Kpi78 * (x ^ b * Real.log x) := by
  have hb0 : 0 < b := by linarith
  have hC0 : (0 : ℝ) ≤ Ctheta := by linarith [Ctheta_ge]
  have hk := pi_const_le (b := b) (C := Ctheta) (m := 5 / 3) (k := 3) Ctheta_ge hb0 (by norm_num)
    (by have := log_two_gt; nlinarith) (by norm_num)
  intro x hx
  have h := primeCounting_le_of hb0 hC0 (theta_explicit_sharp hb hb1 hlow) x hx
  have hg : 0 ≤ x ^ b * Real.log x :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
  calc _ ≤ _ := h
    _ ≤ (3 * Ctheta) * (x ^ b * Real.log x) := mul_le_mul_of_nonneg_right hk hg

/-! ### Prime gaps from an explicit θ bound -/

/-- **One short interval.** `PrimeGapsB.exists_prime_of_theta_bound` at a single `x`. -/
theorem prime_of_theta_at {g : ℝ → ℝ} {C₀ K C x : ℝ} (hK : 0 ≤ K) (hx1 : 1 ≤ x)
    (hθ : ∀ y, x ≤ y → y ≤ 2 * x → |Chebyshev.theta y - y| ≤ C₀ * g y)
    (hpos : ∀ y, x ≤ y → y ≤ 2 * x → 0 < g y)
    (hdbl : ∀ y, x ≤ y → y ≤ 2 * x → g y ≤ K * g x)
    (hCbig : (1 + K) * |C₀| < C) (hsmall : C * g x ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * g x := by
  have hx0 : 0 < x := by linarith
  have hgx : 0 < g x := hpos x le_rfl (by linarith)
  set y := x + C * g x with hy
  have hC : 0 < C := lt_of_le_of_lt (mul_nonneg (by linarith) (abs_nonneg _)) hCbig
  have hxy : x ≤ y := by have := mul_pos hC hgx; linarith
  have hy2 : y ≤ 2 * x := by linarith
  by_contra hno
  push Not at hno
  have hθe : Chebyshev.theta y = Chebyshev.theta x := by
    refine PrimeGaps.theta_eq_of_no_prime hxy fun p hp hpx => ?_
    have h1 : x < p := (Nat.floor_lt hx0.le).mp hpx
    exact (Nat.floor_lt (by linarith)).mpr (hno p hp h1)
  have bx := hθ x le_rfl (by linarith)
  have byy := hθ y hxy hy2
  have hgy0 : 0 < g y := hpos y hxy hy2
  have hgy := hdbl y hxy hy2
  have h1 : |Chebyshev.theta x - x| ≤ |C₀| * g x :=
    bx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hgx.le)
  have h2 : |Chebyshev.theta y - y| ≤ |C₀| * (K * g x) :=
    byy.trans (mul_le_mul (le_abs_self _) hgy hgy0.le (abs_nonneg _))
  have e : C * g x = (Chebyshev.theta x - x) - (Chebyshev.theta y - y) := by rw [hθe, hy]; ring
  have h3 : C * g x ≤ |C₀| * g x + |C₀| * (K * g x) := by
    rw [e]
    have := abs_sub (Chebyshev.theta x - x) (Chebyshev.theta y - y)
    have := le_abs_self ((Chebyshev.theta x - x) - (Chebyshev.theta y - y))
    linarith
  have h4 : (1 + K) * |C₀| * g x < C * g x := mul_lt_mul_of_pos_right hCbig hgx
  nlinarith

/-- The doubling bound `g(y) ≤ 4 g(x)` on `[x, 2x]`, `x ≥ 16`, `0 ≤ b ≤ 1`. -/
lemma g_doubling (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ 2 * x) :
    y ^ b * Real.log y ^ 2 ≤ 4 * (x ^ b * Real.log x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hlx := two_le_log hx
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hl2x : 4 * Real.log 2 ≤ Real.log x := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [← h16]; exact Real.log_le_log (by norm_num) hx
  have hly : Real.log y ≤ 5 / 4 * Real.log x := by
    calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy2
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ 5 / 4 * Real.log x := by linarith
  have hyb : y ^ b ≤ 2 * x ^ b := by
    calc y ^ b ≤ (2 * x) ^ b := Real.rpow_le_rpow (by linarith) hy2 hb0
      _ = 2 ^ b * x ^ b := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * x ^ b := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
        calc (2 : ℝ) ^ b ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
          _ = 2 := Real.rpow_one 2
  have hly2 : Real.log y ^ 2 ≤ 25 / 16 * Real.log x ^ 2 := by nlinarith
  have hxb : 0 ≤ x ^ b := Real.rpow_nonneg hx0.le _
  calc y ^ b * Real.log y ^ 2 ≤ (2 * x ^ b) * (25 / 16 * Real.log x ^ 2) :=
        mul_le_mul hyb hly2 (by positivity) (by positivity)
    _ = 25 / 8 * (x ^ b * Real.log x ^ 2) := by ring
    _ ≤ 4 * (x ^ b * Real.log x ^ 2) := by
        have : 0 ≤ x ^ b * Real.log x ^ 2 := by positivity
        linarith

/-- The start of the explicit gap range. -/
def X0gap : ℝ := 10 ^ 150

/-- `C x^b log²x ≤ x` for `x ≥ 10^150`, `b ≤ 7/8`, `0 ≤ C ≤ 10^12`. -/
lemma small_at (hb0 : 0 ≤ b) (hb78 : b ≤ 7 / 8) {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 10 ^ 12) {x : ℝ}
    (hx : X0gap ≤ x) : C * (x ^ b * Real.log x ^ 2) ≤ x := by
  have hX1 : (1 : ℝ) ≤ X0gap := by norm_num [X0gap]
  have hx1 : 1 ≤ x := hX1.trans hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  -- log x ≤ 512 x^{1/512}
  have hlog : Real.log x ≤ x ^ (1 / 512 : ℝ) / (1 / 512) := Real.log_le_rpow_div hx0.le (by norm_num)
  have hlog' : Real.log x ≤ 512 * x ^ (1 / 512 : ℝ) := by
    rw [div_div_eq_mul_div, div_one, mul_comm] at hlog; exact hlog
  have hd0 : 0 ≤ x ^ (1 / 512 : ℝ) := Real.rpow_nonneg hx0.le _
  have hlog2 : Real.log x ^ 2 ≤ 262144 * x ^ (1 / 256 : ℝ) := by
    have e : x ^ (1 / 256 : ℝ) = x ^ (1 / 512 : ℝ) * x ^ (1 / 512 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [e]; nlinarith
  have hxb : x ^ b ≤ x ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hb78
  have hxb0 : 0 ≤ x ^ b := Real.rpow_nonneg hx0.le _
  -- x^{31/256} ≥ 10^18
  have hpow : (10 : ℝ) ^ 18 ≤ x ^ (31 / 256 : ℝ) := by
    have h1 : X0gap ^ (3 / 25 : ℝ) = 10 ^ 18 := by
      rw [X0gap, show ((10 : ℝ) ^ 150) = (10 : ℝ) ^ (150 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) ^ 18 = X0gap ^ (3 / 25 : ℝ) := h1.symm
      _ ≤ x ^ (3 / 25 : ℝ) := Real.rpow_le_rpow (by linarith) hx (by norm_num)
      _ ≤ x ^ (31 / 256 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have esplit : x = x ^ (7 / 8 : ℝ) * x ^ (1 / 256 : ℝ) * x ^ (31 / 256 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have h78 : 0 ≤ x ^ (7 / 8 : ℝ) := Real.rpow_nonneg hx0.le _
  have h256 : 0 ≤ x ^ (1 / 256 : ℝ) := Real.rpow_nonneg hx0.le _
  calc C * (x ^ b * Real.log x ^ 2)
      ≤ 10 ^ 12 * (x ^ (7 / 8 : ℝ) * (262144 * x ^ (1 / 256 : ℝ))) := by
        apply mul_le_mul hC _ (by positivity) (by norm_num)
        exact mul_le_mul hxb hlog2 (by positivity) h78
    _ = (10 ^ 12 * 262144) * (x ^ (7 / 8 : ℝ) * x ^ (1 / 256 : ℝ)) := by ring
    _ ≤ x ^ (31 / 256 : ℝ) * (x ^ (7 / 8 : ℝ) * x ^ (1 / 256 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = x ^ (7 / 8 : ℝ) * x ^ (1 / 256 : ℝ) * x ^ (31 / 256 : ℝ) := by ring
    _ = x := esplit.symm

/-- **Prime gaps from an explicit θ bound.** If `|θ(t) − t| ≤ C₀ t^b log²t` for `t ≥ 2`, `0 ≤ b ≤ 7/8`,
`0 ≤ C₀`, `5 C₀ + 1 ≤ 10^12`, then every `x ≥ 10^150` has a prime in `(x, x + (5 C₀ + 1) x^b log²x]`. -/
theorem prime_gap_of (hb0 : 0 ≤ b) (hb78 : b ≤ 7 / 8) {C₀ : ℝ} (hC0 : 0 ≤ C₀) (hC0' : 5 * C₀ + 1 ≤ 10 ^ 12)
    (hθ : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C₀ * (t ^ b * Real.log t ^ 2)) :
    ∀ x : ℝ, X0gap ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + (5 * C₀ + 1) * (x ^ b * Real.log x ^ 2) := by
  intro x hx
  have hX16 : (16 : ℝ) ≤ X0gap := by norm_num [X0gap]
  have hx16 : 16 ≤ x := hX16.trans hx
  refine prime_of_theta_at (g := fun t => t ^ b * Real.log t ^ 2) (K := 4) (by norm_num) (by linarith)
    (fun y hxy _ => hθ y (by linarith)) (fun y hxy _ => ?_) (fun y hxy hy2 => g_doubling hb0 (by linarith)
      hx16 hxy hy2) ?_ (small_at hb0 hb78 (by positivity) hC0' hx)
  · have hy : 16 ≤ y := by linarith
    have := two_le_log hy
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by positivity)
  · rw [abs_of_nonneg hC0]; linarith

/-- The gap constant: `Cgap = 5 · Ctheta + 1`. -/
def Cgap : ℝ := 5 * Ctheta + 1

lemma Cgap_eq : Cgap = 865492992026 := by rw [Cgap, Ctheta_eq]; norm_num

/-- **Explicit prime gaps.** If ζ has no zero with `Re s > b` (`b ≤ 7/8`) and none with `0 < Im ρ ≤ 12`, then every
`x ≥ 10^150` has a prime in `(x, x + Cgap · x^b (log x)²]`, `Cgap = 865492992026`. -/
theorem prime_gap_explicit_sharp (hb : ZeroFreeRight b) (hb78 : b ≤ 7 / 8) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x : ℝ, X0gap ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + Cgap * (x ^ b * Real.log x ^ 2) := by
  have h12 := half_le_of_zeroFreeRight hb
  have h := prime_gap_of (by linarith) hb78 (by linarith [Ctheta_ge])
    (by rw [Ctheta_eq]; norm_num) (theta_explicit_sharp hb (by linarith) hlow)
  intro x hx; exact h x hx

/-! ### Instances: 7/8, Liu's bLiu, RH -/

theorem theta_explicit_sharp_oai (H : QuasiRH.OAIQuasiRH) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ Ctheta * (t ^ (7 / 8 : ℝ) * Real.log t ^ 2) :=
  theta_explicit_sharp (QuasiRH.zeroFreeRight_of_oai H) (by norm_num) hlow

/-- At Liu's exponent, conditional on `QuasiRH.LiuHalfPlane` (Liu, arXiv:2610.12234, not yet refereed; its ζ
statement is formally verified in Lean) and `NoLowZeros`. -/
theorem theta_explicit_sharp_liu (H : QuasiRH.LiuHalfPlane) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ Ctheta * (t ^ QuasiRH.bLiu * Real.log t ^ 2) :=
  theta_explicit_sharp (QuasiRH.zeroFreeRight_of_liu H) (by norm_num [QuasiRH.bLiu]) hlow

theorem primeCounting_explicit_sharp_oai (H : QuasiRH.OAIQuasiRH) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
        ≤ Kpi78 * (x ^ (7 / 8 : ℝ) * Real.log x) :=
  primeCounting_explicit_sharp (QuasiRH.zeroFreeRight_of_oai H) (by norm_num) (by norm_num) hlow

theorem primeCounting_explicit_sharp_liu (H : QuasiRH.LiuHalfPlane) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
        ≤ Kpi78 * (x ^ QuasiRH.bLiu * Real.log x) :=
  primeCounting_explicit_sharp (QuasiRH.zeroFreeRight_of_liu H) (by norm_num [QuasiRH.bLiu])
    (by norm_num [QuasiRH.bLiu]) hlow

theorem primeCounting_explicit_sharp_rh (hRH : RiemannHypothesis) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
        ≤ Kpi * (x ^ (1 / 2 : ℝ) * Real.log x) :=
  primeCounting_explicit_sharp_half (riemannHypothesis_iff_zeroFreeRight_half.1 hRH) (by norm_num) hlow

theorem prime_gap_explicit_sharp_oai (H : QuasiRH.OAIQuasiRH) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x : ℝ, X0gap ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + Cgap * (x ^ (7 / 8 : ℝ) * Real.log x ^ 2) :=
  prime_gap_explicit_sharp (QuasiRH.zeroFreeRight_of_oai H) le_rfl hlow

theorem prime_gap_explicit_sharp_liu (H : QuasiRH.LiuHalfPlane) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x : ℝ, X0gap ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + Cgap * (x ^ QuasiRH.bLiu * Real.log x ^ 2) :=
  prime_gap_explicit_sharp (QuasiRH.zeroFreeRight_of_liu H) (by norm_num [QuasiRH.bLiu]) hlow

end LeanClassics.ThetaPiNamed
