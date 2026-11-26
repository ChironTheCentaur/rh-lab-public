import DbnConverse.HeatFlowC1

/-!
# Heat-flow rung D4d-9 R4: the second-order remainder `Q_N(u) − C₀(ρ) − C₁(ρ, u)/a = O(1/a²)`

Rung R1 (`HeatFlowSaddle.lean`)
wrote `Q_N(u) = e^{iπ/8} ∫ saddleF dτ` with `saddleF = C0F · e^{h_u(z)}`, `z = ρ/2 + ητ`; rung R2 (`HeatFlowC0.lean`)
the `h = 0` term `C₀int(ρ)`; rung R3 (`HeatFlowC1.lean`) the `1/a` term `C₁int(ρ, u)` with `h₁ = −uz − (2πi/3)z³`.
This file bounds what is left:

    ‖e^{iπ/8} ∫ saddleF − C₀int(ρ) − C₁int(ρ, u)/a‖ ≤ Kint(u)/a²      (a ≥ 69000, |u| ≤ 100, |ρ| ≤ 1),

with `Kint(u) = ∫ gR u τ dτ` an explicit Gaussian integral (`gR` below), and the same for `Q_N(u)` itself
(`norm_Qr_sub_C1_le`, `ρ = 1 − 2(a − N)`). The remainder integrand is `Fr = C0F · (e^{h} − 1 − h₁/a)`.

**Inner region** `Z := 1/2 + |τ| ≤ a/40` (so `‖z‖ ≤ Z ≤ a/2`):
* `‖e^h − 1 − h‖ ≤ ‖h‖² e^{‖h‖}` (Mathlib `norm_exp_sub_sum_le_norm_mul_exp`);
* `‖h‖ ≤ H/a`, `H = (3/2)|u|Z + (4π/3)Z³` (R1 `norm_hU_le`), and `‖h‖ ≤ Z/400 + (π/30)Z²`;
* `‖h − h₁/a‖ ≤ (|u|Z² + πZ⁴)/a²` (log Taylor to orders 1 and 3, `norm_h2_le`);
* `‖C0F‖ ≤ e^{−2πτ² + √2π|τ|}/2` (`norm_C0F_le'`), and `−2πτ² + √2π|τ| + Z/400 + (π/30)Z² ≤ −3τ² + 7/4`.

**Far region** `Z > a/40` (so `|τ| ≥ 1724`): the full exponent of `saddleF` is
`Re(2πiz² + h) = −u log‖1+x‖ + 2πa²(arg(1+x) − q − pq)` (`x = z/a = p + iq`, `re_E_eq`), and
`arg(1 + r + q + iq) − q − (r+q)q ≤ −q²/4 + 4|r||q|` for `|r| ≤ 1/100` (`arg_bound`, elementary: `θ ≤ tan θ`,
`arcsin y ≥ y`), so `‖saddleF‖ ≤ exp(|u|(Z/a + 2) − πτ²/4 + 4π·hh|τ|)/2`; with `a ≤ 40Z` every piece of
`‖Fr‖ a²` is `≤ e^{−τ²/2}`.

Float check (mpmath, NOT a certificate): `d4d/d4d9/r4/pw.py` → `pw.out`: `arg_bound` on a grid (max of lhs − rhs
`= 0`, attained at `q = 0`), and `‖Fr‖ a² / gR ≤ 0.0133` on 1360 points (`a ∈ {69000, 10⁶}`, `|u| ≤ 100`,
`ρ ∈ {±1, ±1/2, 0}`, `τ` up to `40000`).

PROVED here (no hypotheses, standard axioms): `arg_bound`, `re_E_eq`, `norm_h2_le`, `norm_Fr_le`, `integrable_Fr`,
`saddle_sub_eq`, `norm_saddle_sub_C1_le`, `norm_Qr_sub_C1_le`, `Kint_eq`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Rem2

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.C0
  DbnConverse.HeatFlow.Saddle DbnConverse.HeatFlow.C1 DbnConverse.HeatFlow DbnConverse.HeatFlow.Phase

/-! ### Definitions -/

/-- The remainder integrand `Fr = C0F · (e^{h_u(z)} − 1 − h₁(u, z)/a)`, `z = ρ/2 + ητ`. -/
def Fr (a u ρ τ : ℝ) : ℂ := C0F ρ τ * (cexp (hU a u (zOf ρ τ)) - 1 - h1 u (zOf ρ τ) / a)

/-- `Z = 1/2 + |τ|` (`‖z‖ ≤ Z` when `|ρ| ≤ 1`). -/
abbrev Zf (τ : ℝ) : ℝ := 1 / 2 + |τ|

/-- `H = (3/2)|u|Z + (4π/3)Z³` (`a‖h‖ ≤ H` near the saddle). -/
abbrev Hf (u τ : ℝ) : ℝ := 3 / 2 * |u| * Zf τ + 4 * π / 3 * Zf τ ^ 3

/-- The dominating function: `‖Fr‖ ≤ gR/a²` (`norm_Fr_le`). -/
def gR (u τ : ℝ) : ℝ :=
  Real.exp (-3 * τ ^ 2 + 7 / 4) / 2 * (Hf u τ ^ 2 + |u| * Zf τ ^ 2 + π * Zf τ ^ 4) + 3 * Real.exp (-(1 / 2) * τ ^ 2)

/-- `Kint(u) = ∫ gR u τ dτ`: the constant of the `1/a²` remainder. -/
def Kint (u : ℝ) : ℝ := ∫ τ : ℝ, gR u τ

lemma saddleF_eq (a u ρ τ : ℝ) : saddleF a u ρ τ = C0F ρ τ * cexp (hU a u (zOf ρ τ)) := by
  unfold saddleF C0F; ring

/-! ### Elementary bounds -/

lemma norm_zOf_le' {ρ : ℝ} (hρ : |ρ| ≤ 1) (τ : ℝ) : ‖zOf ρ τ‖ ≤ Zf τ := by
  have := norm_zOf_le ρ τ; simp only [Zf]; linarith

lemma Zf_pos (τ : ℝ) : 0 < Zf τ := by simp only [Zf]; positivity

/-- `‖e^{2πiz²}‖ = e^{−2πτ² − 2πρ·hh·τ}`. -/
lemma norm_exp_two_sq (ρ τ : ℝ) :
    ‖cexp (2 * π * I * zOf ρ τ ^ 2)‖ = Real.exp (-2 * π * τ ^ 2 - 2 * π * ρ * hh * τ) := by
  rw [C0.zOf_eq, Complex.norm_exp]
  congr 1
  have h3 : hh * hh = 1 / 2 := by rw [← sq]; exact hh_sq
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  linear_combination (-(4 * π * τ ^ 2)) * h3

/-- `‖C0F‖ ≤ e^{−2πτ² + 2π·hh|τ|}/2` for `|ρ| ≤ 1` (the sharp Gaussian rate `2π`). -/
lemma norm_C0F_le' {ρ : ℝ} (hρ : |ρ| ≤ 1) (τ : ℝ) :
    ‖C0F ρ τ‖ ≤ Real.exp (-2 * π * τ ^ 2 + 2 * π * hh * |τ|) / 2 := by
  unfold C0F
  rw [norm_div]
  refine div_le_div₀ (Real.exp_pos _).le ?_ (by norm_num) (norm_den_C0 τ)
  rw [norm_exp_two_sq]
  apply Real.exp_le_exp.2
  have h1 : -(ρ * τ) ≤ |τ| := by
    have := neg_abs_le (ρ * τ)
    rw [abs_mul] at this
    nlinarith [abs_nonneg ρ, abs_nonneg τ]
  nlinarith [hh_pos, Real.pi_pos, mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π * hh)]

/-! ### The exponential remainder and the second-order part of `h` -/

lemma norm_exp_sub_one_sub_le (h : ℂ) : ‖cexp h - 1 - h‖ ≤ ‖h‖ ^ 2 * Real.exp ‖h‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp h 2
  simpa [Finset.sum_range_succ, sub_sub] using this

lemma logTaylor_two (x : ℂ) : Complex.logTaylor 2 x = x := by
  simp [Complex.logTaylor, Finset.sum_range_succ]

lemma logTaylor_four (x : ℂ) : Complex.logTaylor 4 x = x - x ^ 2 / 2 + x ^ 3 / 3 := by
  simp [Complex.logTaylor, Finset.sum_range_succ]; ring

/-- `h_u − h₁/a = −u(L − x) − 2πia²(L − x + x²/2 − x³/3)`, `x = z/a`. -/
lemma hU_sub_h1 {a : ℝ} (ha : 0 < a) (u : ℝ) (z : ℂ) :
    hU a u z - h1 u z / a = -(u : ℂ) * (Complex.log (1 + z / a) - z / a) -
      2 * π * I * (a : ℂ) ^ 2 * (Complex.log (1 + z / a) - (z / a - (z / a) ^ 2 / 2 + (z / a) ^ 3 / 3)) := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hU_eq ha]; unfold h1; field_simp; ring

/-- **Second-order part of `h`.** For `‖z‖ ≤ a/2`: `‖h_u(z) − h₁(u, z)/a‖ ≤ (|u|‖z‖² + π‖z‖⁴)/a²`. -/
theorem norm_h2_le {a : ℝ} (ha : 0 < a) (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ a / 2) :
    ‖hU a u z - h1 u z / a‖ ≤ (|u| * ‖z‖ ^ 2 + π * ‖z‖ ^ 4) / a ^ 2 := by
  have hxa : ‖z / (a : ℂ)‖ = ‖z‖ / a := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hx2 : ‖z / (a : ℂ)‖ ≤ 1 / 2 := by
    rw [hxa, div_le_iff₀ ha]; linarith
  have hx1 : ‖z / (a : ℂ)‖ < 1 := by linarith
  set t := ‖z / (a : ℂ)‖ with ht
  have t0 : 0 ≤ t := norm_nonneg _
  have hinv : (1 - t)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hL1 : ‖Complex.log (1 + z / a) - z / a‖ ≤ t ^ 2 := by
    have h := Complex.norm_log_sub_logTaylor_le 1 hx1
    rw [show (1 + 1 : ℕ) = 2 from rfl, logTaylor_two] at h
    refine h.trans ?_
    rw [← ht]
    have : t ^ (1 + 1) * (1 - t)⁻¹ ≤ t ^ 2 * 2 := by
      rw [show (1 + 1 : ℕ) = 2 from rfl]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
    push_cast
    linarith
  have hL3 : ‖Complex.log (1 + z / a) - (z / a - (z / a) ^ 2 / 2 + (z / a) ^ 3 / 3)‖ ≤ t ^ 4 / 2 := by
    have h := Complex.norm_log_sub_logTaylor_le 3 hx1
    rw [show (3 + 1 : ℕ) = 4 from rfl, logTaylor_four] at h
    refine h.trans ?_
    rw [← ht]
    have : t ^ (3 + 1) * (1 - t)⁻¹ ≤ t ^ 4 * 2 := by
      rw [show (3 + 1 : ℕ) = 4 from rfl]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
    push_cast
    linarith
  rw [hU_sub_h1 ha]
  have hnorm2 : ‖(2 : ℂ) * π * I * (a : ℂ) ^ 2‖ = 2 * π * a ^ 2 := by
    simp [Complex.norm_real, abs_of_pos ha, abs_of_pos Real.pi_pos]
  calc _ ≤ ‖-(u : ℂ) * (Complex.log (1 + z / a) - z / a)‖ +
        ‖2 * π * I * (a : ℂ) ^ 2 * (Complex.log (1 + z / a) - (z / a - (z / a) ^ 2 / 2 + (z / a) ^ 3 / 3))‖ :=
        norm_sub_le _ _
    _ ≤ |u| * t ^ 2 + 2 * π * a ^ 2 * (t ^ 4 / 2) := by
      rw [norm_mul, norm_mul, hnorm2, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    _ = (|u| * ‖z‖ ^ 2 + π * ‖z‖ ^ 4) / a ^ 2 := by
      rw [hxa]; field_simp


/-! ### The far region: the exponent of `saddleF` -/

lemma arg_poly_aux {s Q r : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 100) (hQ : 0 < Q) (hc : 0 ≤ 1 + r - Q)
    (hrs : r ≤ s) (hB : 0 < 1 - 3 * s - 3 / 4 * Q) :
    (1 - 3 * s - 3 / 4 * Q) ^ 2 * ((1 + r - Q) ^ 2 + Q ^ 2) ≤ 1 := by
  have hQ43 : Q ≤ 4 / 3 := by linarith
  have hc2 : (1 + r - Q) ^ 2 ≤ (1 + s - Q) ^ 2 := pow_le_pow_left₀ hc (by linarith) 2
  have hB2 : 0 ≤ (1 - 3 * s - 3 / 4 * Q) ^ 2 := sq_nonneg _
  have h1 : (1 - 3 * s - 3 / 4 * Q) ^ 2 * ((1 + r - Q) ^ 2 + Q ^ 2) ≤
      (1 - 3 * s - 3 / 4 * Q) ^ 2 * ((1 + s - Q) ^ 2 + Q ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hB2
  refine h1.trans ?_
  clear h1 hc2 hB2 hc hrs
  nlinarith [mul_nonneg hQ.le hs, mul_nonneg (mul_nonneg hQ.le hQ.le) hs, mul_nonneg hQ.le (sq_nonneg (Q - 1)),
    mul_nonneg (mul_nonneg hQ.le hQ.le) (by linarith : (0:ℝ) ≤ 4/3 - Q), mul_nonneg hs (by linarith : (0:ℝ) ≤ 1/100 - s),
    mul_nonneg (mul_nonneg hQ.le hs) hs, mul_nonneg (mul_nonneg hQ.le hQ.le) (sq_nonneg (Q - 1)),
    mul_nonneg (mul_nonneg hQ.le hQ.le) (mul_nonneg hQ.le hs), mul_nonneg (mul_nonneg hs hs) (sq_nonneg Q)]

/-- **The `arg` bound.** For `|r| ≤ 1/100` and every real `q`:
`arg(1 + r + q + iq) − q − (r + q)q ≤ −q²/4 + 4|r||q|`. -/
theorem arg_bound {r q : ℝ} (hr : |r| ≤ 1 / 100) :
    Complex.arg (⟨1 + r + q, q⟩ : ℂ) - q - (r + q) * q ≤ -q ^ 2 / 4 + 4 * |r| * |q| := by
  have hr1 := abs_le.1 hr
  have hs := abs_nonneg r
  rcases le_or_gt 0 q with hq | hq
  · have hm : 0 < 1 + r + q := by linarith
    have harg0 : 0 ≤ Complex.arg (⟨1 + r + q, q⟩ : ℂ) := Complex.arg_nonneg_iff.2 hq
    have harg1 : Complex.arg (⟨1 + r + q, q⟩ : ℂ) < π / 2 :=
      (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hm))).2
    have htan : Complex.arg (⟨1 + r + q, q⟩ : ℂ) ≤ q / (1 + r + q) := by
      have := Real.le_tan harg0 harg1
      rwa [Complex.tan_arg] at this
    have hpoly : 0 ≤ (1 + r + q - q / 4 + 4 * |r|) * (1 + r + q) - 1 := by
      rcases abs_cases r with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hr ⊢
      · nlinarith [mul_nonneg hq h2, sq_nonneg q, sq_nonneg r]
      · nlinarith [mul_nonneg hq (neg_nonneg.2 h2.le), sq_nonneg q,
          mul_nonneg (neg_nonneg.2 h2.le) (by linarith : (0 : ℝ) ≤ 2 + 3 * r)]
    have key : q / (1 + r + q) ≤ q + (r + q) * q - q ^ 2 / 4 + 4 * |r| * q := by
      rw [div_le_iff₀ hm]
      have e : (q + (r + q) * q - q ^ 2 / 4 + 4 * |r| * q) * (1 + r + q) - q =
          q * ((1 + r + q - q / 4 + 4 * |r|) * (1 + r + q) - 1) := by ring
      nlinarith [mul_nonneg hq hpoly]
    rw [abs_of_nonneg hq]
    linarith
  · set Q := -q with hQ
    have hQ0 : 0 < Q := by linarith
    have hv : (⟨1 + r + q, q⟩ : ℂ) = (starRingEnd ℂ) (⟨1 + r - Q, Q⟩ : ℂ) := by
      apply Complex.ext <;> simp [hQ] <;> ring
    have hne : Complex.arg (⟨1 + r - Q, Q⟩ : ℂ) ≠ π := by
      intro h; have := (Complex.arg_eq_pi_iff.1 h).2; simp at this; linarith
    have harg : Complex.arg (⟨1 + r + q, q⟩ : ℂ) = -Complex.arg (⟨1 + r - Q, Q⟩ : ℂ) := by
      rw [hv, Complex.arg_conj, if_neg hne]
    rw [harg, abs_of_neg hq]
    set v : ℂ := ⟨1 + r - Q, Q⟩ with hvdef
    have hv0 : 0 ≤ Complex.arg v := Complex.arg_nonneg_iff.2 hQ0.le
    -- it suffices: arg v ≥ Q (1 − 3|r|) − (3/4) Q²
    suffices hmain : Q * (1 - 3 * |r|) - 3 / 4 * Q ^ 2 ≤ Complex.arg v by
      have e : -q - (r + q) * q = Q + r * Q - Q ^ 2 := by rw [hQ]; ring
      have e2 : -q = Q := by rw [hQ]
      have hrQ : r * Q ≤ |r| * Q := mul_le_mul_of_nonneg_right (le_abs_self r) hQ0.le
      rw [e2]
      linarith
    rcases le_or_gt 0 (1 + r - Q) with hre | hre
    · have hvre : 0 ≤ v.re := hre
      have hvi : v.im = Q := rfl
      have himn : Q ≤ ‖v‖ := by
        have := Complex.abs_im_le_norm v
        rwa [hvi, abs_of_pos hQ0] at this
      have hnv : 0 < ‖v‖ := by linarith
      have hy0 : 0 ≤ Q / ‖v‖ := by positivity
      have hy1 : Q / ‖v‖ ≤ 1 := by rw [div_le_one hnv]; exact himn
      have harc : Q / ‖v‖ ≤ Complex.arg v := by
        rw [Complex.arg_of_re_nonneg hvre, hvi]
        have h1 := Real.sin_arcsin (by linarith : (-1 : ℝ) ≤ Q / ‖v‖) hy1
        have h2 := Real.sin_le (Real.arcsin_nonneg.2 hy0)
        linarith
      rcases le_or_gt (1 - 3 * |r| - 3 / 4 * Q) 0 with hB | hB
      · have : Q * (1 - 3 * |r|) - 3 / 4 * Q ^ 2 = Q * (1 - 3 * |r| - 3 / 4 * Q) := by ring
        rw [this]
        nlinarith [mul_nonneg hQ0.le (by linarith : (0 : ℝ) ≤ -(1 - 3 * |r| - 3 / 4 * Q))]
      · have hnsq : ‖v‖ ^ 2 = (1 + r - Q) ^ 2 + Q ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [hvdef]; ring
        have hsq : ((1 - 3 * |r| - 3 / 4 * Q) * ‖v‖) ^ 2 ≤ 1 := by
          rw [mul_pow, hnsq]
          exact arg_poly_aux hs hr hQ0 hre (le_abs_self r) hB
        have hB2 : (1 - 3 * |r| - 3 / 4 * Q) * ‖v‖ ≤ 1 :=
          (pow_le_one_iff_of_nonneg (mul_nonneg hB.le hnv.le) two_ne_zero).1 hsq
        have : Q * (1 - 3 * |r| - 3 / 4 * Q) ≤ Q / ‖v‖ := by
          rw [le_div_iff₀ hnv]
          have := mul_le_mul_of_nonneg_left hB2 hQ0.le
          linarith
        have e : Q * (1 - 3 * |r|) - 3 / 4 * Q ^ 2 = Q * (1 - 3 * |r| - 3 / 4 * Q) := by ring
        linarith
    · have hvre : ¬ (0 ≤ v.re) := by show ¬ (0 ≤ 1 + r - Q); linarith
      have h1 : π / 2 < |Complex.arg v| := by
        by_contra h; exact hvre (Complex.abs_arg_le_pi_div_two_iff.1 (not_lt.1 h))
      rw [abs_of_nonneg hv0] at h1
      nlinarith [Real.pi_gt_three, sq_nonneg (Q - 2 / 3), mul_nonneg hQ0.le hs]

/-- `2πiz² + h_u(z) = −uL − 2πia²(L − x − x²/2)`, `x = z/a`, `L = log(1 + x)`. -/
lemma E_eq {a : ℝ} (ha : 0 < a) (u : ℝ) (z : ℂ) :
    2 * π * I * z ^ 2 + hU a u z = -(u : ℂ) * Complex.log (1 + z / a) -
      2 * π * I * (a : ℂ) ^ 2 * (Complex.log (1 + z / a) - z / a - (z / a) ^ 2 / 2) := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hU_eq ha]; field_simp; ring

/-- `Re(2πiz² + h_u) = −u log‖1+x‖ + 2πa²(arg(1+x) − Im x − Re x · Im x)`. -/
lemma re_E {a : ℝ} (ha : 0 < a) (u : ℝ) (z : ℂ) :
    (2 * π * I * z ^ 2 + hU a u z).re = -u * Real.log ‖1 + z / a‖ +
      2 * π * a ^ 2 * (Complex.arg (1 + z / a) - (z / a).im - (z / a).re * (z / a).im) := by
  rw [E_eq ha]
  set x := z / (a : ℂ)
  have h2 : ((a : ℂ) ^ 2) = ((a ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_re, Complex.log_im, Complex.sub_im,
    Complex.div_re, Complex.div_im, pow_two, Complex.re_ofNat, Complex.im_ofNat]
  norm_num
  ring_nf
  all_goals simp

lemma one_add_x {a : ℝ} (ha : 0 < a) (ρ τ : ℝ) :
    1 + zOf ρ τ / (a : ℂ) = (⟨1 + ρ / (2 * a) + hh * τ / a, hh * τ / a⟩ : ℂ) := by
  rw [C0.zOf_eq]
  apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;> field_simp <;> ring

/-- **The exponent of `saddleF`, everywhere on the line.** For `a ≥ 69000`, `|ρ| ≤ 1`:
`Re(2πiz² + h_u(z)) ≤ |u|(Z/a + 2) − πτ²/4 + 4π·hh|τ|`. -/
theorem re_E_le {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) :
    (2 * π * I * zOf ρ τ ^ 2 + hU a u (zOf ρ τ)).re ≤
      |u| * (Zf τ / a + 2) - π * τ ^ 2 / 4 + 4 * π * hh * |τ| := by
  have ha0 : 0 < a := by linarith
  have hxre : (zOf ρ τ / (a : ℂ)).re = ρ / (2 * a) + hh * τ / a := by
    rw [C0.zOf_eq]; simp [Complex.div_ofReal_re]; field_simp
  have hxim : (zOf ρ τ / (a : ℂ)).im = hh * τ / a := by
    rw [C0.zOf_eq]; simp [Complex.div_ofReal_im]
  have hxn : ‖zOf ρ τ / (a : ℂ)‖ ≤ Zf τ / a := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    exact div_le_div_of_nonneg_right (norm_zOf_le' hρ τ) ha0.le
  have hr : |ρ / (2 * a)| ≤ 1 / 100 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * a), div_le_iff₀ (by linarith)]; linarith
  have hA := arg_bound (q := hh * τ / a) hr
  rw [re_E ha0, hxre, hxim, one_add_x ha0]
  -- the log term
  set w : ℂ := ⟨1 + ρ / (2 * a) + hh * τ / a, hh * τ / a⟩ with hw
  have hw1 : ‖w‖ ≤ 1 + ‖zOf ρ τ / (a : ℂ)‖ := by
    rw [hw, ← one_add_x ha0]; exact (norm_add_le _ _).trans (by simp)
  have hw2 : 2 / 5 ≤ ‖w‖ := by
    have hi := Complex.abs_im_le_norm w
    have hre := Complex.abs_re_le_norm w
    have hi' : w.im = hh * τ / a := rfl
    have hre' : w.re = 1 + ρ / (2 * a) + hh * τ / a := rfl
    rw [hi'] at hi; rw [hre'] at hre
    have := abs_le.1 hr
    rcases le_or_gt (2 / 5) |hh * τ / a| with h | h
    · linarith
    · have := abs_lt.1 h
      have : 2 / 5 ≤ |1 + ρ / (2 * a) + hh * τ / a| := by
        rw [abs_of_pos (by linarith)]; linarith
      linarith
  have hlog : |Real.log ‖w‖| ≤ Zf τ / a + 2 := by
    have hpos : 0 < ‖w‖ := by linarith
    rw [abs_le]; constructor
    · have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
      rw [Real.log_inv] at this
      have : ‖w‖⁻¹ ≤ 5 / 2 := by rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      have : 0 ≤ Zf τ / a := div_nonneg (Zf_pos τ).le ha0.le
      linarith
    · have := Real.log_le_sub_one_of_pos hpos
      linarith
  have hu1 : -u * Real.log ‖w‖ ≤ |u| * (Zf τ / a + 2) := by
    have := neg_abs_le (u * Real.log ‖w‖)
    rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left hlog (abs_nonneg u)]
  -- the arg term
  have hpi : 0 < 2 * π * a ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hA hpi.le
  have hq : |hh * τ / a| = hh * |τ| / a := by
    rw [abs_div, abs_mul, abs_of_pos hh_pos, abs_of_pos ha0]
  have hrr : |ρ / (2 * a)| = |ρ| / (2 * a) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * a)]
  rw [hq, hrr] at h2
  have e : 2 * π * a ^ 2 * (-(hh * τ / a) ^ 2 / 4 + 4 * (|ρ| / (2 * a)) * (hh * |τ| / a)) =
      -(π * (hh ^ 2) * τ ^ 2 / 2) + 4 * π * hh * (|ρ| * |τ|) := by
    field_simp; ring
  rw [e, hh_sq] at h2
  have h3 : 4 * π * hh * (|ρ| * |τ|) ≤ 4 * π * hh * |τ| := by
    have : |ρ| * |τ| ≤ |τ| := by nlinarith [abs_nonneg τ]
    exact mul_le_mul_of_nonneg_left this (by have := hh_pos; positivity)
  linarith

/-- `‖saddleF‖ ≤ e^{Re(2πiz² + h)}/2`. -/
lemma norm_saddleF_le (a u ρ τ : ℝ) :
    ‖saddleF a u ρ τ‖ ≤ Real.exp (2 * π * I * zOf ρ τ ^ 2 + hU a u (zOf ρ τ)).re / 2 := by
  unfold saddleF
  rw [← Complex.exp_add, norm_div, Complex.norm_exp]
  exact div_le_div₀ (Real.exp_pos _).le le_rfl (by norm_num) (norm_den_C0 τ)

/-! ### The pointwise bound -/

lemma hh_le : hh ≤ 0.7072 := by nlinarith [hh_sq, hh_pos]

lemma exp_mul_le {c x : ℝ} (hc : 0 ≤ c) : c * Real.exp x ≤ Real.exp (x + c) := by
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp c, Real.exp_pos x]

lemma le_exp_self' (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

lemma norm_h1_le (u : ℝ) (z : ℂ) : ‖h1 u z‖ ≤ |u| * ‖z‖ + 3 * ‖z‖ ^ 3 := by
  unfold h1
  have h2 : ‖(2 : ℂ) * π * I / 3‖ = 2 * π / 3 := by
    simp [abs_of_pos Real.pi_pos]
  calc ‖-(u : ℂ) * z - 2 * π * I / 3 * z ^ 3‖ ≤ ‖-(u : ℂ) * z‖ + ‖2 * π * I / 3 * z ^ 3‖ := norm_sub_le _ _
    _ = |u| * ‖z‖ + 2 * π / 3 * ‖z‖ ^ 3 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, h2, norm_pow]
    _ ≤ _ := by nlinarith [Real.pi_lt_d2, pow_nonneg (norm_nonneg z) 3]

/-- The Gaussian exponent of the inner region. -/
lemma expo_inner (τ : ℝ) :
    -2 * π * τ ^ 2 + 2 * π * hh * |τ| + (Zf τ / 400 + π / 30 * Zf τ ^ 2) ≤ -3 * τ ^ 2 + 7 / 4 := by
  have ht := abs_nonneg τ
  have hsq : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
  simp only [Zf]
  rw [hsq]
  set t := |τ|
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hh1 := hh_le
  have hh0 := hh_pos
  have hA : 3.178 * t ^ 2 ≤ (2 * π - π / 30 - 3) * t ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  have hph : π * hh ≤ 3.1416 * 0.7072 := mul_le_mul hp2.le hh1 hh0.le (by norm_num)
  have hB : (2 * π * hh + 1 / 400 + π / 30) * t ≤ 4.552 * t :=
    mul_le_mul_of_nonneg_right (by nlinarith) ht
  nlinarith [sq_nonneg (t - 0.7162)]

/-- **Inner region** `Z ≤ a/40`: `‖Fr‖ ≤ e^{−3τ² + 7/4}/2 · (H² + |u|Z² + πZ⁴)/a²`. -/
theorem norm_Fr_le_inner {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hu : |u| ≤ 100) (hρ : |ρ| ≤ 1)
    (hZ : Zf τ ≤ a / 40) :
    ‖Fr a u ρ τ‖ ≤ Real.exp (-3 * τ ^ 2 + 7 / 4) / 2 * (Hf u τ ^ 2 + |u| * Zf τ ^ 2 + π * Zf τ ^ 4) / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  set z := zOf ρ τ with hzdef
  set Z := Zf τ with hZdef
  have hZ0 : 0 < Z := Zf_pos τ
  have hz : ‖z‖ ≤ Z := norm_zOf_le' hρ τ
  have hz2 : ‖z‖ ≤ a / 2 := by linarith
  have hzn := norm_nonneg z
  have hu0 := abs_nonneg u
  -- size of h
  have hh1 : ‖hU a u z‖ ≤ Hf u τ / a := by
    refine (norm_hU_le ha0 u hz2).trans ?_
    apply div_le_div_of_nonneg_right _ ha0.le
    simp only [Hf, ← hZdef]
    have : ‖z‖ ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hzn hz 3
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hz hu0]
  have hh2 : ‖hU a u z‖ ≤ Z / 400 + π / 30 * Z ^ 2 := by
    refine hh1.trans ?_
    simp only [Hf, ← hZdef]
    rw [div_le_iff₀ ha0]
    have e1 : 3 / 2 * |u| * Z ≤ Z / 400 * a := by nlinarith
    have e2 : 4 * π / 3 * Z ^ 3 ≤ π / 30 * Z ^ 2 * a := by
      have : Z ^ 3 = Z ^ 2 * Z := by ring
      rw [this]
      have hZ2 := sq_nonneg Z
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hZ (mul_nonneg Real.pi_pos.le hZ2)]
    linarith
  have hexp : ‖cexp (hU a u z) - 1 - hU a u z‖ ≤ (Hf u τ / a) ^ 2 * Real.exp (Z / 400 + π / 30 * Z ^ 2) := by
    refine (norm_exp_sub_one_sub_le _).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh1 2) (Real.exp_le_exp.2 hh2) (Real.exp_pos _).le
      (sq_nonneg _)
  have h2b : ‖hU a u z - h1 u z / a‖ ≤ (|u| * Z ^ 2 + π * Z ^ 4) / a ^ 2 := by
    refine (norm_h2_le ha0 u hz2).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg a)
    have h2 : ‖z‖ ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hzn hz 2
    have h4 : ‖z‖ ^ 4 ≤ Z ^ 4 := pow_le_pow_left₀ hzn hz 4
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h2 hu0]
  have hC := norm_C0F_le' hρ τ
  have hsplit : cexp (hU a u z) - 1 - h1 u z / a = (cexp (hU a u z) - 1 - hU a u z) + (hU a u z - h1 u z / a) := by
    ring
  have hE := expo_inner τ
  rw [← hZdef] at hE
  set E1 := -2 * π * τ ^ 2 + 2 * π * hh * |τ|
  set E2 := Z / 400 + π / 30 * Z ^ 2
  have hE2 : 1 ≤ Real.exp E2 := Real.one_le_exp (by positivity)
  unfold Fr
  rw [← hzdef, norm_mul, hsplit]
  have hP : 0 ≤ Hf u τ ^ 2 + |u| * Z ^ 2 + π * Z ^ 4 := by positivity
  calc ‖C0F ρ τ‖ * ‖(cexp (hU a u z) - 1 - hU a u z) + (hU a u z - h1 u z / a)‖
      ≤ Real.exp E1 / 2 * ((Hf u τ / a) ^ 2 * Real.exp E2 + (|u| * Z ^ 2 + π * Z ^ 4) / a ^ 2) :=
        mul_le_mul hC ((norm_add_le _ _).trans (add_le_add hexp h2b)) (norm_nonneg _) (by positivity)
    _ ≤ Real.exp E1 / 2 * ((Hf u τ / a) ^ 2 * Real.exp E2 + (|u| * Z ^ 2 + π * Z ^ 4) / a ^ 2 * Real.exp E2) := by
        gcongr; exact le_mul_of_one_le_right (by positivity) hE2
    _ = Real.exp (E1 + E2) / 2 * (Hf u τ ^ 2 + |u| * Z ^ 2 + π * Z ^ 4) / a ^ 2 := by
        rw [Real.exp_add E1 E2]; ring
    _ ≤ _ := by
        gcongr

lemma pow3_le_exp {Z : ℝ} (hZ : 0 ≤ Z) : Z ^ 3 ≤ Real.exp (3 * Z) := by
  have h := le_exp_self' Z
  calc Z ^ 3 ≤ Real.exp Z ^ 3 := pow_le_pow_left₀ hZ h 3
    _ = Real.exp (3 * Z) := by rw [← Real.exp_nat_mul]; norm_num

lemma sq_le_exp {Z : ℝ} (hZ : 0 ≤ Z) : Z ^ 2 ≤ Real.exp (2 * Z) := by
  have h := le_exp_self' Z
  calc Z ^ 2 ≤ Real.exp Z ^ 2 := pow_le_pow_left₀ hZ h 2
    _ = Real.exp (2 * Z) := by rw [← Real.exp_nat_mul]; norm_num

lemma pi_hh_le : π * hh ≤ 2.2218 := by
  have := mul_le_mul Real.pi_lt_d4.le hh_le hh_pos.le (by norm_num); linarith

lemma far_ineq1 {t R : ℝ} (ht : 1724 ≤ t) (hR : R ≤ (1 / 2 + t) + 200 - π * t ^ 2 / 4 + 4 * π * hh * t) :
    R + 2 * (1 / 2 + t) + 800 ≤ -(1 / 2) * t ^ 2 := by
  have h1 : 4 * π * hh * t ≤ 8.9 * t := by nlinarith [pi_hh_le]
  have h2 : 3.1415 * t ^ 2 ≤ π * t ^ 2 := mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (sq_nonneg t)
  nlinarith

lemma far_ineq2 {t : ℝ} (ht : 1724 ≤ t) (c : ℝ) (hc : c ≤ 2100) :
    -2 * π * t ^ 2 + 2 * π * hh * t + 4 * (1 / 2 + t) + c ≤ -(1 / 2) * t ^ 2 := by
  have h1 : 2 * π * hh * t ≤ 4.5 * t := by nlinarith [pi_hh_le]
  have h2 : 3.1415 * t ^ 2 ≤ π * t ^ 2 := mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (sq_nonneg t)
  nlinarith

lemma norm_h1_le_far {u Z : ℝ} {z : ℂ} (hu : |u| ≤ 100) (hz : ‖z‖ ≤ Z) (hZ1 : 1 ≤ Z) :
    ‖h1 u z‖ ≤ 103 * Real.exp (3 * Z) := by
  refine (norm_h1_le u z).trans ?_
  have hzn := norm_nonneg z
  have hz3 : ‖z‖ ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hzn hz 3
  have hZ3 := pow3_le_exp (by linarith : (0 : ℝ) ≤ Z)
  have hZZ3 : Z ≤ Z ^ 3 := by
    have : 1 ≤ Z ^ 2 := by nlinarith
    calc Z = Z * 1 := by ring
      _ ≤ Z * Z ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
      _ = Z ^ 3 := by ring
  have e1 : |u| * ‖z‖ ≤ 100 * Z := mul_le_mul hu hz hzn (by norm_num)
  linarith

/-- **Far region** `Z > a/40`: `‖Fr‖ a² ≤ 3 e^{−τ²/2}`. -/
theorem norm_Fr_le_far {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hu : |u| ≤ 100) (hρ : |ρ| ≤ 1)
    (hZ : a / 40 < Zf τ) :
    ‖Fr a u ρ τ‖ * a ^ 2 ≤ 3 * Real.exp (-(1 / 2) * τ ^ 2) := by
  have ha0 : 0 < a := by linarith
  have ht : 1724 ≤ |τ| := by simp only [Zf] at hZ; linarith
  have hsq : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
  have hz : ‖zOf ρ τ‖ ≤ Zf τ := norm_zOf_le' hρ τ
  have hZ0 : 0 ≤ Zf τ := (Zf_pos τ).le
  have ha2 : a ^ 2 ≤ 1600 * Real.exp (2 * Zf τ) := by
    have h1 : a ^ 2 ≤ (40 * Zf τ) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith) 2
    have h2 := sq_le_exp hZ0
    nlinarith
  have hFr : Fr a u ρ τ = saddleF a u ρ τ - C0F ρ τ - C0F ρ τ * h1 u (zOf ρ τ) / a := by
    unfold Fr; rw [saddleF_eq]; ring
  have hC := norm_C0F_le' hρ τ
  have hS := norm_saddleF_le a u ρ τ
  have hR := re_E_le (u := u) (τ := τ) ha hρ
  have hRZ : |u| * (Zf τ / a + 2) ≤ Zf τ + 200 := by
    have : |u| * Zf τ / a ≤ Zf τ := by
      rw [div_le_iff₀ ha0]; nlinarith
    have e : |u| * (Zf τ / a + 2) = |u| * Zf τ / a + 2 * |u| := by ring
    linarith
  -- piece 1
  have p1 : ‖saddleF a u ρ τ‖ * a ^ 2 ≤ Real.exp (-(1 / 2) * τ ^ 2) := by
    set R := (2 * π * I * zOf ρ τ ^ 2 + hU a u (zOf ρ τ)).re
    calc ‖saddleF a u ρ τ‖ * a ^ 2 ≤ Real.exp R / 2 * (1600 * Real.exp (2 * Zf τ)) :=
          mul_le_mul hS ha2 (sq_nonneg a) (by positivity)
      _ = 800 * Real.exp (R + 2 * Zf τ) := by rw [Real.exp_add R]; ring
      _ ≤ Real.exp (R + 2 * Zf τ + 800) := exp_mul_le (by norm_num)
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        rw [hsq]
        have hR' : R ≤ (1 / 2 + |τ|) + 200 - π * |τ| ^ 2 / 4 + 4 * π * hh * |τ| := by
          rw [← hsq]; simp only [Zf] at hRZ ⊢; linarith
        exact far_ineq1 ht hR'
  -- the C0F exponent
  set A := -2 * π * τ ^ 2 + 2 * π * hh * |τ| with hA
  have hA2 : A + 2 * Zf τ + 800 ≤ -(1 / 2) * τ ^ 2 := by
    have := far_ineq2 ht (800 - 2 * (1 / 2 + |τ|)) (by linarith)
    rw [hA, hsq]; simp only [Zf]; linarith
  have hA4 : A + 4 * Zf τ + 2060 ≤ -(1 / 2) * τ ^ 2 := by
    have := far_ineq2 ht 2060 (by norm_num)
    rw [hA, hsq]; simp only [Zf]; linarith
  -- piece 2
  have p2 : ‖C0F ρ τ‖ * a ^ 2 ≤ Real.exp (-(1 / 2) * τ ^ 2) := by
    calc ‖C0F ρ τ‖ * a ^ 2 ≤ Real.exp A / 2 * (1600 * Real.exp (2 * Zf τ)) :=
          mul_le_mul hC ha2 (sq_nonneg a) (by positivity)
      _ = 800 * Real.exp (A + 2 * Zf τ) := by rw [Real.exp_add A]; ring
      _ ≤ Real.exp (A + 2 * Zf τ + 800) := exp_mul_le (by norm_num)
      _ ≤ _ := Real.exp_le_exp.2 hA2
  -- piece 3
  have hh1n : ‖h1 u (zOf ρ τ)‖ ≤ 103 * Real.exp (3 * Zf τ) :=
    norm_h1_le_far hu hz (by simp only [Zf]; linarith)
  have p3 : ‖C0F ρ τ * h1 u (zOf ρ τ) / a‖ * a ^ 2 ≤ Real.exp (-(1 / 2) * τ ^ 2) := by
    have e : ‖C0F ρ τ * h1 u (zOf ρ τ) / a‖ * a ^ 2 = ‖C0F ρ τ‖ * ‖h1 u (zOf ρ τ)‖ * a := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]; field_simp
    rw [e]
    have ha40 : a ≤ 40 * Real.exp (Zf τ) := by linarith [le_exp_self' (Zf τ)]
    calc ‖C0F ρ τ‖ * ‖h1 u (zOf ρ τ)‖ * a
        ≤ Real.exp A / 2 * (103 * Real.exp (3 * Zf τ)) * (40 * Real.exp (Zf τ)) := by
          gcongr
      _ = 2060 * Real.exp (A + 4 * Zf τ) := by
          rw [Real.exp_add A, show 4 * Zf τ = 3 * Zf τ + Zf τ by ring, Real.exp_add (3 * Zf τ)]; ring
      _ ≤ Real.exp (A + 4 * Zf τ + 2060) := exp_mul_le (by norm_num)
      _ ≤ _ := Real.exp_le_exp.2 hA4
  rw [hFr]
  calc ‖saddleF a u ρ τ - C0F ρ τ - C0F ρ τ * h1 u (zOf ρ τ) / a‖ * a ^ 2
      ≤ (‖saddleF a u ρ τ‖ + ‖C0F ρ τ‖ + ‖C0F ρ τ * h1 u (zOf ρ τ) / a‖) * a ^ 2 := by
        gcongr
        linarith [norm_sub_le (saddleF a u ρ τ) (C0F ρ τ),
          norm_sub_le (saddleF a u ρ τ - C0F ρ τ) (C0F ρ τ * h1 u (zOf ρ τ) / a)]
    _ = ‖saddleF a u ρ τ‖ * a ^ 2 + ‖C0F ρ τ‖ * a ^ 2 + ‖C0F ρ τ * h1 u (zOf ρ τ) / a‖ * a ^ 2 := by ring
    _ ≤ _ := by linarith

/-- **The pointwise bound**, every `τ`: `‖Fr‖ ≤ gR(u, τ)/a²` for `a ≥ 69000`, `|u| ≤ 100`, `|ρ| ≤ 1`. -/
theorem norm_Fr_le {a u ρ : ℝ} (ha : 69000 ≤ a) (hu : |u| ≤ 100) (hρ : |ρ| ≤ 1) (τ : ℝ) :
    ‖Fr a u ρ τ‖ ≤ gR u τ / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have ha2 : 0 < a ^ 2 := by positivity
  have h3 : 0 ≤ 3 * Real.exp (-(1 / 2) * τ ^ 2) := by positivity
  have hP : 0 ≤ Real.exp (-3 * τ ^ 2 + 7 / 4) / 2 * (Hf u τ ^ 2 + |u| * Zf τ ^ 2 + π * Zf τ ^ 4) := by
    have := Zf_pos τ; have := abs_nonneg u; have := Real.pi_pos; positivity
  unfold gR
  rcases le_or_gt (Zf τ) (a / 40) with hZ | hZ
  · refine (norm_Fr_le_inner ha hu hρ hZ).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) ha2.le
  · have := norm_Fr_le_far ha hu hρ hZ
    rw [le_div_iff₀ ha2]
    nlinarith

/-! ### Integrating the pointwise bound -/

lemma measurable_Fr (a u ρ : ℝ) : Measurable (Fr a u ρ) := by
  unfold Fr C0F hU h1 zOf η; fun_prop

lemma integrable_Zpow (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun τ : ℝ => Zf τ ^ j * Real.exp (-b * τ ^ 2)) := by
  have h1 : Integrable (fun τ : ℝ => ‖τ ^ j * Real.exp (-b * τ ^ 2)‖) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hb (s := (j : ℝ)) (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)
    simp_rw [Real.rpow_natCast] at this
    exact this.norm
  have h0 := integrable_exp_neg_mul_sq hb
  refine ((h0.add h1).const_mul (2 ^ j)).mono' ?_ (Eventually.of_forall fun τ => ?_)
  · exact (by fun_prop : Continuous fun τ : ℝ => Zf τ ^ j * Real.exp (-b * τ ^ 2)).aestronglyMeasurable
  · have hZ0 := (Zf_pos τ).le
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hm : Zf τ ≤ 2 * max 1 |τ| := by
      simp only [Zf]; have := le_max_left 1 |τ|; have := le_max_right 1 |τ|; linarith
    have hp : Zf τ ^ j ≤ 2 ^ j * (1 + |τ| ^ j) := by
      calc Zf τ ^ j ≤ (2 * max 1 |τ|) ^ j := pow_le_pow_left₀ hZ0 hm j
        _ = 2 ^ j * max 1 |τ| ^ j := mul_pow _ _ _
        _ ≤ 2 ^ j * (1 + |τ| ^ j) := by
          gcongr
          rcases le_total 1 |τ| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg τ) j]
    have he := Real.exp_pos (-b * τ ^ 2)
    calc Zf τ ^ j * Real.exp (-b * τ ^ 2) ≤ 2 ^ j * (1 + |τ| ^ j) * Real.exp (-b * τ ^ 2) :=
          mul_le_mul_of_nonneg_right hp he.le
      _ = 2 ^ j * (Real.exp (-b * τ ^ 2) + |τ| ^ j * Real.exp (-b * τ ^ 2)) := by ring

/-- `gR` as a combination of the Gaussian moments `Z^j e^{−3τ²}` and `e^{−τ²/2}`. -/
lemma gR_eq (u τ : ℝ) : gR u τ = Real.exp (7 / 4) / 2 *
    ((9 / 4 * |u| ^ 2 + |u|) * (Zf τ ^ 2 * Real.exp (-3 * τ ^ 2)) +
      (4 * π * |u| + π) * (Zf τ ^ 4 * Real.exp (-3 * τ ^ 2)) +
      16 * π ^ 2 / 9 * (Zf τ ^ 6 * Real.exp (-3 * τ ^ 2))) + 3 * Real.exp (-(1 / 2) * τ ^ 2) := by
  unfold gR Hf
  rw [show -3 * τ ^ 2 + 7 / 4 = 7 / 4 + -3 * τ ^ 2 by ring, Real.exp_add]
  ring

lemma integrable_gR (u : ℝ) : Integrable (gR u) := by
  rw [show gR u = _ from funext (gR_eq u)]
  have h3 : (0 : ℝ) < 3 := by norm_num
  exact ((((integrable_Zpow 2 h3).const_mul _).add ((integrable_Zpow 4 h3).const_mul _)).add
    ((integrable_Zpow 6 h3).const_mul _)).const_mul _ |>.add
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 3)

/-- The Gaussian moments `ν_j = ∫ (1/2 + |τ|)^j e^{−3τ²} dτ`. -/
def ν (j : ℕ) : ℝ := ∫ τ : ℝ, Zf τ ^ j * Real.exp (-3 * τ ^ 2)

/-- `Kint(u)` in closed form through `ν₂, ν₄, ν₆`. -/
theorem Kint_eq (u : ℝ) : Kint u = Real.exp (7 / 4) / 2 *
    ((9 / 4 * |u| ^ 2 + |u|) * ν 2 + (4 * π * |u| + π) * ν 4 + 16 * π ^ 2 / 9 * ν 6) +
      3 * Real.sqrt (π / (1 / 2)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  unfold Kint
  rw [show gR u = _ from funext (gR_eq u)]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_add, integral_add, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_gaussian]
  · rfl
  all_goals first
    | exact (integrable_Zpow _ h3).const_mul _
    | exact ((integrable_Zpow 2 h3).const_mul _).add ((integrable_Zpow 4 h3).const_mul _)
    | exact (((((integrable_Zpow 2 h3).const_mul _).add ((integrable_Zpow 4 h3).const_mul _)).add
        ((integrable_Zpow 6 h3).const_mul _)).const_mul _)
    | exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 3)

lemma integrable_Fr {a u ρ : ℝ} (ha : 69000 ≤ a) (hu : |u| ≤ 100) (hρ : |ρ| ≤ 1) : Integrable (Fr a u ρ) :=
  ((integrable_gR u).div_const (a ^ 2)).mono' (measurable_Fr a u ρ).aestronglyMeasurable
    (Eventually.of_forall (norm_Fr_le ha hu hρ))

/-- `e^{iπ/8}∫ saddleF − C₀int − C₁int/a = e^{iπ/8}∫ Fr` (exact; `Fr` integrable). -/
theorem saddle_sub_eq {a u ρ : ℝ} (hF : Integrable (Fr a u ρ)) :
    cexp (π / 8 * I) * (∫ τ : ℝ, saddleF a u ρ τ) - C0int ρ - C1int ρ u / a =
      cexp (π / 8 * I) * ∫ τ : ℝ, Fr a u ρ τ := by
  have hC : Integrable (C0F ρ) := by
    have := C1.integrable_G 0 ρ
    have e : C1.G 0 ρ = C0F ρ := by funext τ; simp [C1.G]
    rwa [e] at this
  have hCh : Integrable (fun τ => C0F ρ τ * h1 u (zOf ρ τ)) := by
    have e : (fun τ => C0F ρ τ * h1 u (zOf ρ τ)) =
        fun τ => -(u : ℂ) * C1.G 1 ρ τ - 2 * π * I / 3 * C1.G 3 ρ τ := by
      funext τ; simp only [C1.G, h1]; ring
    rw [e]; exact ((C1.integrable_G 1 ρ).const_mul _).sub ((C1.integrable_G 3 ρ).const_mul _)
  have hs : (fun τ => saddleF a u ρ τ) =
      fun τ => Fr a u ρ τ + C0F ρ τ + C0F ρ τ * h1 u (zOf ρ τ) / a := by
    funext τ; rw [saddleF_eq]; unfold Fr; ring
  rw [hs, integral_add (f := fun τ => Fr a u ρ τ + C0F ρ τ) (hF.add hC) (hCh.div_const _),
    integral_add hF hC, integral_div]
  unfold C0int C1int
  ring

lemma norm_phase8 : ‖cexp (π / 8 * I)‖ = 1 := by
  rw [show (π / 8 * I : ℂ) = ((π / 8 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- **D4d-9 R4 (saddle form).** For `a ≥ 69000`, `|u| ≤ 100`, `|ρ| ≤ 1`:
`‖e^{iπ/8}∫ saddleF − C₀int(ρ) − C₁int(ρ, u)/a‖ ≤ Kint(u)/a²`. -/
theorem norm_saddle_sub_C1_le {a u ρ : ℝ} (ha : 69000 ≤ a) (hu : |u| ≤ 100) (hρ : |ρ| ≤ 1) :
    ‖cexp (π / 8 * I) * (∫ τ : ℝ, saddleF a u ρ τ) - C0int ρ - C1int ρ u / a‖ ≤ Kint u / a ^ 2 := by
  rw [saddle_sub_eq (integrable_Fr ha hu hρ), norm_mul, norm_phase8, one_mul]
  calc ‖∫ τ : ℝ, Fr a u ρ τ‖ ≤ ∫ τ : ℝ, gR u τ / a ^ 2 :=
        norm_integral_le_of_norm_le ((integrable_gR u).div_const _) (Eventually.of_forall (norm_Fr_le ha hu hρ))
    _ = Kint u / a ^ 2 := by unfold Kint; exact integral_div _ _

/-- **D4d-9 R4.** For `T' > 0` with `a = √(T'/2π) ≥ 69000`, `|u| ≤ 100`, and `N` with `|ρ| ≤ 1`,
`ρ = 1 − 2(a − N)`: `‖Q_N(u) − C₀int(ρ) − C₁int(ρ, u)/a‖ ≤ Kint(u)/a²`. -/
theorem norm_Qr_sub_C1_le {T' : ℝ} (hT : 0 < T') (N : ℕ) {u : ℝ} (ha : 69000 ≤ aOf T') (hu : |u| ≤ 100)
    (hρ : |rhoOf N (aOf T')| ≤ 1) :
    ‖Qr N T' u - C0int (rhoOf N (aOf T')) - C1int (rhoOf N (aOf T')) u / aOf T'‖ ≤ Kint u / aOf T' ^ 2 := by
  rw [Qr_saddle hT N u]
  exact norm_saddle_sub_C1_le ha hu hρ

/-- With `N = ⌊a⌋`, `ρ = 1 − 2(a − ⌊a⌋) ∈ (−1, 1]`. -/
lemma abs_rhoOf_floor_le {a : ℝ} (ha : 0 ≤ a) : |rhoOf ⌊a⌋₊ a| ≤ 1 := by
  unfold rhoOf
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  rw [abs_le]; constructor <;> linarith

/-- **D4d-9 R4, in `AriasNorm`'s form** (`N = ⌊a⌋`). -/
theorem norm_Qr_floor_sub_C1_le {T' : ℝ} (hT : 0 < T') {u : ℝ} (ha : 69000 ≤ aOf T') (hu : |u| ≤ 100) :
    ‖Qr ⌊aOf T'⌋₊ T' u - C0int (rhoOf ⌊aOf T'⌋₊ (aOf T')) -
        C1int (rhoOf ⌊aOf T'⌋₊ (aOf T')) u / aOf T'‖ ≤ Kint u / aOf T' ^ 2 :=
  norm_Qr_sub_C1_le hT _ ha hu (abs_rhoOf_floor_le (by linarith))

/-! ### The constant: `Kint(u) ≤ 91 + 40|u| + (13/2)u²` -/

/-- Half-line Gaussian moments `m_i = ∫_0^∞ t^i e^{−3t²} dt`. -/
def m (i : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ i * Real.exp (-3 * t ^ 2)

lemma integrableOn_m (i : ℕ) : IntegrableOn (fun t : ℝ => t ^ i * Real.exp (-3 * t ^ 2)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3) (s := (i : ℝ))
    (by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith)
  simpa [Real.rpow_natCast] using this

lemma m_eq (i : ℕ) : m i = (3 : ℝ) ^ (-((i : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((i : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (i : ℝ)) (b := 3) two_pos
    (by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith) (by norm_num)
  rw [← h]
  unfold m
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  simp [Real.rpow_natCast]

/-- `c = 3^{−1/2} √π = √(π/3)`. -/
abbrev cG : ℝ := (3 : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt π

lemma cG_le : cG ≤ 1.0234 := by
  have h0 : 0 ≤ cG := by positivity
  have h3 : ((3 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsq : cG ^ 2 = π / 3 := by
    simp only [cG]; rw [mul_pow, h3, Real.sq_sqrt Real.pi_pos.le]; ring
  nlinarith [Real.pi_lt_d4]

lemma rpow3 (k : ℕ) : (3 : ℝ) ^ (-((2 * k : ℕ) + 1 : ℝ) / 2) = (3 : ℝ) ^ (-(1 : ℝ) / 2) / 3 ^ k := by
  rw [show (-((2 * k : ℕ) + 1 : ℝ) / 2) = -(1 : ℝ) / 2 + (-(k : ℝ)) by push_cast; ring,
    Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]
  ring

lemma Gamma_half : Real.Gamma (1 / 2) = Real.sqrt π := Real.Gamma_one_half_eq

lemma Gamma_3half : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Gamma_half]; ring

lemma Gamma_5half : Real.Gamma (5 / 2) = 3 * Real.sqrt π / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Gamma_3half]; ring

lemma Gamma_7half : Real.Gamma (7 / 2) = 15 * Real.sqrt π / 8 := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Gamma_5half]; ring

lemma m0 : m 0 = cG / 2 := by
  rw [m_eq]; norm_num [Gamma_half]; ring

lemma m1 : m 1 = 1 / 6 := by
  rw [m_eq]; norm_num [Real.Gamma_one]

lemma m2 : m 2 = cG / 12 := by
  have := rpow3 1
  rw [m_eq]; norm_num at this ⊢; rw [this, Gamma_3half]; ring

lemma m3 : m 3 = 1 / 18 := by
  rw [m_eq]; norm_num [Real.Gamma_two]

lemma m4 : m 4 = cG / 24 := by
  have := rpow3 2
  rw [m_eq]; norm_num at this ⊢; rw [this, Gamma_5half]; ring

lemma m5 : m 5 = 1 / 27 := by
  rw [m_eq]
  have : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; norm_num
  norm_num [this]

lemma m6 : m 6 = 5 * cG / 144 := by
  have := rpow3 3
  rw [m_eq]; norm_num at this ⊢; rw [this, Gamma_7half]; ring

lemma ν_eq_half (j : ℕ) : ν j = 2 * ∫ t in Ioi (0 : ℝ), (1 / 2 + t) ^ j * Real.exp (-3 * t ^ 2) := by
  unfold ν
  have : (fun τ : ℝ => Zf τ ^ j * Real.exp (-3 * τ ^ 2)) =
      fun τ => (fun t : ℝ => (1 / 2 + t) ^ j * Real.exp (-3 * t ^ 2)) |τ| := by
    funext τ; simp [Zf, sq_abs]
  rw [this]
  exact integral_comp_abs (f := fun t : ℝ => (1 / 2 + t) ^ j * Real.exp (-3 * t ^ 2))

lemma setInt_m (c : ℝ) (i : ℕ) :
    ∫ t in Ioi (0 : ℝ), c * (t ^ i * Real.exp (-3 * t ^ 2)) = c * m i := integral_const_mul _ _

lemma ν2_eq : ν 2 = 2 * (m 2 + m 1 + 1 / 4 * m 0) := by
  rw [ν_eq_half]
  have e : (fun t : ℝ => (1 / 2 + t) ^ 2 * Real.exp (-3 * t ^ 2)) = fun t =>
      (t ^ 2 * Real.exp (-3 * t ^ 2) + t ^ 1 * Real.exp (-3 * t ^ 2)) + 1 / 4 * (t ^ 0 * Real.exp (-3 * t ^ 2)) := by
    funext t; ring
  have I := integrableOn_m
  rw [e, integral_add, integral_add, setInt_m]
  · rfl
  all_goals first
    | exact I _
    | exact (I _).const_mul _
    | exact (I _).add (I _)

lemma ν4_eq : ν 4 = 2 * (m 4 + 2 * m 3 + 3 / 2 * m 2 + 1 / 2 * m 1 + 1 / 16 * m 0) := by
  rw [ν_eq_half]
  have e : (fun t : ℝ => (1 / 2 + t) ^ 4 * Real.exp (-3 * t ^ 2)) = fun t =>
      t ^ 4 * Real.exp (-3 * t ^ 2) + 2 * (t ^ 3 * Real.exp (-3 * t ^ 2)) +
        3 / 2 * (t ^ 2 * Real.exp (-3 * t ^ 2)) + 1 / 2 * (t ^ 1 * Real.exp (-3 * t ^ 2)) +
        1 / 16 * (t ^ 0 * Real.exp (-3 * t ^ 2)) := by
    funext t; ring
  have I := integrableOn_m
  rw [e, integral_add, integral_add, integral_add, integral_add, setInt_m, setInt_m, setInt_m, setInt_m]
  · rfl
  all_goals first
    | exact I _
    | exact (I _).const_mul _
    | exact (I _).add ((I _).const_mul _)
    | exact ((I _).add ((I _).const_mul _)).add ((I _).const_mul _)
    | exact (((I _).add ((I _).const_mul _)).add ((I _).const_mul _)).add ((I _).const_mul _)

lemma ν6_eq : ν 6 = 2 * (m 6 + 3 * m 5 + 15 / 4 * m 4 + 5 / 2 * m 3 + 15 / 16 * m 2 + 3 / 16 * m 1 +
    1 / 64 * m 0) := by
  rw [ν_eq_half]
  have e : (fun t : ℝ => (1 / 2 + t) ^ 6 * Real.exp (-3 * t ^ 2)) = fun t =>
      t ^ 6 * Real.exp (-3 * t ^ 2) + 3 * (t ^ 5 * Real.exp (-3 * t ^ 2)) +
        15 / 4 * (t ^ 4 * Real.exp (-3 * t ^ 2)) + 5 / 2 * (t ^ 3 * Real.exp (-3 * t ^ 2)) +
        15 / 16 * (t ^ 2 * Real.exp (-3 * t ^ 2)) + 3 / 16 * (t ^ 1 * Real.exp (-3 * t ^ 2)) +
        1 / 64 * (t ^ 0 * Real.exp (-3 * t ^ 2)) := by
    funext t; ring
  have I := integrableOn_m
  rw [e, integral_add, integral_add, integral_add, integral_add, integral_add, integral_add,
    setInt_m, setInt_m, setInt_m, setInt_m, setInt_m, setInt_m]
  · rfl
  all_goals first
    | exact I _
    | exact (I _).const_mul _
    | exact (I _).add ((I _).const_mul _)
    | exact ((I _).add ((I _).const_mul _)).add ((I _).const_mul _)
    | exact (((I _).add ((I _).const_mul _)).add ((I _).const_mul _)).add ((I _).const_mul _)
    | exact ((((I _).add ((I _).const_mul _)).add ((I _).const_mul _)).add ((I _).const_mul _)).add
        ((I _).const_mul _)
    | exact (((((I _).add ((I _).const_mul _)).add ((I _).const_mul _)).add ((I _).const_mul _)).add
        ((I _).const_mul _)).add ((I _).const_mul _)

lemma ν2_le : ν 2 ≤ 0.76 := by
  rw [ν2_eq, m2, m1, m0]; nlinarith [cG_le]

lemma ν4_le : ν 4 ≤ 0.795 := by
  rw [ν4_eq, m4, m3, m2, m1, m0]; nlinarith [cG_le]

lemma ν6_le : ν 6 ≤ 1.13 := by
  rw [ν6_eq, m6, m5, m4, m3, m2, m1, m0]; nlinarith [cG_le]

lemma ν_nonneg (j : ℕ) : 0 ≤ ν j :=
  integral_nonneg fun τ => by have := Zf_pos τ; positivity

/-- **The explicit constant.** `Kint(u) ≤ 91 + 40|u| + (13/2)u²` (float: `Kint(u) ≈ 71.7 + 30.9|u| + 4.92u²`). -/
theorem Kint_le (u : ℝ) : Kint u ≤ 91 + 40 * |u| + 13 / 2 * u ^ 2 := by
  rw [Kint_eq]
  have he : Real.exp (7 / 4) ≤ 7.3891 := by
    have h1 : Real.exp (7 / 4) ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_pos 1
    nlinarith
  have hs : Real.sqrt (π / (1 / 2)) ≤ 2.5067 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d4; norm_num; linarith
  have hu0 := abs_nonneg u
  have husq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hp1 := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  have h2 := ν2_le; have h4 := ν4_le; have h6 := ν6_le
  have n2 := ν_nonneg 2; have n4 := ν_nonneg 4; have n6 := ν_nonneg 6
  have hE0 := Real.exp_pos (7 / 4)
  -- the bracket
  set B := (9 / 4 * |u| ^ 2 + |u|) * ν 2 + (4 * π * |u| + π) * ν 4 + 16 * π ^ 2 / 9 * ν 6 with hB
  have hB1 : B ≤ (9 / 4 * u ^ 2 + |u|) * 0.76 + (4 * 3.1416 * |u| + 3.1416) * 0.795 + 16 * 3.1416 ^ 2 / 9 * 1.13 := by
    rw [hB, husq]
    have a1 : (9 / 4 * u ^ 2 + |u|) * ν 2 ≤ (9 / 4 * u ^ 2 + |u|) * 0.76 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have a2 : (4 * π * |u| + π) * ν 4 ≤ (4 * 3.1416 * |u| + 3.1416) * 0.795 :=
      mul_le_mul (by nlinarith) h4 n4 (by positivity)
    have a3 : 16 * π ^ 2 / 9 * ν 6 ≤ 16 * 3.1416 ^ 2 / 9 * 1.13 :=
      mul_le_mul (by nlinarith) h6 n6 (by positivity)
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hEB : Real.exp (7 / 4) / 2 * B ≤ 7.3891 / 2 * B := by
    apply mul_le_mul_of_nonneg_right _ hB0; linarith
  nlinarith [mul_le_mul_of_nonneg_left hB1 (by norm_num : (0 : ℝ) ≤ 7.3891 / 2), sq_nonneg u]

/-- **D4d-9 R4 with explicit constant** (`N = ⌊a⌋`, `AriasNorm`'s `Q`):
`‖Q_N(u) − C₀int(ρ) − C₁int(ρ, u)/a‖ ≤ (91 + 40|u| + (13/2)u²)/a²` for `a ≥ 69000`, `|u| ≤ 100`. -/
theorem norm_Qr_floor_sub_C1_le' {T' : ℝ} (hT : 0 < T') {u : ℝ} (ha : 69000 ≤ aOf T') (hu : |u| ≤ 100) :
    ‖Qr ⌊aOf T'⌋₊ T' u - C0int (rhoOf ⌊aOf T'⌋₊ (aOf T')) -
        C1int (rhoOf ⌊aOf T'⌋₊ (aOf T')) u / aOf T'‖ ≤ (91 + 40 * |u| + 13 / 2 * u ^ 2) / aOf T' ^ 2 :=
  (norm_Qr_floor_sub_C1_le hT ha hu).trans (div_le_div_of_nonneg_right (Kint_le u) (sq_nonneg _))

end DbnConverse.HeatFlow.Rem2
