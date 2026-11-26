import DbnConverse.DobnerSeries
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.StripBounds

/-!
# The saddle point for the deformed gamma factor (Dobner's Lemma `mainlemma`, qualitative)

Notation (`c > 0`): `E(s) = (c/4)(Log s − log 2π)`, `J(s) = s + E(s)`, `γ_t(s) = γ(s) e^{E(s)²/c}`.
For `h ≥ 0` the line integral `∫ gK c (J(s) + h) (p + iv) dv` is taken on the line through
`p = s + (h + K − Re s)` (real part `h + K`, `K` fixed), and normalised:

  `Rat c K s h v = gK c (J + h) (p + iv) / (γ_t(s) e^{(2h/c) E})
                 = e^{(d + iv)²/c} · γ(s + u) / (γ(s) e^{(2/c) E u})`,   `d = K − Re s`, `u = h + d + iv`.

The second factor is `e^{q}` with `q = u²/(4s) + Λ` small by the ratio lemma (`gam_ratio`), so
`∫ Rat dv → ∫ e^{(d+iv)²/c} dv = √(πc)`. This file proves, uniformly on a vertical strip `a ≤ Re s ≤ b`:

* `norm_Rat_le`: `|Rat c K s h v| ≤ C e^{κh} Γ((h+K)/2) e^{−v²/(2c)}` for all `h ≥ 0`, `v`, `Im s ≥ Y`;
* `tendsto_integral_Rat`: for each fixed `h ≥ 0`, `∫ Rat c K s h v dv → √(πc)` as `Im s → ∞`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace DbnConverse.Dobner

open DeBruijnNewman

/-- `E(s) = (c/4)(Log s − log 2π)`. -/
noncomputable def EE (c : ℝ) (s : ℂ) : ℂ := c / 4 * (log s - Real.log (2 * π))

/-- `J(s) = s + (c/4)(Log s − log 2π)`. -/
noncomputable def JJ (c : ℝ) (s : ℂ) : ℂ := s + EE c s

/-- `γ_t(s) = γ(s) exp(E(s)²/c)`. -/
noncomputable def gamT (c : ℝ) (s : ℂ) : ℂ := gam s * cexp (EE c s ^ 2 / c)

/-- The normalised saddle-point integrand. -/
noncomputable def Rat (c K : ℝ) (s : ℂ) (h v : ℝ) : ℂ :=
  gK c (JJ c s + h) (s + ((h + K - s.re : ℝ) : ℂ) + v * I) /
    (gamT c s * cexp (2 * h / c * EE c s))

/-! ### Elementary inequalities -/

/-- `−v²/c + β|v| ≤ cβ²/2 − v²/(2c)`. -/
lemma gauss_absorb {c : ℝ} (hc : 0 < c) (β v : ℝ) :
    Real.exp (-v ^ 2 / c + β * |v|) ≤ Real.exp (c * β ^ 2 / 2) * Real.exp (-v ^ 2 / (2 * c)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← sq_abs v]
  set w := |v|
  have h : 0 ≤ (w - c * β) ^ 2 / (2 * c) := by positivity
  have e : (w - c * β) ^ 2 / (2 * c) = w ^ 2 / (2 * c) - β * w + c * β ^ 2 / 2 := by
    field_simp; ring
  have e2 : -w ^ 2 / c = -(w ^ 2 / (2 * c)) - w ^ 2 / (2 * c) := by field_simp; ring
  rw [e] at h; rw [e2]
  have : -w ^ 2 / (2 * c) = -(w ^ 2 / (2 * c)) := by ring
  rw [this]; linarith

/-- `w ≤ e^w`. -/
lemma le_exp_self (w : ℝ) : w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]

/-- `w² ≤ e^{2w}` for `w ≥ 0`. -/
lemma sq_le_exp_two_mul {w : ℝ} (hw : 0 ≤ w) : w ^ 2 ≤ Real.exp (2 * w) := by
  have h := le_exp_self w
  rw [show 2 * w = w + w by ring, Real.exp_add, sq]
  exact mul_le_mul h h hw (Real.exp_pos _).le

/-! ### The normalised integrand -/

/-- `(Log s − log 2π)/2 = (2/c) E(s)`. -/
lemma half_log_eq {c : ℝ} (hc : 0 < c) (s : ℂ) :
    (log s - Real.log (2 * π)) / 2 = 2 / c * EE c s := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  unfold EE; field_simp; ring

/-- The ratio `γ(s + u) / (γ(s) e^{(2/c) E u})`. -/
noncomputable def rhoR (c : ℝ) (s u : ℂ) : ℂ := gam (s + u) / (gam s * cexp (2 / c * EE c s * u))

/-- **The normalised integrand factorises**: `Rat = e^{(d+iv)²/c} · rhoR`. -/
lemma Rat_eq {c : ℝ} (hc : 0 < c) (K : ℝ) {s : ℂ} (hs : 0 < s.im) (h v : ℝ) :
    Rat c K s h v = cexp ((((K - s.re : ℝ) : ℂ) + v * I) ^ 2 / c) *
      rhoR c s (((h + K - s.re : ℝ) : ℂ) + v * I) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hg := gam_ne_zero hs.ne'
  unfold Rat rhoR gK gamT JJ
  set E := EE c s
  set u : ℂ := ((h + K - s.re : ℝ) : ℂ) + v * I
  set d : ℂ := ((K - s.re : ℝ) : ℂ) + v * I
  have hud : u = h + d := by simp only [u, d]; push_cast; ring
  rw [show s + ((h + K - s.re : ℝ) : ℂ) + v * I = s + u by simp only [u]; ring]
  have lhs : cexp ((s + u - (s + E + h)) ^ 2 / c) * gam (s + u) /
      (gam s * cexp (E ^ 2 / c) * cexp (2 * h / c * E)) =
      gam (s + u) / gam s * cexp ((s + u - (s + E + h)) ^ 2 / c - E ^ 2 / c - 2 * h / c * E) := by
    rw [Complex.exp_sub, Complex.exp_sub]; field_simp
  have rhs : cexp (d ^ 2 / c) * (gam (s + u) / (gam s * cexp (2 / c * E * u))) =
      gam (s + u) / gam s * cexp (d ^ 2 / c - 2 / c * E * u) := by
    rw [Complex.exp_sub]; field_simp
  rw [lhs, rhs]
  congr 2
  rw [hud]; field_simp; ring

/-- **Regime I** (ratio lemma): `rhoR = e^q` with `q` controlled. -/
lemma rhoR_eq_exp {c : ℝ} (hc : 0 < c) {s u : ℂ} (hs : 0 < s.im) (hz : 0 < (s + u).im)
    (hu : ‖u‖ ≤ ‖s‖ / 2) {B : ℝ} (hB : ∀ r ∈ Icc (0 : ℝ) 1, ‖rhoG (s + r * u)‖ ≤ B) :
    ∃ q : ℂ, rhoR c s u = cexp q ∧
      ‖q‖ ≤ ‖u‖ ^ 2 / (4 * ‖s‖) + ‖u‖ ^ 3 / ‖s‖ ^ 2 + ‖u‖ * B := by
  have hzs : (s + u) - s = u := by ring
  obtain ⟨Λ, hΛ, hΛb⟩ := gam_ratio hs hz (by rwa [hzs]) (B := B) (by simpa [hzs] using hB)
  rw [hzs] at hΛ hΛb
  refine ⟨u ^ 2 / (4 * s) + Λ, ?_, ?_⟩
  · have hg := gam_ne_zero hs.ne'
    unfold rhoR
    rw [hΛ, half_log_eq hc, add_assoc, Complex.exp_add]
    field_simp
  · have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have e : ‖u ^ 2 / (4 * s)‖ = ‖u‖ ^ 2 / (4 * ‖s‖) := by
      rw [norm_div, norm_pow, norm_mul]; norm_num
    calc ‖u ^ 2 / (4 * s) + Λ‖ ≤ ‖u ^ 2 / (4 * s)‖ + ‖Λ‖ := norm_add_le _ _
      _ ≤ _ := by rw [e]; linarith

/-! ### A lower bound for `|γ(s)|` on a vertical strip -/

lemma norm_log_le_add {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖log w‖ ≤ ‖w‖ + π := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im, abs_of_nonneg (Real.log_nonneg hw)]
  have h1 := Real.log_le_self (norm_nonneg w)
  have h2 := abs_arg_le_pi w
  linarith

lemma arith_lower {D y q : ℝ} (hD : 0 ≤ D) (hy : 0 ≤ y)
    (hq : q ≤ D / 2 * y + (11 / 2 + π / 2) * D + D ^ 2 + D ^ 3) :
    π * y / 4 + q ≤ (π / 4 + D / 2 + 7 * D + D ^ 2 + D ^ 3 + D) * (1 + y) := by
  have hpi := Real.pi_le_four
  have h1 : π * D ≤ 4 * D := mul_le_mul_of_nonneg_right hpi hD
  have h2 : 0 ≤ (8 * D + D ^ 2 + D ^ 3) * y := mul_nonneg (by positivity) hy
  nlinarith [Real.pi_pos]

/-- `|γ(s)| ≥ e^{−A(1 + Im s)}` on `a ≤ Re s ≤ b`, high up. -/
theorem exists_norm_gam_ge (a b : ℝ) :
    ∃ A Y : ℝ, 0 < A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
      Real.exp (-(A * (1 + s.im))) ≤ ‖gam s‖ := by
  set D : ℝ := |a| + |b| + 2
  have hD : 0 ≤ D := by positivity
  obtain ⟨C₀, Y₀, hC₀, hY₀, hρ⟩ := exists_norm_rhoG_le (min 2 a)
  set A : ℝ := π / 4 + D / 2 + 7 * D + D ^ 2 + D ^ 3 + D
  have hA : 0 < A := by positivity
  refine ⟨A, max (max 3 (2 * D)) (max Y₀ C₀), hA, fun s ha hb hY => ?_⟩
  set y := s.im
  have hy3 : 3 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hyD : 2 * D ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hyY : Y₀ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hyC : C₀ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  set s₀ : ℂ := 2 + y * I
  have hs₀im : s₀.im = y := by simp [s₀]
  have hs₀re : s₀.re = 2 := by simp [s₀]
  have hdiff : s - s₀ = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s₀, y]
  have hx2 : |s.re - 2| ≤ D := by
    simp only [D]; rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
  have hnd : ‖s - s₀‖ ≤ D := by rw [hdiff, norm_real, Real.norm_eq_abs]; exact hx2
  have hs₀n : y ≤ ‖s₀‖ := by
    have := abs_im_le_norm s₀; rw [hs₀im, abs_of_pos (by linarith)] at this; exact this
  have hs₀n' : ‖s₀‖ ≤ 2 + y := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [hs₀re, hs₀im]; simp only [abs_of_pos (show (0 : ℝ) < y by linarith)]; norm_num
  have hs₀1 : 1 ≤ ‖s₀‖ := by linarith
  have hB : ∀ r ∈ Icc (0 : ℝ) 1, ‖rhoG (s₀ + r * (s - s₀))‖ ≤ 1 := by
    intro r hr
    have him : (s₀ + r * (s - s₀)).im = y := by rw [hdiff]; simp [hs₀im]
    have hre : min 2 a ≤ (s₀ + r * (s - s₀)).re := by
      rw [hdiff]; simp only [add_re, hs₀re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      rcases le_total 2 s.re with h | h
      · have : 0 ≤ r * (s.re - 2) := mul_nonneg hr.1 (by linarith)
        linarith [min_le_left 2 a]
      · have : r * (s.re - 2) ≥ s.re - 2 := by nlinarith [hr.2]
        linarith [min_le_right 2 a]
    have := hρ _ hre (by rw [him]; exact hyY)
    rw [him] at this
    exact this.trans ((div_le_one (by linarith)).mpr hyC)
  have hs0pos : 0 < s₀.im := by rw [hs₀im]; linarith
  have hspos : 0 < s.im := by simp only [y] at hy3; linarith
  obtain ⟨Λ, hΛ, hΛb⟩ := gam_ratio hs0pos hspos (by linarith) hB
  set Q := (log s₀ - Real.log (2 * π)) / 2 * (s - s₀) + (s - s₀) ^ 2 / (4 * s₀) + Λ
  have hlog2pi : |Real.log (2 * π)| ≤ 7 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * π), Real.pi_le_four]
  have hlog : ‖log s₀ - Real.log (2 * π)‖ ≤ 2 + y + π + 7 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    linarith [norm_log_le_add hs₀1]
  have hQ : ‖Q‖ ≤ D / 2 * y + (11 / 2 + π / 2) * D + D ^ 2 + D ^ 3 := by
    have t1 : ‖(log s₀ - Real.log (2 * π)) / 2 * (s - s₀)‖ ≤ (2 + y + π + 7) / 2 * D := by
      rw [norm_mul, norm_div]; norm_num
      exact mul_le_mul (by linarith) hnd (norm_nonneg _) (by positivity)
    have t2 : ‖(s - s₀) ^ 2 / (4 * s₀)‖ ≤ D ^ 2 := by
      rw [norm_div, norm_pow, norm_mul]; norm_num
      rw [div_le_iff₀ (by positivity)]
      have : ‖s - s₀‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnd 2
      nlinarith [sq_nonneg D]
    have t3 : ‖Λ‖ ≤ D ^ 3 + D := by
      refine hΛb.trans ?_
      have h3 : ‖s - s₀‖ ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnd 3
      have h4 : ‖s - s₀‖ ^ 3 / ‖s₀‖ ^ 2 ≤ ‖s - s₀‖ ^ 3 :=
        div_le_self (by positivity) (one_le_pow₀ hs₀1)
      nlinarith
    calc ‖Q‖ ≤ ‖(log s₀ - Real.log (2 * π)) / 2 * (s - s₀)‖ + ‖(s - s₀) ^ 2 / (4 * s₀)‖ + ‖Λ‖ :=
          norm_add₃_le
      _ ≤ (2 + y + π + 7) / 2 * D + D ^ 2 + (D ^ 3 + D) := by linarith
      _ = _ := by ring
  have hg0 := norm_gam_two_add_I_ge hy3
  rw [hΛ, norm_mul, Complex.norm_exp]
  have hre : -‖Q‖ ≤ Q.re := by linarith [neg_abs_le Q.re, abs_re_le_norm Q]
  have e1 : Real.exp (-(A * (1 + y))) ≤ Real.exp (-(π * y) / 4) * Real.exp (-‖Q‖) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hpi := Real.pi_le_four
    have hy0 : 0 ≤ y := by linarith
    have := arith_lower hD hy0 hQ
    simp only [A]; linarith
  calc Real.exp (-(A * (1 + y))) ≤ Real.exp (-(π * y) / 4) * Real.exp (-‖Q‖) := e1
    _ ≤ ‖gam s₀‖ * Real.exp Q.re := by
        gcongr

/-! ### The two regimes -/

lemma norm_cexp_sq_line {c : ℝ} (hc : 0 < c) (d v : ℝ) :
    ‖cexp (((d : ℂ) + v * I) ^ 2 / c)‖ = Real.exp ((d ^ 2 - v ^ 2) / c) := by
  rw [norm_cexp_div_real]; congr 2; simp [sq]

lemma norm_line_le (e v : ℝ) : ‖(e : ℂ) + v * I‖ ≤ |e| + |v| := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_; simp

lemma im_le_norm' {s : ℂ} (hs : 0 ≤ s.im) : s.im ≤ ‖s‖ := by
  have := abs_im_le_norm s; rwa [abs_of_nonneg hs] at this

/-- **Regime I**: when `e + |v| ≤ Im s / 2` the ratio is `e^q` with `q = O((e + |v|)³ / Im s)`. -/
lemma regimeI {c : ℝ} (hc : 0 < c) {a C₀ Y₀ : ℝ}
    (hρ : ∀ w : ℂ, a ≤ w.re → Y₀ ≤ w.im → ‖rhoG w‖ ≤ C₀ / w.im) (hC₀ : 0 ≤ C₀)
    {s : ℂ} (ha : a ≤ s.re) (hyY : 2 * Y₀ ≤ s.im) (hy0 : 0 < s.im) {e v : ℝ} (he : 0 ≤ e)
    (hm : e + |v| ≤ s.im / 2) :
    ∃ q : ℂ, rhoR c s ((e : ℂ) + v * I) = cexp q ∧
      ‖q‖ ≤ (e + |v|) ^ 2 / (4 * s.im) + (e + |v|) ^ 3 / s.im ^ 2 + (e + |v|) * (2 * C₀ / s.im) := by
  set y := s.im
  set u : ℂ := (e : ℂ) + v * I
  have hu : ‖u‖ ≤ e + |v| := by simpa [abs_of_nonneg he] using norm_line_le e v
  have hsy : y ≤ ‖s‖ := im_le_norm' hy0.le
  have hv : |v| ≤ y / 2 := by linarith
  have hvl : -(y / 2) ≤ v := by linarith [neg_abs_le v]
  have hz : 0 < (s + u).im := by simp only [u, add_im, ofReal_im, mul_im, ofReal_re, I_im,
    I_re, mul_zero, mul_one, zero_add]; linarith
  have hus : ‖u‖ ≤ ‖s‖ / 2 := by linarith
  have hB : ∀ r ∈ Icc (0 : ℝ) 1, ‖rhoG (s + r * u)‖ ≤ 2 * C₀ / y := by
    intro r hr
    have hre : a ≤ (s + r * u).re := by
      simp only [u, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        mul_one, zero_mul, add_zero]
      nlinarith [hr.1]
    have him : (s + r * u).im = y + r * v := by
      simp only [u, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul,
        add_zero, zero_add, y]
    have hrv : -(y / 2) ≤ r * v := by
      rcases le_total 0 v with h0 | h0
      · nlinarith [hr.1]
      · nlinarith [hr.2]
    have him2 : y / 2 ≤ (s + r * u).im := by rw [him]; linarith
    refine (hρ _ hre (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨q, hq, hqb⟩ := rhoR_eq_exp hc hy0 hz hus hB
  refine ⟨q, hq, hqb.trans ?_⟩
  have hn : 0 ≤ ‖u‖ := norm_nonneg _
  have hm0 : 0 ≤ e + |v| := by positivity
  have t1 : ‖u‖ ^ 2 / (4 * ‖s‖) ≤ (e + |v|) ^ 2 / (4 * y) := by gcongr
  have t2 : ‖u‖ ^ 3 / ‖s‖ ^ 2 ≤ (e + |v|) ^ 3 / y ^ 2 := by gcongr
  have t3 : ‖u‖ * (2 * C₀ / y) ≤ (e + |v|) * (2 * C₀ / y) := by gcongr
  linarith

/-- In regime I the bound on `q` is at most `e + |v|`, once `Im s ≥ 4 C₀`. -/
lemma regimeI_le {C₀ y m : ℝ} (hC₀ : 0 ≤ C₀) (hy : 0 < y) (hyC : 4 * C₀ ≤ y) (hm0 : 0 ≤ m)
    (hm : m ≤ y / 2) : m ^ 2 / (4 * y) + m ^ 3 / y ^ 2 + m * (2 * C₀ / y) ≤ m := by
  have h1 : m ^ 2 / (4 * y) ≤ m / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h2 : m ^ 3 / y ^ 2 ≤ m / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : m ^ 2 ≤ y ^ 2 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hm0]
  have h3 : m * (2 * C₀ / y) ≤ m / 2 := by
    have : 2 * C₀ / y ≤ 1 / 2 := by rw [div_le_div_iff₀ hy (by norm_num)]; linarith
    nlinarith
  linarith

/-- **Regime II** (crude): `|rhoR| ≤ |γ(s+u)| e^{2|v|} / |γ(s)|` once `|s| ≥ 2π`. -/
lemma norm_rhoR_le {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.im) (hs2 : 2 * π ≤ ‖s‖) {e v : ℝ}
    (he : 0 ≤ e) :
    ‖rhoR c s ((e : ℂ) + v * I)‖ ≤ ‖gam (s + ((e : ℂ) + v * I))‖ * Real.exp (2 * |v|) / ‖gam s‖ := by
  have hg := gam_ne_zero hs.ne'
  have hgn : 0 < ‖gam s‖ := norm_pos_iff.mpr hg
  unfold rhoR
  rw [← half_log_eq hc, norm_div, norm_mul, Complex.norm_exp]
  set G : ℂ := (log s - Real.log (2 * π)) / 2
  have hGre : 0 ≤ G.re := by
    have : G.re = (Real.log ‖s‖ - Real.log (2 * π)) / 2 := by simp [G, log_re]
    rw [this]
    have := Real.log_le_log (by positivity) hs2
    linarith
  have hGim : |G.im| ≤ π / 2 := by
    have : G.im = arg s / 2 := by simp [G, log_im]
    rw [this, abs_div, abs_two]
    have := abs_arg_le_pi s
    linarith
  have hre : -(2 * |v|) ≤ (G * ((e : ℂ) + v * I)).re := by
    have : (G * ((e : ℂ) + v * I)).re = G.re * e - G.im * v := by simp
    rw [this]
    have h1 : 0 ≤ G.re * e := mul_nonneg hGre he
    have h2 : G.im * v ≤ |G.im| * |v| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : |G.im| * |v| ≤ 2 * |v| := by
      have : |G.im| ≤ 2 := by linarith [Real.pi_le_four]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg v)
    linarith
  rw [div_le_div_iff₀ (mul_pos hgn (Real.exp_pos _)) hgn]
  have : ‖gam (s + ((e : ℂ) + v * I))‖ ≤ ‖gam (s + ((e : ℂ) + v * I))‖ *
      (Real.exp (2 * |v|) * Real.exp (G * ((e : ℂ) + v * I)).re) := by
    have : 1 ≤ Real.exp (2 * |v|) * Real.exp (G * ((e : ℂ) + v * I)).re := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith [norm_nonneg (gam (s + ((e : ℂ) + v * I)))]
  nlinarith [Real.exp_pos (G * ((e : ℂ) + v * I)).re]

lemma gauss_absorb' {c : ℝ} (hc : 0 < c) (β v : ℝ) :
    -(v ^ 2 / c) + β * |v| ≤ c * β ^ 2 / 2 - v ^ 2 / (2 * c) := by
  have := gauss_absorb hc β v
  rw [← Real.exp_add, Real.exp_le_exp] at this
  have e1 : -v ^ 2 / c = -(v ^ 2 / c) := by ring
  have e2 : -v ^ 2 / (2 * c) = -(v ^ 2 / (2 * c)) := by ring
  rw [e1, e2] at this; linarith

lemma one_le_Gamma {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.Gamma x := by
  have := Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2 : ℝ) ∈ Ici 2 from Set.mem_Ici.mpr le_rfl)
    (show x ∈ Ici 2 from hx) hx
  rwa [Real.Gamma_two] at this

lemma exp_neg_sq_div (v c : ℝ) : Real.exp (-v ^ 2 / (2 * c)) = Real.exp (-(v ^ 2 / (2 * c))) := by
  congr 1; ring

/-- Regime I bound for `Rat`. -/
lemma norm_Rat_le_I {c : ℝ} (hc : 0 < c) {K a C₀ Y₀ : ℝ}
    (hρ : ∀ w : ℂ, a ≤ w.re → Y₀ ≤ w.im → ‖rhoG w‖ ≤ C₀ / w.im) (hC₀ : 0 ≤ C₀)
    {s : ℂ} (ha : a ≤ s.re) (hyY : 2 * Y₀ ≤ s.im) (hyC : 4 * C₀ ≤ s.im) (hy0 : 0 < s.im)
    (hd : 0 ≤ K - s.re) {h v : ℝ} (hh : 0 ≤ h) (hI : (h + K - s.re) + |v| ≤ s.im / 2) :
    ‖Rat c K s h v‖ ≤ Real.exp ((K - s.re) ^ 2 / c + (K - s.re) + c / 2) * Real.exp h *
      Real.exp (-v ^ 2 / (2 * c)) := by
  have he0 : 0 ≤ h + K - s.re := by linarith
  obtain ⟨q, hq, hqb⟩ := regimeI hc hρ hC₀ ha hyY hy0 he0 hI
  have hq' : ‖q‖ ≤ (h + K - s.re) + |v| := hqb.trans (regimeI_le hC₀ hy0 hyC (by positivity) hI)
  rw [Rat_eq hc K hy0 h v, norm_mul, norm_cexp_sq_line hc, hq, Complex.norm_exp,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hqre : q.re ≤ (h + K - s.re) + |v| := (re_le_norm q).trans hq'
  have hab := gauss_absorb' hc 1 v
  rw [sub_div, show -v ^ 2 / (2 * c) = -(v ^ 2 / (2 * c)) by ring]
  linarith

/-- Regime II bound for `Rat`. -/
lemma norm_Rat_le_II {c : ℝ} (hc : 0 < c) {K A : ℝ} (hA : 0 ≤ A) {s : ℂ} (hy0 : 0 < s.im)
    (hs2 : 2 * π ≤ ‖s‖) (hgs : Real.exp (-(A * (1 + s.im))) ≤ ‖gam s‖) (hd : 0 ≤ K - s.re)
    (hK : 2 ≤ K) {h v : ℝ} (hh : 0 ≤ h) (hII : s.im / 2 < (h + K - s.re) + |v|) :
    ‖Rat c K s h v‖ ≤ 9 * Real.Gamma ((h + K) / 2) *
      Real.exp ((K - s.re) ^ 2 / c + 2 * (K + (K - s.re)) + A + 2 * A * (K - s.re) +
        c * (4 + 2 * A) ^ 2 / 2) * Real.exp ((2 + 2 * A) * h) * Real.exp (-v ^ 2 / (2 * c)) := by
  set d := K - s.re
  set y := s.im
  have he0 : 0 ≤ h + K - s.re := by linarith
  have hR := norm_rhoR_le hc hy0 hs2 (v := v) he0
  set z : ℂ := s + (((h + K - s.re : ℝ) : ℂ) + v * I)
  have hzre : z.re = h + K := by simp [z]
  have hzim : z.im = y + v := by simp [z, y]
  have hgz := norm_gam_le (z := z) (by rw [hzre]; linarith)
  rw [hzre] at hgz
  have hW : 0 ≤ h + |v| + K + d := by positivity
  have hzn : ‖z‖ ≤ 3 * (h + |v| + K + d) := by
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    rw [hzre, hzim, abs_of_nonneg (by linarith : 0 ≤ h + K)]
    have := abs_add_le y v
    rw [abs_of_pos hy0] at this
    have : y ≤ 2 * (h + d + |v|) := by simp only [d]; linarith
    linarith [abs_nonneg v]
  have hzn2 : ‖z‖ ^ 2 ≤ 9 * Real.exp (2 * (h + |v| + K + d)) := by
    have := sq_le_exp_two_mul hW
    have h2 : ‖z‖ ^ 2 ≤ (3 * (h + |v| + K + d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
    nlinarith
  have hG0 : 0 < Real.Gamma ((h + K) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hgsn : 0 < ‖gam s‖ := lt_of_lt_of_le (Real.exp_pos _) hgs
  have hinv : ‖gam s‖⁻¹ ≤ Real.exp (A * (1 + y)) := by
    have := inv_anti₀ (Real.exp_pos _) hgs
    rwa [← Real.exp_neg, neg_neg] at this
  have hgz' : ‖gam z‖ ≤ 9 * Real.Gamma ((h + K) / 2) * Real.exp (2 * (h + |v| + K + d)) := by
    refine hgz.trans ?_
    rw [mul_comm (‖z‖ ^ 2)]
    calc Real.Gamma ((h + K) / 2) * ‖z‖ ^ 2
        ≤ Real.Gamma ((h + K) / 2) * (9 * Real.exp (2 * (h + |v| + K + d))) := by gcongr
      _ = _ := by ring
  have hrho : ‖rhoR c s (((h + K - s.re : ℝ) : ℂ) + v * I)‖ ≤ 9 * Real.Gamma ((h + K) / 2) *
      Real.exp (2 * (h + |v| + K + d) + 2 * |v| + A * (1 + y)) := by
    refine hR.trans ?_
    rw [div_eq_mul_inv, Real.exp_add, Real.exp_add]
    calc ‖gam z‖ * Real.exp (2 * |v|) * ‖gam s‖⁻¹
        ≤ (9 * Real.Gamma ((h + K) / 2) * Real.exp (2 * (h + |v| + K + d))) *
            Real.exp (2 * |v|) * Real.exp (A * (1 + y)) := by gcongr
      _ = _ := by ring
  rw [Rat_eq hc K hy0 h v, norm_mul, norm_cexp_sq_line hc]
  have hyb : y ≤ 2 * (h + d + |v|) := by simp only [d]; linarith
  have hab := gauss_absorb' hc (4 + 2 * A) v
  have hAy : A * y ≤ A * (2 * (h + d + |v|)) := mul_le_mul_of_nonneg_left hyb hA
  have hexp : (d ^ 2 - v ^ 2) / c + (2 * (h + |v| + K + d) + 2 * |v| + A * (1 + y)) ≤
      (d ^ 2 / c + 2 * (K + d) + A + 2 * A * d + c * (4 + 2 * A) ^ 2 / 2) + (2 + 2 * A) * h +
        -(v ^ 2 / (2 * c)) := by
    rw [sub_div]; nlinarith
  calc Real.exp ((d ^ 2 - v ^ 2) / c) * ‖rhoR c s (((h + K - s.re : ℝ) : ℂ) + v * I)‖
      ≤ Real.exp ((d ^ 2 - v ^ 2) / c) * (9 * Real.Gamma ((h + K) / 2) *
          Real.exp (2 * (h + |v| + K + d) + 2 * |v| + A * (1 + y))) := by gcongr
    _ = 9 * Real.Gamma ((h + K) / 2) * Real.exp ((d ^ 2 - v ^ 2) / c +
          (2 * (h + |v| + K + d) + 2 * |v| + A * (1 + y))) := by
          rw [Real.exp_add ((d ^ 2 - v ^ 2) / c)]; ring
    _ ≤ 9 * Real.Gamma ((h + K) / 2) * Real.exp ((d ^ 2 / c + 2 * (K + d) + A + 2 * A * d +
          c * (4 + 2 * A) ^ 2 / 2) + (2 + 2 * A) * h + -(v ^ 2 / (2 * c))) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_add, exp_neg_sq_div]; ring

/-- **The pointwise bound** `|Rat| ≤ C e^{κh} Γ((h+K)/2) e^{−v²/(2c)}` on a strip, high up
(`K = 4 + |a| + |b|`). -/
theorem exists_norm_Rat_le {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∃ C κ Y : ℝ, 0 < C ∧ 0 ≤ κ ∧ 0 < Y ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
      ∀ h : ℝ, 0 ≤ h → ∀ v : ℝ, ‖Rat c (4 + |a| + |b|) s h v‖ ≤
        C * Real.exp (κ * h) * Real.Gamma ((h + (4 + |a| + |b|)) / 2) *
          Real.exp (-v ^ 2 / (2 * c)) := by
  set K : ℝ := 4 + |a| + |b|
  set D₁ : ℝ := K - a
  obtain ⟨C₀, Y₀, hC₀, hY₀, hρ⟩ := exists_norm_rhoG_le a
  obtain ⟨A, YL, hA, hL⟩ := exists_norm_gam_ge a b
  set κ : ℝ := 2 + 2 * A
  set LI : ℝ := D₁ ^ 2 / c + D₁ + c / 2
  set LII : ℝ := D₁ ^ 2 / c + 2 * (K + D₁) + A + 2 * A * D₁ + c * (4 + 2 * A) ^ 2 / 2
  refine ⟨Real.exp LI + 9 * Real.exp LII, κ, max (max (2 * Y₀) (4 * C₀)) (max YL 7),
    by positivity, by positivity, by positivity, fun s ha hb hY h hh v => ?_⟩
  have hyY₀ : 2 * Y₀ ≤ s.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hyC : 4 * C₀ ≤ s.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hyL : YL ≤ s.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hy7 : 7 ≤ s.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  have hy0 : 0 < s.im := by linarith
  have hd4 : 4 ≤ K - s.re := by simp only [K]; cases abs_cases a <;> cases abs_cases b <;> linarith
  have hdD : K - s.re ≤ D₁ := by simp only [D₁]; linarith
  have hK : 4 ≤ K := by show 4 ≤ 4 + |a| + |b|; linarith [abs_nonneg a, abs_nonneg b]
  have hΓ : 1 ≤ Real.Gamma ((h + K) / 2) := one_le_Gamma (by linarith)
  have hEκ : Real.exp h ≤ Real.exp (κ * h) :=
    Real.exp_le_exp.mpr (show h ≤ (2 + 2 * A) * h by nlinarith)
  have hdsq : (K - s.re) ^ 2 / c ≤ D₁ ^ 2 / c :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hdD 2) hc.le
  have hE := Real.exp_pos (-v ^ 2 / (2 * c))
  rcases le_or_gt ((h + K - s.re) + |v|) (s.im / 2) with hI | hII
  · refine (norm_Rat_le_I hc hρ hC₀.le ha hyY₀ hyC hy0 (by linarith) hh hI).trans ?_
    have h1 : Real.exp ((K - s.re) ^ 2 / c + (K - s.re) + c / 2) ≤ Real.exp LI + 9 * Real.exp LII :=
      (Real.exp_le_exp.mpr (show _ ≤ D₁ ^ 2 / c + D₁ + c / 2 by linarith)).trans
        (by linarith [Real.exp_pos LII])
    calc Real.exp ((K - s.re) ^ 2 / c + (K - s.re) + c / 2) * Real.exp h * Real.exp (-v ^ 2 / (2 * c))
        ≤ (Real.exp LI + 9 * Real.exp LII) * Real.exp (κ * h) * 1 * Real.exp (-v ^ 2 / (2 * c)) := by
          rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  · have hs2 : 2 * π ≤ ‖s‖ := by
      have := im_le_norm' hy0.le; linarith [Real.pi_lt_d2]
    refine (norm_Rat_le_II hc hA.le hy0 hs2 (hL s ha hb hyL) (by linarith) (by linarith) hh
      hII).trans ?_
    have h1 : Real.exp ((K - s.re) ^ 2 / c + 2 * (K + (K - s.re)) + A + 2 * A * (K - s.re) +
        c * (4 + 2 * A) ^ 2 / 2) ≤ Real.exp LII := by
      apply Real.exp_le_exp.mpr
      show _ ≤ D₁ ^ 2 / c + 2 * (K + D₁) + A + 2 * A * D₁ + c * (4 + 2 * A) ^ 2 / 2
      have := mul_le_mul_of_nonneg_left hdD hA.le
      linarith
    have h2 : 9 * Real.exp LII ≤ Real.exp LI + 9 * Real.exp LII := by linarith [Real.exp_pos LI]
    calc 9 * Real.Gamma ((h + K) / 2) * Real.exp ((K - s.re) ^ 2 / c + 2 * (K + (K - s.re)) + A +
          2 * A * (K - s.re) + c * (4 + 2 * A) ^ 2 / 2) * Real.exp ((2 + 2 * A) * h) *
          Real.exp (-v ^ 2 / (2 * c))
        ≤ 9 * Real.Gamma ((h + K) / 2) * Real.exp LII * Real.exp (κ * h) *
          Real.exp (-v ^ 2 / (2 * c)) := by gcongr
      _ = 9 * Real.exp LII * Real.exp (κ * h) * Real.Gamma ((h + K) / 2) *
          Real.exp (-v ^ 2 / (2 * c)) := by ring
      _ ≤ _ := by gcongr

/-! ### The limit for fixed `h` -/

/-- `∫ e^{(d + iv)²/c} dv = √(πc)` for every real `d`. -/
lemma integral_cexp_sq_line {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ∫ v : ℝ, cexp ((((d : ℝ) : ℂ) + v * I) ^ 2 / c) = ((Real.sqrt (π * c) : ℝ) : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hb : (-(1 / c : ℂ)).re < 0 := by
    have : (-(1 / c : ℂ)) = ((-(1 / c) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]; simp; positivity
  have e : ∀ v : ℝ, cexp ((((d : ℝ) : ℂ) + v * I) ^ 2 / c) =
      cexp (-(1 / c : ℂ) * v ^ 2 + (2 * d * I / c) * v + d ^ 2 / c) := by
    intro v; congr 1; field_simp; linear_combination (v : ℂ) ^ 2 * I_sq
  simp_rw [e]
  rw [integral_cexp_quadratic hb]
  have e2 : (d : ℂ) ^ 2 / c - (2 * d * I / c) ^ 2 / (4 * -(1 / c : ℂ)) = 0 := by
    field_simp; linear_combination (4 * (d : ℂ) ^ 2) * I_sq
  rw [e2, Complex.exp_zero, mul_one]
  have e3 : (π : ℂ) / -(-(1 / c : ℂ)) = ((π * c : ℝ) : ℂ) := by push_cast; field_simp
  rw [e3, Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  push_cast; ring_nf

lemma integrable_cexp_sq_line {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Integrable fun v : ℝ => cexp ((((d : ℝ) : ℂ) + v * I) ^ 2 / c) := by
  have hb : (-(1 / c : ℂ)).re < 0 := by
    have : (-(1 / c : ℂ)) = ((-(1 / c) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]; simp; positivity
  refine (integrable_cexp_quadratic' hb (2 * d * I / c) (d ^ 2 / c)).congr
    (Eventually.of_forall fun v => ?_)
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  simp only; congr 1; field_simp; linear_combination -(v : ℂ) ^ 2 * I_sq

lemma continuous_gK_line {c : ℝ} (W : ℂ) {p : ℂ} (hp : 0 < p.re) :
    Continuous fun v : ℝ => gK c W (p + v * I) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have h := (differentiableAt_gK c W (z := p + v * I) (by simpa using hp)).continuousAt
  exact ContinuousAt.comp (g := gK c W) h (by fun_prop : ContinuousAt (fun v : ℝ => p + v * I) v)

lemma continuous_Rat (c : ℝ) {K : ℝ} (s : ℂ) {h : ℝ} (hK : 0 < h + K) :
    Continuous fun v : ℝ => Rat c K s h v := by
  unfold Rat
  exact (continuous_gK_line (c := c) _ (p := s + ((h + K - s.re : ℝ) : ℂ)) (by simpa using hK)).div_const _

/-- The filter "high up in the strip `a ≤ Re s ≤ b`". -/
def stripTop (a b : ℝ) : Filter ℂ := comap im atTop ⊓ 𝓟 {s | a ≤ s.re ∧ s.re ≤ b}

instance (a b : ℝ) : (stripTop a b).IsCountablyGenerated := by
  unfold stripTop; infer_instance

lemma eventually_stripTop {a b : ℝ} {P : ℂ → Prop} (Y : ℝ)
    (hP : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im → P s) : ∀ᶠ s in stripTop a b, P s := by
  unfold stripTop
  rw [eventually_inf_principal]
  refine Filter.eventually_comap.mpr ((eventually_ge_atTop Y).mono fun y hy s hs hmem => ?_)
  exact hP s hmem.1 hmem.2 (hs ▸ hy)

lemma exists_of_eventually_stripTop {a b : ℝ} {P : ℂ → Prop} (h : ∀ᶠ s in stripTop a b, P s) :
    ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im → P s := by
  unfold stripTop at h
  rw [eventually_inf_principal] at h
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (Filter.eventually_comap.mp h)
  exact ⟨Y, fun s ha hb hs => hY s.im hs s rfl ⟨ha, hb⟩⟩

lemma tendsto_im_stripTop (a b : ℝ) : Tendsto im (stripTop a b) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma tendsto_psi (M C₀ : ℝ) :
    Tendsto (fun y : ℝ => M ^ 2 / (4 * y) + M ^ 3 / y ^ 2 + M * (2 * C₀ / y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => M ^ 2 / (4 * y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun y : ℝ => M ^ 3 / y ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h3 : Tendsto (fun y : ℝ => M * (2 * C₀ / y)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := 2 * C₀)).div_atTop tendsto_id
    simpa using this.const_mul M
  simpa using (h1.add h2).add h3

lemma integrable_gauss0 {c : ℝ} (hc : 0 < c) :
    Integrable fun v : ℝ => Real.exp (-v ^ 2 / (2 * c)) := by
  simpa using integrable_gauss hc 0

/-- **The saddle-point limit** (Dobner's Lemma `mainlemma`, qualitative): for every fixed `h ≥ 0`,
`∫ Rat c K s h v dv → √(πc)` as `Im s → ∞` in the strip `a ≤ Re s ≤ b`. -/
theorem tendsto_integral_Rat {c : ℝ} (hc : 0 < c) (a b : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun s => ∫ v : ℝ, Rat c (4 + |a| + |b|) s h v) (stripTop a b)
      (𝓝 ((Real.sqrt (π * c) : ℝ) : ℂ)) := by
  set K : ℝ := 4 + |a| + |b|
  set D₁ : ℝ := K - a
  have hK : 4 ≤ K := by show 4 ≤ 4 + |a| + |b|; linarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨C, κ, YP, hC, hκ, hYP, hP⟩ := exists_norm_Rat_le hc a b
  obtain ⟨C₀, Y₀, hC₀, hY₀, hρ⟩ := exists_norm_rhoG_le a
  set G : ℂ → ℝ → ℂ := fun s v => Rat c K s h v - cexp ((((K - s.re : ℝ) : ℂ) + v * I) ^ 2 / c)
  set B : ℝ := C * Real.exp (κ * h) * Real.Gamma ((h + K) / 2) + Real.exp (D₁ ^ 2 / c)
  have hRint : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → YP ≤ s.im → Integrable (fun v => Rat c K s h v) := by
    intro s ha hb hY
    refine ((integrable_gauss0 hc).const_mul (C * Real.exp (κ * h) * Real.Gamma ((h + K) / 2))).mono'
      (continuous_Rat c s (by linarith)).aestronglyMeasurable
      (Eventually.of_forall fun v => hP s ha hb hY h hh v)
  have hlim : Tendsto (fun s => ∫ v, G s v) (stripTop a b) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := stripTop a b) (μ := volume)
      (F := G) (f := fun _ => (0 : ℂ)) (fun v => B * Real.exp (-v ^ 2 / (2 * c)))
      (Eventually.of_forall fun s => ((continuous_Rat c s (by linarith)).sub
        (by fun_prop)).aestronglyMeasurable)
      (eventually_stripTop YP fun s ha hb hY => Eventually.of_forall fun v => by
        have hd : (K - s.re) ^ 2 ≤ D₁ ^ 2 := by
          have h1 : 0 ≤ K - s.re := by
            simp only [K]; cases abs_cases a <;> cases abs_cases b <;> linarith
          exact pow_le_pow_left₀ h1 (by simp only [D₁]; linarith) 2
        have h2 : ‖cexp ((((K - s.re : ℝ) : ℂ) + v * I) ^ 2 / c)‖ ≤
            Real.exp (D₁ ^ 2 / c) * Real.exp (-v ^ 2 / (2 * c)) := by
          rw [norm_cexp_sq_line hc, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [sub_div, show -v ^ 2 / (2 * c) = -(v ^ 2 / (2 * c)) by ring]
          have : v ^ 2 / (2 * c) ≤ v ^ 2 / c := by
            apply div_le_div_of_nonneg_left (sq_nonneg v) hc; linarith
          have : (K - s.re) ^ 2 / c ≤ D₁ ^ 2 / c := div_le_div_of_nonneg_right hd hc.le
          linarith
        calc ‖G s v‖ ≤ ‖Rat c K s h v‖ + ‖cexp ((((K - s.re : ℝ) : ℂ) + v * I) ^ 2 / c)‖ :=
              norm_sub_le _ _
          _ ≤ C * Real.exp (κ * h) * Real.Gamma ((h + K) / 2) * Real.exp (-v ^ 2 / (2 * c)) +
              Real.exp (D₁ ^ 2 / c) * Real.exp (-v ^ 2 / (2 * c)) := add_le_add (hP s ha hb hY h hh v) h2
          _ = _ := by simp only [B]; ring)
      ((integrable_gauss0 hc).const_mul B)
      (Eventually.of_forall fun v => ?_)
    · simpa using this
    -- pointwise limit
    set M : ℝ := h + D₁ + |v|
    have hM : 0 ≤ M := by
      have : 0 ≤ D₁ := by simp only [D₁, K]; cases abs_cases a <;> cases abs_cases b <;> linarith
      positivity
    set ψ : ℝ → ℝ := fun y => M ^ 2 / (4 * y) + M ^ 3 / y ^ 2 + M * (2 * C₀ / y)
    have hψ : Tendsto (fun s : ℂ => ψ s.im) (stripTop a b) (𝓝 0) :=
      (tendsto_psi M C₀).comp (tendsto_im_stripTop a b)
    have hψ1 : ∀ᶠ s in stripTop a b, ψ s.im < 1 := hψ.eventually (gt_mem_nhds one_pos)
    have hbd : ∀ᶠ s in stripTop a b, ‖G s v‖ ≤ Real.exp (D₁ ^ 2 / c) * (2 * ψ s.im) := by
      filter_upwards [hψ1, eventually_stripTop (max (max (2 * Y₀) (4 * C₀)) (max (2 * M) 1))
        fun s ha hb hY => And.intro ha (And.intro hb hY)] with s hψs ⟨ha, hb, hY⟩
      have hyY₀ : 2 * Y₀ ≤ s.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
      have hyM : 2 * M ≤ s.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
      have hy1 : 1 ≤ s.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
      have hy0 : 0 < s.im := by linarith
      have hd0 : 0 ≤ K - s.re := by
        simp only [K]; cases abs_cases a <;> cases abs_cases b <;> linarith
      have he0 : 0 ≤ h + K - s.re := by linarith
      have heM : h + K - s.re + |v| ≤ M := by simp only [M, D₁]; linarith
      obtain ⟨q, hq, hqb⟩ := regimeI hc hρ hC₀.le ha hyY₀ hy0 he0 (v := v) (by linarith)
      have hqψ : ‖q‖ ≤ ψ s.im := by
        refine hqb.trans ?_
        have hm0 : 0 ≤ h + K - s.re + |v| := by positivity
        simp only [ψ]
        gcongr
      have hGe : G s v = cexp ((((K - s.re : ℝ) : ℂ) + v * I) ^ 2 / c) * (cexp q - 1) := by
        simp only [G]; rw [Rat_eq hc K hy0 h v, hq]; ring
      rw [hGe, norm_mul]
      have hdsq : ‖cexp ((((K - s.re : ℝ) : ℂ) + v * I) ^ 2 / c)‖ ≤ Real.exp (D₁ ^ 2 / c) := by
        rw [norm_cexp_sq_line hc]; apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hc.le
        have : (K - s.re) ^ 2 ≤ D₁ ^ 2 := pow_le_pow_left₀ hd0 (by simp only [D₁]; linarith) 2
        nlinarith [sq_nonneg v]
      have hq1 : ‖q‖ ≤ 1 := by linarith
      have := Complex.norm_exp_sub_one_le hq1
      gcongr
      linarith
    have hg : Tendsto (fun s : ℂ => Real.exp (D₁ ^ 2 / c) * (2 * ψ s.im)) (stripTop a b) (𝓝 0) := by
      simpa using (hψ.const_mul 2).const_mul (Real.exp (D₁ ^ 2 / c))
    exact squeeze_zero_norm' hbd hg
  have heq : ∀ᶠ s in stripTop a b, ∫ v, Rat c K s h v =
      (∫ v, G s v) + ((Real.sqrt (π * c) : ℝ) : ℂ) := by
    refine eventually_stripTop YP fun s ha hb hY => ?_
    simp only [G]
    rw [integral_sub (hRint s ha hb hY) (integrable_cexp_sq_line hc _), integral_cexp_sq_line hc]
    ring
  have := hlim.add_const ((Real.sqrt (π * c) : ℝ) : ℂ)
  rw [zero_add] at this
  exact this.congr' (heq.mono fun s hs => hs.symm)

end DbnConverse.Dobner
