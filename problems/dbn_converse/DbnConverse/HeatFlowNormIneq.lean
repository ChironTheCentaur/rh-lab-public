import DbnConverse.HeatFlowRem2
import DbnConverse.HeatFlowAriasNorm

/-!
# Heat-flow rung D4d-9 R5: the 2-D inequality `‖C₀ + C₁/a‖ + K/a² ≤ 1/2 + ariasB'`, hence `AriasNorm` for `|u| ≤ 100`

Rung R4 (`HeatFlowRem2.lean`) proved
`‖Q_⌊a⌋(u) − C₀int(ρ) − C₁int(ρ, u)/a‖ ≤ (91 + 40|u| + (13/2)u²)/a²` for `a ≥ 69000`, `|u| ≤ 100`. This file proves

    ‖C₀int(ρ) + C₁int(ρ, u)/a‖ + (91 + 40|u| + (13/2)u²)/a² ≤ 1/2 + ariasB'(a, u)      (`norm_C0_add_C1_le`)

for every `|ρ| ≤ 1`, `|u| ≤ 100`, `a ≥ 69000`, and so `AriasNorm` on `|u| ≤ 100` (`ariasNormSmall`). Two regions in `ρ`:

* **`|ρ| ≤ 999/1000`: a deficit in `C₀`.** R2's identity `cos²(πρ) − |N₀|² = w((w−1)²(w+2) − 4S²)`
  (`w = √2 cos(πρ/2)`) with the sharper `4S² ≤ 1.454 (w−1)²` gives `cos²(πρ) − |N₀|² ≥ w(w−1)²(w + 0.546)`, and
  `cos(πρ) = (w−1)(w+1)`, so `|C₀| ≤ 1/2 − 29/100000` once `w ≥ 0.00222` (`norm_C0int_le_sub`; `ρ = ±1/2` by continuity).
  Then the crude moment bound `‖C₁int‖ ≤ 4.49 + 2.432|u|` (`‖C0F‖ ≤ e^{7/4−3τ²}/2`, R4's Gaussian moments) suffices:
  `−20.01 + 4.49 + 2.432|u| + K/69000 ≤ 0.2·9^u + 0.1·2^{−u}` (`ineqAB`).
* **`999/1000 ≤ |ρ| ≤ 1`: the exact value at `ρ = ±1`.** `C₁int(1, u) = A + uB` with
  `A = −√2/16 − iπE/12 − 11i√2π/192`, `B = (E + √2/2)/4`, `E = e^{7πi/8}` (R3's `C1int_closed`), so `|A| ≤ 0.018`,
  `|B| ≤ 0.1101` (`cos(π/8) = √(2+√2)/2`); a mean-value step `‖M_k(1) − M_k(ρ)‖ ≤ L_k (1 − ρ)` (R3's `hasDerivAt_Mom`,
  crude `L₁ ≤ 15.22`, `L₃ ≤ 17.66`) and `C₁int(−ρ, u) = −C₁int(ρ, u)` give `‖C₁int(ρ, u)‖ ≤ 0.055 + 0.1254|u|`, and
  `0.055 + 0.1254|u| + K/69000 ≤ 0.2·9^u + 0.1·2^{−u}` (`ineqC`).

Float check (mpmath, NOT a certificate): `d4d/d4d9/r5/ab_float.py` → `ab_float.out` (`max|A₁| = 0.01731`,
`max|B₁| = 0.10995`, both at `ρ = ±1`; worst slack of the sharp inequality `0.092` at `u ≈ −1.1`) and `near1.py`
(deficit `1/2 − |C₀(ρ)| ≈ 0.42(1 − ρ)` near `ρ = 1`).

PROVED here (no hypotheses, standard axioms): `Mom_neg`, `norm_C0int_le_sub`, `C1int_one`, `norm_C1int_le_crude`,
`norm_C1int_le_edge`, `norm_C0_add_C1_le`, `norm_Qr_floor_le`, `ariasNormSmall`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.NormIneq

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.C0
  DbnConverse.HeatFlow.Saddle DbnConverse.HeatFlow.C1 DbnConverse.HeatFlow DbnConverse.HeatFlow.Phase
  DbnConverse.HeatFlow.Rem2 DbnConverse.HeatFlow.AriasNorm DbnConverse.HeatFlow.Remainder

/-! ### Symmetry `ρ ↦ −ρ` -/

lemma zOf_neg (ρ τ : ℝ) : zOf (-ρ) (-τ) = -zOf ρ τ := by
  unfold zOf; push_cast; ring

lemma C0F_neg (ρ τ : ℝ) : C0F (-ρ) (-τ) = C0F ρ τ := by
  unfold C0F
  rw [zOf_neg, neg_sq]
  congr 2
  push_cast
  rw [show (π : ℂ) * η * -(τ : ℂ) = -(π * η * τ) by ring, Complex.cos_neg]

lemma G_neg (k : ℕ) (ρ τ : ℝ) : C1.G k (-ρ) (-τ) = (-1) ^ k * C1.G k ρ τ := by
  unfold C1.G; rw [C0F_neg, zOf_neg, neg_pow]; ring

/-- `M_k(−ρ) = (−1)^k M_k(ρ)`. -/
theorem Mom_neg (k : ℕ) (ρ : ℝ) : Mom k (-ρ) = (-1) ^ k * Mom k ρ := by
  unfold Mom
  have h : (∫ τ : ℝ, C1.G k (-ρ) τ) = ∫ τ : ℝ, C1.G k (-ρ) (-τ) :=
    (integral_neg_eq_self (fun τ => C1.G k (-ρ) τ) volume).symm
  rw [h]
  simp_rw [G_neg]
  rw [integral_const_mul]; ring

lemma C1int_neg (ρ u : ℝ) : C1int (-ρ) u = -C1int ρ u := by
  rw [C1int_eq_moments, C1int_eq_moments, Mom_neg, Mom_neg]; ring

/-! ### Crude moment bounds -/

lemma exp74_le : Real.exp (7 / 4) ≤ 5.755 := by
  have h7 : Real.exp (7 / 4) ^ 4 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  by_contra h0
  have h : 5.755 < Real.exp (7 / 4) := lt_of_not_ge h0
  have h4 : (5.755 : ℝ) ^ 4 < Real.exp (7 / 4) ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have h5 : Real.exp 1 ^ 7 < 2.7182818286 ^ 7 := pow_lt_pow_left₀ he he0.le (by norm_num)
  rw [h7] at h4
  norm_num at h4 h5
  linarith

lemma norm_C0F_le3 {ρ : ℝ} (hρ : |ρ| ≤ 1) (τ : ℝ) :
    ‖C0F ρ τ‖ ≤ Real.exp (7 / 4) / 2 * Real.exp (-3 * τ ^ 2) := by
  calc ‖C0F ρ τ‖ ≤ Real.exp (-2 * π * τ ^ 2 + 2 * π * hh * |τ|) / 2 := norm_C0F_le' hρ τ
    _ ≤ Real.exp (-3 * τ ^ 2 + 7 / 4) / 2 := by
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num)
        have := expo_inner τ
        have : 0 ≤ Zf τ / 400 + π / 30 * Zf τ ^ 2 := by have := Zf_pos τ; positivity
        linarith
    _ = _ := by rw [show -3 * τ ^ 2 + 7 / 4 = 7 / 4 + -3 * τ ^ 2 by ring, Real.exp_add]; ring

lemma norm_G_le3 {ρ : ℝ} (hρ : |ρ| ≤ 1) (k : ℕ) (τ : ℝ) :
    ‖C1.G k ρ τ‖ ≤ Real.exp (7 / 4) / 2 * (Zf τ ^ k * Real.exp (-3 * τ ^ 2)) := by
  unfold C1.G
  rw [norm_mul, norm_pow]
  have h1 := norm_C0F_le3 hρ τ
  have h2 : ‖zOf ρ τ‖ ^ k ≤ Zf τ ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_zOf_le' hρ τ) k
  calc ‖C0F ρ τ‖ * ‖zOf ρ τ‖ ^ k ≤ (Real.exp (7 / 4) / 2 * Real.exp (-3 * τ ^ 2)) * Zf τ ^ k :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- `‖M_k(ρ)‖ ≤ e^{7/4}/2 · ν_k` for `|ρ| ≤ 1`. -/
theorem norm_Mom_le3 {ρ : ℝ} (hρ : |ρ| ≤ 1) (k : ℕ) : ‖Mom k ρ‖ ≤ Real.exp (7 / 4) / 2 * ν k := by
  unfold Mom
  rw [norm_mul, norm_phase8, one_mul]
  unfold ν
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_Zpow k (by norm_num)).const_mul _)
    (Eventually.of_forall (norm_G_le3 hρ k))

lemma ν0_eq : ν 0 = 2 * m 0 := by
  rw [ν_eq_half]; unfold m; simp only [pow_zero]

lemma ν1_eq : ν 1 = 2 * (m 1 + 1 / 2 * m 0) := by
  rw [ν_eq_half]
  have e : (fun t : ℝ => (1 / 2 + t) ^ 1 * Real.exp (-3 * t ^ 2)) = fun t =>
      t ^ 1 * Real.exp (-3 * t ^ 2) + 1 / 2 * (t ^ 0 * Real.exp (-3 * t ^ 2)) := by
    funext t; ring
  have I := integrableOn_m
  rw [e, integral_add, setInt_m]
  · rfl
  all_goals first
    | exact I _
    | exact (I _).const_mul _

lemma ν3_eq : ν 3 = 2 * (m 3 + 3 / 2 * m 2 + 3 / 4 * m 1 + 1 / 8 * m 0) := by
  rw [ν_eq_half]
  have e : (fun t : ℝ => (1 / 2 + t) ^ 3 * Real.exp (-3 * t ^ 2)) = fun t =>
      t ^ 3 * Real.exp (-3 * t ^ 2) + 3 / 2 * (t ^ 2 * Real.exp (-3 * t ^ 2)) +
        3 / 4 * (t ^ 1 * Real.exp (-3 * t ^ 2)) + 1 / 8 * (t ^ 0 * Real.exp (-3 * t ^ 2)) := by
    funext t; ring
  have I := integrableOn_m
  rw [e, integral_add, integral_add, integral_add, setInt_m, setInt_m, setInt_m]
  · rfl
  all_goals first
    | exact I _
    | exact (I _).const_mul _
    | exact (I _).add ((I _).const_mul _)
    | exact ((I _).add ((I _).const_mul _)).add ((I _).const_mul _)

lemma ν0_le : ν 0 ≤ 1.0234 := by rw [ν0_eq, m0]; linarith [cG_le]

lemma ν1_le : ν 1 ≤ 0.8451 := by rw [ν1_eq, m1, m0]; linarith [cG_le]

lemma ν3_le : ν 3 ≤ 0.745 := by rw [ν3_eq, m3, m2, m1, m0]; linarith [cG_le]

lemma norm_twoPiI3 : ‖(2 * π * I / 3 : ℂ)‖ = 2 * π / 3 := by
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

lemma norm_C1int_le_mom (ρ u : ℝ) : ‖C1int ρ u‖ ≤ |u| * ‖Mom 1 ρ‖ + 2 * π / 3 * ‖Mom 3 ρ‖ := by
  rw [C1int_eq_moments]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_twoPiI3]

/-- **Crude `C₁` bound** (every `|ρ| ≤ 1`): `‖C₁int(ρ, u)‖ ≤ 4.49 + 2.432|u|`. -/
theorem norm_C1int_le_crude {ρ : ℝ} (hρ : |ρ| ≤ 1) (u : ℝ) : ‖C1int ρ u‖ ≤ 4.49 + 2.432 * |u| := by
  have hE := exp74_le
  have hE0 := Real.exp_pos (7 / 4)
  have h1 := norm_Mom_le3 hρ 1
  have h3 := norm_Mom_le3 hρ 3
  have n1 := ν1_le; have n3 := ν3_le
  have n1' := ν_nonneg 1; have n3' := ν_nonneg 3
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  have hu := abs_nonneg u
  have a1 : Real.exp (7 / 4) / 2 * ν 1 ≤ 2.432 := by nlinarith
  have a3 : 2 * π / 3 * (Real.exp (7 / 4) / 2 * ν 3) ≤ 4.49 := by
    have : Real.exp (7 / 4) / 2 * ν 3 ≤ 5.755 / 2 * 0.745 := by nlinarith
    have h0 : 0 ≤ Real.exp (7 / 4) / 2 * ν 3 := by positivity
    nlinarith
  calc ‖C1int ρ u‖ ≤ |u| * ‖Mom 1 ρ‖ + 2 * π / 3 * ‖Mom 3 ρ‖ := norm_C1int_le_mom ρ u
    _ ≤ |u| * (Real.exp (7 / 4) / 2 * ν 1) + 2 * π / 3 * (Real.exp (7 / 4) / 2 * ν 3) := by gcongr
    _ ≤ |u| * 2.432 + 4.49 := by gcongr
    _ = _ := by ring

/-! ### The deficit `|C₀(ρ)| ≤ 1/2 − 29/100000` on `|ρ| ≤ 999/1000` -/

/-- `|x||y| ≤ 1.3386 |sin x||sin y|` for `|x| ≤ π/8`, `|y| ≤ 3π/8`. -/
lemma mul_le_sin_mul {x y : ℝ} (hx : |x| ≤ π / 8) (hy : |y| ≤ 3 * π / 8) :
    |x| * |y| ≤ 1.3386 * (|Real.sin x| * |Real.sin y|) := by
  have ha0 : 0 ≤ |x| := abs_nonneg x
  have hb0 : 0 ≤ |y| := abs_nonneg y
  have hsa : |x| - |x| ^ 3 / 6 ≤ |Real.sin x| := (sin_ge_sub_cube ha0).trans (sin_abs_le_abs_sin x)
  have hsb : |y| - |y| ^ 3 / 6 ≤ |Real.sin y| := (sin_ge_sub_cube hb0).trans (sin_abs_le_abs_sin y)
  have hπ2 := Real.pi_lt_d2
  have ha1 : |x| ≤ 0.39375 := by linarith
  have hb1 : |y| ≤ 1.18125 := by linarith
  have ha2 : |x| ^ 2 ≤ 0.156 := by nlinarith
  have hb2 : |y| ^ 2 ≤ 1.396 := by nlinarith
  have h1 : 0.974 ≤ 1 - |x| ^ 2 / 6 := by linarith
  have h2 : 0.767 ≤ 1 - |y| ^ 2 / 6 := by linarith
  have h3 : 0.974 * 0.767 ≤ (1 - |x| ^ 2 / 6) * (1 - |y| ^ 2 / 6) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hA : 0 ≤ |x| - |x| ^ 3 / 6 := by nlinarith
  have hB : 0 ≤ |y| - |y| ^ 3 / 6 := by nlinarith
  have hxy := mul_nonneg ha0 hb0
  calc |x| * |y| ≤ 1.3386 * ((|x| * |y|) * ((1 - |x| ^ 2 / 6) * (1 - |y| ^ 2 / 6))) := by
        nlinarith [mul_le_mul_of_nonneg_left h3 hxy]
    _ = 1.3386 * ((|x| - |x| ^ 3 / 6) * (|y| - |y| ^ 3 / 6)) := by ring
    _ ≤ 1.3386 * (|Real.sin x| * |Real.sin y|) := by gcongr

/-- **Quantitative form of R2's `num_sq_le`**: with `w = √2 cos(πρ/2)`,
`cos²φ + (sin φ − w)² + w(w−1)²(w + 0.546) ≤ cos²(πρ)` on `[−1, 1]`. -/
lemma num_sq_le' {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Real.cos (π * (ρ ^ 2 / 2 + 3 / 8)) ^ 2 +
      (Real.sin (π * (ρ ^ 2 / 2 + 3 / 8)) - Real.sqrt 2 * Real.cos (π * ρ / 2)) ^ 2 +
      Real.sqrt 2 * Real.cos (π * ρ / 2) * (Real.sqrt 2 * Real.cos (π * ρ / 2) - 1) ^ 2 *
        (Real.sqrt 2 * Real.cos (π * ρ / 2) + 0.546) ≤
      Real.cos (π * ρ) ^ 2 := by
  obtain ⟨hρ1, hρ2⟩ := hρ
  have hπ := Real.pi_pos
  set c := Real.cos (π * ρ / 2) with hc_def
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hcos : Real.cos (π * ρ) = 2 * c ^ 2 - 1 := by
    rw [show π * ρ = 2 * (π * ρ / 2) by ring, Real.cos_two_mul]
  set S := Real.sin (π * (ρ ^ 2 - 1 / 4) / 4) with hS_def
  have hsin : Real.sin (π * (ρ ^ 2 / 2 + 3 / 8)) = 1 - 2 * S ^ 2 := by
    rw [show π * (ρ ^ 2 / 2 + 3 / 8) = 2 * (π * (ρ ^ 2 - 1 / 4) / 4) + π / 2 by ring, Real.sin_add_pi_div_two,
      Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (ρ ^ 2 - 1 / 4) / 4)
  set P := π * (ρ - 1 / 2) / 4 with hP
  set Q := π * (ρ + 1 / 2) / 4 with hQ
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hu : Real.sqrt 2 * c - 1 = -(2 * Real.sqrt 2 * Real.sin P * Real.sin Q) := by
    have h := Real.cos_sub_cos (π * ρ / 2) (π / 4)
    rw [Real.cos_pi_div_four, show (π * ρ / 2 + π / 4) / 2 = Q by rw [hQ]; ring,
      show (π * ρ / 2 - π / 4) / 2 = P by rw [hP]; ring] at h
    linear_combination (Real.sqrt 2) * h + (1 / 2 : ℝ) * h22
  have hSb : |S| ≤ 4 * |P| * |Q| / π := by
    refine (Real.abs_sin_le_abs).trans (le_of_eq ?_)
    rw [show π * (ρ ^ 2 - 1 / 4) / 4 = 4 * P * Q / π by rw [hP, hQ]; field_simp; ring, abs_div, abs_mul, abs_mul,
      abs_of_pos hπ, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hxy : |P| * |Q| ≤ 1.3386 * (|Real.sin P| * |Real.sin Q|) := by
    have k1 := mul_nonneg hπ.le (sub_nonneg.2 hρ2)
    have k2 := mul_nonneg hπ.le (show 0 ≤ ρ + 1 by linarith)
    rcases le_total 0 ρ with h0 | h0
    · have k3 := mul_nonneg hπ.le h0
      exact mul_le_sin_mul (abs_le.2 ⟨by rw [hP]; nlinarith, by rw [hP]; nlinarith⟩)
        (abs_le.2 ⟨by rw [hQ]; nlinarith, by rw [hQ]; nlinarith⟩)
    · have k3 := mul_nonneg hπ.le (neg_nonneg.2 h0)
      have := mul_le_sin_mul (x := Q) (y := P) (abs_le.2 ⟨by rw [hQ]; nlinarith, by rw [hQ]; nlinarith⟩)
        (abs_le.2 ⟨by rw [hP]; nlinarith, by rw [hP]; nlinarith⟩)
      linarith [mul_comm |P| |Q|, mul_comm |Real.sin P| |Real.sin Q|]
  have hS2 : 4 * S ^ 2 ≤ 11.63 * (Real.sin P ^ 2 * Real.sin Q ^ 2) := by
    have hpi := Real.pi_gt_d4
    have hsp := mul_nonneg (abs_nonneg (Real.sin P)) (abs_nonneg (Real.sin Q))
    have h1 : |S| ≤ 1.7045 * (|Real.sin P| * |Real.sin Q|) := by
      refine hSb.trans ?_
      rw [div_le_iff₀ hπ]
      have := mul_le_mul_of_nonneg_left hpi.le hsp
      linarith
    have h3 : S ^ 2 ≤ (1.7045 * (|Real.sin P| * |Real.sin Q|)) ^ 2 := by
      rw [← sq_abs S]; exact pow_le_pow_left₀ (abs_nonneg S) h1 2
    have h4 : (1.7045 * (|Real.sin P| * |Real.sin Q|)) ^ 2 = 1.7045 ^ 2 * (Real.sin P ^ 2 * Real.sin Q ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
    have hz : 0 ≤ Real.sin P ^ 2 * Real.sin Q ^ 2 := by positivity
    linarith
  set u := Real.sqrt 2 * c with hu_def
  have hu0 : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg 2) hc0
  have hu2 : u ^ 2 = 2 * c ^ 2 := by rw [hu_def, mul_pow, sq, h22]
  have hX : (u - 1) ^ 2 = 8 * Real.sin P ^ 2 * Real.sin Q ^ 2 := by
    rw [hu]; linear_combination (4 * Real.sin P ^ 2 * Real.sin Q ^ 2) * h22
  have hY : (u - 1) ^ 2 * (u + 0.546) ≤ (u - 1) ^ 2 * (u + 2) - 4 * S ^ 2 := by
    have : (u - 1) ^ 2 * (u + 2) - (u - 1) ^ 2 * (u + 0.546) = 1.454 * (8 * (Real.sin P ^ 2 * Real.sin Q ^ 2)) := by
      rw [hX]; ring
    have hz : 0 ≤ Real.sin P ^ 2 * Real.sin Q ^ 2 := by positivity
    linarith
  have hpy := Real.cos_sq_add_sin_sq (π * (ρ ^ 2 / 2 + 3 / 8))
  rw [hsin] at hpy ⊢
  rw [hcos]
  have hid : (2 * c ^ 2 - 1) ^ 2 - (Real.cos (π * (ρ ^ 2 / 2 + 3 / 8)) ^ 2 + (1 - 2 * S ^ 2 - u) ^ 2) =
      u * ((u - 1) ^ 2 * (u + 2) - 4 * S ^ 2) := by
    linear_combination (-1 : ℝ) * hpy + (-(2 * c ^ 2 + u ^ 2 - 2)) * hu2
  have := mul_le_mul_of_nonneg_left hY hu0
  linarith

lemma sqrt2_bounds : 1.41421 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.414214 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- `w = √2 cos(πρ/2) ≥ 0.00222` on `|ρ| ≤ 999/1000`. -/
lemma w_ge {ρ : ℝ} (hρ : |ρ| ≤ 999 / 1000) : 0.00222 ≤ Real.sqrt 2 * Real.cos (π * ρ / 2) := by
  have hπ := Real.pi_pos
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have h1 : Real.cos (π * (999 / 1000) / 2) ≤ Real.cos (π * ρ / 2) := by
    rw [← Real.cos_abs (π * ρ / 2)]
    have e : |π * ρ / 2| = π * |ρ| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hπ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [e]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    nlinarith
  have h2 : Real.cos (π * (999 / 1000) / 2) = Real.sin (π / 2000) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  have h3 : π / 2000 - (π / 2000) ^ 3 / 6 ≤ Real.sin (π / 2000) := sin_ge_sub_cube (by positivity)
  have hcube : (π / 2000) ^ 3 ≤ (0.0016 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hs : 0.0015707 ≤ Real.sin (π / 2000) := by nlinarith
  have hc : 0.0015707 ≤ Real.cos (π * ρ / 2) := by linarith
  obtain ⟨hq, -⟩ := sqrt2_bounds
  nlinarith

/-- **The deficit**, where `cos πρ ≠ 0`: `‖C0f ρ‖ ≤ 1/2 − 29/100000` once `w ≥ 0.00222`. -/
theorem norm_C0f_le_sub {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hw : 0.00222 ≤ Real.sqrt 2 * Real.cos (π * ρ / 2))
    (hc : Real.cos (π * ρ) ≠ 0) : ‖C0f ρ‖ ≤ 1 / 2 - 29 / 100000 := by
  unfold C0f
  rw [norm_div]
  have hden : ‖(2 * (Real.cos (π * ρ) : ℂ))‖ = 2 * |Real.cos (π * ρ)| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hN : cexp (π * I * (ρ ^ 2 / 2 + 3 / 8)) - I * (Real.sqrt 2 : ℂ) * (Real.cos (π * ρ / 2) : ℂ) =
      ((Real.cos (π * (ρ ^ 2 / 2 + 3 / 8)) : ℝ) : ℂ) +
        ((Real.sin (π * (ρ ^ 2 / 2 + 3 / 8)) - Real.sqrt 2 * Real.cos (π * ρ / 2) : ℝ) : ℂ) * I := by
    rw [show (π : ℂ) * I * ((ρ : ℂ) ^ 2 / 2 + 3 / 8) = ((π * (ρ ^ 2 / 2 + 3 / 8) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hN, Complex.norm_add_mul_I, hden]
  have hpos : 0 < 2 * |Real.cos (π * ρ)| := by have := abs_pos.2 hc; positivity
  rw [div_le_iff₀ hpos, Real.sqrt_le_left (by positivity)]
  have key := num_sq_le' hρ
  set w := Real.sqrt 2 * Real.cos (π * ρ / 2) with hw_def
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcos : Real.cos (π * ρ) = w ^ 2 - 1 := by
    rw [show π * ρ = 2 * (π * ρ / 2) by ring, Real.cos_two_mul, hw_def, mul_pow, sq (Real.sqrt 2), h22]
  have hb : 0 ≤ w * (w + 0.546) - 0.00116 * (w + 1) ^ 2 := by nlinarith
  have hm := mul_nonneg (sq_nonneg (w - 1)) hb
  have e : ((1 / 2 - 29 / 100000) * (2 * |Real.cos (π * ρ)|)) ^ 2 =
      (1 - 58 / 100000) ^ 2 * Real.cos (π * ρ) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  rw [e]
  rw [hcos] at key ⊢
  nlinarith [sq_nonneg (w ^ 2 - 1)]

/-- **`‖C₀int(ρ)‖ ≤ 1/2 − 29/100000` on `|ρ| ≤ 999/1000`**, the removable points `ρ = ±1/2` by continuity. -/
theorem norm_C0int_le_sub {ρ : ℝ} (hρ : |ρ| ≤ 999 / 1000) : ‖C0int ρ‖ ≤ 1 / 2 - 29 / 100000 := by
  have hI : ∀ x : ℝ, |x| ≤ 999 / 1000 → Real.cos (π * x) ≠ 0 → ‖C0int x‖ ≤ 1 / 2 - 29 / 100000 := by
    intro x hx hc
    rw [C0int_eq_C0f hc]
    exact norm_C0f_le_sub ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩ (w_ge hx) hc
  have hρ1 := neg_abs_le ρ
  have hρ2 := le_abs_self ρ
  by_cases hc : Real.cos (π * ρ) = 0
  · have hlt : ρ < 999 / 1000 := by
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
      have e1 : ρ = (2 * k + 1) / 2 := mul_left_cancel₀ Real.pi_ne_zero (hk.trans (by ring))
      have hρ3 : ρ ≤ 999 / 1000 := hρ2.trans hρ
      have a1 : (k : ℝ) < 1 := by rw [e1] at hρ3; linarith
      have b1 : k ≤ 0 := by
        have : k < 1 := by exact_mod_cast a1
        omega
      have b2 : (k : ℝ) ≤ 0 := by exact_mod_cast b1
      rw [e1]; linarith
    have hT : Tendsto (fun x => ‖C0int x‖) (𝓝[>] ρ) (𝓝 ‖C0int ρ‖) :=
      ((continuousAt_C0int (by linarith) (by linarith)).norm).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsGT (show ρ < min (ρ + 1) (999 / 1000) from lt_min (by linarith) hlt)] with x hx
    have hx1 : x < ρ + 1 := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have hx2 : x < 999 / 1000 := lt_of_lt_of_le hx.2 (min_le_right _ _)
    exact hI x (abs_le.2 ⟨by linarith [hx.1], hx2.le⟩) (cos_ne_zero_near hc hx.1 hx1)
  · exact hI ρ hρ hc

/-! ### The exact value at `ρ = 1` -/

lemma cpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero

lemma piI_sq : ((π : ℂ) * I) ^ 2 = -(π : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring

lemma D0_one : D0 1 = -2 := by simp [D0]
lemma D1_one : D1 1 = 0 := by simp [D1]
lemma D2_one : D2 1 = 2 * (π : ℂ) ^ 2 := by simp [D2]
lemma D3_one : D3 1 = 0 := by simp [D3]

lemma N1_one : N1 1 = π * I * E0 1 + I * (Real.sqrt 2 : ℂ) * (π / 2) := by simp [N1]
lemma N2_one : N2 1 = (π * I + (π * I) ^ 2) * E0 1 := by simp [N2]
lemma N3_one : N3 1 = (3 * (π * I) ^ 2 + (π * I) ^ 3) * E0 1 - I * (Real.sqrt 2 : ℂ) * (π / 2) ^ 3 := by simp [N3]

lemma C0f_one : C0f 1 = -(E0 1) / 2 := by
  simp [C0f, E0]; ring

lemma C0d1_one : C0d1 1 = -((π : ℂ) * I) * (E0 1 + (Real.sqrt 2 : ℂ) / 2) / 2 := by
  unfold C0d1; rw [N1_one, C0f_one, D1_one, D0_one]; ring

lemma C0d2_one : C0d2 1 = -((π : ℂ) * I * E0 1) / 2 := by
  unfold C0d2; rw [N2_one, C0d1_one, C0f_one, D1_one, D2_one, D0_one]
  linear_combination (-(E0 1) / 2) * piI_sq

lemma C0d3_one : C0d3 1 = (π : ℂ) ^ 2 * (3 / 2 * E0 1 - I * π * E0 1 - 11 / 16 * I * (Real.sqrt 2 : ℂ) * π) := by
  unfold C0d3; rw [N3_one, C0d2_one, C0d1_one, C0f_one, D1_one, D2_one, D3_one, D0_one]
  linear_combination (-((3 + (π : ℂ) * I) * E0 1) / 2) * piI_sq

/-- `C₁int(1, u) = A + uB`, `A = −√2/16 − iπE/12 − 11i√2π/192`, `B = (E + √2/2)/4`, `E = E0 1 = e^{7πi/8}`. -/
theorem C1int_one (u : ℝ) : C1int 1 u =
    (-(Real.sqrt 2 : ℂ) / 16 - I * π * E0 1 / 12 - 11 * I * (Real.sqrt 2 : ℂ) * π / 192) +
      u * ((E0 1 + (Real.sqrt 2 : ℂ) / 2) / 4) := by
  have hc : Real.cos (π * 1) ≠ 0 := by rw [mul_one, Real.cos_pi]; norm_num
  rw [C1int_closed hc, C0d3_one, C0d1_one]
  have hpi2 : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 cpi_ne
  have hpiI : (π : ℂ) * I ≠ 0 := mul_ne_zero cpi_ne Complex.I_ne_zero
  have e1 : (π : ℂ) ^ 2 * (3 / 2 * E0 1 - I * π * E0 1 - 11 / 16 * I * (Real.sqrt 2 : ℂ) * π) / (12 * π ^ 2) =
      (3 / 2 * E0 1 - I * π * E0 1 - 11 / 16 * I * (Real.sqrt 2 : ℂ) * π) / 12 := by
    rw [mul_comm (12 : ℂ), mul_div_mul_left _ _ hpi2]
  have e2 : (1 / 2 - (u : ℂ)) * (-((π : ℂ) * I) * (E0 1 + (Real.sqrt 2 : ℂ) / 2) / 2) / (2 * π * I) =
      (1 / 2 - (u : ℂ)) * (-(E0 1 + (Real.sqrt 2 : ℂ) / 2)) / 4 := by
    rw [show (1 / 2 - (u : ℂ)) * (-((π : ℂ) * I) * (E0 1 + (Real.sqrt 2 : ℂ) / 2) / 2) =
        ((π : ℂ) * I) * ((1 / 2 - (u : ℂ)) * (-(E0 1 + (Real.sqrt 2 : ℂ) / 2)) / 2) by ring,
      show (2 * π * I : ℂ) = ((π : ℂ) * I) * 2 by ring, mul_div_mul_left _ _ hpiI]
    ring
  rw [e1, e2]; ring

/-- `E0 1 = −cos(π/8) + i sin(π/8)`. -/
lemma E0_one : E0 1 = ((-Real.cos (π / 8) : ℝ) : ℂ) + ((Real.sin (π / 8) : ℝ) : ℂ) * I := by
  unfold E0
  rw [show (π : ℂ) * I * (((1 : ℝ) : ℂ) ^ 2 / 2 + 3 / 8) = ((7 * π / 8 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show 7 * π / 8 = π - π / 8 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub]

lemma cS_bounds : 0.923879 ≤ Real.cos (π / 8) ∧ Real.cos (π / 8) ≤ 0.92388 ∧
    0.38268 ≤ Real.sin (π / 8) ∧ Real.sin (π / 8) ≤ 0.382685 := by
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  have hc := Real.cos_pi_div_eight
  have hs := Real.sin_pi_div_eight
  have hc2 : Real.sqrt (2 + Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have hc0 := Real.sqrt_nonneg (2 + Real.sqrt 2)
  have hs0 := Real.sqrt_nonneg (2 - Real.sqrt 2)
  rw [hc, hs]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `|B| ≤ 0.1101`. -/
lemma norm_B_one : ‖(E0 1 + (Real.sqrt 2 : ℂ) / 2) / 4‖ ≤ 0.1101 := by
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  obtain ⟨c1, c2, t1, t2⟩ := cS_bounds
  have e : (E0 1 + (Real.sqrt 2 : ℂ) / 2) / 4 =
      (((Real.sqrt 2 / 2 - Real.cos (π / 8)) / 4 : ℝ) : ℂ) + ((Real.sin (π / 8) / 4 : ℝ) : ℂ) * I := by
    rw [E0_one]; push_cast; ring
  rw [e, Complex.norm_add_mul_I, Real.sqrt_le_left (by norm_num)]
  nlinarith

/-- `|A| ≤ 0.018` (float: `0.01731`). -/
lemma norm_A_one :
    ‖-(Real.sqrt 2 : ℂ) / 16 - I * π * E0 1 / 12 - 11 * I * (Real.sqrt 2 : ℂ) * π / 192‖ ≤ 0.018 := by
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  obtain ⟨c1, c2, t1, t2⟩ := cS_bounds
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have e : -(Real.sqrt 2 : ℂ) / 16 - I * π * E0 1 / 12 - 11 * I * (Real.sqrt 2 : ℂ) * π / 192 =
      ((π * Real.sin (π / 8) / 12 - Real.sqrt 2 / 16 : ℝ) : ℂ) +
        ((π * Real.cos (π / 8) / 12 - 11 * Real.sqrt 2 * π / 192 : ℝ) : ℂ) * I := by
    rw [E0_one]
    generalize Real.sin (π / 8) = sC
    generalize Real.cos (π / 8) = cC
    push_cast
    linear_combination (-(π : ℂ) * (sC : ℂ) / 12) * Complex.I_sq
  rw [e, Complex.norm_add_mul_I, Real.sqrt_le_left (by norm_num)]
  have hr1 : π * Real.sin (π / 8) / 12 - Real.sqrt 2 / 16 ≤ 0.0122 := by nlinarith
  have hr2 : -0.0122 ≤ π * Real.sin (π / 8) / 12 - Real.sqrt 2 / 16 := by nlinarith
  have hi1 : π * Real.cos (π / 8) / 12 - 11 * Real.sqrt 2 * π / 192 ≤ 0.0131 := by nlinarith
  have hi2 : -0.0131 ≤ π * Real.cos (π / 8) / 12 - 11 * Real.sqrt 2 * π / 192 := by nlinarith
  nlinarith

/-- `‖C₁int(1, u)‖ ≤ 0.018 + 0.1101|u|`. -/
lemma norm_C1int_one (u : ℝ) : ‖C1int 1 u‖ ≤ 0.018 + 0.1101 * |u| := by
  rw [C1int_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := norm_B_one
  have := norm_A_one
  have := abs_nonneg u
  nlinarith

/-! ### Mean-value step on `[999/1000, 1]` -/

lemma deriv_bound1 {x : ℝ} (hx : |x| ≤ 1) :
    ‖2 * π * I * Mom (1 + 1) x + ((1 : ℕ) / 2 : ℂ) * Mom (1 - 1) x‖ ≤ 15.22 := by
  have hE := exp74_le
  have hE0 := Real.exp_pos (7 / 4)
  have h2 := norm_Mom_le3 hx 2
  have h0 := norm_Mom_le3 hx 0
  have n2 := ν2_le; have n0 := ν0_le
  have n2' := ν_nonneg 2; have n0' := ν_nonneg 0
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have e1 : ‖((1 : ℕ) / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e1, show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) - 1 = 0 from rfl]
  have a2 : ‖Mom 2 x‖ ≤ 5.755 / 2 * 0.76 := h2.trans (by nlinarith)
  have a0 : ‖Mom 0 x‖ ≤ 5.755 / 2 * 1.0234 := h0.trans (by nlinarith)
  have := norm_nonneg (Mom 2 x)
  norm_num at *
  nlinarith

lemma deriv_bound3 {x : ℝ} (hx : |x| ≤ 1) :
    ‖2 * π * I * Mom (3 + 1) x + ((3 : ℕ) / 2 : ℂ) * Mom (3 - 1) x‖ ≤ 17.66 := by
  have hE := exp74_le
  have hE0 := Real.exp_pos (7 / 4)
  have h4 := norm_Mom_le3 hx 4
  have h2 := norm_Mom_le3 hx 2
  have n4 := ν4_le; have n2 := ν2_le
  have n2' := ν_nonneg 2; have n4' := ν_nonneg 4
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have e1 : ‖((3 : ℕ) / 2 : ℂ)‖ = 3 / 2 := by norm_num
  rw [e1, show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) - 1 = 2 from rfl]
  have a4 : ‖Mom 4 x‖ ≤ 5.755 / 2 * 0.795 := h4.trans (by nlinarith)
  have a2 : ‖Mom 2 x‖ ≤ 5.755 / 2 * 0.76 := h2.trans (by nlinarith)
  have := norm_nonneg (Mom 4 x)
  norm_num at *
  nlinarith

lemma Mom_sub_le {k : ℕ} {L ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL : ∀ x : ℝ, |x| ≤ 1 → ‖2 * π * I * Mom (k + 1) x + ((k : ℕ) / 2 : ℂ) * Mom (k - 1) x‖ ≤ L) :
    ‖Mom k 1 - Mom k ρ‖ ≤ L * (1 - ρ) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f := Mom k)
    (f' := fun x => 2 * π * I * Mom (k + 1) x + ((k : ℕ) / 2 : ℂ) * Mom (k - 1) x)
    (fun x _ => (hasDerivAt_Mom k x).hasDerivWithinAt) (fun x hx => hL x ?_) 1 ⟨hρ1, le_rfl⟩
  exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **`C₁` near `ρ = 1`**: `‖C₁int(ρ, u)‖ ≤ 0.055 + 0.1254|u|` for `999/1000 ≤ ρ ≤ 1`. -/
lemma norm_C1int_le_edge_pos {ρ : ℝ} (hρ0 : 999 / 1000 ≤ ρ) (hρ1 : ρ ≤ 1) (u : ℝ) :
    ‖C1int ρ u‖ ≤ 0.055 + 0.1254 * |u| := by
  have m1 := Mom_sub_le (k := 1) (by linarith) hρ1 fun x hx => deriv_bound1 hx
  have m3 := Mom_sub_le (k := 3) (by linarith) hρ1 fun x hx => deriv_bound3 hx
  have e : C1int ρ u = C1int 1 u + ((u : ℂ) * (Mom 1 1 - Mom 1 ρ) + 2 * π * I / 3 * (Mom 3 1 - Mom 3 ρ)) := by
    rw [C1int_eq_moments, C1int_eq_moments]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_C1int_one u
  have h2 : ‖(u : ℂ) * (Mom 1 1 - Mom 1 ρ) + 2 * π * I / 3 * (Mom 3 1 - Mom 3 ρ)‖ ≤
      |u| * (15.22 * (1 - ρ)) + 2 * π / 3 * (17.66 * (1 - ρ)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left m1 (abs_nonneg u)
    · rw [norm_mul, norm_twoPiI3]; exact mul_le_mul_of_nonneg_left m3 (by positivity)
  have hp := Real.pi_lt_d4
  have hu := abs_nonneg u
  have hd : 0 ≤ 1 - ρ := by linarith
  have hd1 : 1 - ρ ≤ 1 / 1000 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hd1 hu]

/-- **`C₁` near `ρ = ±1`**: `‖C₁int(ρ, u)‖ ≤ 0.055 + 0.1254|u|` for `999/1000 ≤ |ρ| ≤ 1`. -/
theorem norm_C1int_le_edge {ρ : ℝ} (hρ0 : 999 / 1000 ≤ |ρ|) (hρ1 : |ρ| ≤ 1) (u : ℝ) :
    ‖C1int ρ u‖ ≤ 0.055 + 0.1254 * |u| := by
  rcases le_total 0 ρ with h | h
  · rw [abs_of_nonneg h] at hρ0 hρ1
    exact norm_C1int_le_edge_pos hρ0 hρ1 u
  · rw [abs_of_nonpos h] at hρ0 hρ1
    have := norm_C1int_le_edge_pos hρ0 hρ1 u
    rwa [C1int_neg, norm_neg] at this

/-! ### The two one-variable inequalities in `u` -/

lemma exp_ge_T4 {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have := Real.sum_le_exp_of_nonneg hx 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

lemma T4_mono {y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) :
    1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
  have h2 := pow_le_pow_left₀ hz hzy 2
  have h3 := pow_le_pow_left₀ hz hzy 3
  have h4 := pow_le_pow_left₀ hz hzy 4
  linarith

/-- Lower bound of the `ariasB'` exponentials: for `u ≤ 0`, `2^{−u} ≥ T₄(0.6931|u|)`; for `u ≥ 0`, `9^u ≥ T₄(2.079u)`. -/
lemma exp_neg_log2_ge {u : ℝ} (hu : u ≤ 0) :
    1 + 0.6931 * -u + (0.6931 * -u) ^ 2 / 2 + (0.6931 * -u) ^ 3 / 6 + (0.6931 * -u) ^ 4 / 24 ≤
      Real.exp (-Real.log 2 * u) := by
  have hl := Real.log_two_gt_d9
  have hy : 0.6931 * -u ≤ -Real.log 2 * u := by nlinarith
  exact (T4_mono (by nlinarith) hy).trans (exp_ge_T4 (by nlinarith))

lemma exp_log9_ge {u : ℝ} (hu : 0 ≤ u) :
    1 + 2.079 * u + (2.079 * u) ^ 2 / 2 + (2.079 * u) ^ 3 / 6 + (2.079 * u) ^ 4 / 24 ≤
      Real.exp (Real.log 9 * u) := by
  have hl := Real.log_two_gt_d9
  have h98 : Real.log 8 ≤ Real.log 9 := Real.log_le_log (by norm_num) (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hy : 2.079 * u ≤ Real.log 9 * u := by nlinarith
  exact (T4_mono (by nlinarith) hy).trans (exp_ge_T4 (by nlinarith))

/-- The inequality for `999/1000 ≤ |ρ| ≤ 1`. -/
lemma ineqC (u : ℝ) :
    0.055 + 0.1254 * |u| + (91 + 40 * |u| + 13 / 2 * u ^ 2) / 69000 ≤
      0.2 * Real.exp (Real.log 9 * u) + 0.1 * Real.exp (-Real.log 2 * u) := by
  have hX := Real.exp_pos (Real.log 9 * u)
  have hY := Real.exp_pos (-Real.log 2 * u)
  rcases le_total 0 u with h | h
  · have := exp_log9_ge h
    rw [abs_of_nonneg h]
    nlinarith [sq_nonneg u, pow_nonneg h 3, pow_nonneg h 4]
  · have := exp_neg_log2_ge h
    rw [abs_of_nonpos h]
    have hx : 0 ≤ -u := by linarith
    nlinarith [sq_nonneg (-u - 1), pow_nonneg hx 3, pow_nonneg hx 4, mul_nonneg hx (sq_nonneg (-u - 1))]

/-- The inequality for `|ρ| ≤ 999/1000` (`20.01 = 69000 · 29/100000`). -/
lemma ineqAB (u : ℝ) :
    4.49 + 2.432 * |u| + (91 + 40 * |u| + 13 / 2 * u ^ 2) / 69000 - 20.01 ≤
      0.2 * Real.exp (Real.log 9 * u) + 0.1 * Real.exp (-Real.log 2 * u) := by
  have hX := Real.exp_pos (Real.log 9 * u)
  have hY := Real.exp_pos (-Real.log 2 * u)
  rcases le_total 0 u with h | h
  · have := exp_log9_ge h
    rw [abs_of_nonneg h]
    nlinarith [sq_nonneg u, pow_nonneg h 3, pow_nonneg h 4, sq_nonneg (u - 2)]
  · have := exp_neg_log2_ge h
    rw [abs_of_nonpos h]
    have hx : 0 ≤ -u := by linarith
    nlinarith [sq_nonneg (-u - 7), pow_nonneg hx 3, pow_nonneg hx 4, mul_nonneg hx (sq_nonneg (-u - 7)),
      sq_nonneg ((-u) ^ 2 - 49)]

/-! ### The 2-D inequality and `AriasNorm` on `|u| ≤ 100` -/

lemma ariasB'_ge {a : ℝ} (ha : 69000 ≤ a) (u : ℝ) :
    (0.2 * Real.exp (Real.log 9 * u) + 0.1 * Real.exp (-Real.log 2 * u)) / a ≤ ariasB' a u := by
  unfold ariasB' ariasB
  have hX := Real.exp_pos (Real.log 9 * u)
  have hY := Real.exp_pos (-Real.log 2 * u)
  have ht := tailG_nonneg u
  have ha0 : 0 < a := by linarith
  have h1 : 0.2 / a * Real.exp (Real.log 9 * u) ≤ 0.2 / (a - 0.865) * Real.exp (Real.log 9 * u) := by
    gcongr <;> linarith
  have e : (0.2 * Real.exp (Real.log 9 * u) + 0.1 * Real.exp (-Real.log 2 * u)) / a =
      0.2 / a * Real.exp (Real.log 9 * u) + 0.029 / a * Real.exp (-Real.log 2 * u) +
        0.071 / a * Real.exp (-Real.log 2 * u) := by
    field_simp; ring
  rw [e]
  have : (0 : ℝ) ≤ 1 / 10 ^ 12 := by norm_num
  linarith

/-- **D4d-9 R5.** For `a ≥ 69000`, `|u| ≤ 100`, `|ρ| ≤ 1`:
`‖C₀int(ρ) + C₁int(ρ, u)/a‖ + (91 + 40|u| + (13/2)u²)/a² ≤ 1/2 + ariasB'(a, u)`. -/
theorem norm_C0_add_C1_le {a u ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) :
    ‖C0int ρ + C1int ρ u / a‖ + (91 + 40 * |u| + 13 / 2 * u ^ 2) / a ^ 2 ≤ 1 / 2 + ariasB' a u := by
  have ha0 : 0 < a := by linarith
  have hB := ariasB'_ge ha u
  set R := 0.2 * Real.exp (Real.log 9 * u) + 0.1 * Real.exp (-Real.log 2 * u) with hR
  set K := 91 + 40 * |u| + 13 / 2 * u ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKa : K / a ^ 2 ≤ K / 69000 / a := by
    rw [div_div, sq]; exact div_le_div_of_nonneg_left hK0 (by positivity) (by nlinarith)
  have hsplit : ‖C0int ρ + C1int ρ u / a‖ ≤ ‖C0int ρ‖ + ‖C1int ρ u‖ / a := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  rcases le_total |ρ| (999 / 1000) with h | h
  · have h0 := norm_C0int_le_sub h
    have h1 := norm_C1int_le_crude hρ u
    have hi := ineqAB u
    have hε : 20.01 / a ≤ 29 / 100000 := by rw [div_le_iff₀ ha0]; linarith
    have : (‖C1int ρ u‖ + K / 69000 - 20.01) / a ≤ R / a :=
      div_le_div_of_nonneg_right (by linarith) ha0.le
    have e : (‖C1int ρ u‖ + K / 69000 - 20.01) / a = ‖C1int ρ u‖ / a + K / 69000 / a - 20.01 / a := by
      field_simp
    linarith
  · have h0 := norm_C0int_le (show ρ ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [neg_abs_le ρ], by linarith [le_abs_self ρ]⟩)
    have h1 := norm_C1int_le_edge h hρ u
    have hi := ineqC u
    have : (‖C1int ρ u‖ + K / 69000) / a ≤ R / a := div_le_div_of_nonneg_right (by linarith) ha0.le
    have e : (‖C1int ρ u‖ + K / 69000) / a = ‖C1int ρ u‖ / a + K / 69000 / a := by field_simp
    linarith

/-- **`AriasNorm` on `|u| ≤ 100`**: `‖Q_⌊a⌋(u)‖ ≤ 1/2 + ariasB'(a, u)` for `a ≥ 69000`, `|u| ≤ 100`
(R4 `norm_Qr_floor_sub_C1_le'` + R5 `norm_C0_add_C1_le`). -/
theorem norm_Qr_floor_le {T' : ℝ} (hT : 0 < T') (ha : 69000 ≤ aOf T') {u : ℝ} (hu : |u| ≤ 100) :
    ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u := by
  have h1 := norm_Qr_floor_sub_C1_le' hT ha hu
  have h2 := norm_C0_add_C1_le (u := u) ha (abs_rhoOf_floor_le (a := aOf T') (by linarith))
  set Q := Qr ⌊aOf T'⌋₊ T' u
  set C := C0int (rhoOf ⌊aOf T'⌋₊ (aOf T')) + C1int (rhoOf ⌊aOf T'⌋₊ (aOf T')) u / aOf T'
  have e : Q = (Q - C0int (rhoOf ⌊aOf T'⌋₊ (aOf T')) - C1int (rhoOf ⌊aOf T'⌋₊ (aOf T')) u / aOf T') + C := by
    simp only [C]; ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- `AriasNorm` restricted to `|u| ≤ 100` (rung R6 covers `|u| > 100`, R7 assembles `AriasNorm`). -/
def AriasNormSmall : Prop :=
  ∀ T' : ℝ, 0 < T' → 69000 ≤ aOf T' → ∀ u : ℝ, |u| ≤ 100 → ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u

/-- **D4d-9 R5 headline: `AriasNormSmall` holds** (no hypotheses). -/
theorem ariasNormSmall : AriasNormSmall := fun _ hT ha _ hu => norm_Qr_floor_le hT ha hu

end DbnConverse.HeatFlow.NormIneq
