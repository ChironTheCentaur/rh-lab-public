/-
**G2 rung 1: the window kernel's zero sum off the critical line.** For the explicit-formula test function of
`Cramer.lean` (supported in `[a, a + 2η]`), every zero ρ = β + iγ contributes at most

    2A · e^{max(β − 1/2, 0)(a + 2η)} · T²/(T² + γ²),

where `A = 2ηM₂ ≥ ‖D‖₁` and `‖D″‖₁ ≤ A T²` (`T = 5c/η`). No hypothesis on the zeros is used.

Why this form. zeta23's decay bounds (`Zeta23.norm_paperFT_le`, `Zeta23.norm_paperFT_mul_sq_le`) carry the factor
e^{|Im z| Λ} for a test function supported in |u| ≤ Λ. Applied directly (as `PsiSharpB` does) that is
e^{|β − 1/2|(a + 2η)}, so zeros LEFT of the line would cost as much as their reflections, and the layer count of G2
rung 2 would need the reflection β ↔ 1 − β. Translating the kernel to its centre a + η first,
h_D(z) = e^{iz(a+η)} h_g(z) with g supported in |v| ≤ η, gives |e^{iz(a+η)}| = e^{(β − 1/2)(a + η)}, which is ≤ 1
for β < 1/2. So only zeros with β > 1/2 pay, and they are counted by `Density.Nsigma` as they stand.

Main statements: `paperFT_shift` (translation), `norm_paperFT_shift_weight` (the bound for any C² kernel supported in
[c − r, c + r]), `exp_factor_le` (the exponent bookkeeping), `zero_sum_weight_off` (the carrier sum), and
`zero_sum_kD_off` (the window kernel of `Cramer.lean`).
-/
import LeanClassics.Cramer

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch LeanClassics.Cramer

noncomputable section

namespace LeanClassics.InghamZeroSum

/-! ### Translation -/

/-- `h_f(z) = e^{izc} h_g(z)` for `g(v) = f(v + c)`. -/
lemma paperFT_shift (f : ℝ → ℂ) (c : ℝ) (z : ℂ) :
    Zeta23.paperFT f z = cexp (I * z * c) * Zeta23.paperFT (fun v => f (v + c)) z := by
  rw [Zeta23.paperFT_def, Zeta23.paperFT_def, ← integral_const_mul,
    ← integral_add_right_eq_self (fun u : ℝ => f u * cexp (I * z * u)) c]
  congr 1; funext v
  push_cast
  rw [show I * z * ((v : ℂ) + c) = I * z * c + I * z * v by ring, Complex.exp_add]
  ring

lemma norm_phase (z : ℂ) (c : ℝ) : ‖cexp (I * z * c)‖ = Real.exp (-z.im * c) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-! ### The bound for a kernel supported in `[c − r, c + r]` -/

section general

variable {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {c r : ℝ} (hsupp : ∀ u, f u ≠ 0 → |u - c| ≤ r)
  {A T : ℝ} (hT : 0 < T) (hA : ∫ u, ‖f u‖ ≤ A) (hB : ∫ u, ‖deriv (deriv f) u‖ ≤ A * T ^ 2)
include hf hsupp hT hA hB

lemma norm_paperFT_shift_weight (z : ℂ) :
    ‖Zeta23.paperFT f z‖
      ≤ Real.exp (-z.im * c + |z.im| * r) * (2 * A * T ^ 2 / (T ^ 2 + z.re ^ 2)) := by
  set g : ℝ → ℂ := fun v => f (v + c) with hg
  have hgc : ContDiff ℝ 2 g := hf.comp (contDiff_id.add contDiff_const)
  have hgs : ∀ v, g v ≠ 0 → |v| ≤ r := fun v hv => by
    have := hsupp (v + c) hv
    rwa [add_sub_cancel_right] at this
  have hgA : ∫ v, ‖g v‖ ≤ A := by
    rw [show (∫ v, ‖g v‖) = ∫ u, ‖f u‖ from
      integral_add_right_eq_self (fun u => ‖f u‖) c]
    exact hA
  have hd : deriv (deriv g) = fun v => deriv (deriv f) (v + c) := by
    have h1 : deriv g = fun v => deriv f (v + c) := by
      funext v; exact deriv_comp_add_const (f := f) c v
    rw [h1]; funext v; exact deriv_comp_add_const (f := deriv f) c v
  have hgB : ∫ v, ‖deriv (deriv g) v‖ ≤ A * T ^ 2 := by
    rw [hd, show (∫ v, ‖deriv (deriv f) (v + c)‖) = ∫ u, ‖deriv (deriv f) u‖ from
      integral_add_right_eq_self (fun u => ‖deriv (deriv f) u‖) c]
    exact hB
  set W := Real.exp (|z.im| * r) with hW
  have hW0 : 0 < W := Real.exp_pos _
  have hcs := Zeta23.hasCompactSupport_of_support_subset_abs hgs
  have h1 := Zeta23.norm_paperFT_le (hgc.continuous.integrable_of_hasCompactSupport hcs) hgs z
  have h2 := Zeta23.norm_paperFT_mul_sq_le hgc hgs z
  have h1' : ‖Zeta23.paperFT g z‖ ≤ W * A := h1.trans (mul_le_mul_of_nonneg_left hgA hW0.le)
  have h2' : ‖Zeta23.paperFT g z‖ * z.re ^ 2 ≤ W * A * T ^ 2 := by
    have hre : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
    calc ‖Zeta23.paperFT g z‖ * z.re ^ 2 ≤ ‖Zeta23.paperFT g z‖ * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hre (norm_nonneg _)
      _ ≤ W * ∫ v, ‖deriv (deriv g) v‖ := h2
      _ ≤ W * (A * T ^ 2) := mul_le_mul_of_nonneg_left hgB hW0.le
      _ = W * A * T ^ 2 := by ring
  have hwl := weight_le h1' h2' le_rfl hT
  rw [paperFT_shift f c z, norm_mul, norm_phase, ← hg]
  have e : Real.exp (-z.im * c + |z.im| * r) * (2 * A * T ^ 2 / (T ^ 2 + z.re ^ 2))
      = Real.exp (-z.im * c) * (2 * (W * A) * T ^ 2 / (T ^ 2 + z.re ^ 2)) := by
    rw [Real.exp_add, hW]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hwl (Real.exp_pos _).le

end general

/-! ### The exponent at a zero -/

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

lemma gammaOf_im (ρ : ℂ) : (gammaOf ρ).im = 1 / 2 - ρ.re := by
  unfold gammaOf; rw [Complex.div_I]; simp

lemma gammaOf_re (ρ : ℂ) : (gammaOf ρ).re = ρ.im := by
  unfold gammaOf; rw [Complex.div_I]; simp

/-- `−Im γ_ρ · c + |Im γ_ρ| · r ≤ max(β − 1/2, 0)(c + r)` for `r ≤ c`: a zero left of the line pays nothing. -/
lemma exp_factor_le {c r : ℝ} (hrc : r ≤ c) (ρ : ℂ) :
    -(gammaOf ρ).im * c + |(gammaOf ρ).im| * r ≤ max (ρ.re - 1 / 2) 0 * (c + r) := by
  rw [gammaOf_im]
  rcases le_total (1 / 2) ρ.re with h | h
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

/-- The weight of a zero: `e^{max(β − 1/2, 0) Λ} · T²/(T² + γ²)`. -/
def wOff (Λ T : ℝ) (ρ : ℂ) : ℝ := Real.exp (max (ρ.re - 1 / 2) 0 * Λ) * (T ^ 2 / (T ^ 2 + ρ.im ^ 2))

lemma wOff_nonneg (Λ T : ℝ) (ρ : ℂ) : 0 ≤ wOff Λ T ρ := by unfold wOff; positivity

lemma re_lt_one (ρ : C) : (ρ : ℂ).re < 1 := ρ.2.2.2

lemma summable_carrier_wOff {Λ : ℝ} (hΛ : 0 ≤ Λ) (T : ℝ) :
    Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ := by
  refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (wOff_nonneg _ _ _))
    (fun ρ => ?_) ((summable_carrier_wT T).mul_left (Real.exp (Λ / 2)))
  have hm := max_le (show (ρ : ℂ).re - 1 / 2 ≤ 1 / 2 by linarith [re_lt_one ρ]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have he : Real.exp (max ((ρ : ℂ).re - 1 / 2) 0 * Λ) ≤ Real.exp (Λ / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  unfold wOff
  have hw : 0 ≤ T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2) := by
    rcases eq_or_lt_of_le (sq_nonneg T) with h | h
    · rw [← h, zero_div]
    · positivity
  calc (zeroMult (ρ : ℂ) : ℝ) * (Real.exp (max ((ρ : ℂ).re - 1 / 2) 0 * Λ)
        * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2)))
      ≤ (zeroMult (ρ : ℂ) : ℝ) * (Real.exp (Λ / 2) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hw) (Nat.cast_nonneg _)
    _ = _ := by ring

/-! ### The zero sum -/

section sum

variable {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {c r : ℝ} (hsupp : ∀ u, f u ≠ 0 → |u - c| ≤ r)
  (hr : 0 ≤ r) (hrc : r ≤ c)
  {A T : ℝ} (hT : 0 < T) (hA : ∫ u, ‖f u‖ ≤ A) (hB : ∫ u, ‖deriv (deriv f) u‖ ≤ A * T ^ 2)
include hf hsupp hr hrc hT hA hB

/-- **The zero sum off the line**: `‖∑_ρ m_ρ h_f(γ_ρ)‖ ≤ 2A ∑_ρ m_ρ e^{max(β−1/2,0)(c+r)} T²/(T²+γ²)`. -/
lemma zero_sum_weight_off :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT f (gammaOf ρ)‖ ≤
      2 * A * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff (c + r) T ρ := by
  have hA0 : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hA
  have hsum := (summable_carrier_wOff (by linarith : 0 ≤ c + r) T).mul_left (2 * A)
  have hb : ∀ ρ : C, ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT f (gammaOf ρ)‖ ≤
      2 * A * ((zeroMult (ρ : ℂ) : ℝ) * wOff (c + r) T ρ) := fun ρ => by
    rw [norm_mul, Complex.norm_natCast]
    have h := norm_paperFT_shift_weight hf hsupp hT hA hB (gammaOf (ρ : ℂ))
    have he := Real.exp_le_exp.mpr (exp_factor_le hrc (ρ : ℂ))
    rw [gammaOf_re] at h
    have hw : 0 ≤ 2 * A * T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2) := by
      rcases eq_or_lt_of_le (sq_nonneg T) with h0 | h0
      · rw [← h0]; simp
      · positivity
    have h' := h.trans (mul_le_mul_of_nonneg_right he hw)
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT f (gammaOf (ρ : ℂ))‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (Real.exp (max ((ρ : ℂ).re - 1 / 2) 0 * (c + r))
            * (2 * A * T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
      _ = 2 * A * ((zeroMult (ρ : ℂ) : ℝ) * wOff (c + r) T ρ) := by unfold wOff; ring
  have hns : Summable fun ρ : C => ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT f (gammaOf ρ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [← tsum_mul_left]
  exact hns.tsum_le_tsum hb hsum

end sum

/-! ### The window kernel -/

/-- For `Cramer.kD a η` (`T = 5c/η`, `A = 2ηM₂`): `‖Z‖ ≤ 4ηM₂ ∑_ρ m_ρ e^{max(β−1/2,0)(a+2η)} T²/(T²+γ²)`. -/
lemma zero_sum_kD_off {a η : ℝ} (ha : 1 ≤ a) (hη : 0 < η) (hη1 : η ≤ 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c) :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kD a η) (gammaOf ρ)‖ ≤
      2 * (2 * η * M2 a η) * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff (a + 2 * η) (5 * c / η) ρ := by
  set M := M2 a η with hM
  have hM0 : 0 < M := Real.exp_pos _
  set Ah := 2 * η * M with hAh
  set T := 5 * c / η with hT
  have hT0 : 0 < T := by positivity
  have hIA : ∫ u, ‖kD a η u‖ ≤ Ah := integral_norm_kD_le ha hη
  have hIB : ∫ u, ‖deriv (deriv (kD a η)) u‖ ≤ Ah * T ^ 2 := by
    refine (integral_norm_kD2_le ha hη hη1 hc1 hc).trans ?_
    rw [hAh, hT, div_le_iff₀ hη]
    have e : 2 * η * M * (5 * c / η) ^ 2 * η = 50 * c ^ 2 * M := by field_simp; ring
    rw [e, ← hM]
    have h1 : 0 ≤ c * M := by positivity
    nlinarith
  have hsupp : ∀ u, kD a η u ≠ 0 → |u - (a + η)| ≤ η := fun u hu => by
    by_contra h
    apply hu
    rw [kD_eq, dQ_eq_zero hη, mul_zero, Complex.ofReal_zero]
    intro hm
    exact h (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
  have h := zero_sum_weight_off contDiff_kD hsupp hη.le (by linarith) hT0 hIA hIB
  rwa [show a + η + η = a + 2 * η by ring] at h

end LeanClassics.InghamZeroSum
