import LeanClassics.PiLiPrime
import LeanClassics.Cramer
import LeanClassics.SelbergGamma
import Zeta23.Taper.Decay

/-!
# The explicit formula for Ingham's test function

Under RH, the Weil explicit formula (`Zeta23.WeilEF.EF_lit_zeta`) for `k_v` of `PiLiTest`, multiplied
by `c_v = v e^{−v/2}`, reads

  `Z(v) + Σ_ρ m_ρ R_v(γ)/(1/2 + iγ) = c_v (h(i/2) + M − P + Γ_v)`,

with `Z(v) = Σ_ρ m_ρ e^{iγv} K̂(γ)/(1/2 + iγ)` (`Zf`), `|R_v(γ)| ≤ ε(v)/(1 + |γ|)` and `P − M` the prime
side of `PiLiPrime`. If `π(n) ≤ Li(n) + a` for all large `n`, then `c_v (P − M) ≤ C₀`, and every other term
tends to `0` as `v → ∞` (the Γ-term by the Riemann–Lebesgue lemma). Hence (`eventually_re_Zf_ge`)

  `Re Z(v) ≥ −B` for all large `v`, with `B` independent of `δ`.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.PiLiEF

open LeanClassics.PiLiTest LeanClassics.PiLiPrime
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open ArithmeticFunction (vonMangoldt)

local notation "𝒵" => zetaZeroConfig.carrier

/-! ### `1/2 + iγ` -/

lemma half_add_ne_zero (γ : ℝ) : (1 / 2 : ℂ) + I * γ ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma abs_le_norm_half_add (γ : ℝ) : |γ| ≤ ‖(1 / 2 : ℂ) + I * γ‖ := by
  have := Complex.abs_im_le_norm ((1 / 2 : ℂ) + I * γ); simpa using this

lemma half_le_norm_half_add (γ : ℝ) : 1 / 2 ≤ ‖(1 / 2 : ℂ) + I * γ‖ := by
  have := Complex.abs_re_le_norm ((1 / 2 : ℂ) + I * γ)
  norm_num at this; exact this

lemma norm_half_add_pos (γ : ℝ) : 0 < ‖(1 / 2 : ℂ) + I * γ‖ := by
  linarith [half_le_norm_half_add γ]

lemma one_add_abs_le_norm (γ : ℝ) : (1 + |γ|) / 4 ≤ ‖(1 / 2 : ℂ) + I * γ‖ := by
  linarith [abs_le_norm_half_add γ, half_le_norm_half_add γ]

lemma norm_cexp_I_mul_mul (γ v : ℝ) : ‖cexp (I * γ * v)‖ = 1 := by
  rw [show I * (γ : ℂ) * v = ((γ * v : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ### The two zero-side terms -/

/-- `e^{iγv} K̂(γ)/(1/2 + iγ)`. -/
def zterm (δ v γ : ℝ) : ℂ := cexp (I * γ * v) * Khat δ γ / ((1 / 2 : ℂ) + I * γ)

/-- `R_v(γ)/(1/2 + iγ)`, `R_v(γ) = paperFT g_v (γ − i/2)`. -/
def rterm (δ v γ : ℝ) : ℂ := paperFT (gC δ v) ((γ : ℂ) - I / 2) / ((1 / 2 : ℂ) + I * γ)

/-- `Z(v) = Σ_ρ m_ρ e^{iγv} K̂(γ)/(1/2 + iγ)`. -/
def Zf (δ v : ℝ) : ℂ := ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * zterm δ v (ρ : ℂ).im

variable {δ v : ℝ}

lemma cv_mul_paperFT (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (γ : ℝ) :
    (cv v : ℂ) * paperFT (kv δ v) γ = zterm δ v γ + rterm δ v γ := by
  rw [zterm, rterm, ← add_div, eq_div_iff (half_add_ne_zero γ)]
  exact zero_side hδ hδ1 hv γ

lemma norm_zterm_le {CK : ℝ} (hCK : ∀ γ : ℝ, ‖Khat δ γ‖ * γ ^ 2 ≤ CK) {γ : ℝ} (hγ : γ ≠ 0) :
    ‖zterm δ v γ‖ ≤ CK / |γ| ^ 3 := by
  have hγ0 : 0 < |γ| := abs_pos.mpr hγ
  rw [zterm, norm_div, norm_mul, norm_cexp_I_mul_mul, one_mul,
    div_le_div_iff₀ (norm_half_add_pos γ) (by positivity)]
  have h1 := hCK γ
  have h2 := abs_le_norm_half_add γ
  have h3 : ‖Khat δ γ‖ * |γ| ^ 3 = ‖Khat δ γ‖ * γ ^ 2 * |γ| := by
    rw [pow_succ, sq_abs]; ring
  rw [h3]
  have h0 : 0 ≤ CK := (by positivity : 0 ≤ ‖Khat δ γ‖ * γ ^ 2).trans h1
  calc ‖Khat δ γ‖ * γ ^ 2 * |γ| ≤ CK * |γ| := mul_le_mul_of_nonneg_right h1 hγ0.le
    _ ≤ CK * ‖(1 / 2 : ℂ) + I * γ‖ := mul_le_mul_of_nonneg_left h2 h0

lemma norm_zterm_le_const (hδ : 0 < δ) (hδ1 : δ ≤ 1) (γ : ℝ) :
    ‖zterm δ v γ‖ ≤ 2 * Real.exp (1 / 2) := by
  rw [zterm, norm_div, norm_mul, norm_cexp_I_mul_mul, one_mul,
    div_le_iff₀ (norm_half_add_pos γ)]
  have := norm_Khat_le hδ hδ1 γ
  have := half_le_norm_half_add γ
  nlinarith [Real.exp_pos (1 / 2)]

lemma norm_rterm_le {Cσ c : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (γ : ℝ) :
    ‖rterm δ v γ‖ * ((1 + |γ|) * ‖(1 / 2 : ℂ) + I * γ‖) ≤ εv Cσ c v := by
  have h := norm_g_le hC hσC hc1 hc hδ hδ1 hv γ
  rw [rterm, norm_div]
  have hn := norm_half_add_pos γ
  calc ‖paperFT (gC δ v) ((γ : ℂ) - I / 2)‖ / ‖(1 / 2 : ℂ) + I * γ‖ *
        ((1 + |γ|) * ‖(1 / 2 : ℂ) + I * γ‖)
      = ‖paperFT (gC δ v) ((γ : ℂ) - I / 2)‖ * (1 + |γ|) := by
        rw [mul_comm (1 + |γ|), ← mul_assoc, div_mul_cancel₀ _ hn.ne']
    _ ≤ εv Cσ c v := h

lemma εv_nonneg {Cσ c : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hv : 2 ≤ v) : 0 ≤ εv Cσ c v :=
  (by positivity : (0 : ℝ) ≤ _).trans
    (norm_g_le (δ := 1) hC hσC hc1 hc one_pos le_rfl hv 0)

lemma norm_rterm_le_div {Cσ c : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) {γ : ℝ} (hγ : γ ≠ 0) :
    ‖rterm δ v γ‖ ≤ εv Cσ c v / γ ^ 2 := by
  have h := norm_rterm_le hC hσC hc1 hc hδ hδ1 hv γ
  have hγ0 : 0 < |γ| := abs_pos.mpr hγ
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  rw [← sq_abs]
  have h2 := abs_le_norm_half_add γ
  have := norm_nonneg (rterm δ v γ)
  calc ‖rterm δ v γ‖ * |γ| ^ 2 = ‖rterm δ v γ‖ * (|γ| * |γ|) := by ring
    _ ≤ ‖rterm δ v γ‖ * ((1 + |γ|) * ‖(1 / 2 : ℂ) + I * γ‖) := by
        gcongr
        linarith

/-! ### Summability over the zeros -/

lemma summable_m_div {s : ℝ} (hs : 1 < s) :
    Summable fun ρ : 𝒵 => (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ s :=
  LeanClassics.VonKoch.summable_carrier_rpow hs

lemma summable_m_div_sq : Summable fun ρ : 𝒵 => (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 :=
  (summable_m_div (s := 2) (by norm_num)).congr fun ρ => by
    rw [Real.rpow_two, sq_abs]

lemma summable_m_div_cube : Summable fun ρ : 𝒵 => (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ 3 :=
  (summable_m_div (s := 3) (by norm_num)).congr fun ρ => by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `Z₂ = Σ_ρ m_ρ/γ²`. -/
def Z₂ : ℝ := ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2

lemma Z₂_nonneg : 0 ≤ Z₂ := tsum_nonneg fun _ => by positivity

lemma summable_zterm (hδ : 0 < δ) (hδ1 : δ ≤ 1) (v : ℝ) :
    Summable fun ρ : 𝒵 => (zeroMult (ρ : ℂ) : ℂ) * zterm δ v (ρ : ℂ).im := by
  obtain ⟨CK, hCK⟩ := exists_Khat_bound hδ hδ1
  refine Summable.of_norm_bounded (summable_m_div_cube.mul_left CK) fun ρ => ?_
  rw [norm_mul, Complex.norm_natCast]
  have h := norm_zterm_le (v := v) hCK (LeanClassics.VonKoch.im_ne_zero ρ)
  calc (zeroMult (ρ : ℂ) : ℝ) * ‖zterm δ v (ρ : ℂ).im‖
      ≤ (zeroMult (ρ : ℂ) : ℝ) * (CK / |(ρ : ℂ).im| ^ 3) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = CK * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ 3) := by ring

lemma summable_norm_zterm (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Summable fun ρ : 𝒵 => (zeroMult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖ := by
  have := (summable_zterm hδ hδ1 0).norm
  refine this.congr fun ρ => ?_
  rw [norm_mul, Complex.norm_natCast]

lemma norm_zterm_eq (γ v : ℝ) : ‖zterm δ v γ‖ = ‖zterm δ 0 γ‖ := by
  simp only [zterm, norm_div, norm_mul, norm_cexp_I_mul_mul]

lemma summable_rterm (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    Summable fun ρ : 𝒵 => (zeroMult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im := by
  obtain ⟨Cσ, hC, -, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  refine Summable.of_norm_bounded (summable_m_div_sq.mul_left (εv Cσ c v)) fun ρ => ?_
  rw [norm_mul, Complex.norm_natCast]
  have h := norm_rterm_le_div hC hσC hc1 hc hδ hδ1 hv (LeanClassics.VonKoch.im_ne_zero ρ)
  calc (zeroMult (ρ : ℂ) : ℝ) * ‖rterm δ v (ρ : ℂ).im‖
      ≤ (zeroMult (ρ : ℂ) : ℝ) * (εv Cσ c v / (ρ : ℂ).im ^ 2) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = εv Cσ c v * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2) := by ring

lemma norm_tsum_rterm_le {Cσ c : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ‖∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im‖ ≤ εv Cσ c v * Z₂ := by
  have hb : ∀ ρ : 𝒵, ‖(zeroMult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im‖ ≤
      εv Cσ c v * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2) := fun ρ => by
    rw [norm_mul, Complex.norm_natCast]
    have h := norm_rterm_le_div hC hσC hc1 hc hδ hδ1 hv (LeanClassics.VonKoch.im_ne_zero ρ)
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖rterm δ v (ρ : ℂ).im‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (εv Cσ c v / (ρ : ℂ).im ^ 2) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
  have hs := summable_m_div_sq.mul_left (εv Cσ c v)
  have hns : Summable fun ρ : 𝒵 => ‖(zeroMult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [Z₂, ← tsum_mul_left]
  exact hns.tsum_le_tsum hb hs

/-! ### Unpacking the explicit formula -/

lemma paperFT_kv_neg_I_half (δ v : ℝ) :
    paperFT (kv δ v) (-I / 2) = ((∫ u, Real.exp u * φ δ v u : ℝ) : ℂ) := by
  rw [paperFT_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [kv]
  rw [show I * (-I / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) by push_cast; ring_nf; rw [I_sq]; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  rw [show Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) by rw [← Real.exp_add]; ring_nf]
  ring

lemma prime_term (hδ : 0 < δ) (n : ℕ) :
    ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (kv δ v (Real.log n) + kv δ v (-Real.log n)) =
      ((vonMangoldt n * φ δ v (Real.log n) : ℝ) : ℂ) := by
  have h0 : φ δ v (-Real.log n) = 0 :=
    φ_eq_zero hδ fun hm => by linarith [hm.1, Real.log_natCast_nonneg n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs : Real.exp (Real.log n / 2) = Real.sqrt n := by
      rw [Real.exp_half, Real.exp_log (by exact_mod_cast hn)]
    have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    simp only [kv, h0, mul_zero, Complex.ofReal_zero, add_zero, hs]
    rw [← Complex.ofReal_mul]; congr 1; field_simp

lemma prime_tsum (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑' n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (kv δ v (Real.log n) + kv δ v (-Real.log n)) =
      ((∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k) : ℝ) : ℂ) := by
  rw [tsum_congr (prime_term hδ), Complex.ofReal_sum]
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_Icc, not_and_or] at hn
  rcases hn with h | h
  · exact absurd (Nat.zero_le n) h
  · have hlt : Real.exp (v + 1) < n := Nat.lt_of_floor_lt (not_le.mp h)
    have : v + 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (v + 1)])]; exact hlt
    rw [φ_eq_zero hδ fun hm => by linarith [hm.2]]; simp

/-- The Γ-term `Γ_v = (1/2π) ∫ h_v(r) [Re ψ(1/4 + ir/2) − log π] dr`. -/
def Gv (δ v : ℝ) : ℂ := (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT (kv δ v) r * (EF.gammaBracket r : ℂ)

/-- The explicit formula multiplied by `c_v`, under RH. -/
lemma ef_eq (hRH : RiemannHypothesis) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    (cv v : ℂ) * (paperFT (kv δ v) (I / 2) + ((∫ u, Real.exp u * φ δ v u : ℝ) : ℂ)
      - ((∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k) : ℝ) : ℂ)
      + Gv δ v) =
    Zf δ v + ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im := by
  have hEF := (WeilEF.EF_lit_zeta zetaSeam (kv δ v) contDiff_kv (hasCompactSupport_kv hδ hδ1 hv)).2
  have e : ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kv δ v) (gammaOf ρ) =
      EF.literatureRHS (kv δ v) := hEF
  rw [EF.literatureRHS, prime_tsum hδ hδ1, paperFT_kv_neg_I_half] at e
  rw [Gv, ← e, ← tsum_mul_left, Zf, ← (summable_zterm hδ hδ1 v).tsum_add (summable_rterm hδ hδ1 hv)]
  refine tsum_congr fun ρ => ?_
  rw [LeanClassics.VonKoch.gammaOf_eq_of_rh hRH ρ, ← mul_add, ← cv_mul_paperFT hδ hδ1 hv]
  ring

/-- **The lower bound for `Re Z(v)`** in terms of the prime side and three error terms. -/
lemma re_Zf_ge (hRH : RiemannHypothesis) {Cσ c C₀ : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v)
    (hP : cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
      - ∫ u, Real.exp u * φ δ v u) ≤ C₀) :
    -C₀ - cv v * ‖paperFT (kv δ v) (I / 2)‖ - cv v * ‖Gv δ v‖ - εv Cσ c v * Z₂ ≤ (Zf δ v).re := by
  have e := ef_eq hRH hδ hδ1 hv
  set H := paperFT (kv δ v) (I / 2)
  set M := ∫ u, Real.exp u * φ δ v u
  set P := ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
  set R := ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im
  have hZ : Zf δ v = (cv v : ℂ) * (H + (M : ℂ) - (P : ℂ) + Gv δ v) - R := by rw [e]; ring
  have hR : R.re ≤ εv Cσ c v * Z₂ :=
    (Complex.re_le_norm R).trans (norm_tsum_rterm_le hC hσC hc1 hc hδ hδ1 hv)
  have hcv : 0 ≤ cv v := by unfold cv; have : 0 ≤ v := by linarith
                            positivity
  have hH : -‖H‖ ≤ H.re := by linarith [Complex.abs_re_le_norm H, neg_abs_le H.re]
  have hG : -‖Gv δ v‖ ≤ (Gv δ v).re := by
    linarith [Complex.abs_re_le_norm (Gv δ v), neg_abs_le (Gv δ v).re]
  rw [hZ, Complex.sub_re, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  have h1 := mul_le_mul_of_nonneg_left hH hcv
  have h2 := mul_le_mul_of_nonneg_left hG hcv
  nlinarith

/-! ### The error terms tend to `0` -/

lemma norm_paperFT_kv_I_half_le {Cσ : ℝ} (hσ : ∀ u, |σ u| ≤ Cσ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ‖paperFT (kv δ v) (I / 2)‖ ≤ Cσ * (v + 1) := by
  rw [paperFT_def]
  have hC0 : 0 ≤ Cσ := (abs_nonneg _).trans (hσ 0)
  have hint : Integrable ((Icc 0 (v + 1)).indicator (fun _ : ℝ => Cσ)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun u => ?_)).trans
    (le_of_eq ?_)
  · rw [norm_mul, show I * (I / 2) * (u : ℂ) = ((-(u / 2) : ℝ) : ℂ) by
      push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, Real.abs_exp]
    simp only [kv, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    by_cases hu : u ∈ Icc 0 (v + 1)
    · rw [indicator_of_mem hu]
      have h1 : |φ δ v u| ≤ Cσ := by
        rw [φ, abs_mul, abs_of_nonneg (q_nonneg u)]
        nlinarith [hσ u, q_le_one (δ := δ) (v := v) u, q_nonneg (δ := δ) (v := v) u, abs_nonneg (σ u)]
      calc Real.exp (u / 2) * |φ δ v u| * Real.exp (-(u / 2))
          = |φ δ v u| * (Real.exp (u / 2) * Real.exp (-(u / 2))) := by ring
        _ = |φ δ v u| := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cσ := h1
    · rw [indicator_of_notMem hu, φ_eq_zero hδ fun hm => hu ⟨by linarith [hm.1], by linarith [hm.2]⟩]
      simp
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul]
    ring

lemma tendsto_cv_mul (D : ℝ) : Tendsto (fun v : ℝ => cv v * (D * (v + 1))) atTop (𝓝 0) := by
  unfold cv
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.atTop_div_const
    (by norm_num : (0 : ℝ) < 2))
  have h' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_div_const
    (by norm_num : (0 : ℝ) < 2))
  have := (h.const_mul (4 * D)).add (h'.const_mul (2 * D))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun v => ?_
  simp only [Function.comp, id]; ring

/-- Riemann–Lebesgue in the paper's normalisation. -/
lemma tendsto_paperFT_atTop (f : ℝ → ℂ) : Tendsto (fun v : ℝ => paperFT f v) atTop (𝓝 0) := by
  have h2 : Tendsto (fun v : ℝ => -v / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const (by positivity)).mono_right atBot_le_cocompact
  exact ((Real.zero_at_infty_fourier f).comp h2).congr fun v => by
    simp only [Function.comp_apply]; exact (EF.paperFT_ofReal_eq_fourier f v).symm

/-- The constant of the `log(2 + |r|)/(1 + r²)` weight. -/
def L₁ : ℝ := 2 * Real.log (1 + 3) + 4

lemma log_div_le (r : ℝ) :
    Real.log (2 + |r|) / (1 + r ^ 2) ≤ L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by
  have h := LeanClassics.Cramer.weight_log_le (T := 1) le_rfl (abs_nonneg r)
  rw [sq_abs, one_pow] at h
  have hl : Real.log (2 + |r|) ≤ Real.log (|r| + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  calc Real.log (2 + |r|) / (1 + r ^ 2) ≤ Real.log (|r| + 3) / (1 + r ^ 2) := by gcongr
    _ = 1 / (1 + r ^ 2) * Real.log (|r| + 3) := by ring
    _ ≤ _ := h

/-- `f_RL(r) = K̂(r) G(r)/(1/2 + ir)`, whose Fourier transform carries the main part of `c_v Γ_v`. -/
def fRL (δ r : ℝ) : ℂ := Khat δ r * (EF.gammaBracket r : ℂ) / ((1 / 2 : ℂ) + I * r)

lemma continuous_Khat (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Continuous fun r : ℝ => Khat δ r :=
  Zeta23.Taper.continuous_paperFT_ofReal (contDiff_KC.continuous.integrable_of_hasCompactSupport
    (Zeta23.hasCompactSupport_of_support_subset_abs (K_support hδ hδ1)))

lemma continuous_half_add : Continuous fun r : ℝ => (1 / 2 : ℂ) + I * r := by fun_prop

lemma continuous_G : Continuous fun r : ℝ => (EF.gammaBracket r : ℂ) :=
  Complex.continuous_ofReal.comp LeanClassics.Selberg.continuous_gammaBracket

lemma continuous_fRL (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Continuous (fRL δ) :=
  ((continuous_Khat hδ hδ1).mul continuous_G).div continuous_half_add half_add_ne_zero

lemma norm_fRL_le {Cd : ℝ} (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|)) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {CK : ℝ} (hCK : ∀ γ : ℝ, ‖Khat δ γ‖ * γ ^ 2 ≤ CK) (r : ℝ) :
    ‖fRL δ r‖ ≤ 2 * Cd * (Real.exp (1 / 2) + CK) * L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by
  have hK1 := norm_Khat_le hδ hδ1 r
  have hK2 := hCK r
  have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
  have hKr : ‖Khat δ r‖ * (1 + r ^ 2) ≤ Real.exp (1 / 2) + CK := by linarith
  have hw := log_div_le r
  have hn := half_le_norm_half_add r
  rw [fRL, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (norm_half_add_pos r)]
  have hr2 : 0 < 1 + r ^ 2 := by positivity
  have hG' : ‖Khat δ r‖ * |EF.gammaBracket r| ≤ (Real.exp (1 / 2) + CK) * Cd *
      (Real.log (2 + |r|) / (1 + r ^ 2)) := by
    calc ‖Khat δ r‖ * |EF.gammaBracket r| ≤ ‖Khat δ r‖ * (Cd * Real.log (2 + |r|)) :=
          mul_le_mul_of_nonneg_left (hG r) (norm_nonneg _)
      _ = ‖Khat δ r‖ * (1 + r ^ 2) * Cd * (Real.log (2 + |r|) / (1 + r ^ 2)) := by
          field_simp
      _ ≤ (Real.exp (1 / 2) + CK) * Cd * (Real.log (2 + |r|) / (1 + r ^ 2)) := by
          gcongr
  have hCK0 : 0 ≤ CK := (by positivity : 0 ≤ ‖Khat δ r‖ * r ^ 2).trans hK2
  have hpow : 0 ≤ (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by positivity
  calc ‖Khat δ r‖ * |EF.gammaBracket r| ≤ (Real.exp (1 / 2) + CK) * Cd *
        (Real.log (2 + |r|) / (1 + r ^ 2)) := hG'
    _ ≤ (Real.exp (1 / 2) + CK) * Cd * (L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ))) := by gcongr
    _ ≤ 2 * Cd * (Real.exp (1 / 2) + CK) * L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) *
          ‖(1 / 2 : ℂ) + I * r‖ := by
        have hL : 0 ≤ L₁ := by unfold L₁; have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 3 by norm_num)
                               positivity
        have : 0 ≤ (Real.exp (1 / 2) + CK) * Cd * L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by
          positivity
        nlinarith

lemma integrable_fRL {Cd : ℝ} (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fRL δ) := by
  obtain ⟨CK, hCK⟩ := exists_Khat_bound hδ hδ1
  exact Integrable.mono' ((LeanClassics.Cramer.integrable_rpow_abs one_pos).const_mul _)
    (continuous_fRL hδ hδ1).aestronglyMeasurable
    (Eventually.of_forall fun r => norm_fRL_le hCd hG hδ hδ1 hCK r)

lemma integrable_kv (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) : Integrable (kv δ v) :=
  contDiff_kv.continuous.integrable_of_hasCompactSupport (hasCompactSupport_kv hδ hδ1 hv)

/-- `c_v |Γ_v| ≤ |paperFT f_RL (v)| + 16 C_d L₁ ε(v)`. -/
lemma cv_norm_Gv_le {Cσ c Cd : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hCd : 0 < Cd) (hG : ∀ r : ℝ, |EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    cv v * ‖Gv δ v‖ ≤ ‖paperFT (fRL δ) v‖ + 16 * Cd * L₁ * εv Cσ c v := by
  have hcv : 0 ≤ cv v := by unfold cv; have : 0 ≤ v := by linarith
                            positivity
  set F : ℝ → ℂ := fun r => (cv v : ℂ) * paperFT (kv δ v) r * (EF.gammaBracket r : ℂ) with hF
  set A : ℝ → ℂ := fun r => fRL δ r * cexp (I * v * r) with hA
  set B : ℝ → ℂ := fun r => rterm δ v r * (EF.gammaBracket r : ℂ) with hB
  have hFAB : ∀ r, F r = A r + B r := fun r => by
    simp only [hF, hA, hB, fRL]
    rw [cv_mul_paperFT hδ hδ1 hv, zterm]
    ring_nf
  have hFc : Continuous F :=
    (continuous_const.mul (Zeta23.Taper.continuous_paperFT_ofReal (integrable_kv hδ hδ1 hv))).mul continuous_G
  have hAi : Integrable A := by
    refine (integrable_fRL hCd hG hδ hδ1).mul_bdd (c := 1) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · exact Eventually.of_forall fun r => by
        rw [show I * (v : ℂ) * r = ((v * r : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hAc : Continuous A := (continuous_fRL hδ hδ1).mul (by fun_prop)
  have hBc : Continuous B := by
    have : B = fun r => F r - A r := funext fun r => by rw [hFAB r]; ring
    rw [this]; exact hFc.sub hAc
  have hε0 := εv_nonneg hC hσC hc1 hc hv
  have hBb : ∀ r, ‖B r‖ ≤ 4 * Cd * L₁ * εv Cσ c v * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := fun r => by
    have h1 := norm_rterm_le hC hσC hc1 hc hδ hδ1 hv r
    have h2 := one_add_abs_le_norm r
    have hw := log_div_le r
    have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
    simp only [hB, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    -- `‖rterm‖ ≤ 4 ε/(1 + |r|)² ≤ 4 ε/(1 + r²)`
    have hsq : 1 + r ^ 2 ≤ (1 + |r|) ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
    have hr : ‖rterm δ v r‖ * (1 + r ^ 2) ≤ 4 * εv Cσ c v := by
      have : ‖rterm δ v r‖ * ((1 + |r|) * ((1 + |r|) / 4)) ≤ εv Cσ c v :=
        le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
          (norm_nonneg _)) h1
      nlinarith [norm_nonneg (rterm δ v r)]
    have hpow : 0 ≤ (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by positivity
    calc ‖rterm δ v r‖ * |EF.gammaBracket r|
        ≤ ‖rterm δ v r‖ * (Cd * Real.log (2 + |r|)) :=
          mul_le_mul_of_nonneg_left (hG r) (norm_nonneg _)
      _ = ‖rterm δ v r‖ * (1 + r ^ 2) * Cd * (Real.log (2 + |r|) / (1 + r ^ 2)) := by
          field_simp
      _ ≤ 4 * εv Cσ c v * Cd * (L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ))) := by
          gcongr
      _ = _ := by ring
  have hBi : Integrable B :=
    Integrable.mono' ((LeanClassics.Cramer.integrable_rpow_abs one_pos).const_mul _)
      hBc.aestronglyMeasurable (Eventually.of_forall hBb)
  have hGv : (cv v : ℂ) * Gv δ v = (1 / (2 * π) : ℂ) * ∫ r, F r := by
    rw [Gv, mul_left_comm, ← EF.cintegral_const_mul]
    congr 2; ext r; simp only [hF]; ring
  have hint : ∫ r, F r = paperFT (fRL δ) v + ∫ r, B r := by
    rw [integral_congr_ae (Eventually.of_forall hFAB), integral_add hAi hBi, paperFT_def]
  have hBn : ‖∫ r, B r‖ ≤ 16 * Cd * L₁ * εv Cσ c v := by
    refine (norm_integral_le_of_norm_le
      ((LeanClassics.Cramer.integrable_rpow_abs one_pos).const_mul _) (Eventually.of_forall hBb)).trans
      (le_of_eq ?_)
    rw [integral_const_mul, LeanClassics.Cramer.integral_rpow_abs one_pos]; ring
  have hc2 : ‖(1 / (2 * π) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  calc cv v * ‖Gv δ v‖ = ‖(cv v : ℂ) * Gv δ v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcv]
    _ = ‖(1 / (2 * π) : ℂ)‖ * ‖paperFT (fRL δ) v + ∫ r, B r‖ := by rw [hGv, hint, norm_mul]
    _ ≤ 1 * (‖paperFT (fRL δ) v‖ + 16 * Cd * L₁ * εv Cσ c v) :=
        mul_le_mul hc2 ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ### The conclusion -/

/-- **Under RH, `π ≤ Li + a` eventually forces `Re Z(v) ≥ −B` for all large `v`**, with `B` independent
of `δ ∈ (0, 1]`. -/
theorem eventually_re_Zf_ge (hRH : RiemannHypothesis) {a : ℝ}
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + a) :
    ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, -B ≤ (Zf δ v).re := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := prime_side_le hπ
  obtain ⟨Cσ, hC, hσ, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := LeanClassics.VonKoch.gammaBracket_bound
  refine ⟨C₀ + 1, fun δ hδ hδ1 => ?_⟩
  have hU : Tendsto (fun v => cv v * (Cσ * (v + 1)) +
      (‖paperFT (fRL δ) v‖ + 16 * Cd * L₁ * εv Cσ c v) + εv Cσ c v * Z₂) atTop (𝓝 0) := by
    have h1 := tendsto_cv_mul Cσ
    have h2 := (tendsto_paperFT_atTop (fRL δ)).norm
    have h3 := tendsto_εv Cσ c
    have := (h1.add (h2.add (h3.const_mul (16 * Cd * L₁)))).add (h3.mul_const Z₂)
    simpa using this
  filter_upwards [eventually_ge_atTop V₀, hU.eventually (ge_mem_nhds zero_lt_one)] with v hv hUv
  have hv2 : 2 ≤ v := hV₀.trans hv
  have h := re_Zf_ge hRH hC hσC hc1 hc hδ hδ1 hv2 (hP δ v hδ hδ1 hv)
  have hH := mul_le_mul_of_nonneg_left (norm_paperFT_kv_I_half_le hσ hδ hδ1 hv2)
    (show 0 ≤ cv v by unfold cv; have : 0 ≤ v := by linarith
                      positivity)
  have hΓ := cv_norm_Gv_le hC hσC hc1 hc hCd hG hδ hδ1 hv2
  linarith

end LeanClassics.PiLiEF
