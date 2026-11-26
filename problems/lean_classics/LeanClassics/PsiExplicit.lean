/-
**An explicit ψ(x) bound with a named constant on every zero-free half-plane.** For `1/2 ≤ b ≤ 1` with
`ZeroFreeRight b` (no zero of ζ with `Re s > b`):

    ∀ x ≥ 16,  |ψ(x) − x| ≤ Cpsi · x^b (log x)²,   Cpsi = 4 + 168 (64·13 + 72·540000000) · 960².

This is `PsiSharpB.psi_sharp_explicit_b` with its `∃ Cψ` replaced by a defined numeral. That `∃` came from
three places, each now an explicit number:

* the ramp `c` (`VonKoch.exists_ramp_bound`, a compactness bound): `RampExplicit.ramp_bound_explicit`, `c = 960`;
* the Γ-term `Cd` (`VonKoch.gammaBracket_bound`, from zeta23's existential `digamma_growth_strip`):
  `gammaBracket_le`, `Cd = 13`, from the shift `ψ(s) = ψ(s+2) − 1/s − 1/(s+1)` and the vendored
  `ZeroFreeBridge.norm_digamma_sub_log_le` (‖ψ(w) − log w‖ ≤ 1/(Re w − 1) on Re w ≥ 2);
* the zero sum `K₀` (`VonKochSharp.carrier_le`, from zeta23's existential `zeta_local_zero_count`):
  `carrier_le_explicit`, `K₀ = 72 · 540000000`, from zeta23's `WeilEF.zeta_local_zero_count_explicit`
  (N(t, t+1] ≤ 540000000 log(|t| + 3)) and `Volchkov.LowZero.riemannZeta_ne_zero_low` (no zero with
  `t² ≤ 1/12`), which bounds the low window `∑_{0<γ≤1} m/γ²` by `12 N(0, 1]`.

The proofs of the Γ-term and the assembly are those of `VonKochSharp.gamma_term_bound'`,
`PsiSharpB.err_bound_b` and `PsiSharpB.psi_sharp_explicit_b`, copied with the existential inputs turned into
hypotheses (`PsiSharpB` itself is left unchanged because the qrh1 glue packages import it on an older Mathlib).

The constant is not meant to be good: `Cpsi ≈ 6.0 · 10^18`. It is the first named one.
-/
import LeanClassics.PsiSharpB
import LeanClassics.RampExplicit
import LeanClassics.ArdaDigamma
import LeanClassics.VolLowZero
import Zeta23.WeilEF.Effective

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch LeanClassics.VonKochSharp LeanClassics.SBMGen LeanClassics.Abscissa
open LeanClassics.PsiSharpB

noncomputable section

namespace LeanClassics.PsiExplicit

local notation "sT" => Real.smoothTransition

/-! ### The Γ-term: `|Re ψ(1/4 + ir/2) − log π| ≤ 13 log(2 + |r|)` -/

/-- The explicit digamma constant. -/
def Cd : ℝ := 13

lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma gammaBracket_le (r : ℝ) : |Zeta23.EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|) := by
  set s : ℂ := 1 / 4 + I * r / 2 with hs
  have hsre : s.re = 1 / 4 := by simp [hs]
  have hsim : s.im = r / 2 := by simp [hs]
  have hs0 : 0 < s.re := by rw [hsre]; norm_num
  have hshift := ZeroFreeBridge.digamma_eq_shift_sub hs0 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, add_zero, zero_add,
    Nat.cast_one, Nat.cast_ofNat] at hshift
  set w : ℂ := s + 2 with hw
  have hwre : w.re = 9 / 4 := by simp [hw, hsre]; norm_num
  have hwim : w.im = r / 2 := by simp [hw, hsim]
  have hstir := ZeroFreeBridge.norm_digamma_sub_log_le (s := w) (by rw [hwre]; norm_num)
  rw [hwre] at hstir
  -- ‖w‖ bounds
  set L := Real.log (2 + |r|) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg r])
  have hLh : (1 / 2 : ℝ) ≤ L := log_two_ge_half.trans hL2
  have hL7 : (0.69 : ℝ) ≤ L := by have := Real.log_two_gt_d9; linarith
  have hwge : 1 ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w; rw [hwre] at this; rw [abs_of_pos (by norm_num)] at this
    linarith
  have hwle : ‖w‖ ≤ (2 + |r|) ^ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [hwre, hwim, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4), abs_div, abs_two] at h
    nlinarith [abs_nonneg r]
  have hlogw0 : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hwge
  have hlogw : Real.log ‖w‖ ≤ 2 * L := by
    have := Real.log_le_log (by linarith) hwle
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogre : (Complex.log w).re = Real.log ‖w‖ := Complex.log_re w
  -- ψ(w) real part
  have hψw : |(Complex.digamma w).re| ≤ 2 * L + 4 / 5 := by
    have h1 : |(Complex.digamma w - Complex.log w).re| ≤ 4 / 5 :=
      (Complex.abs_re_le_norm _).trans (hstir.trans (by norm_num))
    rw [Complex.sub_re, hlogre] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  -- the two reciprocals
  have hsn : 1 / 4 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s; rw [hsre, abs_of_pos (by norm_num)] at this; exact this
  have hs1n : 5 / 4 ≤ ‖s + 1‖ := by
    have := Complex.abs_re_le_norm (s + 1)
    rw [Complex.add_re, hsre, Complex.one_re, abs_of_pos (by norm_num)] at this
    linarith
  have hinv1 : |(s⁻¹).re| ≤ 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_inv]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv2 : |((s + 1)⁻¹).re| ≤ 4 / 5 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_inv]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hψs : |(Complex.digamma s).re| ≤ 2 * L + 4 / 5 + 4 + 4 / 5 := by
    rw [hshift, Complex.sub_re, Complex.add_re]
    rw [abs_le] at hψw hinv1 hinv2 ⊢
    constructor <;> linarith [hψw.1, hψw.2, hinv1.1, hinv1.2, hinv2.1, hinv2.2]
  -- log π
  have hpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi : Real.log Real.pi ≤ 2 * L := by
    have h4 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
    have h4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  unfold Zeta23.EF.gammaBracket
  rw [← hs]
  rw [abs_le] at hψs ⊢
  unfold Cd
  constructor <;> linarith [hψs.1, hψs.2]

/-- The explicit Γ-term constant `Kg = 64 Cd = 832`. -/
def Kg : ℝ := 64 * Cd

lemma gamma_term_bound_explicit : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a η : ℝ, 0 < η →
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
      Kg / θ ^ 2 * ((∫ u, ‖k a η u‖) + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) := by
  have hCd : (0 : ℝ) < Cd := by norm_num [Cd]
  have hG := gammaBracket_le
  intro θ hθ0 hθ1 a η hη
  set δ := θ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have hint : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(1 + δ))) :=
    integrable_one_add_norm (by simp; linarith)
  have hI : ∫ r : ℝ, (1 + ‖r‖) ^ (-(1 + δ)) = 2 / δ := integral_one_add_abs_rpow hδ0
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hpt : ∀ r : ℝ, ‖Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
      (4 * Cd * (2 / δ) * (A + B)) * (1 + ‖r‖) ^ (-(1 + δ)) := fun r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := norm_h_le_decay (a := a) hη hθ0.le hθ1 r
    have h2 := (hG r).trans (mul_le_mul_of_nonneg_left (log_le_rpow_one_add hδ0 hδ1 r) hCd.le)
    have hp : 0 < 1 + |r| := by positivity
    have e : (1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ) = (1 + |r|) ^ (-(1 + δ)) := by
      rw [← Real.rpow_sub hp]; congr 1; rw [hδ]; ring
    calc ‖Zeta23.paperFT (k a η) r‖ * |Zeta23.EF.gammaBracket r|
        ≤ (4 * (A + B) / (1 + |r|) ^ (1 + θ)) * (Cd * (2 / δ * (1 + |r|) ^ δ)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * Cd * (2 / δ) * (A + B)) * ((1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ)) := by ring
      _ = _ := by rw [e]
  have hnorm := norm_integral_le_of_norm_le (hint.const_mul (4 * Cd * (2 / δ) * (A + B)))
    (Eventually.of_forall hpt)
  rw [integral_const_mul, hI] at hnorm
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  rw [norm_mul]
  have e : 4 * Cd * (2 / δ) * (A + B) * (2 / δ) = 64 * Cd / θ ^ 2 * (A + B) := by
    rw [hδ]; field_simp; ring
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ *
        ‖∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖
      ≤ 1 * (4 * Cd * (2 / δ) * (A + B) * (2 / δ)) :=
        mul_le_mul hc hnorm (norm_nonneg _) zero_le_one
    _ = Kg / θ ^ 2 * (A + B) := by rw [one_mul, e]; rfl


/-! ### The zero sum: `∑_ρ m_ρ/|γ|^{1+θ} ≤ 72 A₀/θ²`, `A₀ = 540000000` -/

section carrier

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LeanClassics.Lagarias (ξ)

local notation "C" => zetaZeroConfig.carrier

/-- zeta23's explicit local-count constant. -/
def A₀ : ℝ := 540000000

/-- The explicit zero-sum constant `K₀ = 72 A₀`. -/
def K₀e : ℝ := 72 * A₀

lemma low_im {ρ : ℂ} (h : ρ ∈ Zeta23.zerosIn 0 1) : 1 / 12 < ρ.im ^ 2 := by
  obtain ⟨⟨hz, h0, h1⟩, -, -⟩ := h
  by_contra hle
  push Not at hle
  rcases le_or_gt (1 / 2) ρ.re with hre | hre
  · exact LeanClassics.Volchkov.LowZero.riemannZeta_ne_zero_low hre h1 hle hz
  · have hnt : Zeta23.IsNontrivialZero ρ := ⟨hz, h0, h1⟩
    have h1' : Zeta23.IsNontrivialZero (1 - ρ) := by
      have e : ξ (1 - ρ) = ξ ρ := Zeta23.XiPrime.xi_one_sub _
      exact (Abscissa.xi_eq_zero_iff _).1 (e.trans ((Abscissa.xi_eq_zero_iff _).2 hnt))
    obtain ⟨hz', -, h1''⟩ := h1'
    have hre' : 1 / 2 ≤ (1 - ρ).re := by simp; linarith
    have him : (1 - ρ).im ^ 2 ≤ 1 / 12 := by simp; nlinarith
    exact LeanClassics.Volchkov.LowZero.riemannZeta_ne_zero_low hre' h1'' him hz'

lemma W_low_le :
    LeanClassics.RvM.W (LeanClassics.RvM.wa 2) 0 1 ≤ 12 * (Zeta23.Ncount 0 1 : ℝ) := by
  rw [LeanClassics.RvM.Ncount_eq_sum, Finset.mul_sum, LeanClassics.RvM.W]
  apply Finset.sum_le_sum
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  have hlow := low_im hρ
  unfold LeanClassics.RvM.wa
  have hm : (0 : ℝ) ≤ (zeroMult ρ : ℝ) := Nat.cast_nonneg _
  have hpos : 0 < ρ.im := lt_of_le_of_lt le_rfl hρ.2.1
  rw [div_le_iff₀ (by positivity)]
  have e : ρ.im ^ (2 : ℝ) = ρ.im ^ 2 := by norm_cast
  rw [e]
  nlinarith

lemma W_low_le_A₀ : LeanClassics.RvM.W (LeanClassics.RvM.wa 2) 0 1 ≤ 24 * A₀ := by
  have h := Zeta23.WeilEF.zeta_local_zero_count_explicit 0
  simp only [abs_zero, zero_add] at h
  have hl3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have := W_low_le
  unfold A₀
  nlinarith

lemma carrier_le_explicit {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ) ≤ K₀e / θ ^ 2 := by
  have hA : ∀ t : ℝ, (Zeta23.Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) :=
    Zeta23.WeilEF.zeta_local_zero_count_explicit
  have hA0 : (0 : ℝ) ≤ A₀ := by norm_num [A₀]
  have h1 := tsum_carrier_le (s := 1 + θ) (by linarith)
  have h2 := tsum_upper_le hA0 hA hθ0 hθ1
  have hW := W_low_le_A₀
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ21 : θ ^ 2 ≤ 1 := by nlinarith
  have h3 : 24 * A₀ ≤ 24 * A₀ / θ ^ 2 := by
    rw [le_div_iff₀ hθ2]; nlinarith
  have e : K₀e / θ ^ 2 = 2 * (24 * A₀ / θ ^ 2 + 12 * A₀ / θ ^ 2) := by unfold K₀e; ring
  rw [e]
  linarith

end carrier

/-! ### The error bound and the assembly, with the three inputs as hypotheses -/

section assembly

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LeanClassics.Lagarias (ξ)

local notation "C" => zetaZeroConfig.carrier

variable {b : ℝ}

lemma err_bound_b_of (hb : ZeroFreeRight b) {Kg K₀ : ℝ} (hKg : 0 ≤ Kg)
    (hΓ : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a η : ℝ, 0 < η →
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
        Kg / θ ^ 2 * ((∫ u, ‖k a η u‖) + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
          * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ))
    (hK₀ : 0 ≤ K₀) (hS : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ) ≤ K₀ / θ ^ 2) :
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a η : ℝ, 0 < η → 0 ≤ a →
      |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ (a + η) + (Kg + K₀) / θ ^ 2 *
        (Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖k a η u‖)
          + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ)) := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  intro θ hθ0 hθ1 a η hη ha
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  set W := Real.exp ((b - 1 / 2) * (a + η)) with hWd
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hW1 : 1 ≤ W := Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
  have hid := ef_identity (a := a) hη
  rw [paperFT_neg_I_half] at hid
  have hw := norm_paperFT_I_half (a := a) hη ha
  have hZ := zero_sum_bound_b hb hθ0 hθ1 hη ha
  have hSθ := hS θ hθ0 hθ1
  have hG := hΓ θ hθ0 hθ1 a η hη
  have hdiff : ((primeSum a η - ∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ)
      = Zeta23.paperFT (k a η) (I / 2)
        + ((1 / (2 * Real.pi) : ℂ) *
          ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
        - ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ) := by
    rw [Complex.ofReal_sub, hid]
    generalize (∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)) = G
    generalize (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)) = Z
    ring
  have hn : |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)|
      = ‖((primeSum a η - ∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hdiff]
  have h1 := norm_sub_le (Zeta23.paperFT (k a η) (I / 2)
        + ((1 / (2 * Real.pi) : ℂ) *
          ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)))
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ))
  have h2 := norm_add_le (Zeta23.paperFT (k a η) (I / 2))
      ((1 / (2 * Real.pi) : ℂ) *
        ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hAB : 0 ≤ A + B := by linarith
  have hBS : W * B * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ) ≤ K₀ / θ ^ 2 * (W * (A + B)) := by
    calc _ ≤ W * B * (K₀ / θ ^ 2) := mul_le_mul_of_nonneg_left hSθ (by positivity)
      _ ≤ K₀ / θ ^ 2 * (W * (A + B)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
            (by positivity)
  have hGW : Kg / θ ^ 2 * (A + B) ≤ Kg / θ ^ 2 * (W * (A + B)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hAB hW1) (by positivity)
  have e : (Kg + K₀) / θ ^ 2 * (W * (A + B))
      = Kg / θ ^ 2 * (W * (A + B)) + K₀ / θ ^ 2 * (W * (A + B)) := by ring
  rw [e]
  linarith


set_option maxHeartbeats 1000000 in
/-- `PsiSharpB.psi_sharp_explicit_b` with its three existential inputs as hypotheses (verbatim proof). -/
lemma psi_bound_of (hb : ZeroFreeRight b) (hb1 : b ≤ 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) {D : ℝ} (hD : 0 ≤ D)
    (herr : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a η : ℝ, 0 < η → 0 ≤ a →
      |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ (a + η) + D / θ ^ 2 *
        (Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖k a η u‖)
          + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ))) :
    ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ (4 + 168 * D * c ^ 2) * (x ^ b * Real.log x ^ 2) := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  set K := 168 * D * c ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  intro x hx
  show |Chebyshev.psi x - x| ≤ (4 + K) * (x ^ b * Real.log x ^ 2)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set s := x ^ ((1 : ℝ) / 2) with hs
  set η := x ^ (-(1 : ℝ) / 2) with hηd
  set ℓ := Real.log x with hℓ
  set t := x ^ (b - 1 / 2) with ht
  have hst : s * t = x ^ b := by rw [hs, ht, ← Real.rpow_add hx0]; congr 1; ring
  rw [← hst]
  have hss : s * s = x := by rw [hs, ← Real.rpow_add hx0]; norm_num
  have hsη : s * η = 1 := by rw [hs, hηd, ← Real.rpow_add hx0]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow hx1 (by norm_num)
  have ht1 : 1 ≤ t := Real.one_le_rpow hx1 (by linarith)
  have hη0 : 0 < η := Real.rpow_pos_of_pos hx0 _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hℓ32 := three_halves_le_log hx
  rw [← hℓ] at hℓ32
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓpos : 0 < ℓ := by linarith
  set θ := 1 / ℓ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hℓpos]; linarith
  have hDθ : D / θ ^ 2 = D * ℓ ^ 2 := by rw [hθ]; field_simp
  have hηθ : η ^ (-θ) ≤ 2 := by
    have e : η ^ (-θ) = Real.exp (1 / 2) := by
      rw [hηd, ← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0, ← hℓ, hθ]
      congr 1; field_simp
    rw [e]; exact exp_half_le_two
  have hsexp : Real.exp (ℓ / 2) = s := by rw [hs, Real.rpow_def_of_pos hx0]; congr 1; ring
  have htexp : Real.exp ((b - 1 / 2) * ℓ) = t := by
    rw [ht, Real.rpow_def_of_pos hx0, ← hℓ]; congr 1; ring
  have hxη : x * η = s := by rw [← hss]; linear_combination s * hsη
  have hE := exp_half_le_two
  have hℓ2 : 0 ≤ ℓ ^ 2 := by positivity
  have hWup : Real.exp ((b - 1 / 2) * (ℓ + η)) ≤ 2 * t := by
    rw [mul_add, Real.exp_add, htexp]
    have : Real.exp ((b - 1 / 2) * η) ≤ 2 :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans hE
    nlinarith [Real.exp_pos ((b - 1 / 2) * η)]
  have hWlo : Real.exp ((b - 1 / 2) * (ℓ - η + η)) = t := by rw [sub_add_cancel, htexp]
  -- upper bound
  have hup : Chebyshev.psi x - x ≤ 2 * s + ℓ + 1 + K * (s * t) * ℓ ^ 2 := by
    have h1 := psi_le_primeSum hη0 hx1
    rw [← hℓ] at h1
    have h2 := (abs_le.mp (herr θ hθ0 hθ1 ℓ η hη0 hℓ0)).2
    have h3 := main_upper hη0 hℓ0
    have hA := I0_le (a := ℓ) hη0 hℓ0
    have hB := B_le hθ0 hθ1 hc1 hc hη0 hη1 hℓ0
    have hM : M ℓ η ≤ 2 * s := by
      rw [M, show (ℓ + η) / 2 = ℓ / 2 + η / 2 by ring, Real.exp_add, hsexp]
      have : Real.exp (η / 2) ≤ 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans hE
      nlinarith [Real.exp_pos (η / 2)]
    have hM0 : 0 ≤ M ℓ η := (Real.exp_pos _).le
    have hB' : (∫ u, ‖deriv (k ℓ η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k ℓ η)) u‖) ^ θ
        ≤ 40 * c ^ 2 * M ℓ η := by
      have : 20 * c ^ 2 * M ℓ η * η ^ (-θ) ≤ 20 * c ^ 2 * M ℓ η * 2 :=
        mul_le_mul_of_nonneg_left hηθ (by positivity)
      linarith
    have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc1
    have hAB : (∫ u, ‖k ℓ η u‖) + (∫ u, ‖deriv (k ℓ η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k ℓ η)) u‖) ^ θ ≤ 84 * c ^ 2 * s := by
      have h5 : 1 * M ℓ η ≤ c ^ 2 * M ℓ η := mul_le_mul_of_nonneg_right hc2 hM0
      have h4 : c ^ 2 * M ℓ η ≤ c ^ 2 * (2 * s) := mul_le_mul_of_nonneg_left hM (by positivity)
      have e1 : 40 * c ^ 2 * M ℓ η = 40 * (c ^ 2 * M ℓ η) := by ring
      have e2 : 84 * c ^ 2 * s = 42 * (c ^ 2 * (2 * s)) := by ring
      linarith
    have hAB0 : 0 ≤ (∫ u, ‖k ℓ η u‖) + (∫ u, ‖deriv (k ℓ η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k ℓ η)) u‖) ^ θ :=
      add_nonneg (integral_nonneg fun _ => norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
          (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _))
    have hWAB := mul_le_mul hWup hAB hAB0 (by positivity)
    have hDAB := mul_le_mul_of_nonneg_left hWAB (by positivity : 0 ≤ D * ℓ ^ 2)
    rw [hDθ] at h2
    have hexp : Real.exp (ℓ + η) ≤ x + 2 * s := by
      rw [Real.exp_add, hℓ, Real.exp_log hx0]
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη0]; exact hη1)
      rw [abs_of_pos hη0] at this
      have h := mul_le_mul_of_nonneg_left (abs_le.mp this).2 hx0.le
      linarith
    have e : D * ℓ ^ 2 * (2 * t * (84 * c ^ 2 * s)) = K * (s * t) * ℓ ^ 2 := by rw [hK]; ring
    linarith
  -- lower bound
  have hlo : x - Chebyshev.psi x ≤ s + 2 + ℓ + K * (s * t) * ℓ ^ 2 := by
    have ha0 : 0 ≤ ℓ - η := by linarith
    have h1 := primeSum_le_psi hη0 hx1
    have h2 := (abs_le.mp (herr θ hθ0 hθ1 (ℓ - η) η hη0 ha0)).1
    have h3 := main_lower hη0 (by linarith : 1 / 2 ≤ ℓ - η)
    have hA := I0_le (a := ℓ - η) hη0 ha0
    have hB := B_le hθ0 hθ1 hc1 hc hη0 hη1 ha0
    have hM : M (ℓ - η) η = s := by rw [M, sub_add_cancel, hsexp]
    rw [hM] at hA hB
    have hB' : (∫ u, ‖deriv (k (ℓ - η) η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k (ℓ - η) η)) u‖) ^ θ ≤ 40 * c ^ 2 * s := by
      have : 20 * c ^ 2 * s * η ^ (-θ) ≤ 20 * c ^ 2 * s * 2 :=
        mul_le_mul_of_nonneg_left hηθ (by positivity)
      linarith
    have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc1
    have hAB : (∫ u, ‖k (ℓ - η) η u‖) + (∫ u, ‖deriv (k (ℓ - η) η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k (ℓ - η) η)) u‖) ^ θ ≤ 84 * c ^ 2 * s := by
      have h5 : 1 * s ≤ c ^ 2 * s := mul_le_mul_of_nonneg_right hc2 (by linarith)
      have e1 : 40 * c ^ 2 * s = 40 * (c ^ 2 * s) := by ring
      have e2 : 84 * c ^ 2 * s = 84 * (c ^ 2 * s) := by ring
      linarith
    have hWAB := mul_le_mul_of_nonneg_left hAB (by linarith : 0 ≤ t)
    have hDAB := mul_le_mul_of_nonneg_left hWAB (by positivity : 0 ≤ D * ℓ ^ 2)
    rw [hDθ, hWlo, sub_add_cancel] at h2
    have hexp : x - s ≤ Real.exp (ℓ - η) := by
      rw [Real.exp_sub, hℓ, Real.exp_log hx0, le_div_iff₀ (Real.exp_pos _)]
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
      have e : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
      rw [e] at h
      have hxs : x - s = x * (1 - η) := by rw [← hxη]; ring
      rw [hxs]
      have h' := mul_le_mul_of_nonneg_left h hx0.le
      linarith
    have e : D * ℓ ^ 2 * (t * (84 * c ^ 2 * s)) ≤ K * (s * t) * ℓ ^ 2 := by
      rw [hK]; nlinarith [mul_nonneg (mul_nonneg hD hℓ2) (mul_nonneg (by linarith : 0 ≤ t)
        (mul_nonneg (by positivity : 0 ≤ c ^ 2) (by linarith : 0 ≤ s)))]
    linarith
  -- combine
  set u := s * t with hu
  have hsu : s ≤ u := le_mul_of_one_le_right (by linarith) ht1
  have hu1 : 1 ≤ u := hs1.trans hsu
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hl2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
  have hsl : s ≤ u * ℓ ^ 2 := hsu.trans (le_mul_of_one_le_right (by linarith) hl2)
  have hll : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hℓ1 two_ne_zero
  have hl2s : ℓ ^ 2 ≤ u * ℓ ^ 2 := le_mul_of_one_le_left (by positivity) hu1
  have hl : ℓ ≤ u * ℓ ^ 2 := hll.trans hl2s
  have h1 : 1 ≤ u * ℓ ^ 2 := hl2.trans hl2s
  have e : (4 + K) * (u * ℓ ^ 2) = 4 * (u * ℓ ^ 2) + K * u * ℓ ^ 2 := by ring
  rw [abs_le, e]
  constructor <;> linarith


end assembly

/-! ### The named constant -/

/-- **The named ψ constant**: `Cpsi = 4 + 168 (Kg + K₀) c²` with `Kg = 832`, `K₀ = 72·540000000`, `c = 960`. -/
def Cpsi : ℝ := 4 + 168 * (Kg + K₀e) * RampExplicit.rampC ^ 2

lemma Cpsi_eq : Cpsi = 6019743872817561604 := by
  norm_num [Cpsi, Kg, Cd, K₀e, A₀, RampExplicit.rampC]

variable {b : ℝ}

/-- **Explicit ψ bound on every zero-free half-plane, with a named constant.** If ζ has no zero with
`Re s > b`, `b ≤ 1`, then `|ψ(x) − x| ≤ Cpsi · x^b (log x)²` for every `x ≥ 16`. -/
theorem psi_explicit (hb : ZeroFreeRight b) (hb1 : b ≤ 1) :
    ∀ x : ℝ, 16 ≤ x → |Chebyshev.psi x - x| ≤ Cpsi * (x ^ b * Real.log x ^ 2) := by
  have hKg : (0 : ℝ) ≤ Kg := by norm_num [Kg, Cd]
  have hK₀ : (0 : ℝ) ≤ K₀e := by norm_num [K₀e, A₀]
  have herr := err_bound_b_of hb hKg gamma_term_bound_explicit hK₀
    (fun θ h0 h1 => carrier_le_explicit h0 h1)
  have h := psi_bound_of hb hb1 RampExplicit.ramp_bound_explicit.1 RampExplicit.ramp_bound_explicit.2
    (by positivity) herr
  intro x hx
  have := h x hx
  have e : Cpsi = 4 + 168 * (Kg + K₀e) * RampExplicit.rampC ^ 2 := rfl
  rw [e]; exact this

/-- At Liu's exponent `bLiu = 0.874957019420098947`, conditional on `QuasiRH.LiuHalfPlane` (Liu,
arXiv:2610.12234, not yet refereed; its ζ statement is formally verified in Lean). -/
theorem psi_explicit_liu (H : QuasiRH.LiuHalfPlane) :
    ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ Cpsi * (x ^ QuasiRH.bLiu * Real.log x ^ 2) :=
  psi_explicit (QuasiRH.zeroFreeRight_of_liu H) (by norm_num [QuasiRH.bLiu])

/-- At `7/8`, conditional on `QuasiRH.OAIQuasiRH`. -/
theorem psi_explicit_oai (H : QuasiRH.OAIQuasiRH) :
    ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ Cpsi * (x ^ (7 / 8 : ℝ) * Real.log x ^ 2) :=
  psi_explicit (QuasiRH.zeroFreeRight_of_oai H) (by norm_num)

/-- Regression check at `b = 1/2`: under RH, `|ψ(x) − x| ≤ Cpsi · √x (log x)²` for `x ≥ 16`. -/
theorem psi_explicit_rh (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ Cpsi * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) :=
  psi_explicit (riemannHypothesis_iff_zeroFreeRight_half.1 hRH) (by norm_num)

end LeanClassics.PsiExplicit
