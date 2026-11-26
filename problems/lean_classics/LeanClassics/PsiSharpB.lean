/-
**Sharp ψ on every line: Θ ≤ b ⇒ ψ(x) = x + O(x^b log² x).** The ε-free form of row 18 of
`UnifyMaster.master_tfae_full` (classically Ingham, *The Distribution of Prime Numbers*, Thm 30, shape
ψ(x) − x = O(x^Θ log² x); the theorem number is recalled, not re-read). At b = 1/2 this is
`VonKochSharp.psi_sub_isBigO_of_riemannHypothesis`; with `QuasiRH.OAIQuasiRH` it gives
ψ(x) = x + O(x^{7/8} log² x) (`psi_sharp_of_oai`).

Proof. `VonKochSharp`'s argument verbatim except at one place, the zero sum. Off the critical line
γ = (ρ − 1/2)/i is not real: |Im γ| = |Re ρ − 1/2| ≤ b − 1/2, because Re ρ ≤ b and, by ξ(1 − s) = ξ(s),
Re ρ ≥ 1 − b. zeta23's decay bounds `norm_paperFT_mul_le` / `norm_paperFT_mul_sq_le` carry the factor
e^{|Im z| Λ} for a test function supported in |u| ≤ Λ = a + η, so every zero term gets the extra factor
W = e^{(b − 1/2)(a + η)} ≤ 2 x^{b − 1/2} (a = log x, η = x^{−1/2}), and ‖γ‖ ≥ |Re γ| = |Im ρ| keeps
∑ m_ρ/|Im ρ|^{1+θ} ≤ K₀/θ². The prime side, the main term and the Γ-integral are unchanged.
-/
import LeanClassics.VonKochSharp
import LeanClassics.QuasiRH

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch LeanClassics.VonKochSharp LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.PsiSharpB

/-! ### Decay of h off the real line -/

section decay

variable {a η : ℝ} (hη : 0 < η)
include hη

lemma norm_h_mul_le_c (z : ℂ) :
    ‖Zeta23.paperFT (k a η) z‖ * ‖z‖ ≤ Real.exp (|z.im| * (a + η)) * ∫ u, ‖deriv (k a η) u‖ :=
  Zeta23.Taper.norm_paperFT_mul_le ((contDiff_k (a := a) (η := η)).of_le (by norm_num)) (k_supp hη) z

lemma norm_h_mul_sq_le_c (z : ℂ) :
    ‖Zeta23.paperFT (k a η) z‖ * ‖z‖ ^ 2
      ≤ Real.exp (|z.im| * (a + η)) * ∫ u, ‖deriv (deriv (k a η)) u‖ :=
  Zeta23.norm_paperFT_mul_sq_le (contDiff_k (a := a) (η := η)) (k_supp hη) z

/-- Interpolated decay with the factor `W = e^{|Im z| (a + η)}`, for any `0 < r ≤ ‖z‖`. -/
lemma norm_h_le_interp_c {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hrz : r ≤ ‖z‖) :
    ‖Zeta23.paperFT (k a η) z‖ ≤ Real.exp (|z.im| * (a + η)) * ((∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
      * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) / r ^ (1 + θ) := by
  set W := Real.exp (|z.im| * (a + η))
  set I1 := ∫ u, ‖deriv (k a η) u‖
  set I2 := ∫ u, ‖deriv (deriv (k a η)) u‖
  have hW : 0 < W := Real.exp_pos _
  have hI1 : 0 ≤ I1 := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => norm_nonneg _
  have h0 := norm_nonneg (Zeta23.paperFT (k a η) z)
  have h1 : ‖Zeta23.paperFT (k a η) z‖ * r ≤ W * I1 :=
    (mul_le_mul_of_nonneg_left hrz h0).trans (norm_h_mul_le_c hη z)
  have h2 : ‖Zeta23.paperFT (k a η) z‖ * r ^ 2 ≤ W * I2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrz 2) h0).trans (norm_h_mul_sq_le_c hη z)
  have h := interp h0 hr hθ0 hθ1 h1 h2
  have e : (W * I1) ^ (1 - θ) * (W * I2) ^ θ = W * (I1 ^ (1 - θ) * I2 ^ θ) := by
    rw [Real.mul_rpow hW.le hI1, Real.mul_rpow hW.le hI2, mul_mul_mul_comm, ← Real.rpow_add hW]
    norm_num
  rwa [e] at h

end decay

/-! ### The zero sum on Re s ≤ b -/

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LeanClassics.Lagarias (ξ)

local notation "C" => zetaZeroConfig.carrier

variable {b : ℝ}

lemma one_sub_re_le (hb : ZeroFreeRight b) (ρ : C) : 1 - b ≤ (ρ : ℂ).re := by
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
  have h1 : IsNontrivialZero (1 - (ρ : ℂ)) := by
    have e : ξ (1 - (ρ : ℂ)) = ξ (ρ : ℂ) := Zeta23.XiPrime.xi_one_sub _
    exact (Abscissa.xi_eq_zero_iff _).1 (e.trans ((Abscissa.xi_eq_zero_iff _).2 hρ))
  have := nontrivial_re_le hb h1
  simp at this
  linarith

lemma abs_im_gammaOf_le (hb : ZeroFreeRight b) (ρ : C) :
    |(gammaOf (ρ : ℂ)).im| ≤ b - 1 / 2 := by
  have hup := nontrivial_re_le hb (ρ.2 : IsNontrivialZero (ρ : ℂ))
  have hlo := one_sub_re_le hb ρ
  have e : (gammaOf (ρ : ℂ)).im = 1 / 2 - (ρ : ℂ).re := by
    unfold gammaOf; rw [Complex.div_I]; simp
  rw [e, abs_le]
  constructor <;> linarith

lemma abs_im_le_norm_gammaOf (ρ : C) : |(ρ : ℂ).im| ≤ ‖gammaOf (ρ : ℂ)‖ := by
  have e : (gammaOf (ρ : ℂ)).re = (ρ : ℂ).im := by
    unfold gammaOf; rw [Complex.div_I]; simp
  rw [← e]
  exact Complex.abs_re_le_norm _

lemma zero_sum_bound_b (hb : ZeroFreeRight b) {θ : ℝ} {a η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : 0 < η) (ha : 0 ≤ a) :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ)
        * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ) := by
  set B := Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
    * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ)
  have hsum := (summable_carrier_rpow (by linarith : (1 : ℝ) < 1 + θ)).mul_left B
  have hI : 0 ≤ (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ :=
    mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
      (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hb' : ∀ ρ : C, ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      B * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ)) := fun ρ => by
    rw [norm_mul, Complex.norm_natCast]
    have hr : 0 < |(ρ : ℂ).im| := abs_pos.mpr (im_ne_zero ρ)
    have h := norm_h_le_interp_c (a := a) hη hθ0.le hθ1 (gammaOf (ρ : ℂ)) hr
      (abs_im_le_norm_gammaOf ρ)
    have hW : Real.exp (|(gammaOf (ρ : ℂ)).im| * (a + η)) ≤ Real.exp ((b - 1 / 2) * (a + η)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_im_gammaOf_le hb ρ) (by linarith))
    have h' : ‖paperFT (k a η) (gammaOf (ρ : ℂ))‖ ≤ B / |(ρ : ℂ).im| ^ (1 + θ) :=
      h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hI) (by positivity))
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT (k a η) (gammaOf (ρ : ℂ))‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (B / |(ρ : ℂ).im| ^ (1 + θ)) :=
          mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
      _ = B * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ)) := by ring
  have hns : Summable fun ρ : C => ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb' hsum
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [← tsum_mul_left]
  exact hns.tsum_le_tsum hb' hsum

/-! ### The error bound on every line -/

lemma err_bound_b (hb : ZeroFreeRight b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a η : ℝ, 0 < η → 0 ≤ a →
      |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ (a + η) + D / θ ^ 2 *
        (Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖k a η u‖)
          + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ)) := by
  obtain ⟨Kg, hKg, hΓ⟩ := gamma_term_bound'
  obtain ⟨K₀, hK₀, hS⟩ := carrier_le
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  refine ⟨Kg + K₀, by positivity, fun θ hθ0 hθ1 a η hη ha => ?_⟩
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

/-! ### Assembly -/

set_option maxHeartbeats 1000000 in
/-- Explicit form: if ζ has no zero with Re s > b, 1/2 ≤ b ≤ 1, then `|ψ(x) − x| ≤ C x^b (log x)²` for
`x ≥ 16`. -/
lemma psi_sharp_explicit_b (hb : ZeroFreeRight b) (hb1 : b ≤ 1) :
    ∃ Cψ : ℝ, ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ Cψ * (x ^ b * Real.log x ^ 2) := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  obtain ⟨c, hc1, hc⟩ := exists_ramp_bound
  obtain ⟨D, hD, herr⟩ := err_bound_b hb
  set K := 168 * D * c ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨4 + K, fun x hx => ?_⟩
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

/-- **Θ ≤ b ⇒ ψ(x) = x + O(x^b log² x)**, for every real b (Ingham's sharp form of von Koch). -/
theorem psi_sub_isBigO_of_zeroFreeRight (hb : ZeroFreeRight b) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 := by
  have hb' : ZeroFreeRight (min b 1) := by
    rcases le_total b 1 with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]; exact zeroFreeRight_of_one_le le_rfl
  obtain ⟨Cψ, hC⟩ := psi_sharp_explicit_b hb' (min_le_right _ _)
  refine Asymptotics.IsBigO.of_bound (max Cψ 0) ?_
  filter_upwards [eventually_ge_atTop 16] with x hx
  have hx1 : 1 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hpow : x ^ (min b 1) * Real.log x ^ 2 ≤ x ^ b * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _))
      (by positivity)
  calc |Chebyshev.psi x - x| ≤ Cψ * (x ^ (min b 1) * Real.log x ^ 2) := hC x hx
    _ ≤ max Cψ 0 * (x ^ (min b 1) * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max Cψ 0 * (x ^ b * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left hpow (le_max_right _ _)

/-- **Unconditional modulo OpenAI's theorem:** ψ(x) = x + O(x^{7/8} log² x). -/
theorem psi_sharp_of_oai (H : QuasiRH.OAIQuasiRH) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (7 / 8 : ℝ) * Real.log x ^ 2 :=
  psi_sub_isBigO_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_oai H)

/-- The same at Liu's exponent `bLiu` = 874957019420098947/10^18. -/
theorem psi_sharp_of_liu (H : QuasiRH.LiuHalfPlane) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ QuasiRH.bLiu * Real.log x ^ 2 :=
  psi_sub_isBigO_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_liu H)

/-- Regression check: at b = 1/2 the statement is von Koch's sharp form (`VonKochSharp`), whose
`√x` is `x ^ (1/2)`. -/
theorem psi_sharp_half_of_riemannHypothesis (hRH : RiemannHypothesis) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) * Real.log x ^ 2 :=
  psi_sub_isBigO_of_zeroFreeRight (riemannHypothesis_iff_zeroFreeRight_half.1 hRH)

end LeanClassics.PsiSharpB
