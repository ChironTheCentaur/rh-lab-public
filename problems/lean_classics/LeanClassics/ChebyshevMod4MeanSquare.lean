import LeanClassics.ZeroSumMeanSquare
import LeanClassics.Selberg
import LeanClassics.ChebyshevMod4EF

/-!
# The local mean square of `ψ(x, χ₄)` under GRH for `L(s, χ₄)`

Rung R2 of the mod-4 Chebyshev-bias ladder (Kaczorowski), also rung W3 of the weighted-bias ladder.

With `ψ(x, χ₄) = ∑_{n ≤ x} χ₄(n) Λ(n)` (`psiChi4`) and `GRHchi4` (formal-conjectures' `hGRH`, every zero
of `L(s, χ₄)` in the open critical strip has real part `1/2`):

* `integral_sq_psiChi4_le` (Cramér's mean value, local form): there is `K` with
  `∫_X^{2X} ψ(x, χ₄)² dx ≤ K X²` for every `X ≥ 1`;
* `integral_sq_psiChi4_shift_sub_le` (short differences, fixed width): for `0 < δ ≤ 1` and `X ≥ 1`,
  `∫_X^{2X} (ψ(x + δx, χ₄) − ψ(x, χ₄))² dx ≤ 10 K X²`;
* `integral_sq_Dchi_le` (one window): `∫_Y^{2Y} (ψ(y, χ₄) − ψ(y/e, χ₄))² dy ≤ K₁ Y²` for `Y ≥ 8`.

The pointwise bound under GRH is `ψ(x, χ₄) ≪ √x log² x`; these mean squares are a factor `log⁴` better,
which is what the Kaczorowski rung needs (an exceptional set of density 0 is controlled through
Cauchy–Schwarz).

Proof. The explicit formula for `L(s, χ₄)` (`Zeta23.ThmE.EF_lit_chi_L`, primitive χ₄, no pole) at
Selberg's window kernel `kW` (`LeanClassics.Selberg`, window `(p, q) = (−1, 0)` around `log y`, edge width
`η = 1/Y`) gives, under GRH, `W(y) = √y (H(log y) − S(log y))` with `S` the zero sum and `H` the Γ-term
(`ef_identity_W_chi`, `window_sq_le_chi`). Their mean squares over `log y ∈ [U, U + 3/2]` are bounded
(`ZeroMS.integral_norm_sq_Sz_le`, `ZeroMS.integral_norm_sq_Hz_le`, local count `localCountChi`), so
`∫_Y^{2Y} W² ≪ Y²`. The sharp difference `ψ(y, χ₄) − ψ(y/e, χ₄)` differs from `W(y)` by two edge sums of
length `≈ y/Y`, each `O(log Y)` (`abs_primeSumChi_sub_psiChi4_le`). Finally
`ψ(x, χ₄) = ∑_{j < J} D(x e^{−j}) + ψ(x e^{−J}, χ₄)` with `x e^{−J} ≤ 16`, and the weighted Cauchy–Schwarz
inequality with weights `e^{−j/2}` sums the windows geometrically.

The hypothesis `GRHchi4` enters only through `gammaOf_eq` (the zeros' ordinates are real).
-/

open Complex Filter Topology MeasureTheory Set
open scoped Interval

noncomputable section

namespace LeanClassics.ChebyshevMod4

open LeanClassics.Selberg (Bw gC kW contDiff_kW hasCompactSupport_kW paperFT_kW norm_ghat_le_inv
  continuous_ghat norm_sq_ghat_le Bc Bc_nonneg integral_mul_comp_log_le psi_sub_le sum_Ioc_floor_sub)
open Zeta23 Zeta23.ThmE
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

local notation "sT" => Real.smoothTransition
local notation "𝒵χ" => Zc.carrier

/-! ### Definitions -/

/-- `ψ(x, χ₄) = ∑_{n ≤ x} χ₄(n) Λ(n)`. -/
def psiChi4 (x : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, c4 n * vonMangoldt n

/-- The smoothed sum `∑ χ₄(n) Λ(n) Q_{a,η}(log n)` (VonKoch's cut-off `Q`). -/
def primeSumChi (a η : ℝ) : ℝ := ∑' n : ℕ, c4 n * vonMangoldt n * VonKoch.Q a η (Real.log n)

/-- One window: `D(y) = ψ(y, χ₄) − ψ(y/e, χ₄)`. -/
def Dchi (y : ℝ) : ℝ := psiChi4 y - psiChi4 (y * Real.exp (-1))

lemma abs_psiChi4_le_psi (x : ℝ) : |psiChi4 x| ≤ Chebyshev.psi x := by
  unfold psiChi4 Chebyshev.psi
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (abs_c4_le_one n)

lemma measurable_psiChi4 : Measurable psiChi4 :=
  (measurable_from_nat (f := fun N : ℕ => ∑ n ∈ Finset.Ioc 0 N, c4 n * vonMangoldt n)).comp
    Nat.measurable_floor

lemma measurable_Dchi : Measurable Dchi :=
  measurable_psiChi4.sub (measurable_psiChi4.comp (measurable_id.mul_const _))

lemma psi_le_of_le {x y : ℝ} (hxy : x ≤ y) : Chebyshev.psi x ≤ Chebyshev.psi y :=
  Chebyshev.psi_mono hxy

/-- `|ψ(x, χ₄)| ≤ ψ(y)` for `x ≤ y`. -/
lemma abs_psiChi4_le_of_le {x y : ℝ} (hxy : x ≤ y) : |psiChi4 x| ≤ Chebyshev.psi y :=
  (abs_psiChi4_le_psi x).trans (psi_le_of_le hxy)

/-- An interval-integrability criterion: measurable and bounded on the interval. -/
lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {a b M : ℝ}
    (hM : ∀ x ∈ Ι a b, |f x| ≤ M) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun' hf.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun x hx => by
      show ‖f x‖ ≤ M
      rw [Real.norm_eq_abs]; exact hM x hx))

lemma psi_le_mul_log {z : ℝ} (hz : 1 ≤ z) : Chebyshev.psi z ≤ z * Real.log z := by
  have h := psi_sub_le (le_refl (1 : ℝ)) hz
  have h1 : Chebyshev.psi 1 = 0 := by
    unfold Chebyshev.psi; simp [ArithmeticFunction.vonMangoldt_apply_one]
  rw [h1] at h; linarith

/-- `|ψ(z, χ₄)| ≤ 48` for `z ≤ 16`. -/
lemma abs_psiChi4_le_small {z : ℝ} (hz : z ≤ 16) : |psiChi4 z| ≤ 48 := by
  refine (abs_psiChi4_le_of_le hz).trans ((psi_le_mul_log (by norm_num)).trans ?_)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h16]; linarith

/-! ### The explicit formula at the window kernel -/

lemma coeff_chi4' (n : ℕ) : coeff chi4 n = (c4 n : ℂ) := chi4_natCast_eq_c4 n

lemma summable_primeSumChi {a η : ℝ} (hη : 0 < η) :
    Summable fun n : ℕ => c4 n * vonMangoldt n * VonKoch.Q a η (Real.log n) :=
  summable_of_ne_finset_zero fun n hn => by
    rw [mul_assoc, VonKoch.primeSum_finite hη n hn, mul_zero]

/-- **The explicit formula for `L(s, χ₄)` at `kW P Q η`** (unconditional; ordinates `gammaOf ρ`). -/
lemma ef_identity_W_chi {P Q η : ℝ} (hη : 0 < η) :
    ((primeSumChi Q η - primeSumChi P η : ℝ) : ℂ)
      = ((1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (kW P Q η) r * (Gchi r : ℂ))
        - ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * paperFT (kW P Q η) (gammaOf ρ) := by
  have hEF := (EF_lit_chi_L (χ := chi4) one_lt_four chi4_isPrimitive (kW P Q η) contDiff_kW
    (hasCompactSupport_kW hη)).2
  have hterm : ∀ n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (coeff chi4 n * kW P Q η (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * kW P Q η (-Real.log n))
      = ((c4 n * vonMangoldt n * VonKoch.Q Q η (Real.log n) : ℝ) : ℂ)
        - ((c4 n * vonMangoldt n * VonKoch.Q P η (Real.log n) : ℝ) : ℂ) := by
    intro n
    rw [coeff_chi4', Complex.conj_ofReal]
    have h1 := VonKoch.prime_term (a := Q) (η := η) n
    have h2 := VonKoch.prime_term (a := P) (η := η) n
    have e : ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        ((c4 n : ℂ) * kW P Q η (Real.log n) + (c4 n : ℂ) * kW P Q η (-Real.log n))
        = (c4 n : ℂ) * (((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
            (VonKoch.k Q η (Real.log n) + VonKoch.k Q η (-Real.log n)))
          - (c4 n : ℂ) * (((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
            (VonKoch.k P η (Real.log n) + VonKoch.k P η (-Real.log n))) := by
      unfold kW; ring
    rw [e, h1, h2]; push_cast; ring
  have hs1 := summable_primeSumChi (a := Q) hη
  have hs0 := summable_primeSumChi (a := P) hη
  have hP : ∑' n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (coeff chi4 n * kW P Q η (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * kW P Q η (-Real.log n))
      = ((primeSumChi Q η - primeSumChi P η : ℝ) : ℂ) := by
    rw [tsum_congr hterm, (Complex.summable_ofReal.mpr hs1).tsum_sub
      (Complex.summable_ofReal.mpr hs0), primeSumChi, primeSumChi, Complex.ofReal_sub,
      Complex.ofReal_tsum, Complex.ofReal_tsum]
  have e : ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * paperFT (kW P Q η) (gammaOf ρ)
      = literatureRHSchi (parity chi4) 4 (coeff chi4) (kW P Q η) := hEF
  rw [literatureRHSchi, hP] at e
  have e' : ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * paperFT (kW P Q η) (gammaOf ρ)
      = -((primeSumChi Q η - primeSumChi P η : ℝ) : ℂ)
        + (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (kW P Q η) r * (Gchi r : ℂ) := e
  linear_combination e'

/-! ### One window, under GRH(χ₄) -/

/-- Under GRH(χ₄), one window `(p, q)` of length `q + η − p ≤ 3/2`:
`W(x)² ≤ 2 x F(log x)` with `F ≥ 0` continuous and `∫_U^{U+3/2} F ≤ Bc c Cd CK` for every `U`. -/
lemma window_sq_le_chi (hGRH : GRHchi4) {c Cd CK : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |Gchi r| ≤ Cd * Real.log (2 + |r|)) (hCK0 : 0 ≤ CK)
    (hCK : ∀ t : ℝ, Summable (ZeroMS.kz Zc t) ∧ ∑' ρ, ZeroMS.kz Zc t ρ ≤ CK * Real.log (|t| + 3))
    {p q η : ℝ} (hη : 0 < η) (hpq : p ≤ q) (hq1 : q + η ≤ 1) (hw : q + η - p ≤ 3 / 2) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ u, 0 ≤ F u) ∧
      (∀ U, ∫ u in U..U + 3 / 2, F u ≤ Bc c Cd CK) ∧
      ∀ x : ℝ, 0 < x → 1 / 2 ≤ Real.log x + p →
        (primeSumChi (Real.log x + q) η - primeSumChi (Real.log x + p) η) ^ 2
          ≤ 2 * (x * F (Real.log x)) := by
  set gh : ℝ → ℂ := fun r => paperFT (gC p q η) r with hgh_def
  obtain ⟨M', hM'⟩ := norm_ghat_le_inv hη hpq
  have hgh : Continuous gh := continuous_ghat hη hpq
  have hM0 : (0 : ℝ) ≤ 9 + 36 * c ^ 2 := by positivity
  have hM := norm_sq_ghat_le hη hpq hq1 hc1 hc one_pos le_rfl (by linarith)
  obtain ⟨hHc, hHi, hHb⟩ := ZeroMS.integral_norm_sq_Hz_le continuous_Gchi hgh hM' hCd hG
    one_pos le_rfl hM0 hM
  have hs0 := (hCK 0).1
  have hSc : Continuous (ZeroMS.Sz Zc gh) := ZeroMS.continuous_Sz Zc hM' hs0
  refine ⟨fun u => ‖ZeroMS.Hz Gchi gh u‖ ^ 2 + ‖ZeroMS.Sz Zc gh u‖ ^ 2, by fun_prop,
    fun u => by positivity, fun U => ?_, fun x hx hp => ?_⟩
  · have hS := ZeroMS.integral_norm_sq_Sz_le Zc hM' hs0 hCK0 hCK one_pos le_rfl hM0 hM U
    have hH : ∫ u in U..U + 3 / 2, ‖ZeroMS.Hz Gchi gh u‖ ^ 2 ≤ ∫ u, ‖ZeroMS.Hz Gchi gh u‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hHi (Eventually.of_forall fun u => by positivity)
    show ∫ u in U..U + 3 / 2, (‖ZeroMS.Hz Gchi gh u‖ ^ 2 + ‖ZeroMS.Sz Zc gh u‖ ^ 2) ≤ _
    rw [intervalIntegral.integral_add (f := fun u => ‖ZeroMS.Hz Gchi gh u‖ ^ 2)
      (g := fun u => ‖ZeroMS.Sz Zc gh u‖ ^ 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [div_one, Real.log_one, zero_add, one_pow, mul_one] at hHb hS
    have e : Bc c Cd CK
        = 1 / (2 * Real.pi) * ((9 + 36 * c ^ 2) * Cd ^ 2 * (2 * Real.pi + 2 * Selberg.Jc))
          + 96 * (9 + 36 * c ^ 2) * CK ^ 2 * (2 * Real.pi + 2 * Selberg.Jc) := rfl
    rw [e]; linarith
  · set L := Real.log x with hL
    set s := Real.exp (L / 2) with hs
    have hs0' : 0 < s := Real.exp_pos _
    have hs2 : s ^ 2 = x := by
      rw [hs, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (L / 2) = L by push_cast; ring, hL,
        Real.exp_log hx]
    have hid := ef_identity_W_chi (P := L + p) (Q := L + q) hη
    have hGm : (∫ r : ℝ, paperFT (kW (L + p) (L + q) η) r * (Gchi r : ℂ))
        = (s : ℂ) * ∫ r : ℝ, ZeroMS.φg Gchi gh r * cexp (I * r * L) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only
      rw [paperFT_kW hη hpq hp]
      simp only [ZeroMS.φg, hgh_def]
      ring
    have hZm : ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * paperFT (kW (L + p) (L + q) η) (gammaOf ρ)
        = (s : ℂ) * ZeroMS.Sz Zc gh L := by
      rw [ZeroMS.Sz, ← tsum_mul_left]
      refine tsum_congr fun ρ => ?_
      rw [gammaOf_eq hGRH ρ, paperFT_kW hη hpq hp]
      simp only [ZeroMS.za, hgh_def]
      ring
    rw [hGm, hZm] at hid
    set W := primeSumChi (L + q) η - primeSumChi (L + p) η with hW
    have hkey : ((W : ℝ) : ℂ) = (s : ℂ) * ZeroMS.Hz Gchi gh L - (s : ℂ) * ZeroMS.Sz Zc gh L := by
      rw [hid, ZeroMS.Hz]; ring
    have hnorm : |W| ≤ s * ‖ZeroMS.Hz Gchi gh L‖ + s * ‖ZeroMS.Sz Zc gh L‖ := by
      have h := congrArg norm hkey
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      rw [h]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0']
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0']
    set c' := s * ‖ZeroMS.Hz Gchi gh L‖
    set d := s * ‖ZeroMS.Sz Zc gh L‖
    have hc0 : 0 ≤ c' := by positivity
    have hd0 : 0 ≤ d := by positivity
    have hsq : W ^ 2 ≤ (c' + d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    have hc2 : c' ^ 2 = x * ‖ZeroMS.Hz Gchi gh L‖ ^ 2 := by rw [mul_pow, hs2]
    have hd2 : d ^ 2 = x * ‖ZeroMS.Sz Zc gh L‖ ^ 2 := by rw [mul_pow, hs2]
    have h2 : (c' + d) ^ 2 ≤ 2 * (c' ^ 2 + d ^ 2) := by nlinarith [sq_nonneg (c' - d)]
    calc W ^ 2 ≤ 2 * (c' ^ 2 + d ^ 2) := hsq.trans h2
      _ = 2 * (x * (‖ZeroMS.Hz Gchi gh L‖ ^ 2 + ‖ZeroMS.Sz Zc gh L‖ ^ 2)) := by
        rw [hc2, hd2]; ring

/-! ### Sharp against smooth -/

/-- `|∑ χ₄(n)Λ(n) Q_{log x, η}(log n) − ψ(x, χ₄)| ≤ ψ(x e^η) − ψ(x)`. -/
lemma abs_primeSumChi_sub_psiChi4_le {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : 1 ≤ x) :
    |primeSumChi (Real.log x) η - psiChi4 x| ≤ Chebyshev.psi (x * Real.exp η) - Chebyshev.psi x := by
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ x * Real.exp η := le_mul_of_one_le_right hx0.le (Real.one_le_exp hη.le)
  set N := ⌊x * Real.exp η⌋₊ with hN
  set f : ℕ → ℝ := fun n => c4 n * vonMangoldt n * VonKoch.Q (Real.log x) η (Real.log n) with hf
  have hlogy : Real.log x + η = Real.log (x * Real.exp η) := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos η).ne', Real.log_exp]
  have hS : primeSumChi (Real.log x) η = ∑ n ∈ Finset.Ioc 0 N, f n := by
    unfold primeSumChi
    rw [tsum_eq_sum (s := Finset.Ioc 0 N)]
    intro n hn
    rw [Finset.mem_Ioc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      simp [this]
    · have hxn : x * Real.exp η < n := Nat.lt_of_floor_lt (not_le.mp h)
      rw [VonKoch.Q_eq_zero hη, mul_zero]
      rw [hlogy]
      exact Real.log_le_log (by positivity) hxn.le
  have hfl : ⌊x⌋₊ ≤ N := Nat.floor_le_floor hxy
  have hsplit : ∑ n ∈ Finset.Ioc 0 N, f n
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n + ∑ n ∈ Finset.Ioc ⌊x⌋₊ N, f n :=
    (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl).symm
  have hlow : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n = psiChi4 x := by
    unfold psiChi4
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hx0.le)
    simp only [hf]
    rw [VonKoch.Q_eq_one hη (Real.log_le_log hn1 hnx), mul_one]
  rw [hS, hsplit, hlow, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpsi : Chebyshev.psi (x * Real.exp η) - Chebyshev.psi x
      = ∑ n ∈ Finset.Ioc ⌊x⌋₊ N, vonMangoldt n := by
    unfold Chebyshev.psi; exact sum_Ioc_floor_sub _ hxy
  rw [hpsi]
  refine Finset.sum_le_sum fun n _ => ?_
  simp only [hf]
  rw [abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
    abs_of_nonneg (VonKoch.Q_nonneg (a := Real.log x) (η := η) (Real.log n))]
  have h1 := abs_c4_le_one n
  have h2 := VonKoch.Q_le_one (a := Real.log x) (η := η) (Real.log n)
  have h3 := VonKoch.Q_nonneg (a := Real.log x) (η := η) (Real.log n)
  have h4 : (0 : ℝ) ≤ vonMangoldt n := vonMangoldt_nonneg
  calc |c4 n| * vonMangoldt n * VonKoch.Q (Real.log x) η (Real.log n)
      ≤ 1 * vonMangoldt n * 1 := by gcongr
    _ = vonMangoldt n := by ring

/-- The edge: for `1 ≤ z`, `η ≤ 1`, `ψ(z e^η) − ψ(z) ≤ (2 z η + 1) log(z e^η)`. -/
lemma psi_edge_le {η z : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hz : 1 ≤ z) :
    Chebyshev.psi (z * Real.exp η) - Chebyshev.psi z ≤ (2 * z * η + 1) * Real.log (z * Real.exp η) := by
  have hz0 : 0 < z := by linarith
  have hxy : z ≤ z * Real.exp η := le_mul_of_one_le_right hz0.le (Real.one_le_exp hη.le)
  refine (psi_sub_le hz hxy).trans ?_
  have he1 : Real.exp η - 1 ≤ 2 * η := by
    have h := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact hη1)
    rw [abs_of_pos hη] at h
    linarith [le_abs_self (Real.exp η - 1)]
  have hl : 0 ≤ Real.log (z * Real.exp η) := Real.log_nonneg (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ hl
  nlinarith

/-! ### The window mean square -/

/-- `(log t)² ≤ 4t` for `t ≥ 1`. -/
lemma log_sq_le {t : ℝ} (ht : 1 ≤ t) : Real.log t ^ 2 ≤ 4 * t := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht0.le]; ring
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h3 : Real.log t ≤ 2 * Real.sqrt t := by linarith
  have h4 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  nlinarith

/-- **One window in mean square, under GRH(χ₄)**: `∫_Y^{2Y} (ψ(y, χ₄) − ψ(y/e, χ₄))² dy ≤ K Y²`
for `Y ≥ 8`. -/
theorem integral_sq_Dchi_le (hGRH : GRHchi4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 8 ≤ Y → ∫ y in Y..2 * Y, Dchi y ^ 2 ≤ K * Y ^ 2 := by
  obtain ⟨c, hc1, hc⟩ := VonKoch.exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := Gchi_bound
  obtain ⟨A₀, hA₀, hloc⟩ := localCountChi (χ := chi4) one_lt_four chi4_isPrimitive
  have hloc' : ∀ t : ℝ, (Zc.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
    intro t; rw [LZeros_N]; exact hloc t
  obtain ⟨CK, hCK0, hCK⟩ := ZeroMS.kernel_bound Zc hA₀ hloc'
  set B := Bc c Cd CK with hB
  have hB0 : 0 ≤ B := Bc_nonneg _ _ _
  refine ⟨16 * B + 9600, by positivity, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  set η := 1 / Y with hη_def
  have hη0 : 0 < η := by positivity
  have hη8 : η ≤ 1 / 8 := by rw [hη_def]; exact one_div_le_one_div_of_le (by norm_num) hY
  obtain ⟨F, hFc, hF0, hFI, hF⟩ := window_sq_le_chi hGRH hc1 hc hCd hG hCK0 hCK
    (p := -1) (q := 0) hη0 (by norm_num) (by linarith) (by linarith)
  set Lg := Real.log (6 * Y) with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (by linarith)
  have hLg2 : Lg ^ 2 ≤ 24 * Y := by
    have := log_sq_le (show (1 : ℝ) ≤ 6 * Y by linarith); linarith
  have hlog8 : (3 / 2 : ℝ) ≤ Real.log 8 := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [h8]; linarith [Real.log_two_gt_d9]
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have heinv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hexpη : Real.exp η ≤ 3 := by
    have := Real.exp_le_exp.mpr (show η ≤ 1 by linarith); linarith
  -- the pointwise bound
  have hpt : ∀ y ∈ Icc Y (2 * Y), Dchi y ^ 2 ≤ 400 * Lg ^ 2 + 4 * (y * F (Real.log y)) := by
    intro y hy
    have hy1 : 1 ≤ y := by linarith [hy.1]
    have hy0 : 0 < y := by linarith [hy.1]
    set z := y * Real.exp (-1) with hz
    have hz3 : y ≤ 3 * z := by
      rw [hz]
      have : y = y * Real.exp (-1) * Real.exp 1 := by rw [mul_assoc, heinv, mul_one]
      nlinarith [mul_pos hy0 he0]
    have hz1 : 1 ≤ z := by linarith [hy.1]
    have hzy : z ≤ y := by
      rw [hz]; exact mul_le_of_le_one_right hy0.le (Real.exp_le_one_iff.mpr (by norm_num))
    have hlogz : Real.log z = Real.log y + -1 := by
      rw [hz, Real.log_mul hy0.ne' he0.ne', Real.log_exp]
    have hlogy : 3 / 2 ≤ Real.log y :=
      hlog8.trans (Real.log_le_log (by norm_num) (by linarith [hy.1]))
    have hW := hF y hy0 (by linarith)
    rw [add_zero] at hW
    have e1 := abs_primeSumChi_sub_psiChi4_le hη0 hy1
    have e2 := abs_primeSumChi_sub_psiChi4_le hη0 hz1
    rw [hlogz] at e2
    have hη1 : η ≤ 1 := by linarith
    have ed1 := psi_edge_le hη0 hη1 hy1
    have ed2 := psi_edge_le hη0 hη1 hz1
    -- the edges are at most `5 Lg` each
    have hedge : ∀ w : ℝ, 1 ≤ w → w ≤ 2 * Y →
        (2 * w * η + 1) * Real.log (w * Real.exp η) ≤ 5 * Lg := by
      intro w hw1 hw2
      have hw0 : 0 < w := by linarith
      have h1 : 2 * w * η ≤ 4 := by
        rw [hη_def, show 2 * w * (1 / Y) = 2 * w / Y by ring, div_le_iff₀ hY0]; linarith
      have hwe : w * Real.exp η ≤ 6 * Y :=
        calc w * Real.exp η ≤ (2 * Y) * 3 := mul_le_mul hw2 hexpη (Real.exp_pos _).le (by linarith)
          _ = 6 * Y := by ring
      have h2 : Real.log (w * Real.exp η) ≤ Lg := Real.log_le_log (by positivity) hwe
      have h3 : 0 ≤ Real.log (w * Real.exp η) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hw1 (Real.one_le_exp hη0.le))
      calc (2 * w * η + 1) * Real.log (w * Real.exp η) ≤ 5 * Real.log (w * Real.exp η) :=
            mul_le_mul_of_nonneg_right (by linarith) h3
        _ ≤ 5 * Lg := by linarith
    have hb1 := hedge y hy1 hy.2
    have hb2 := hedge z hz1 (by linarith [hy.2])
    set W := primeSumChi (Real.log y) η - primeSumChi (Real.log y + -1) η with hWdef
    have hDW : |Dchi y - W| ≤ 10 * Lg := by
      have e : Dchi y - W = (psiChi4 y - primeSumChi (Real.log y) η)
          + (primeSumChi (Real.log y + -1) η - psiChi4 z) := by
        simp only [Dchi, hWdef, hz]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm]
      linarith [e1, e2, ed1, ed2, hb1, hb2]
    have hsq : (Dchi y - W) ^ 2 ≤ (10 * Lg) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDW 2
    have hid : Dchi y ^ 2 = 2 * (Dchi y - W) ^ 2 + 2 * W ^ 2 - (Dchi y - 2 * W) ^ 2 := by ring
    have h10 : (10 * Lg) ^ 2 = 100 * Lg ^ 2 := by ring
    have hs2 := sq_nonneg (Dchi y - 2 * W)
    rw [hid]
    linarith [hsq, hW, hs2, h10, sq_nonneg Lg]
  -- integrate
  by_cases hint : IntervalIntegrable (fun y => Dchi y ^ 2) volume Y (2 * Y)
  swap
  · rw [intervalIntegral.integral_undef hint]; positivity
  have hcov := integral_mul_comp_log_le hFc hF0 hY0
  have hi2 : IntervalIntegrable (fun x => x * F (Real.log x)) volume Y (2 * Y) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.mul (hFc.comp_continuousOn (Real.continuousOn_log.mono fun y hy => ?_))
    rw [uIcc_of_le (by linarith)] at hy
    exact (show (0 : ℝ) < y by linarith [hy.1]).ne'
  calc ∫ y in Y..2 * Y, Dchi y ^ 2
      ≤ ∫ y in Y..2 * Y, (400 * Lg ^ 2 + 4 * (y * F (Real.log y))) :=
        intervalIntegral.integral_mono_on (by linarith) hint
          (intervalIntegrable_const.add (hi2.const_mul 4)) hpt
    _ = 400 * Lg ^ 2 * Y + 4 * ∫ y in Y..2 * Y, y * F (Real.log y) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hi2.const_mul 4),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
        ring
    _ ≤ 400 * (24 * Y) * Y + 4 * (4 * Y ^ 2 * B) := by
        gcongr
        exact hcov.trans (mul_le_mul_of_nonneg_left (hFI _) (by positivity))
    _ = (16 * B + 9600) * Y ^ 2 := by ring

/-! ### Cramér's mean value: telescoping the windows -/

lemma intervalIntegrable_sq_psiChi4_comp {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    IntervalIntegrable (fun x => psiChi4 (x * c) ^ 2) volume a b := by
  refine intervalIntegrable_of_bound (M := Chebyshev.psi (|b| * c) ^ 2)
    ((measurable_psiChi4.comp (measurable_id.mul_const c)).pow_const 2) fun x hx => ?_
  rw [uIoc_of_le hab] at hx
  have h1 := abs_psiChi4_le_of_le (x := x * c) (y := |b| * c)
    (mul_le_mul_of_nonneg_right (hx.2.trans (le_abs_self b)) hc.le)
  simp only [Function.comp, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma intervalIntegrable_sq_Dchi_comp {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    IntervalIntegrable (fun x => Dchi (x * c) ^ 2) volume a b := by
  refine intervalIntegrable_of_bound (M := (2 * Chebyshev.psi (|b| * c)) ^ 2)
    ((measurable_Dchi.comp (measurable_id.mul_const c)).pow_const 2) fun x hx => ?_
  rw [uIoc_of_le hab] at hx
  have hxb : x * c ≤ |b| * c := mul_le_mul_of_nonneg_right (hx.2.trans (le_abs_self b)) hc.le
  have h1 := abs_psiChi4_le_of_le hxb
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h2 := abs_psiChi4_le_of_le (x := x * c * Real.exp (-1)) (y := |b| * c) (by
    rcases le_or_gt 0 (x * c) with h | h
    · exact (mul_le_of_le_one_right h he).trans hxb
    · have : x * c * Real.exp (-1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (Real.exp_pos _).le
      exact this.trans (by positivity))
  have hD : |Dchi (x * c)| ≤ 2 * Chebyshev.psi (|b| * c) := by
    unfold Dchi
    refine (abs_sub _ _).trans ?_
    linarith
  simp only [Function.comp, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hD 2

/-- `∑_{j < J} e^{−j/2} ≤ 3`. -/
lemma sum_exp_neg_half_le (J : ℕ) : ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ) / 2) ≤ 3 := by
  set r := Real.exp (-1 / 2) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have e : r * Real.exp (1 / 2) = 1 := by rw [hr, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have e : ∀ j : ℕ, Real.exp (-(j : ℝ) / 2) = r ^ j := fun j => by
    rw [hr, ← Real.exp_nat_mul]; ring_nf
  simp_rw [e]
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := J) hr0 (by linarith)
  rw [← Finset.range_eq_Ico, pow_zero] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

/-- **Cramér's mean value for `ψ(x, χ₄)`, local form, under GRH(χ₄)**:
`∫_X^{2X} ψ(x, χ₄)² dx ≤ K X²` for every `X ≥ 1`. -/
theorem integral_sq_psiChi4_le (hGRH : GRHchi4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → ∫ x in X..2 * X, psiChi4 x ^ 2 ≤ K * X ^ 2 := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := integral_sq_Dchi_le hGRH
  refine ⟨18 * K₁ + 4608, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  set J : ℕ := ⌈Real.log (X / 8)⌉₊ with hJ
  set a : ℕ → ℝ → ℝ := fun j x => Dchi (x * Real.exp (-(j : ℝ))) with ha
  set b : ℝ → ℝ := fun x => psiChi4 (x * Real.exp (-(J : ℝ))) with hb
  -- telescoping
  have htel : ∀ x, psiChi4 x = ∑ j ∈ Finset.range J, a j x + b x := by
    intro x
    have h := Finset.sum_range_sub' (fun j : ℕ => psiChi4 (x * Real.exp (-(j : ℝ)))) J
    have e : ∀ j : ℕ, psiChi4 (x * Real.exp (-(j : ℝ))) - psiChi4 (x * Real.exp (-((j + 1 : ℕ) : ℝ)))
        = a j x := fun j => by
      simp only [ha, Dchi]
      congr 2
      rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
    simp_rw [e] at h
    rw [h]; simp only [hb, CharP.cast_eq_zero, neg_zero, Real.exp_zero, mul_one]; ring
  -- the windows that are used have `X e^{−j} ≥ 8`
  have hjbig : ∀ j ∈ Finset.range J, 8 ≤ X * Real.exp (-(j : ℝ)) := by
    intro j hj
    rw [Finset.mem_range, hJ, Nat.lt_ceil] at hj
    have h1 : Real.exp (j : ℝ) ≤ X / 8 := by
      rw [← Real.exp_log (show 0 < X / 8 by positivity)]; exact Real.exp_le_exp.mpr hj.le
    have e : X * Real.exp (-(j : ℝ)) = X / Real.exp (j : ℝ) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [e, le_div_iff₀ (Real.exp_pos _)]
    linarith
  -- the remainder is at most `48`
  have hbsmall : ∀ x ∈ Icc X (2 * X), b x ^ 2 ≤ 2304 := by
    intro x hx
    have hJge : Real.log (X / 8) ≤ J := Nat.le_ceil _
    have h1 : X * Real.exp (-(J : ℝ)) ≤ 8 := by
      have h2 : X / 8 ≤ Real.exp (J : ℝ) := by
        rw [← Real.exp_log (show 0 < X / 8 by positivity)]; exact Real.exp_le_exp.mpr hJge
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have h3 : x * Real.exp (-(J : ℝ)) ≤ 16 := by
      have := mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos (-(J : ℝ))).le
      linarith
    have h4 := abs_psiChi4_le_small h3
    have := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs] at this
    simpa [hb] using this.trans (by norm_num)
  -- weighted Cauchy–Schwarz, pointwise
  have hpt : ∀ x ∈ Icc X (2 * X), psiChi4 x ^ 2
      ≤ 6 * ∑ j ∈ Finset.range J, Real.exp ((j : ℝ) / 2) * a j x ^ 2 + 2 * 2304 := by
    intro x hx
    rw [htel x]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range J)
      (fun j : ℕ => Real.exp (-(j : ℝ) / 4)) (fun j : ℕ => Real.exp ((j : ℝ) / 4) * a j x)
    have e1 : ∀ j : ℕ, Real.exp (-(j : ℝ) / 4) * (Real.exp ((j : ℝ) / 4) * a j x) = a j x :=
      fun j => by rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
    have e2 : ∀ j : ℕ, Real.exp (-(j : ℝ) / 4) ^ 2 = Real.exp (-(j : ℝ) / 2) := fun j => by
      rw [← Real.exp_nat_mul]; ring_nf
    have e3 : ∀ j : ℕ, (Real.exp ((j : ℝ) / 4) * a j x) ^ 2 = Real.exp ((j : ℝ) / 2) * a j x ^ 2 :=
      fun j => by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    simp_rw [e1, e2, e3] at hCS
    have hS3 := sum_exp_neg_half_le J
    have hT0 : 0 ≤ ∑ j ∈ Finset.range J, Real.exp ((j : ℝ) / 2) * a j x ^ 2 :=
      Finset.sum_nonneg fun j _ => by positivity
    have hA : (∑ j ∈ Finset.range J, a j x) ^ 2
        ≤ 3 * ∑ j ∈ Finset.range J, Real.exp ((j : ℝ) / 2) * a j x ^ 2 :=
      hCS.trans (mul_le_mul_of_nonneg_right hS3 hT0)
    have hb2 := hbsmall x hx
    nlinarith [sq_nonneg (∑ j ∈ Finset.range J, a j x - b x)]
  -- each window integrates to at most `K₁ X² e^{−j}`
  have hwin : ∀ j ∈ Finset.range J,
      ∫ x in X..2 * X, a j x ^ 2 ≤ K₁ * X ^ 2 * Real.exp (-(j : ℝ)) := by
    intro j hj
    have hc : Real.exp (-(j : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hsub := intervalIntegral.integral_comp_mul_right (fun y => Dchi y ^ 2) (a := X) (b := 2 * X) hc
    simp only [ha]
    rw [hsub, smul_eq_mul, show 2 * X * Real.exp (-(j : ℝ)) = 2 * (X * Real.exp (-(j : ℝ))) by ring]
    have hY := hK₁ _ (hjbig j hj)
    rw [Real.exp_neg, inv_inv]
    have e : K₁ * X ^ 2 * (Real.exp (j : ℝ))⁻¹
        = Real.exp (j : ℝ) * (K₁ * (X * (Real.exp (j : ℝ))⁻¹) ^ 2) := by
      field_simp
    rw [e, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le
  -- integrate
  have hia : ∀ j ∈ Finset.range J, IntervalIntegrable (fun x => Real.exp ((j : ℝ) / 2) * a j x ^ 2)
      volume X (2 * X) := fun j _ =>
    (intervalIntegrable_sq_Dchi_comp (by linarith) (Real.exp_pos _)).const_mul _
  have hiS : IntervalIntegrable
      (fun x => ∑ j ∈ Finset.range J, Real.exp ((j : ℝ) / 2) * a j x ^ 2) volume X (2 * X) := by
    have := IntervalIntegrable.sum (Finset.range J) hia
    convert this using 1; ext x; simp [Finset.sum_apply]
  have hint : IntervalIntegrable (fun x => psiChi4 x ^ 2) volume X (2 * X) := by
    have := intervalIntegrable_sq_psiChi4_comp (a := X) (b := 2 * X) (c := 1) (by linarith) one_pos
    simpa using this
  calc ∫ x in X..2 * X, psiChi4 x ^ 2
      ≤ ∫ x in X..2 * X, (6 * ∑ j ∈ Finset.range J, Real.exp ((j : ℝ) / 2) * a j x ^ 2 + 2 * 2304) :=
        intervalIntegral.integral_mono_on (by linarith) hint
          ((hiS.const_mul 6).add intervalIntegrable_const) hpt
    _ = 6 * ∑ j ∈ Finset.range J, Real.exp ((j : ℝ) / 2) * (∫ x in X..2 * X, a j x ^ 2)
          + 2 * 2304 * X := by
        rw [intervalIntegral.integral_add (hiS.const_mul 6) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hia]
        simp only [intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ 6 * ∑ j ∈ Finset.range J, Real.exp ((j : ℝ) / 2) * (K₁ * X ^ 2 * Real.exp (-(j : ℝ)))
          + 2 * 2304 * X := by
        have := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hwin j hj) (Real.exp_pos ((j : ℝ) / 2)).le
        linarith
    _ = 6 * (K₁ * X ^ 2) * ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ) / 2) + 2 * 2304 * X := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
        rw [show -(j : ℝ) / 2 = (j : ℝ) / 2 + -(j : ℝ) by ring, Real.exp_add]; ring
    _ ≤ 6 * (K₁ * X ^ 2) * 3 + 2 * 2304 * X ^ 2 := by
        have h3 := sum_exp_neg_half_le J
        have hK : 0 ≤ 6 * (K₁ * X ^ 2) := by positivity
        have hX2 : X ≤ X ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h3 hK
        linarith
    _ = (18 * K₁ + 4608) * X ^ 2 := by ring

/-- **Short differences at fixed relative width, under GRH(χ₄)**: for `0 < δ ≤ 1` and `X ≥ 1`,
`∫_X^{2X} (ψ(x + δx, χ₄) − ψ(x, χ₄))² dx ≤ 12 K X²` with `K` from `integral_sq_psiChi4_le`. -/
theorem integral_sq_psiChi4_shift_sub_le (hGRH : GRHchi4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 1 ≤ X → 0 < δ → δ ≤ 1 →
      ∫ x in X..2 * X, (psiChi4 (x + δ * x) - psiChi4 x) ^ 2 ≤ K * X ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := integral_sq_psiChi4_le hGRH
  refine ⟨12 * K, by positivity, fun X δ hX hδ hδ1 => ?_⟩
  have hX0 : 0 < X := by linarith
  have hc : (1 + δ) ≠ 0 := by linarith
  have hi1 : IntervalIntegrable (fun x => psiChi4 (x * (1 + δ)) ^ 2) volume X (2 * X) :=
    intervalIntegrable_sq_psiChi4_comp (by linarith) (by linarith)
  have hi0 : IntervalIntegrable (fun x => psiChi4 x ^ 2) volume X (2 * X) := by
    simpa using intervalIntegrable_sq_psiChi4_comp (a := X) (b := 2 * X) (c := 1) (by linarith) one_pos
  have hiW : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (fun x => psiChi4 x ^ 2) volume a b := fun a b hab => by
    simpa using intervalIntegrable_sq_psiChi4_comp (a := a) (b := b) (c := 1) hab one_pos
  -- `∫_X^{2X} ψ(x(1 + δ))² ≤ ∫_X^{4X} ψ² ≤ 5 K X²`
  have hshift : ∫ x in X..2 * X, psiChi4 (x * (1 + δ)) ^ 2 ≤ 5 * K * X ^ 2 := by
    rw [intervalIntegral.integral_comp_mul_right (fun y => psiChi4 y ^ 2) hc, smul_eq_mul]
    have hsub : ∫ y in X * (1 + δ)..2 * X * (1 + δ), psiChi4 y ^ 2 ≤ ∫ y in X..4 * X, psiChi4 y ^ 2 :=
      intervalIntegral.integral_mono_interval (by nlinarith) (by nlinarith) (by nlinarith)
        (Eventually.of_forall fun y => sq_nonneg _) (hiW _ _ (by linarith))
    have hsplit : ∫ y in X..4 * X, psiChi4 y ^ 2
        = (∫ y in X..2 * X, psiChi4 y ^ 2) + ∫ y in 2 * X..2 * (2 * X), psiChi4 y ^ 2 := by
      rw [show 2 * (2 * X) = 4 * X by ring]
      exact (intervalIntegral.integral_add_adjacent_intervals (hiW _ _ (by linarith))
        (hiW _ _ (by linarith))).symm
    have h1 := hK X hX
    have h2 := hK (2 * X) (by linarith)
    have hinv : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hI0 : 0 ≤ ∫ y in X * (1 + δ)..2 * X * (1 + δ), psiChi4 y ^ 2 :=
      intervalIntegral.integral_nonneg (by nlinarith) fun y _ => sq_nonneg _
    calc (1 + δ)⁻¹ * ∫ y in X * (1 + δ)..2 * X * (1 + δ), psiChi4 y ^ 2
        ≤ 1 * ∫ y in X * (1 + δ)..2 * X * (1 + δ), psiChi4 y ^ 2 :=
          mul_le_mul_of_nonneg_right hinv hI0
      _ ≤ 5 * K * X ^ 2 := by rw [one_mul]; nlinarith
  have hpt : ∀ x ∈ Icc X (2 * X), (psiChi4 (x + δ * x) - psiChi4 x) ^ 2
      ≤ 2 * psiChi4 (x * (1 + δ)) ^ 2 + 2 * psiChi4 x ^ 2 := by
    intro x _
    rw [show x + δ * x = x * (1 + δ) by ring]
    nlinarith [sq_nonneg (psiChi4 (x * (1 + δ)) + psiChi4 x)]
  by_cases hint : IntervalIntegrable (fun x => (psiChi4 (x + δ * x) - psiChi4 x) ^ 2) volume X (2 * X)
  swap
  · rw [intervalIntegral.integral_undef hint]; positivity
  calc ∫ x in X..2 * X, (psiChi4 (x + δ * x) - psiChi4 x) ^ 2
      ≤ ∫ x in X..2 * X, (2 * psiChi4 (x * (1 + δ)) ^ 2 + 2 * psiChi4 x ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith) hint
          ((hi1.const_mul 2).add (hi0.const_mul 2)) hpt
    _ = 2 * (∫ x in X..2 * X, psiChi4 (x * (1 + δ)) ^ 2) + 2 * ∫ x in X..2 * X, psiChi4 x ^ 2 := by
        rw [intervalIntegral.integral_add (hi1.const_mul 2) (hi0.const_mul 2)]
        simp only [intervalIntegral.integral_const_mul]
    _ ≤ 2 * (5 * K * X ^ 2) + 2 * (K * X ^ 2) := by have := hK X hX; linarith
    _ = 12 * K * X ^ 2 := by ring

end LeanClassics.ChebyshevMod4
