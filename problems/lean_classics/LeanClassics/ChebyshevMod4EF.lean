/- rh-lab attribution notice: this file contains text from another repository.
* the hypothesis `hGRH` of `knapowski_turan_natural_density_false`, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
  file `FormalConjectures/Wikipedia/ChebyshevBias.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.ChebyshevMod4Prime
import LeanClassics.PiLiEF
import Zeta23.ThmE.MainChi
import Zeta23.ThmE.LocalCountChi
import Zeta23.WeilEF.ZeroSummability

/-!
# The explicit formula for `L(s, χ₄)` at Ingham's test function

Rung R1b of the mod-4 Chebyshev-bias ladder, file 2 of 3.

`Zeta23.ThmE.EF_lit_chi_L` (the Weil explicit formula for a primitive character, proved in `Zeta23`) at
`χ₄` (`chi4_isPrimitive`, modulus 4), applied to the test function `k_v` of `PiLiTest` and multiplied by
`c_v = v e^{−v/2}`, reads under GRH for `L(s, χ₄)`

  `Z_χ(v) + Σ_ρ m_ρ R_v(γ)/(1/2 + iγ) = c_v (Γ_χ,v − P_χ)`,

with `Z_χ(v) = Σ_ρ m_ρ e^{iγv} K̂(γ)/(1/2 + iγ)` (`Zchi`), the prime side `P_χ = Σ χ₄(k) Λ(k) φ(log k)` of
`ChebyshevMod4Prime`, and no pole terms. The Γ-term `c_v Γ_χ,v` tends to `0` by Riemann–Lebesgue, the
`R`-sum is `≤ 4 ε(v) Σ m/(1 + γ²)`. Hence:

* `eventually_re_Zchi_ge`: `race n ≤ K √n/log n` eventually ⇒ `Re Z_χ(v) ≥ −B` for all large `v`;
* `eventually_re_Zchi_le`: `race n ≥ −K √n/log n` eventually ⇒ `Re Z_χ(v) ≤ B` for all large `v`;

with `B` independent of `δ ∈ (0, 1]`.

The hypothesis `GRHchi4` is formal-conjectures' `hGRH` of `knapowski_turan_natural_density_false`, verbatim
(`chi4` unfolds to `ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)`). It is used only to put every zero on
`Re s = 1/2` (`gammaOf_eq`). The ordinate `γ = 0` (a zero at `s = 1/2`) is never excluded: every bound is
in terms of `‖1/2 + iγ‖` and `1 + γ²`.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.ChebyshevMod4

open LeanClassics.PiLiTest
open LeanClassics.PiLiEF (zterm rterm cv_mul_paperFT half_add_ne_zero half_le_norm_half_add
  norm_half_add_pos one_add_abs_le_norm abs_le_norm_half_add norm_cexp_I_mul_mul norm_rterm_le εv_nonneg
  prime_term L₁ log_div_le continuous_Khat continuous_half_add tendsto_paperFT_atTop integrable_kv
  tendsto_cv_mul)
open Zeta23 Zeta23.ThmE
open ArithmeticFunction (vonMangoldt)

/-! ### The hypothesis and the zero configuration -/

/-- **GRH for `L(s, χ₄)`**, formal-conjectures' hypothesis `hGRH` (ChebyshevBias.lean, `9097e2f9`):
every zero of `L(s, χ₄)` in the open critical strip lies on `Re s = 1/2`. -/
def GRHchi4 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction chi4 s = 0 → s.re = 1 / 2

lemma one_lt_four : 1 < 4 := by norm_num

/-- The nontrivial zeros of `L(s, χ₄)` with multiplicities (`Zeta23.ThmE.LZeros`). -/
abbrev Zc : ZeroConfig := LZeros (LSeam_of one_lt_four chi4_isPrimitive)

local notation "𝒵χ" => Zc.carrier

instance : Countable 𝒵χ := by
  have h : ∀ n : ℤ, (Zc.carrier ∩ {ρ | (n : ℝ) < ρ.im ∧ ρ.im ≤ n + 1}).Countable :=
    fun n => (Zc.finite_window n (n + 1)).countable
  refine (Set.Countable.mono ?_ (Set.countable_iUnion h)).to_subtype
  intro ρ hρ
  refine Set.mem_iUnion.mpr ⟨⌈ρ.im⌉ - 1, hρ, ?_, ?_⟩
  · push_cast; linarith [Int.ceil_lt_add_one ρ.im]
  · push_cast; linarith [Int.le_ceil ρ.im]

lemma mem_Zc {ρ : ℂ} (hρ : ρ ∈ 𝒵χ) :
    DirichletCharacter.LFunction chi4 ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := hρ

lemma re_eq_half (hGRH : GRHchi4) (ρ : 𝒵χ) : (ρ : ℂ).re = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := mem_Zc ρ.2
  exact hGRH _ h1 h2 h0

/-- Under GRH, `γ_ρ = (ρ − 1/2)/i` is the real ordinate. -/
lemma gammaOf_eq (hGRH : GRHchi4) (ρ : 𝒵χ) : gammaOf (ρ : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) := by
  have hre := re_eq_half hGRH ρ
  unfold gammaOf
  rw [Complex.div_I]
  apply Complex.ext <;> simp [hre]

/-- `Σ_ρ m_ρ/(1 + γ²)` converges (local count `localCountChi` + `zero_sum_inv_sq_gen`). -/
lemma summable_m_div (hGRH : GRHchi4) :
    Summable fun ρ : 𝒵χ => (Zc.mult (ρ : ℂ) : ℝ) / (1 + (ρ : ℂ).im ^ 2) := by
  obtain ⟨A₀, hA₀, hloc⟩ := localCountChi (χ := chi4) one_lt_four chi4_isPrimitive
  have hloc' : ∀ t : ℝ, (Zc.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
    intro t; rw [LZeros_N]; exact hloc t
  refine (Zeta23.WeilEF.zero_sum_inv_sq_gen Zc hA₀ hloc').congr fun ρ => ?_
  rw [gammaOf_eq hGRH ρ, Complex.normSq_ofReal, sq]

/-- `Z₂χ = Σ_ρ m_ρ/(1 + γ²)`. -/
def Z₂χ : ℝ := ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℝ) / (1 + (ρ : ℂ).im ^ 2)

lemma Z₂χ_nonneg : 0 ≤ Z₂χ := tsum_nonneg fun _ => by positivity

/-! ### `Z_χ(v)` and the remainder sum -/

/-- `Z_χ(v) = Σ_ρ m_ρ e^{iγv} K̂(γ)/(1/2 + iγ)`. -/
def Zchi (δ v : ℝ) : ℂ := ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * zterm δ v (ρ : ℂ).im

variable {δ v : ℝ}

lemma norm_zterm_le' (hδ : 0 < δ) (hδ1 : δ ≤ 1) {CK : ℝ} (hCK : ∀ γ : ℝ, ‖Khat δ γ‖ * γ ^ 2 ≤ CK)
    (γ : ℝ) : ‖zterm δ v γ‖ ≤ 2 * (Real.exp (1 / 2) + CK) / (1 + γ ^ 2) := by
  have h1 := norm_Khat_le hδ hδ1 γ
  have h2 := hCK γ
  have hn := half_le_norm_half_add γ
  have hK : ‖Khat δ γ‖ * (1 + γ ^ 2) ≤ Real.exp (1 / 2) + CK := by linarith
  rw [zterm, norm_div, norm_mul, norm_cexp_I_mul_mul, one_mul,
    div_le_div_iff₀ (norm_half_add_pos γ) (by positivity)]
  have h0 : 0 ≤ Real.exp (1 / 2) + CK := (by positivity : 0 ≤ ‖Khat δ γ‖ * (1 + γ ^ 2)).trans hK
  nlinarith [norm_nonneg (Khat δ γ)]

lemma summable_zterm (hGRH : GRHchi4) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (v : ℝ) :
    Summable fun ρ : 𝒵χ => (Zc.mult (ρ : ℂ) : ℂ) * zterm δ v (ρ : ℂ).im := by
  obtain ⟨CK, hCK⟩ := exists_Khat_bound hδ hδ1
  refine Summable.of_norm_bounded ((summable_m_div hGRH).mul_left (2 * (Real.exp (1 / 2) + CK)))
    fun ρ => ?_
  rw [norm_mul, Complex.norm_natCast]
  have h := norm_zterm_le' (v := v) hδ hδ1 hCK (ρ : ℂ).im
  calc (Zc.mult (ρ : ℂ) : ℝ) * ‖zterm δ v (ρ : ℂ).im‖
      ≤ (Zc.mult (ρ : ℂ) : ℝ) * (2 * (Real.exp (1 / 2) + CK) / (1 + (ρ : ℂ).im ^ 2)) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = 2 * (Real.exp (1 / 2) + CK) * ((Zc.mult (ρ : ℂ) : ℝ) / (1 + (ρ : ℂ).im ^ 2)) := by ring

lemma norm_zterm_eq' (γ v : ℝ) : ‖zterm δ v γ‖ = ‖zterm δ 0 γ‖ := by
  simp only [zterm, norm_div, norm_mul, norm_cexp_I_mul_mul]

lemma summable_norm_zterm (hGRH : GRHchi4) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Summable fun ρ : 𝒵χ => (Zc.mult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖ := by
  refine (summable_zterm hGRH hδ hδ1 0).norm.congr fun ρ => ?_
  rw [norm_mul, Complex.norm_natCast]

lemma norm_rterm_le' {Cσ c : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (γ : ℝ) :
    ‖rterm δ v γ‖ ≤ 4 * εv Cσ c v / (1 + γ ^ 2) := by
  have h := norm_rterm_le hC hσC hc1 hc hδ hδ1 hv γ
  have h2 := one_add_abs_le_norm γ
  rw [le_div_iff₀ (by positivity)]
  have hsq : 1 + γ ^ 2 ≤ (1 + |γ|) ^ 2 := by nlinarith [abs_nonneg γ, sq_abs γ]
  have : ‖rterm δ v γ‖ * ((1 + |γ|) * ((1 + |γ|) / 4)) ≤ εv Cσ c v :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
      (norm_nonneg _)) h
  nlinarith [norm_nonneg (rterm δ v γ)]

lemma norm_mrterm_le {Cσ c : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (ρ : 𝒵χ) :
    ‖(Zc.mult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im‖ ≤
      4 * εv Cσ c v * ((Zc.mult (ρ : ℂ) : ℝ) / (1 + (ρ : ℂ).im ^ 2)) := by
  rw [norm_mul, Complex.norm_natCast]
  have h := norm_rterm_le' hC hσC hc1 hc hδ hδ1 hv (ρ : ℂ).im
  calc (Zc.mult (ρ : ℂ) : ℝ) * ‖rterm δ v (ρ : ℂ).im‖
      ≤ (Zc.mult (ρ : ℂ) : ℝ) * (4 * εv Cσ c v / (1 + (ρ : ℂ).im ^ 2)) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by ring

lemma summable_rterm (hGRH : GRHchi4) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    Summable fun ρ : 𝒵χ => (Zc.mult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im := by
  obtain ⟨Cσ, hC, -, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  exact Summable.of_norm_bounded ((summable_m_div hGRH).mul_left (4 * εv Cσ c v))
    (norm_mrterm_le hC hσC hc1 hc hδ hδ1 hv)

lemma norm_tsum_rterm_le (hGRH : GRHchi4) {Cσ c : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ‖∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im‖ ≤ 4 * εv Cσ c v * Z₂χ := by
  have hb := norm_mrterm_le hC hσC hc1 hc hδ hδ1 hv
  have hs := (summable_m_div hGRH).mul_left (4 * εv Cσ c v)
  have hns : Summable fun ρ : 𝒵χ => ‖(Zc.mult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [Z₂χ, ← tsum_mul_left]
  exact hns.tsum_le_tsum hb hs

/-! ### Unpacking the explicit formula -/

lemma coeff_chi4 (n : ℕ) : coeff chi4 n = (c4 n : ℂ) := chi4_natCast_eq_c4 n

lemma prime_term_chi (hδ : 0 < δ) (n : ℕ) :
    ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (coeff chi4 n * kv δ v (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * kv δ v (-Real.log n)) =
      ((c4 n * vonMangoldt n * φ δ v (Real.log n) : ℝ) : ℂ) := by
  rw [coeff_chi4, Complex.conj_ofReal, ← mul_add, mul_left_comm, prime_term hδ n]
  push_cast; ring

lemma prime_tsum_chi (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑' n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (coeff chi4 n * kv δ v (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * kv δ v (-Real.log n)) =
      ((∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k * φ δ v (Real.log k) : ℝ) : ℂ) := by
  rw [tsum_congr (prime_term_chi hδ), Complex.ofReal_sum]
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_Icc, not_and_or] at hn
  rcases hn with h | h
  · exact absurd (Nat.zero_le n) h
  · have hlt : Real.exp (v + 1) < n := Nat.lt_of_floor_lt (not_le.mp h)
    have : v + 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (v + 1)])]; exact hlt
    rw [φ_eq_zero hδ fun hm => by linarith [hm.2]]; simp

/-- The Γ-factor bracket of `L(s, χ₄)` in `literatureRHSchi`: `Re ψ(1/4 + κ/2 + ir/2) + log(4/π)`. -/
def Gchi (r : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + ((parity chi4 : ℕ) : ℂ) / 2 + I * r / 2)).re + Real.log ((4 : ℕ) / π)

lemma parity_le_one : (parity chi4 : ℝ) ≤ 1 := by
  unfold parity; split_ifs <;> norm_num

lemma continuous_Gchi : Continuous Gchi := by
  unfold Gchi
  refine Continuous.add (Complex.continuous_re.comp ?_) continuous_const
  refine LeanClassics.Selberg.continuousOn_digamma.comp_continuous (by fun_prop) (fun r => ?_)
  show 0 < (1 / 4 + ((parity chi4 : ℕ) : ℂ) / 2 + I * r / 2).re
  simp only [Complex.add_re, Complex.div_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
  norm_num
  positivity

lemma Gchi_bound : ∃ Cd : ℝ, 0 < Cd ∧ ∀ r : ℝ, |Gchi r| ≤ Cd * Real.log (2 + |r|) := by
  obtain ⟨Cd, hC, h⟩ := Zeta23.WeilEF.digamma_growth_strip
  refine ⟨Cd + 2, by linarith, fun r => ?_⟩
  have hp0 : (0 : ℝ) ≤ (parity chi4 : ℝ) := Nat.cast_nonneg _
  have hp1 := parity_le_one
  have hre : (1 / 4 + ((parity chi4 : ℕ) : ℂ) / 2 + I * r / 2).re = 1 / 4 + (parity chi4 : ℝ) / 2 := by
    simp
  have hs := h (1 / 4 + ((parity chi4 : ℕ) : ℂ) / 2 + I * r / 2) (by rw [hre]; linarith)
    (by rw [hre]; linarith)
  have him : (1 / 4 + ((parity chi4 : ℕ) : ℂ) / 2 + I * (r : ℂ) / 2).im = r / 2 := by simp
  rw [him] at hs
  have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
  have hl1 : Real.log (2 + |r / 2|) ≤ Real.log (2 + |r|) :=
    Real.log_le_log (by positivity) (by rw [abs_div, abs_two]; linarith [abs_nonneg r])
  have hq : |Real.log ((4 : ℕ) / π)| ≤ 2 * Real.log (2 + |r|) := by
    have hpi := Real.pi_gt_three
    have h4 : (4 : ℕ) / π ≤ 4 := by
      rw [div_le_iff₀ Real.pi_pos]; push_cast; nlinarith
    have h1 : 1 ≤ ((4 : ℕ) : ℝ) / π := by
      rw [le_div_iff₀ Real.pi_pos]; push_cast; linarith [Real.pi_le_four]
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    have h4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2 : Real.log 2 ≤ Real.log (2 + |r|) := Real.log_le_log (by norm_num)
      (by linarith [abs_nonneg r])
    linarith [Real.log_le_log (by linarith) h4]
  unfold Gchi
  have hre' := Complex.abs_re_le_norm (Complex.digamma (1 / 4 + ((parity chi4 : ℕ) : ℂ) / 2 + I * r / 2))
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp hre', abs_le.mp hq]

/-- The Γ-term `Γ_χ,v = (1/2π) ∫ h_v(r) G_χ(r) dr`. -/
def Gvchi (δ v : ℝ) : ℂ := (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT (kv δ v) r * (Gchi r : ℂ)

/-- **The explicit formula multiplied by `c_v`, under GRH(χ₄).** -/
lemma ef_eq_chi (hGRH : GRHchi4) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    (cv v : ℂ) * (Gvchi δ v
      - ((∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k * φ δ v (Real.log k) : ℝ) : ℂ)) =
    Zchi δ v + ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im := by
  have hEF := (EF_lit_chi_L (χ := chi4) one_lt_four chi4_isPrimitive (kv δ v) contDiff_kv
    (hasCompactSupport_kv hδ hδ1 hv)).2
  have e : ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * paperFT (kv δ v) (gammaOf ρ) =
      literatureRHSchi (parity chi4) 4 (coeff chi4) (kv δ v) := hEF
  rw [literatureRHSchi, prime_tsum_chi hδ hδ1] at e
  have eG : (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT (kv δ v) r *
      ((((Complex.digamma (1 / 4 + ((parity chi4 : ℕ) : ℂ) / 2 + I * r / 2)).re +
        Real.log ((4 : ℕ) / π) : ℝ)) : ℂ) = Gvchi δ v := rfl
  rw [eG] at e
  rw [show Gvchi δ v - ((∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k *
      φ δ v (Real.log k) : ℝ) : ℂ) = -((∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k *
      φ δ v (Real.log k) : ℝ) : ℂ) + Gvchi δ v by ring, ← e, ← tsum_mul_left, Zchi,
    ← (summable_zterm hGRH hδ hδ1 v).tsum_add (summable_rterm hGRH hδ hδ1 hv)]
  refine tsum_congr fun ρ => ?_
  rw [gammaOf_eq hGRH ρ, ← mul_add, ← cv_mul_paperFT hδ hδ1 hv]
  ring

/-! ### The Γ-term tends to `0` -/

/-- `f_RL(r) = K̂(r) G_χ(r)/(1/2 + ir)`. -/
def fRLchi (δ r : ℝ) : ℂ := Khat δ r * (Gchi r : ℂ) / ((1 / 2 : ℂ) + I * r)

lemma continuous_Gchi_C : Continuous fun r : ℝ => (Gchi r : ℂ) :=
  Complex.continuous_ofReal.comp continuous_Gchi

lemma continuous_fRLchi (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Continuous (fRLchi δ) :=
  ((continuous_Khat hδ hδ1).mul continuous_Gchi_C).div continuous_half_add half_add_ne_zero

lemma norm_fRLchi_le {Cd : ℝ} (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |Gchi r| ≤ Cd * Real.log (2 + |r|)) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {CK : ℝ} (hCK : ∀ γ : ℝ, ‖Khat δ γ‖ * γ ^ 2 ≤ CK) (r : ℝ) :
    ‖fRLchi δ r‖ ≤ 2 * Cd * (Real.exp (1 / 2) + CK) * L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by
  have hK1 := norm_Khat_le hδ hδ1 r
  have hK2 := hCK r
  have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
  have hKr : ‖Khat δ r‖ * (1 + r ^ 2) ≤ Real.exp (1 / 2) + CK := by linarith
  have hw := log_div_le r
  have hn := half_le_norm_half_add r
  rw [fRLchi, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (norm_half_add_pos r)]
  have hr2 : 0 < 1 + r ^ 2 := by positivity
  have hG' : ‖Khat δ r‖ * |Gchi r| ≤ (Real.exp (1 / 2) + CK) * Cd *
      (Real.log (2 + |r|) / (1 + r ^ 2)) := by
    calc ‖Khat δ r‖ * |Gchi r| ≤ ‖Khat δ r‖ * (Cd * Real.log (2 + |r|)) :=
          mul_le_mul_of_nonneg_left (hG r) (norm_nonneg _)
      _ = ‖Khat δ r‖ * (1 + r ^ 2) * Cd * (Real.log (2 + |r|) / (1 + r ^ 2)) := by
          field_simp
      _ ≤ (Real.exp (1 / 2) + CK) * Cd * (Real.log (2 + |r|) / (1 + r ^ 2)) := by
          gcongr
  have hCK0 : 0 ≤ CK := (by positivity : 0 ≤ ‖Khat δ r‖ * r ^ 2).trans hK2
  have hpow : 0 ≤ (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by positivity
  calc ‖Khat δ r‖ * |Gchi r| ≤ (Real.exp (1 / 2) + CK) * Cd *
        (Real.log (2 + |r|) / (1 + r ^ 2)) := hG'
    _ ≤ (Real.exp (1 / 2) + CK) * Cd * (L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ))) := by gcongr
    _ ≤ 2 * Cd * (Real.exp (1 / 2) + CK) * L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) *
          ‖(1 / 2 : ℂ) + I * r‖ := by
        have hL : 0 ≤ L₁ := by unfold L₁; have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 3 by norm_num)
                               positivity
        have : 0 ≤ (Real.exp (1 / 2) + CK) * Cd * L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by
          positivity
        nlinarith

lemma integrable_fRLchi {Cd : ℝ} (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |Gchi r| ≤ Cd * Real.log (2 + |r|)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fRLchi δ) := by
  obtain ⟨CK, hCK⟩ := exists_Khat_bound hδ hδ1
  exact Integrable.mono' ((LeanClassics.Cramer.integrable_rpow_abs one_pos).const_mul _)
    (continuous_fRLchi hδ hδ1).aestronglyMeasurable
    (Eventually.of_forall fun r => norm_fRLchi_le hCd hG hδ hδ1 hCK r)

/-- `c_v |Γ_χ,v| ≤ |paperFT f_RL (v)| + 16 C_d L₁ ε(v)`. -/
lemma cv_norm_Gvchi_le {Cσ c Cd : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hCd : 0 < Cd) (hG : ∀ r : ℝ, |Gchi r| ≤ Cd * Real.log (2 + |r|))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    cv v * ‖Gvchi δ v‖ ≤ ‖paperFT (fRLchi δ) v‖ + 16 * Cd * L₁ * εv Cσ c v := by
  have hcv : 0 ≤ cv v := by unfold cv; have : 0 ≤ v := by linarith
                            positivity
  set F : ℝ → ℂ := fun r => (cv v : ℂ) * paperFT (kv δ v) r * (Gchi r : ℂ) with hF
  set A : ℝ → ℂ := fun r => fRLchi δ r * cexp (I * v * r) with hA
  set B : ℝ → ℂ := fun r => rterm δ v r * (Gchi r : ℂ) with hB
  have hFAB : ∀ r, F r = A r + B r := fun r => by
    simp only [hF, hA, hB, fRLchi]
    rw [cv_mul_paperFT hδ hδ1 hv, zterm]
    ring_nf
  have hFc : Continuous F :=
    (continuous_const.mul (Zeta23.Taper.continuous_paperFT_ofReal (integrable_kv hδ hδ1 hv))).mul
      continuous_Gchi_C
  have hAi : Integrable A := by
    refine (integrable_fRLchi hCd hG hδ hδ1).mul_bdd (c := 1) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · exact Eventually.of_forall fun r => by
        rw [show I * (v : ℂ) * r = ((v * r : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hAc : Continuous A := (continuous_fRLchi hδ hδ1).mul (by fun_prop)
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
    have hsq : 1 + r ^ 2 ≤ (1 + |r|) ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
    have hr : ‖rterm δ v r‖ * (1 + r ^ 2) ≤ 4 * εv Cσ c v := by
      have : ‖rterm δ v r‖ * ((1 + |r|) * ((1 + |r|) / 4)) ≤ εv Cσ c v :=
        le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
          (norm_nonneg _)) h1
      nlinarith [norm_nonneg (rterm δ v r)]
    have hpow : 0 ≤ (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by positivity
    calc ‖rterm δ v r‖ * |Gchi r|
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
  have hGv : (cv v : ℂ) * Gvchi δ v = (1 / (2 * π) : ℂ) * ∫ r, F r := by
    rw [Gvchi, mul_left_comm, ← EF.cintegral_const_mul]
    congr 2; ext r; simp only [hF]; ring
  have hint : ∫ r, F r = paperFT (fRLchi δ) v + ∫ r, B r := by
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
  calc cv v * ‖Gvchi δ v‖ = ‖(cv v : ℂ) * Gvchi δ v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcv]
    _ = ‖(1 / (2 * π) : ℂ)‖ * ‖paperFT (fRLchi δ) v + ∫ r, B r‖ := by rw [hGv, hint, norm_mul]
    _ ≤ 1 * (‖paperFT (fRLchi δ) v‖ + 16 * Cd * L₁ * εv Cσ c v) :=
        mul_le_mul hc2 ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ### The two one-sided bounds on `Re Z_χ` -/

/-- `|Re Z_χ(v) + c_v P_χ| ≤ c_v |Γ_χ,v| + 4 ε(v) Z₂χ`. -/
lemma abs_re_Zchi_add_le (hGRH : GRHchi4) {Cσ c : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    |(Zchi δ v).re + cv v * ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k *
      φ δ v (Real.log k)| ≤ cv v * ‖Gvchi δ v‖ + 4 * εv Cσ c v * Z₂χ := by
  have e := ef_eq_chi hGRH hδ hδ1 hv
  set P := ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k * φ δ v (Real.log k)
  set R := ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im
  have hZ : Zchi δ v = (cv v : ℂ) * Gvchi δ v - (((cv v * P : ℝ)) : ℂ) - R := by
    push_cast; linear_combination e.symm
  have hR : ‖R‖ ≤ 4 * εv Cσ c v * Z₂χ := norm_tsum_rterm_le hGRH hC hσC hc1 hc hδ hδ1 hv
  have hcv : 0 ≤ cv v := by unfold cv; have : 0 ≤ v := by linarith
                            positivity
  have hre : (Zchi δ v).re + cv v * P = ((cv v : ℂ) * Gvchi δ v - R).re := by
    rw [hZ]; simp only [Complex.sub_re, Complex.ofReal_re]; ring
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcv]
  linarith

lemma tendsto_errors (Cσ c Cd : ℝ) (δ : ℝ) :
    Tendsto (fun v : ℝ => (‖paperFT (fRLchi δ) v‖ + 16 * Cd * L₁ * εv Cσ c v) + 4 * εv Cσ c v * Z₂χ)
      atTop (𝓝 0) := by
  have h2 := (tendsto_paperFT_atTop (fRLchi δ)).norm
  have h3 := tendsto_εv Cσ c
  have := (h2.add (h3.const_mul (16 * Cd * L₁))).add ((h3.const_mul 4).mul_const Z₂χ)
  simpa using this

/-- **Under GRH(χ₄), `race n ≤ K √n/log n` eventually forces `Re Z_χ(v) ≥ −B` for all large `v`**,
with `B` independent of `δ ∈ (0, 1]`. -/
theorem eventually_re_Zchi_ge (hGRH : GRHchi4) {K : ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, race n ≤ K * √(n : ℝ) / Real.log n) :
    ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, -B ≤ (Zchi δ v).re := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := prime_side_chi_le hr
  obtain ⟨Cσ, hC, -, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := Gchi_bound
  refine ⟨C₀ + 1, fun δ hδ hδ1 => ?_⟩
  filter_upwards [eventually_ge_atTop V₀, (tendsto_errors Cσ c Cd δ).eventually (ge_mem_nhds zero_lt_one)]
    with v hv hUv
  have hv2 : 2 ≤ v := hV₀.trans hv
  have h := abs_re_Zchi_add_le hGRH hC hσC hc1 hc hδ hδ1 hv2
  have hΓ := cv_norm_Gvchi_le hC hσC hc1 hc hCd hG hδ hδ1 hv2
  have hP' := hP δ v hδ hδ1 hv
  linarith [neg_abs_le ((Zchi δ v).re + cv v * ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊,
    c4 k * vonMangoldt k * φ δ v (Real.log k))]

/-- **Under GRH(χ₄), `race n ≥ −K √n/log n` eventually forces `Re Z_χ(v) ≤ B` for all large `v`**,
with `B` independent of `δ ∈ (0, 1]`. -/
theorem eventually_re_Zchi_le (hGRH : GRHchi4) {K : ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, -(K * √(n : ℝ) / Real.log n) ≤ race n) :
    ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, (Zchi δ v).re ≤ B := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := prime_side_chi_ge hr
  obtain ⟨Cσ, hC, -, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := Gchi_bound
  refine ⟨C₀ + 1, fun δ hδ hδ1 => ?_⟩
  filter_upwards [eventually_ge_atTop V₀, (tendsto_errors Cσ c Cd δ).eventually (ge_mem_nhds zero_lt_one)]
    with v hv hUv
  have hv2 : 2 ≤ v := hV₀.trans hv
  have h := abs_re_Zchi_add_le hGRH hC hσC hc1 hc hδ hδ1 hv2
  have hΓ := cv_norm_Gvchi_le hC hσC hc1 hc hCd hG hδ hδ1 hv2
  have hP' := hP δ v hδ hδ1 hv
  linarith [le_abs_self ((Zchi δ v).re + cv v * ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊,
    c4 k * vonMangoldt k * φ δ v (Real.log k))]

end LeanClassics.ChebyshevMod4
