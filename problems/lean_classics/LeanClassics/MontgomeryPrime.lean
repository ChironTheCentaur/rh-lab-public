import LeanClassics.MontgomeryEF
import LeanClassics.DensityMV

/-!
# Pair correlation, rung 2: the prime side

Two inputs for the mean square of Montgomery's Dirichlet polynomial
`P(t) = ∑_n Λ(n) n^{−1/2} g(log n − L) n^{−it}` (`MontgomeryEF`).

* `prime_sq_sum_rh`: under RH there is an absolute `K` such that for every `φ ∈ C²` supported in `[−a, a]`
  and `L > a`,

    `‖∑_n Λ(n) log n / n · φ(log n − L) − (L ∫ φ + ∫ v φ(v) dv)‖ ≤ ‖G_L‖_{C²} (K + 2 e^a e^{−L/2})`,

  with `G_L(v) = (v + L) e^{−(v+L)/2} φ(v)` (`WL`) and `‖·‖_{C²} = ‖·‖₁ + ‖·''‖₁` (`MontgomeryEF.Ng`).
  Proof: `MontgomeryEF.montgomery_identity` at `t = 0` for `G_L`, whose prime side is exactly the sum on the
  left and whose pole term `ĥ(−i/2)` is exactly `∫ u φ(u − L) du`; the other pole term, the Γ-term and (under
  RH, through `Selberg.zero_kernel_bound` at `t = 0`) the zero sum are `O(‖G_L‖_{C²})`. No Abel summation and
  no prime number theorem are used: the explicit formula is the prime number theorem here.
* `abs_integral_norm_sq_sum_sub_le`: the Montgomery–Vaughan mean value theorem of `Density`, two-sided:
  `|∫_a^b |∑ x_r e^{iλ_r t}|² dt − (b − a) ∑ |x_r|²| ≤ 26 ∑ |x_r|²/δ_r`.
-/

open Complex Filter Topology MeasureTheory Set
open scoped ArithmeticFunction

noncomputable section

namespace LeanClassics.MontgomeryPrime

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.MontgomeryEF

local notation "C" => zetaZeroConfig.carrier

/-! ### The weight `G_L` -/

/-- `G_L(v) = (v + L) e^{−(v+L)/2} φ(v)`. -/
def WL (φ : ℝ → ℂ) (L : ℝ) (v : ℝ) : ℂ := (((v + L) * Real.exp (-((v + L) / 2)) : ℝ) : ℂ) * φ v

variable {φ : ℝ → ℂ} {a L : ℝ}

lemma contDiff_WL (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 2 (WL φ L) := by
  have h : ContDiff ℝ 2 (fun v : ℝ => (v + L) * Real.exp (-((v + L) / 2))) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h).mul hφ

lemma WL_supp (hsupp : ∀ v, φ v ≠ 0 → |v| ≤ a) (v : ℝ) (h : WL φ L v ≠ 0) : |v| ≤ a :=
  hsupp v (right_ne_zero_of_mul h)

lemma exp_neg_log_half {n : ℕ} (hn : 1 ≤ n) : Real.exp (-(Real.log n / 2)) = 1 / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0, Real.exp_neg, one_div]
  congr 2; ring

/-- The prime side of the identity for `G_L` at `t = 0`. -/
lemma prime_term (n : ℕ) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (WL φ L (Real.log n - L) * cexp (-(I * ((0 : ℝ) : ℂ) * Real.log n)))
      = ((ArithmeticFunction.vonMangoldt n * Real.log n / n : ℝ) : ℂ) * φ (Real.log n - L) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs := exp_neg_log_half hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  unfold WL
  rw [sub_add_cancel, hs]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  have e : ArithmeticFunction.vonMangoldt n / Real.sqrt n * (Real.log n * (1 / Real.sqrt n))
      = ArithmeticFunction.vonMangoldt n * Real.log n / n := by
    calc ArithmeticFunction.vonMangoldt n / Real.sqrt n * (Real.log n * (1 / Real.sqrt n))
        = ArithmeticFunction.vonMangoldt n * Real.log n / (Real.sqrt n * Real.sqrt n) := by ring
      _ = _ := by rw [hsq]
  rw [← e]; push_cast; ring

/-- The pole term `ĥ(−i/2)` for `G_L` is `∫ u φ(u − L) du`. -/
lemma pole_term (hφ : ContDiff ℝ 2 φ) (hsupp : ∀ v, φ v ≠ 0 → |v| ≤ a) :
    paperFT (MontgomeryEF.mk (WL φ L) L 0) (-I / 2) = (L : ℂ) * (∫ v : ℝ, φ v) + ∫ v : ℝ, (v : ℂ) * φ v := by
  have hpt : ∀ u : ℝ, mk (WL φ L) L 0 u * cexp (I * (-I / 2) * u) = (u : ℂ) * φ (u - L) := by
    intro u
    unfold MontgomeryEF.mk WL
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    rw [sub_add_cancel, show I * (-I / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) by
      push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp]
    have he : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by rw [← Real.exp_add]; simp
    calc ((u * Real.exp (-(u / 2)) : ℝ) : ℂ) * φ (u - L) * ((Real.exp (u / 2) : ℝ) : ℂ)
        = ((u * (Real.exp (-(u / 2)) * Real.exp (u / 2)) : ℝ) : ℂ) * φ (u - L) := by push_cast; ring
      _ = (u : ℂ) * φ (u - L) := by rw [he, mul_one]
  rw [paperFT_def]
  simp_rw [hpt]
  have hshift := integral_sub_right_eq_self (μ := volume) (fun v : ℝ => ((v + L : ℝ) : ℂ) * φ v) L
  simp only [sub_add_cancel] at hshift
  rw [hshift]
  have hc : HasCompactSupport φ := Zeta23.hasCompactSupport_of_support_subset_abs hsupp
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hvi : Integrable fun v : ℝ => (v : ℂ) * φ v :=
    ((Complex.continuous_ofReal.mul hφ.continuous)).integrable_of_hasCompactSupport hc.mul_left
  have e : (fun v : ℝ => ((v + L : ℝ) : ℂ) * φ v) = fun v : ℝ => (v : ℂ) * φ v + (L : ℂ) * φ v := by
    funext v; push_cast; ring
  rw [e, integral_add hvi (hi.const_mul _), integral_const_mul]
  ring

/-! ### `‖G_L‖_{C²} = O((1 + L) e^{−L/2})` -/

lemma integrable_norm_of_cs {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable fun v => ‖f v‖ := (hf.integrable_of_hasCompactSupport hc).norm

/-- `‖c (f + L h)‖_{C²} ≤ |c| (‖f‖_{C²} + |L| ‖h‖_{C²})`. -/
lemma Ng_comb {f h : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (hfc : HasCompactSupport f)
    (hhc : HasCompactSupport h) (c L : ℝ) :
    Ng (fun v => (c : ℂ) * (f v + (L : ℂ) * h v)) ≤ |c| * (Ng f + |L| * Ng h) := by
  have hd1 : deriv (fun v => (c : ℂ) * (f v + (L : ℂ) * h v))
      = fun v => (c : ℂ) * (deriv f v + (L : ℂ) * deriv h v) := by
    funext v
    have h1 := ((hf.differentiable (by norm_num) v).hasDerivAt.add
      ((hh.differentiable (by norm_num) v).hasDerivAt.const_mul (L : ℂ))).const_mul (c : ℂ)
    exact h1.deriv
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hh1 : ContDiff ℝ 1 (deriv h) := hh.deriv'
  have hd2 : deriv (deriv (fun v => (c : ℂ) * (f v + (L : ℂ) * h v)))
      = fun v => (c : ℂ) * (deriv (deriv f) v + (L : ℂ) * deriv (deriv h) v) := by
    rw [hd1]
    funext v
    have h1 := ((hf1.differentiable (by norm_num) v).hasDerivAt.add
      ((hh1.differentiable (by norm_num) v).hasDerivAt.const_mul (L : ℂ))).const_mul (c : ℂ)
    exact h1.deriv
  have hf2c : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv le_rfl
  have hh2c : Continuous (deriv (deriv h)) := hh.deriv'.continuous_deriv le_rfl
  have i0f := integrable_norm_of_cs hf.continuous hfc
  have i0h := integrable_norm_of_cs hh.continuous hhc
  have i2f := integrable_norm_of_cs hf2c hfc.deriv.deriv
  have i2h := integrable_norm_of_cs hh2c hhc.deriv.deriv
  have key : ∀ (F H : ℝ → ℂ), Integrable (fun v => ‖F v‖) → Integrable (fun v => ‖H v‖) →
      Continuous F → Continuous H →
      ∫ v, ‖(c : ℂ) * (F v + (L : ℂ) * H v)‖ ≤ |c| * ((∫ v, ‖F v‖) + |L| * ∫ v, ‖H v‖) := by
    intro F H iF iH cF cH
    have hb : ∀ v, ‖(c : ℂ) * (F v + (L : ℂ) * H v)‖ ≤ |c| * (‖F v‖ + |L| * ‖H v‖) := by
      intro v
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hi : Integrable fun v => |c| * (‖F v‖ + |L| * ‖H v‖) := (iF.add (iH.const_mul _)).const_mul _
    calc ∫ v, ‖(c : ℂ) * (F v + (L : ℂ) * H v)‖ ≤ ∫ v, |c| * (‖F v‖ + |L| * ‖H v‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
            (Eventually.of_forall hb)
      _ = |c| * ((∫ v, ‖F v‖) + |L| * ∫ v, ‖H v‖) := by
          rw [integral_const_mul, integral_add iF (iH.const_mul _), integral_const_mul]
  unfold Ng
  rw [hd2]
  have k0 := key f h i0f i0h hf.continuous hh.continuous
  have k2 := key _ _ i2f i2h hf2c hh2c
  have : |c| * ((∫ v, ‖f v‖) + |L| * ∫ v, ‖h v‖) + |c| * ((∫ v, ‖deriv (deriv f) v‖)
      + |L| * ∫ v, ‖deriv (deriv h) v‖) = |c| * ((∫ u, ‖f u‖) + (∫ u, ‖deriv (deriv f) u‖)
      + |L| * ((∫ u, ‖h u‖) + ∫ u, ‖deriv (deriv h) u‖)) := by ring
  linarith

/-- `A(v) = v e^{−v/2} φ(v)`. -/
def Aw (φ : ℝ → ℂ) (v : ℝ) : ℂ := ((v * Real.exp (-(v / 2)) : ℝ) : ℂ) * φ v

/-- `B(v) = e^{−v/2} φ(v)`. -/
def Bw (φ : ℝ → ℂ) (v : ℝ) : ℂ := ((Real.exp (-(v / 2)) : ℝ) : ℂ) * φ v

/-- `‖G_L‖_{C²} ≤ e^{−L/2} (‖A‖_{C²} + L ‖B‖_{C²})` for `L ≥ 0`. -/
theorem Ng_WL_le (hφ : ContDiff ℝ 2 φ) (hsupp : ∀ v, φ v ≠ 0 → |v| ≤ a) (hL : 0 ≤ L) :
    Ng (WL φ L) ≤ Real.exp (-(L / 2)) * (Ng (Aw φ) + L * Ng (Bw φ)) := by
  have hc : HasCompactSupport φ := Zeta23.hasCompactSupport_of_support_subset_abs hsupp
  have hA : ContDiff ℝ 2 (Aw φ) := by
    have h : ContDiff ℝ 2 (fun v : ℝ => v * Real.exp (-(v / 2))) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h).mul hφ
  have hB : ContDiff ℝ 2 (Bw φ) := by
    have h : ContDiff ℝ 2 (fun v : ℝ => Real.exp (-(v / 2))) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h).mul hφ
  have e : WL φ L = fun v => ((Real.exp (-(L / 2)) : ℝ) : ℂ) * (Aw φ v + (L : ℂ) * Bw φ v) := by
    funext v
    unfold WL Aw Bw
    have : Real.exp (-((v + L) / 2)) = Real.exp (-(L / 2)) * Real.exp (-(v / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; push_cast; ring
  rw [e]
  have := Ng_comb hA hB hc.mul_left hc.mul_left (Real.exp (-(L / 2))) L
  rwa [abs_of_pos (Real.exp_pos _), abs_of_nonneg hL] at this

open ArithmeticFunction in
/-- **The prime square sum under RH.** There is an absolute `K` such that for every `φ ∈ C²` supported in
`[−a, a]` and `L > a`,
`‖∑_n Λ(n) log n/n · φ(log n − L) − (L ∫ φ + ∫ v φ(v) dv)‖ ≤ ‖G_L‖_{C²} (K + 2 e^a e^{−L/2})`. -/
theorem prime_sq_sum_rh (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ : ℝ → ℂ} {a L : ℝ}, ContDiff ℝ 2 φ → 0 ≤ a → (∀ v, φ v ≠ 0 → |v| ≤ a) → a < L →
      ‖(∑' n : ℕ, ((Λ n * Real.log n / n : ℝ) : ℂ) * φ (Real.log n - L))
          - ((L : ℂ) * (∫ v : ℝ, φ v) + ∫ v : ℝ, (v : ℂ) * φ v)‖
        ≤ Ng (WL φ L) * (K + 2 * Real.exp a * Real.exp (-(L / 2))) := by
  obtain ⟨CK, hCK0, hCK⟩ := Selberg.zero_kernel_bound hRH
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨CK * Real.log 3 + KG, add_nonneg (mul_nonneg hCK0 hl3) KG_nonneg, ?_⟩
  intro φ a L hφ ha hsupp hL
  have hg := contDiff_WL (L := L) hφ
  have hs := WL_supp (L := L) hsupp
  have hid := montgomery_identity hg hs hL 0
  rw [tsum_congr (prime_term (φ := φ) (L := L)), pole_term hφ hsupp] at hid
  set N := Ng (WL φ L)
  have hN : 0 ≤ N := Ng_nonneg _
  set Z := ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) *
    (cexp (I * (gammaOf ρ - ((0 : ℝ) : ℂ)) * L) * paperFT (WL φ L) (gammaOf ρ - ((0 : ℝ) : ℂ))) with hZdef
  -- the zero sum, under RH
  have hterm : ∀ ρ : C, ‖(zeroMult (ρ : ℂ) : ℂ) *
      (cexp (I * (gammaOf ρ - ((0 : ℝ) : ℂ)) * L) * paperFT (WL φ L) (gammaOf ρ - ((0 : ℝ) : ℂ)))‖
        ≤ N * Selberg.kz 0 ρ := by
    intro ρ
    have e : gammaOf (ρ : ℂ) - ((0 : ℝ) : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) := by
      rw [VonKoch.gammaOf_eq_of_rh hRH ρ]; simp
    rw [e, norm_mul, norm_mul, Complex.norm_natCast]
    have h1 : ‖cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (L : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have h2 := Zeta23.EF.norm_paperFT_mul_one_add_sq_le hg hs (ρ : ℂ).im
    rw [h1, one_mul]
    unfold Selberg.kz
    have hpos : 0 < 1 + (0 - (ρ : ℂ).im) ^ 2 := by positivity
    rw [show (0 - (ρ : ℂ).im) ^ 2 = (ρ : ℂ).im ^ 2 by ring] at hpos ⊢
    rw [mul_div_assoc', le_div_iff₀ hpos]
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT (WL φ L) (((ρ : ℂ).im : ℝ) : ℂ)‖ * (1 + (ρ : ℂ).im ^ 2)
        = (zeroMult (ρ : ℂ) : ℝ) * (‖paperFT (WL φ L) (((ρ : ℂ).im : ℝ) : ℂ)‖ * (1 + (ρ : ℂ).im ^ 2)) := by ring
      _ ≤ (zeroMult (ρ : ℂ) : ℝ) * N := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = N * (zeroMult (ρ : ℂ) : ℝ) := by ring
  obtain ⟨hks, hkb⟩ := hCK 0
  rw [abs_zero, zero_add] at hkb
  have hsumN : Summable fun ρ : C => N * Selberg.kz 0 ρ := hks.mul_left N
  have hns := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumN
  have hZ : ‖Z‖ ≤ N * (CK * Real.log 3) := by
    refine (norm_tsum_le_tsum_norm hns).trans ?_
    refine (hns.tsum_le_tsum hterm hsumN).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hkb hN
  -- the other pole term and the Γ-term
  have hp1 : ‖paperFT (MontgomeryEF.mk (WL φ L) L 0) (I / 2)‖ ≤ Real.exp (-(L / 2)) * (2 * Real.exp a * N) := by
    have := norm_paperFT_mk_pole (L := L) (t := 0) hg ha hs (z := I / 2) (by simp) (by simp; norm_num)
    convert this using 2
    · simp; ring_nf
    · simp [N]
  have hΓ := norm_gamma_term_le hg ha hs hL 0
  set Pr := ∑' n : ℕ, ((Λ n * Real.log n / n : ℝ) : ℂ) * φ (Real.log n - L)
  set M := (L : ℂ) * (∫ v : ℝ, φ v) + ∫ v : ℝ, (v : ℂ) * φ v
  set Γt := (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (MontgomeryEF.mk (WL φ L) L 0) r
    * (Zeta23.EF.gammaBracket r : ℂ)
  have e : Pr - M = paperFT (MontgomeryEF.mk (WL φ L) L 0) (I / 2) + Γt - Z := by
    rw [← sub_eq_zero]; rw [← sub_eq_zero] at hid; rw [← hid]; ring
  rw [e]
  have h3 := norm_sub_le (paperFT (MontgomeryEF.mk (WL φ L) L 0) (I / 2) + Γt) Z
  have h4 := norm_add_le (paperFT (MontgomeryEF.mk (WL φ L) L 0) (I / 2)) Γt
  nlinarith [Real.exp_pos (-(L / 2)), Real.exp_pos a]

/-! ### `Λ(n)²` against `Λ(n) log n` -/

open ArithmeticFunction in
/-- `∑_{n ≤ X} (Λ(n) log n − Λ(n)²) ≤ log X · 2√X log X`: the two agree on primes, and the prime powers with
exponent `≥ 2` carry `ψ(X) − θ(X) ≤ 2√X log X` (Mathlib's `Chebyshev.psi_sub_theta_le`). -/
lemma sum_defect_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n * Real.log n - Λ n ^ 2)
      ≤ Real.log X * (2 * Real.sqrt X * Real.log X) := by
  have hpt : ∀ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      Λ n * Real.log n - Λ n ^ 2 ≤ if n.Prime then 0 else Λ n * Real.log X := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
    split_ifs with hp
    · rw [vonMangoldt_apply_prime hp]; ring_nf; rfl
    · have h0 : 0 ≤ Λ n := vonMangoldt_nonneg
      have hl := Real.log_le_log (by linarith) hnX
      nlinarith [sq_nonneg (Λ n)]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.sum_mul]
  have hpsi : Chebyshev.psi X - Chebyshev.theta X
      = ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime), Λ n := by
    unfold Chebyshev.psi Chebyshev.theta
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊) Nat.Prime]
    have : ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime, Λ n
        = ∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime, Real.log p :=
      Finset.sum_congr rfl fun p hp => vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    rw [this]; ring
  rw [← hpsi, mul_comm]
  exact mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hX) (Real.log_nonneg hX)

variable {g : ℝ → ℂ} {M : ℝ}

lemma supp_window (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) {n : ℕ} (h : g (Real.log n - L) ≠ 0) (hn : 1 ≤ n) :
    Real.exp (L - a) ≤ n ∧ (n : ℝ) ≤ Real.exp (L + a) := by
  have h1 := abs_le.mp (hsupp _ h)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [← Real.exp_log hn0]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hn0]; exact Real.exp_le_exp.mpr (by linarith)

open ArithmeticFunction in
/-- The defect `∑_n (Λ(n) log n − Λ(n)²)/n · ‖g(log n − L)‖²` is `O(M² (L + a)² e^{−L/2})`. -/
theorem defect_le (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hM : ∀ v, ‖g v‖ ≤ M) (ha : 0 ≤ a) (hL : a < L) :
    ∑' n : ℕ, (Λ n * Real.log n - Λ n ^ 2) / n * ‖g (Real.log n - L)‖ ^ 2
      ≤ M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))) := by
  set X := Real.exp (L + a)
  have hX : 1 ≤ X := Real.one_le_exp (by linarith)
  have hsub : ∀ n ∉ Finset.Ioc 0 ⌊X⌋₊,
      (Λ n * Real.log n - Λ n ^ 2) / n * ‖g (Real.log n - L)‖ ^ 2 = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    by_cases hg : g (Real.log n - L) = 0
    · simp [hg]
    exfalso; apply hn
    rw [Finset.mem_Ioc]
    exact ⟨hpos, Nat.le_floor (supp_window hsupp hg hpos).2⟩
  rw [tsum_eq_sum hsub]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hpt : ∀ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n * Real.log n - Λ n ^ 2) / n * ‖g (Real.log n - L)‖ ^ 2
      ≤ (Λ n * Real.log n - Λ n ^ 2) * (M ^ 2 * Real.exp (-(L - a))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hd : 0 ≤ Λ n * Real.log n - Λ n ^ 2 := by
      have := vonMangoldt_le_log (n := n); have := vonMangoldt_nonneg (n := n); nlinarith
    by_cases hg : g (Real.log n - L) = 0
    · rw [hg, norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    have hw := (supp_window hsupp hg hn1).1
    have hinv : 1 / (n : ℝ) ≤ Real.exp (-(L - a)) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hw
    have hg2 : ‖g (Real.log n - L)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
    calc (Λ n * Real.log n - Λ n ^ 2) / n * ‖g (Real.log n - L)‖ ^ 2
        = (Λ n * Real.log n - Λ n ^ 2) * ((1 / n) * ‖g (Real.log n - L)‖ ^ 2) := by ring
      _ ≤ (Λ n * Real.log n - Λ n ^ 2) * (Real.exp (-(L - a)) * M ^ 2) := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_mul]
  have hs := sum_defect_le hX
  have hlog : Real.log X = L + a := Real.log_exp _
  have hsq : Real.sqrt X = Real.exp ((L + a) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
  rw [hlog, hsq] at hs
  have hc : 0 ≤ M ^ 2 * Real.exp (-(L - a)) := by positivity
  calc (∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n * Real.log n - Λ n ^ 2)) * (M ^ 2 * Real.exp (-(L - a)))
      ≤ ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))) * (M ^ 2 * Real.exp (-(L - a))) :=
        mul_le_mul_of_nonneg_right hs hc
    _ = _ := by ring

/-! ### The diagonal of the mean square -/

open ArithmeticFunction in
/-- **The diagonal under RH.** There is an absolute `K` such that for `g ∈ C²` supported in `[−a, a]` with
`‖g‖ ≤ M` and `L > a`, with `φ = ‖g‖²`,
  `|∑_n Λ(n)²/n ‖g(log n − L)‖² − (L ∫ ‖g‖² + ∫ v ‖g(v)‖² dv)|
     ≤ ‖G_L‖_{C²} (K + 2 e^a e^{−L/2}) + M² e^{a−L} (L + a) · 2 e^{(L+a)/2} (L + a)`. -/
theorem diag_rh (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g : ℝ → ℂ} {a L M : ℝ}, ContDiff ℝ 2 g → 0 ≤ a → (∀ v, g v ≠ 0 → |v| ≤ a) →
      (∀ v, ‖g v‖ ≤ M) → a < L →
      |(∑' n : ℕ, Λ n ^ 2 / n * ‖g (Real.log n - L)‖ ^ 2)
          - (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)|
        ≤ Ng (WL (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
          + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))) := by
  obtain ⟨K, hK0, hK⟩ := prime_sq_sum_rh hRH
  refine ⟨K, hK0, ?_⟩
  intro g a L M hg ha hsupp hM hL
  set φ : ℝ → ℂ := fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ) with hφdef
  have hφe : φ = fun v => g v * (starRingEnd ℂ) (g v) := by
    funext v; rw [hφdef, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hφ : ContDiff ℝ 2 φ := by
    rw [hφe]; exact hg.mul (Complex.conjCLE.contDiff.comp hg)
  have hφs : ∀ v, φ v ≠ 0 → |v| ≤ a := by
    intro v hv; refine hsupp v fun h => hv ?_; simp [hφdef, h]
  have h1 := hK hφ ha hφs hL
  -- to real numbers
  set X := Real.exp (L + a)
  set N := ⌊X⌋₊
  have hzero : ∀ n : ℕ, n ∉ Finset.range (N + 1) → g (Real.log n - L) = 0 := by
    intro n hn
    by_contra hgn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hn
    have h2 : n ≤ N := Nat.le_floor (supp_window hsupp hgn hpos).2
    simp at hn; omega
  have hsum : ∀ F : ℕ → ℝ, Summable fun n : ℕ => F n * ‖g (Real.log n - L)‖ ^ 2 := fun F =>
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by rw [hzero n hn]; simp
  have hc1 : ∑' n : ℕ, ((Λ n * Real.log n / n : ℝ) : ℂ) * φ (Real.log n - L)
      = ((∑' n : ℕ, Λ n * Real.log n / n * ‖g (Real.log n - L)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun n => ?_; simp [hφdef]
  have hc2 : ∫ v : ℝ, φ v = ((∫ v : ℝ, ‖g v‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  have hc3 : ∫ v : ℝ, (v : ℂ) * φ v = ((∫ v : ℝ, v * ‖g v‖ ^ 2 : ℝ) : ℂ) := by
    refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans
      (integral_ofReal (𝕜 := ℂ) (f := fun v : ℝ => v * ‖g v‖ ^ 2))
    simp [hφdef]
  rw [hc1, hc2, hc3] at h1
  set S1 := ∑' n : ℕ, Λ n * Real.log n / n * ‖g (Real.log n - L)‖ ^ 2
  set Mn := L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2
  have h1' : |S1 - Mn| ≤ Ng (WL φ L) * (K + 2 * Real.exp a * Real.exp (-(L / 2))) := by
    have e : ((S1 : ℝ) : ℂ) - ((L : ℂ) * ((∫ v : ℝ, ‖g v‖ ^ 2 : ℝ) : ℂ) + ((∫ v : ℝ, v * ‖g v‖ ^ 2 : ℝ) : ℂ))
        = ((S1 - Mn : ℝ) : ℂ) := by simp only [Mn]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  -- the defect
  have hD := defect_le hsupp hM ha hL
  set S2 := ∑' n : ℕ, Λ n ^ 2 / n * ‖g (Real.log n - L)‖ ^ 2
  have hdef : S1 - S2 = ∑' n : ℕ, (Λ n * Real.log n - Λ n ^ 2) / n * ‖g (Real.log n - L)‖ ^ 2 := by
    rw [← (hsum fun n => Λ n * Real.log n / n).tsum_sub (hsum fun n => Λ n ^ 2 / n)]
    refine tsum_congr fun n => ?_; ring
  have hD0 : 0 ≤ ∑' n : ℕ, (Λ n * Real.log n - Λ n ^ 2) / n * ‖g (Real.log n - L)‖ ^ 2 := by
    refine tsum_nonneg fun n => ?_
    have := vonMangoldt_le_log (n := n); have := vonMangoldt_nonneg (n := n)
    have : 0 ≤ Λ n * Real.log n - Λ n ^ 2 := by nlinarith
    positivity
  rw [abs_le] at h1' ⊢
  constructor <;> linarith [h1'.1, h1'.2]

/-! ### The Montgomery–Vaughan mean value theorem, two-sided

The proof is `Density.integral_norm_sq_sum_le`'s, which bounds the off-diagonal part in absolute value; only the
last step differs. -/

section MV

open LeanClassics.Density LeanClassics.ZetaMeanSquare

/-- `|∫_a^b |∑ x_r e^{iλ_r t}|² dt − (b − a) ∑ |x_r|²| ≤ 26 ∑ |x_r|²/δ_r` for `δ_r`-separated frequencies. -/
theorem abs_integral_norm_sq_sum_sub_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    {freq δ : ι → ℝ} (hinj : Function.Injective freq) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) {a b : ℝ} :
    |(∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2) - (b - a) * ∑ r, ‖x r‖ ^ 2| ≤
      26 * ∑ r, ‖x r‖ ^ 2 / δ r := by
  set X := ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2
  have hX : (X : ℂ) = ∑ m, ∑ n, x m * (starRingEnd ℂ) (x n) *
      ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [sq_norm_sum']
    rw [intervalIntegral.integral_finsetSum fun m _ => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
      · refine Finset.sum_congr rfl fun n _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · exact (continuous_term _ _).intervalIntegrable _ _
    · exact (continuous_finsetSum _ fun n _ => continuous_term _ _).intervalIntegrable _ _
  set y : ℝ → ι → ℂ := fun u r => x r * cexp ((freq r : ℂ) * u * I) with hy
  set B : ℝ → ℂ := fun u => ∑ r, ∑ s, if r = s then (0 : ℂ) else
    y u r * (starRingEnd ℂ) (y u s) / ((freq r - freq s : ℝ) : ℂ) with hB
  have hyn : ∀ u r, ‖y u r‖ = ‖x r‖ := fun u r => by
    simp only [hy, norm_mul, norm_cexp_mul, mul_one]
  have hBle : ∀ u, ‖B u‖ ≤ 13 * ∑ r, ‖x r‖ ^ 2 / δ r := fun u => by
    have := Zeta23.MV.mvDiag_thirteen ι freq δ (y u) hinj hδ hsep
    simpa [hB, hyn] using this
  have hyy : ∀ u m n, y u m * (starRingEnd ℂ) (y u n) =
      x m * (starRingEnd ℂ) (x n) * cexp (((freq m - freq n : ℝ) : ℂ) * u * I) := by
    intro u m n
    simp only [hy, map_mul]
    rw [← exp_mul_conj]; ring
  have hoff : ∀ m n, m ≠ n → x m * (starRingEnd ℂ) (x n) *
      ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) =
      (y b m * (starRingEnd ℂ) (y b n) / ((freq m - freq n : ℝ) : ℂ) -
        y a m * (starRingEnd ℂ) (y a n) / ((freq m - freq n : ℝ) : ℂ)) * (-I) := by
    intro m n hmn
    have hc : ((freq m - freq n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr fun e => hmn (hinj e)
    have hcI : ((freq m - freq n : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero hc I_ne_zero
    have e : (fun t : ℝ => cexp (((freq m - freq n : ℝ) : ℂ) * t * I)) =
        fun t : ℝ => cexp (((freq m - freq n : ℝ) : ℂ) * I * t) := by
      funext t; ring_nf
    rw [e, integral_exp_mul_complex hcI, hyy, hyy]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hdiag : ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ) = ∑ m, ∑ n,
      (if m = n then x m * (starRingEnd ℂ) (x n) *
        ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) else 0) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, sub_self, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, mul_one, Complex.real_smul]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hsplit : (X : ℂ) - ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ) = (B b - B a) * (-I) := by
    rw [hX, hdiag, ← Finset.sum_sub_distrib, hB]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · simp
    · rw [sub_zero, hoff m n h]
  have hnorm : ‖(X : ℂ) - ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ)‖ ≤ 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by
    rw [hsplit, norm_mul, norm_neg, Complex.norm_I, mul_one]
    calc ‖B b - B a‖ ≤ ‖B b‖ + ‖B a‖ := norm_sub_le _ _
      _ ≤ 13 * ∑ r, ‖x r‖ ^ 2 / δ r + 13 * ∑ r, ‖x r‖ ^ 2 / δ r := add_le_add (hBle b) (hBle a)
      _ = 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by ring
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

end MV

/-! ### The mean square of Montgomery's Dirichlet polynomial -/

open ArithmeticFunction in
/-- Montgomery's Dirichlet polynomial `P(t) = ∑_n Λ(n) n^{−1/2} g(log n − L) n^{−it}` (the prime side of
`MontgomeryEF.montgomery_identity`). -/
def Pm (g : ℝ → ℂ) (L t : ℝ) : ℂ :=
  ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))

open ArithmeticFunction in
/-- `P` is a finite sum, over `n ≤ e^{L+a}`. -/
lemma Pm_eq_sum (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (t : ℝ) :
    Pm g L t = ∑ n ∈ Finset.range (⌊Real.exp (L + a)⌋₊ + 1),
      ((Λ n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n))) := by
  unfold Pm
  refine tsum_eq_sum fun n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  by_cases hgn : g (Real.log n - L) = 0
  · simp [hgn]
  exfalso; apply hn
  have := Nat.le_floor (supp_window hsupp hgn hpos).2
  simp only [Finset.mem_range]; omega

lemma continuous_Pm (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) : Continuous (Pm g L) := by
  have e : Pm g L = fun t : ℝ => ∑ n ∈ Finset.range (⌊Real.exp (L + a)⌋₊ + 1),
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (g (Real.log n - L) * cexp (-(I * t * Real.log n))) := funext (Pm_eq_sum hsupp)
  rw [e]
  refine continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_const.mul ?_)
  exact ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg.cexp

open ArithmeticFunction in
/-- **Mean square of `P`.** For `g` supported in `[−a, a]` with `‖g‖ ≤ M`, `L > a` and any interval,
  `|∫_{T₀}^{T₁} |P(t)|² dt − (T₁ − T₀) ∑_n Λ(n)²/n ‖g(log n − L)‖²| ≤ 52 M² (L + a)² e^{L+a}`. -/
theorem integral_norm_sq_Pm (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hM : ∀ v, ‖g v‖ ≤ M) (ha : 0 ≤ a) (hL : a < L)
    (T₀ T₁ : ℝ) :
    |(∫ t in T₀..T₁, ‖Pm g L t‖ ^ 2) - (T₁ - T₀) * ∑' n : ℕ, Λ n ^ 2 / n * ‖g (Real.log n - L)‖ ^ 2|
      ≤ 52 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a) := by
  set X := Real.exp (L + a)
  have hX : 1 ≤ X := Real.one_le_exp (by linarith)
  set N := ⌊X⌋₊
  have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- the support
  have hzero : ∀ n : ℕ, N < n → g (Real.log n - L) = 0 := by
    intro n hn
    by_contra hg
    have h1 := (supp_window hsupp hg (by omega)).2
    have h2 : n ≤ N := Nat.le_floor h1
    omega
  set x : Fin N → ℂ := fun r => ((Λ ((r : ℕ) + 1) / Real.sqrt (((r : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ)
    * g (Real.log (((r : ℕ) + 1 : ℕ) : ℝ) - L)
  set freq : Fin N → ℝ := fun r => -Real.log (((r : ℕ) : ℝ) + 1)
  set δ : Fin N → ℝ := fun r => 1 / (((r : ℕ) : ℝ) + 2)
  have hinj : Function.Injective freq := by
    intro i j hij
    simp only [freq, neg_inj] at hij
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((i : ℕ) : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((j : ℕ) : ℝ) + 1)) hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel this))
  have hδ : ∀ r, 0 < δ r := fun r => by positivity
  have hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s| := fun r s h =>
    Density.log_sep (fun e => h (Fin.ext e))
  have hmv := abs_integral_norm_sq_sum_sub_le x hinj hδ hsep (a := T₀) (b := T₁)
  -- sums over `ℕ` supported in `[1, N]` as sums over `Fin N`
  have hreindex : ∀ F : ℕ → ℂ, F 0 = 0 → (∀ n, N < n → F n = 0) →
      ∑' n : ℕ, F n = ∑ r : Fin N, F ((r : ℕ) + 1) := by
    intro F h0 hN
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => hN n (by simp at hn; omega),
      Finset.sum_range_succ', h0, add_zero, Fin.sum_univ_eq_sum_range (fun r => F (r + 1)) N]
  have hreindexR : ∀ F : ℕ → ℝ, F 0 = 0 → (∀ n, N < n → F n = 0) →
      ∑' n : ℕ, F n = ∑ r : Fin N, F ((r : ℕ) + 1) := by
    intro F h0 hN
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => hN n (by simp at hn; omega),
      Finset.sum_range_succ', h0, add_zero, Fin.sum_univ_eq_sum_range (fun r => F (r + 1)) N]
  have hfun : ∀ t : ℝ, Pm g L t = ∑ r, x r * cexp ((freq r : ℂ) * t * I) := by
    intro t
    unfold Pm
    rw [hreindex _ (by simp) (fun n hn => by rw [hzero n hn]; simp)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [x, freq]
    push_cast
    ring_nf
  have hxn : ∀ r : Fin N, ‖x r‖ ^ 2 = Λ ((r : ℕ) + 1) ^ 2 / (((r : ℕ) + 1 : ℕ) : ℝ)
      * ‖g (Real.log (((r : ℕ) + 1 : ℕ) : ℝ) - L)‖ ^ 2 := by
    intro r
    have hn0 : (0 : ℝ) < (((r : ℕ) + 1 : ℕ) : ℝ) := by positivity
    simp only [x, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      Real.sq_sqrt hn0.le]
  have hdiag : ∑ r, ‖x r‖ ^ 2 = ∑' n : ℕ, Λ n ^ 2 / n * ‖g (Real.log n - L)‖ ^ 2 := by
    rw [hreindexR _ (by simp) (fun n hn => by rw [hzero n hn]; simp)]
    exact Finset.sum_congr rfl fun r _ => hxn r
  have hoff : ∑ r, ‖x r‖ ^ 2 / δ r ≤ 2 * M ^ 2 * (L + a) ^ 2 * X := by
    have hb : ∀ r : Fin N, ‖x r‖ ^ 2 / δ r ≤ 2 * M ^ 2 * (L + a) ^ 2 := by
      intro r
      rw [hxn]
      have hn1 : (1 : ℝ) ≤ (((r : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (r : ℕ) : (0:ℝ) ≤ _)]
      have hnN : (((r : ℕ) + 1 : ℕ) : ℝ) ≤ X := by
        refine le_trans ?_ hNX; exact_mod_cast (Nat.succ_le_of_lt r.2)
      have hΛ0 : 0 ≤ Λ ((r : ℕ) + 1) := vonMangoldt_nonneg
      have hΛ : Λ ((r : ℕ) + 1) ≤ L + a := by
        refine (vonMangoldt_le_log).trans ?_
        have := Real.log_le_log (by linarith) hnN
        rwa [Real.log_exp] at this
      have hΛ2 : Λ ((r : ℕ) + 1) ^ 2 ≤ (L + a) ^ 2 := pow_le_pow_left₀ hΛ0 hΛ 2
      have hg2 : ‖g (Real.log (((r : ℕ) + 1 : ℕ) : ℝ) - L)‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
      have hδr : 1 / δ r = (((r : ℕ) + 1 : ℕ) : ℝ) + 1 := by simp only [δ]; push_cast; field_simp; ring
      rw [div_eq_mul_one_div, hδr]
      have hfrac : (((r : ℕ) + 1 : ℕ) : ℝ)⁻¹ * ((((r : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ 2 := by
        rw [inv_mul_le_iff₀ (by linarith)]; linarith
      calc Λ ((r : ℕ) + 1) ^ 2 / (((r : ℕ) + 1 : ℕ) : ℝ) * ‖g (Real.log (((r : ℕ) + 1 : ℕ) : ℝ) - L)‖ ^ 2
            * ((((r : ℕ) + 1 : ℕ) : ℝ) + 1)
          = Λ ((r : ℕ) + 1) ^ 2 * ‖g (Real.log (((r : ℕ) + 1 : ℕ) : ℝ) - L)‖ ^ 2
            * ((((r : ℕ) + 1 : ℕ) : ℝ)⁻¹ * ((((r : ℕ) + 1 : ℕ) : ℝ) + 1)) := by ring
        _ ≤ (L + a) ^ 2 * M ^ 2 * 2 := by
            gcongr
        _ = 2 * M ^ 2 * (L + a) ^ 2 := by ring
    calc ∑ r, ‖x r‖ ^ 2 / δ r ≤ ∑ _r : Fin N, 2 * M ^ 2 * (L + a) ^ 2 := Finset.sum_le_sum fun r _ => hb r
      _ = N * (2 * M ^ 2 * (L + a) ^ 2) := by simp
      _ ≤ X * (2 * M ^ 2 * (L + a) ^ 2) := by gcongr
      _ = 2 * M ^ 2 * (L + a) ^ 2 * X := by ring
  simp_rw [hfun]
  rw [← hdiag]
  calc _ ≤ 26 * ∑ r, ‖x r‖ ^ 2 / δ r := hmv
    _ ≤ 26 * (2 * M ^ 2 * (L + a) ^ 2 * X) := by gcongr
    _ = 52 * M ^ 2 * (L + a) ^ 2 * X := by ring

end LeanClassics.MontgomeryPrime
