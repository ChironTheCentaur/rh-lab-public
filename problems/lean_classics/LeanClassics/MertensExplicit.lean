/-
**Explicit M(x) at a zero-free half-plane** (explicit-constant M(x), rungs 3e and 4).

If ζ has no zero with Re s > b, 1/2 ≤ b < 1, then for 0 < ε ≤ 1 − b and every n ≥ 1,

  |M(n)| = |∑_{k ≤ n} μ(k)| ≤ Cmertens b ε · n^{b+ε},

  Cmertens b ε = K_φ(b, ε/8, ε/4, 7/4, 13440) / (π ε/4) + 3 log 2 + 1   (`Cmertens`),

with K_φ from `MertensExplicitSmooth.Kphi` (built from `MertensExplicitG.CG`). For ε > 1 − b use ε = 1 − b
(`mertens_explicit_all`). This is `MertensB.mertens_bound_of_zeroFreeRight` with every constant named:
the smoothing bump is the explicit ν = ν₀/I₀, ν₀(x) = s(4x − 2) s(8 − 4x) with s Mathlib's smooth transition,
I₀ = ∫ ν₀(x)/x dx ≥ log(7/3) ≥ 4/7, so |ν| ≤ 7/4 and |ν′| ≤ (7/4)·8·960 = 13440 (`RampExplicit`).
-/
import LeanClassics.MertensExplicitSmooth
import LeanClassics.RampExplicit
import LeanClassics.QuasiRH

open Complex Real Set Filter Topology MeasureTheory
open LeanClassics.RHLindelof LeanClassics.MertensB LeanClassics.MertensRH LeanClassics.SBMGen
open LeanClassics.MertensExplicitK LeanClassics.MertensExplicitG LeanClassics.MertensExplicitSmooth
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MertensExplicit

local notation "sT" => Real.smoothTransition

/-! ### The explicit bump -/

/-- ν₀(x) = s(4x − 2) s(8 − 4x): 0 off [1/2, 2], 1 on [3/4, 7/4]. -/
def nu0 (x : ℝ) : ℝ := sT (4 * x - 2) * sT (8 - 4 * x)

/-- I₀ = ∫_{(0,∞)} ν₀(x)/x dx. -/
def I0 : ℝ := ∫ x in Ioi (0 : ℝ), nu0 x / x

/-- The bump ν = ν₀/I₀ (mass one). -/
def nuB (x : ℝ) : ℝ := nu0 x / I0

lemma nu0_nonneg (x : ℝ) : 0 ≤ nu0 x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma nu0_le_one (x : ℝ) : nu0 x ≤ 1 := by
  unfold nu0
  have h1 := Real.smoothTransition.le_one (4 * x - 2)
  have h2 := Real.smoothTransition.le_one (8 - 4 * x)
  have h3 := Real.smoothTransition.nonneg (4 * x - 2)
  have h4 := Real.smoothTransition.nonneg (8 - 4 * x)
  nlinarith

lemma nu0_zero {x : ℝ} (hx : x ∉ Icc (1 / 2 : ℝ) 2) : nu0 x = 0 := by
  unfold nu0
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 8 - 4 * x ≤ 0), mul_zero]

lemma nu0_one {x : ℝ} (hx : x ∈ Icc (3 / 4 : ℝ) (7 / 4)) : nu0 x = 1 := by
  unfold nu0
  rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), mul_one]

lemma nu0_contDiff : ContDiff ℝ 1 nu0 := by
  unfold nu0
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma nu0_continuous : Continuous nu0 := nu0_contDiff.continuous

lemma integrableOn_nu0_div : IntegrableOn (fun x => nu0 x / x) (Ioi 0) := by
  have h1 : IntegrableOn (fun x => nu0 x / x) (Icc (1 / 2 : ℝ) 2) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact nu0_continuous.continuousOn.div continuous_id.continuousOn
      (fun x hx => by have := hx.1; exact ne_of_gt (by linarith))
  have h2 := h1.integrable_of_forall_notMem_eq_zero (fun x hx => by simp [nu0_zero hx])
  exact h2.integrableOn

/-- I₀ ≥ log(7/3). -/
lemma I0_ge_log : Real.log (7 / 3) ≤ I0 := by
  have hsub : ∫ x in Icc (3 / 4 : ℝ) (7 / 4), nu0 x / x ≤ I0 := by
    unfold I0
    refine setIntegral_mono_set integrableOn_nu0_div ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      have : (0 : ℝ) < x := hx
      exact div_nonneg (nu0_nonneg x) this.le
    · exact Eventually.of_forall fun x hx => by
        show (0 : ℝ) < x; linarith [(show x ∈ Icc (3 / 4 : ℝ) (7 / 4) from hx).1]
  have heq : ∫ x in Icc (3 / 4 : ℝ) (7 / 4), nu0 x / x = Real.log (7 / 3) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => x⁻¹) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only
      rw [nu0_one hx, one_div])]
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  linarith

lemma I0_ge : 4 / 7 ≤ I0 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 7 by norm_num)
  have e : Real.log (7 / 3) = -Real.log (3 / 7) := by
    rw [← Real.log_inv]; norm_num
  linarith [I0_ge_log]

lemma I0_pos : 0 < I0 := by linarith [I0_ge]

lemma nuB_nonneg (x : ℝ) : 0 ≤ nuB x := div_nonneg (nu0_nonneg x) I0_pos.le

lemma nuB_supp : nuB.support ⊆ Icc (1 / 2) 2 := by
  intro x hx
  by_contra h
  exact hx (by simp [nuB, nu0_zero h])

lemma nuB_contDiff : ContDiff ℝ 1 nuB := nu0_contDiff.div_const _

lemma nuB_mass : ∫ x in Ioi (0 : ℝ), nuB x / x = 1 := by
  have e : (fun x => nuB x / x) = fun x => (nu0 x / x) / I0 := by
    funext x; unfold nuB; ring
  rw [e, integral_div, ← I0, div_self I0_pos.ne']

lemma nuB_le (x : ℝ) : |nuB x| ≤ 7 / 4 := by
  rw [abs_of_nonneg (nuB_nonneg x), nuB, div_le_iff₀ I0_pos]
  have := nu0_le_one x
  nlinarith [I0_ge]

lemma hasDerivAt_sT (u : ℝ) : HasDerivAt sT (deriv sT u) u :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) u).hasDerivAt

lemma deriv_nu0 (x : ℝ) : deriv nu0 x =
    deriv sT (4 * x - 2) * 4 * sT (8 - 4 * x) + sT (4 * x - 2) * (deriv sT (8 - 4 * x) * -4) := by
  have h1 : HasDerivAt (fun x : ℝ => 4 * x - 2) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).sub_const 2
  have h2 : HasDerivAt (fun x : ℝ => 8 - 4 * x) (-4) x := by
    simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).const_sub 8
  have hA := (hasDerivAt_sT (4 * x - 2)).comp x h1
  have hB := (hasDerivAt_sT (8 - 4 * x)).comp x h2
  exact (hA.mul hB).deriv

lemma deriv_nuB_le (x : ℝ) : |deriv nuB x| ≤ 13440 := by
  have e : deriv nuB x = deriv nu0 x / I0 := by
    show deriv (fun y => nu0 y / I0) x = _
    exact deriv_div_const I0
  rw [e, deriv_nu0, abs_div, abs_of_pos I0_pos, div_le_iff₀ I0_pos]
  obtain ⟨-, hR⟩ := LeanClassics.RampExplicit.ramp_bound_explicit
  have d1 := (hR (4 * x - 2)).1
  have d2 := (hR (8 - 4 * x)).1
  rw [LeanClassics.RampExplicit.rampC] at d1 d2
  set p := deriv sT (4 * x - 2)
  set q := deriv sT (8 - 4 * x)
  set u := sT (4 * x - 2)
  set v := sT (8 - 4 * x)
  have hu0 : 0 ≤ u := Real.smoothTransition.nonneg _
  have hu1 : u ≤ 1 := Real.smoothTransition.le_one _
  have hv0 : 0 ≤ v := Real.smoothTransition.nonneg _
  have hv1 : v ≤ 1 := Real.smoothTransition.le_one _
  have hpv : |p * 4 * v| ≤ 3840 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv0]
    have := abs_nonneg p
    norm_num
    nlinarith
  have huq : |u * (q * -4)| ≤ 3840 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hu0]
    have := abs_nonneg q
    norm_num
    nlinarith
  calc |p * 4 * v + u * (q * -4)| ≤ |p * 4 * v| + |u * (q * -4)| := abs_add_le _ _
    _ ≤ 7680 := by linarith
    _ ≤ 13440 * I0 := by nlinarith [I0_ge]

/-! ### Removing the smoothing, with its constant named -/

/-- `MertensRH.unsmooth` with its constant named: c = log 2 + 2 log 2 (PNT+'s `Smooth1Properties_below/above`). -/
lemma unsmooth_explicit {ν : ℝ → ℝ} (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, 1 ≤ N →
      ‖(∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / N) : ℂ)) - ∑ k ∈ Finset.Icc 1 N, (μ k : ℂ)‖ ≤
        3 * Real.log 2 * ε * N + 1 := by
  obtain ⟨c₁, hc₁, hc₁e, hbelow⟩ := Smooth1Properties_below suppν mass_one
  obtain ⟨c₂, hc₂, hc₂e, habove⟩ := Smooth1Properties_above suppν
  intro ε hε hε1 N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc₁1 : c₁ < 1 := by rw [hc₁e]; linarith [Real.log_two_lt_d9]
  set w : ℕ → ℝ := fun n => Smooth1 ν ε (n / N) with hw
  set B : ℕ := ⌊N * (1 + c₂ * ε)⌋₊ + 1 with hB
  have hzero : ∀ n : ℕ, B ≤ n → w n = 0 := by
    intro n hn
    apply habove ε _ ⟨hε, hε1⟩
    rw [le_div_iff₀ hN0]
    have : N * (1 + c₂ * ε) < n := by
      have := Nat.lt_floor_add_one (N * (1 + c₂ * ε))
      have h' : ((⌊N * (1 + c₂ * ε)⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h'
      linarith
    linarith
  have hNB : N + 1 ≤ B := by
    rw [hB]
    have : N ≤ ⌊(N : ℝ) * (1 + c₂ * ε)⌋₊ := Nat.le_floor (by nlinarith [mul_pos hc₂ hε])
    omega
  have htsum : (∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / N) : ℂ)) =
      ∑ n ∈ Finset.range B, (μ n : ℂ) * (w n : ℂ) := by
    refine tsum_eq_sum (fun n hn => ?_)
    rw [Finset.mem_range, not_lt] at hn
    have := hzero n hn
    simp only [hw] at this
    rw [this]; simp
  set ind : ℕ → ℝ := fun n => if n ≤ N then 1 else 0 with hind
  have hM : ∑ k ∈ Finset.Icc 1 N, (μ k : ℂ) = ∑ n ∈ Finset.range B, (μ n : ℂ) * (ind n : ℂ) := by
    have h1 : ∑ n ∈ Finset.range B, (μ n : ℂ) * (ind n : ℂ) =
        ∑ n ∈ Finset.range (N + 1), (μ n : ℂ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hNB]
      have h2 : ∑ n ∈ Finset.Ico (N + 1) B, (μ n : ℂ) * (ind n : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        simp [hind, show ¬ n ≤ N by omega]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      simp [hind, show n ≤ N by omega]
    rw [h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.Ico_add_one_right_eq_Icc]
    simp
  rw [htsum, hM, ← Finset.sum_sub_distrib]
  -- each term is bounded by the indicator of the window
  set a : ℝ := N * (1 - c₁ * ε) with ha
  set b : ℝ := N * (1 + c₂ * ε) with hb
  have ha0 : 0 ≤ a := by
    rw [ha]; have : c₁ * ε < 1 := by nlinarith
    exact mul_nonneg hN0.le (by linarith)
  have hab : a ≤ b := by rw [ha, hb]; nlinarith [mul_pos hc₁ hε, mul_pos hc₂ hε]
  have hterm : ∀ n ∈ Finset.range B, ‖(μ n : ℂ) * (w n : ℂ) - (μ n : ℂ) * (ind n : ℂ)‖ ≤
      if a < n ∧ (n : ℝ) < b then 1 else 0 := by
    intro n _
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, sub_zero, norm_zero]
      split_ifs <;> norm_num
    have hn0 : (0 : ℝ) < n / N := div_pos (by exact_mod_cast hpos) hN0
    have hw01 : 0 ≤ w n ∧ w n ≤ 1 := ⟨Smooth1Nonneg νpos hn0 hε, Smooth1LeOne νpos mass_one hε hn0⟩
    have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := n)
      rw [Complex.norm_intCast]; exact_mod_cast this
    rw [← mul_sub, norm_mul]
    split_ifs with hwin
    · have hd : ‖(w n : ℂ) - (ind n : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        simp only [hind]; split_ifs <;> constructor <;> linarith [hw01.1, hw01.2]
      simpa using mul_le_mul hμ hd (norm_nonneg _) zero_le_one
    · rw [not_and_or, not_lt, not_lt] at hwin
      have hzero' : w n - ind n = 0 := by
        rcases hwin with hlo | hhi
        · have hle : (n : ℝ) / N ≤ 1 - c₁ * ε := by
            rw [div_le_iff₀ hN0]; rw [ha] at hlo; linarith
          have h1 : w n = 1 := hbelow ε _ hε hn0 hle
          have h2 : ind n = 1 := by
            simp only [hind]
            rw [if_pos]
            have : (n : ℝ) ≤ N := by
              rw [ha] at hlo; nlinarith [mul_pos hc₁ hε]
            exact_mod_cast this
          rw [h1, h2]; ring
        · have hge : 1 + c₂ * ε ≤ (n : ℝ) / N := by
            rw [le_div_iff₀ hN0]; rw [hb] at hhi; linarith
          have h1 : w n = 0 := habove ε _ ⟨hε, hε1⟩ hge
          have h2 : ind n = 0 := by
            simp only [hind]
            rw [if_neg]
            intro hle
            have : (n : ℝ) ≤ N := by exact_mod_cast hle
            rw [hb] at hhi; nlinarith [mul_pos hc₂ hε]
          rw [h1, h2]; ring
      rw [← Complex.ofReal_sub, hzero']; simp
  calc ‖∑ n ∈ Finset.range B, ((μ n : ℂ) * (w n : ℂ) - (μ n : ℂ) * (ind n : ℂ))‖
      ≤ ∑ n ∈ Finset.range B, ‖(μ n : ℂ) * (w n : ℂ) - (μ n : ℂ) * (ind n : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range B, (if a < n ∧ (n : ℝ) < b then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range B).filter (fun n : ℕ => a < n ∧ (n : ℝ) < b)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ b - a + 1 := card_window_le B ha0 hab
    _ = 3 * Real.log 2 * ε * N + 1 := by rw [ha, hb, hc₁e, hc₂e]; ring

/-! ### The explicit Mertens bound -/

/-- **The named Mertens constant.** -/
def Cmertens (b ε : ℝ) : ℝ :=
  Kphi b (ε / 8) (ε / 4) (7 / 4) 13440 / (π * (ε / 4)) + 3 * Real.log 2 + 1

lemma Cmertens_ge (b ε : ℝ) (hε : 0 < ε) : 3 * Real.log 2 + 1 ≤ Cmertens b ε := by
  have := Kphi_nonneg b (ε / 8) (ε / 4) (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (0 : ℝ) < 13440)
  unfold Cmertens
  have : 0 ≤ Kphi b (ε / 8) (ε / 4) (7 / 4) 13440 / (π * (ε / 4)) := by positivity
  linarith

/-- **Explicit M(x) at a zero-free half-plane.** If ζ has no zero with Re s > b (1/2 ≤ b < 1), then for
0 < ε ≤ 1 − b and every n ≥ 1: |M(n)| ≤ Cmertens b ε · n^{b+ε}. -/
theorem mertens_explicit (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 - b) (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens b ε * (n : ℝ) ^ (b + ε) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ (b + ε) := Real.one_le_rpow hn1 (by linarith)
  have hC := Cmertens_ge b ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have hn' : n = 1 := by omega
    subst hn'
    simp only [Finset.Icc_self, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, norm_one, Nat.cast_one, Real.one_rpow, mul_one]
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  set ε' : ℝ := (n : ℝ) ^ (-(1 - b)) with hε'
  have hε'0 : 0 < ε' := Real.rpow_pos_of_pos hn0 _
  have hε'1 : ε' < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have h1 := smoothed_bound_explicit hH hb₀ hb₁ nuB_contDiff (fun x _ => nuB_nonneg x) nuB_supp nuB_mass
    (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (0 : ℝ) < 13440) nuB_le deriv_nuB_le
    (δ := ε / 8) (by positivity) (by linarith) (η := ε / 4) (by positivity) (by linarith) hε'0 hε'1
    (X := n) hn1
  have h2' := unsmooth_explicit (fun x _ => nuB_nonneg x) nuB_supp nuB_mass ε' hε'0 hε'1 n hn
  set K := Kphi b (ε / 8) (ε / 4) (7 / 4) 13440 / (π * (ε / 4)) with hK
  have hK0 : 0 ≤ K := by
    have := Kphi_nonneg b (ε / 8) (ε / 4) (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (0 : ℝ) < 13440)
    positivity
  have hpow : ε' ^ (-(2 * (ε / 4))) * (n : ℝ) ^ (b + 2 * (ε / 8)) ≤ (n : ℝ) ^ (b + ε) := by
    rw [hε', ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
  have hmid : ε' * n ≤ (n : ℝ) ^ (b + ε) := by
    have : ε' * n = (n : ℝ) ^ b := by
      rw [hε']
      nth_rewrite 2 [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  set S := ∑' m : ℕ, (μ m : ℂ) * (Smooth1 nuB ε' (m / n) : ℂ) with hS
  have hP0 : 0 ≤ (n : ℝ) ^ (b + ε) := by positivity
  calc ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖
      = ‖S - (S - ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ))‖ := by ring_nf
    _ ≤ ‖S‖ + ‖S - ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ := norm_sub_le _ _
    _ ≤ K * ε' ^ (-(2 * (ε / 4))) * (n : ℝ) ^ (b + 2 * (ε / 8)) + (3 * Real.log 2 * ε' * n + 1) :=
        add_le_add h1 h2'
    _ = K * (ε' ^ (-(2 * (ε / 4))) * (n : ℝ) ^ (b + 2 * (ε / 8))) + 3 * Real.log 2 * (ε' * n) + 1 := by
        ring
    _ ≤ K * (n : ℝ) ^ (b + ε) + 3 * Real.log 2 * (n : ℝ) ^ (b + ε) + (n : ℝ) ^ (b + ε) := by
        gcongr
    _ = Cmertens b ε * (n : ℝ) ^ (b + ε) := by rw [Cmertens, ← hK]; ring

/-- Every ε > 0: |M(n)| ≤ Cmertens b (min ε (1 − b)) · n^{b+ε}. -/
theorem mertens_explicit_all (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens b (min ε (1 - b)) * (n : ℝ) ^ (b + ε) := by
  have h := mertens_explicit hH hb₀ hb₁ (ε := min ε (1 - b)) (lt_min hε (by linarith)) (min_le_right _ _)
    n hn
  have hC := Cmertens_ge b (min ε (1 - b)) (lt_min hε (by linarith))
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [min_le_left ε (1 - b)])

/-! ### Instances -/

/-- At 7/8, conditional on `QuasiRH.OAIQuasiRH`: |M(n)| ≤ Cmertens (7/8) ε · n^{7/8+ε}, 0 < ε ≤ 1/8. -/
theorem mertens_explicit_oai (H : QuasiRH.OAIQuasiRH) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens (7 / 8) ε * (n : ℝ) ^ ((7 / 8 : ℝ) + ε) :=
  mertens_explicit (QuasiRH.zeroFreeRight_of_oai H) (by norm_num) (by norm_num) hε (by linarith) n hn

/-- At Liu's `bLiu`, conditional on `QuasiRH.LiuHalfPlane`: |M(n)| ≤ Cmertens bLiu ε · n^{bLiu+ε},
0 < ε ≤ 1 − bLiu. -/
theorem mertens_explicit_liu (H : QuasiRH.LiuHalfPlane) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 - QuasiRH.bLiu)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens QuasiRH.bLiu ε * (n : ℝ) ^ (QuasiRH.bLiu + ε) :=
  mertens_explicit (QuasiRH.zeroFreeRight_of_liu H) (by norm_num [QuasiRH.bLiu])
    (by norm_num [QuasiRH.bLiu]) hε hε1 n hn

/-- Regression check at b = 1/2: under RH, |M(n)| ≤ Cmertens (1/2) ε · n^{1/2+ε}, 0 < ε ≤ 1/2. -/
theorem mertens_explicit_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens (1 / 2) ε * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
  mertens_explicit (riemannHypothesis_iff_zeroFreeRight_half.1 hRH) (by norm_num) (by norm_num) hε
    (by linarith) n hn

end LeanClassics.MertensExplicit
