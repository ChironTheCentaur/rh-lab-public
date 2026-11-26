import DbnConverse.HeatFlowRemainder

/-!
# Heat-flow rung D4d-9 R0: the corrected Arias statement `AriasNorm` and its glue to `ApproxDisk X`

Floating-point evidence there
(mpmath, the integral `I_N` checked against `ζ` to `1e-37`) says that two named statements of D4d-3 are **false as
stated**:

* `AriasRS` (Polymath Prop. 6.2): its bound `|C_k| ≤ P₀ 2^{−u} Γ(k/2) κ₀^k` for `u ≤ 0` (Polymath (ck-bound-2),
  copied by HB) carries an extra factor `1/(2π)` relative to Arias de Reyna's constant as he quotes it in Part II
  (arXiv:2201.00342, §3.2: `c = 2^{−σ}/(π√2)`); `|C₁(ρ,u)|` exceeds it by up to `2.08×` (`ρ = −0.95`, `u = −1`).
* `RemainderR` (HB eq (R) with (eps)): near `a = ⌊a⌋` (`ρ = 1`) and `σ ≈ −2`, `|Q_N(σ)| − 1/2 ≈ 0.189/a` against the
  `0.164/a` that (eps) allows.

So every theorem taking `AriasRS` has a false hypothesis. What the chain actually consumes (`remainderFromArias`,
`norm_Rt_le`) is far weaker: per `(T', u)` a point `c` with `|c| ≤ 1/2` and `|Q_N(u) − c| ≤ ariasB a u`, and in the
end only `‖ε‖ < 1/25`. This file states the weaker, float-checked replacement and carries it to `ApproxDisk X`:

* `ariasB'` = `ariasB` with the `2^{−u}` coefficient `0.029` raised to `0.1`;
  `AriasNorm` : `‖Q_N(u)‖ ≤ 1/2 + ariasB' a u` for every `T' > 0` with `a = √(T'/2π) ≥ 69000` and every real `u`
  (float: 7 sweeps of `ρ`, `u ∈ [−100, 40]`, worst margin `+0.120/a` at `ρ = 1`; with `0.029` it is `−0.0716/a`).
* `epsB'` = `epsB` with `0.04` raised to `0.11`; `RemainderR'` = `RemainderR` with `epsB'`.
* `remainderR'_of_ariasNorm : AriasNorm → RemainderR'` (the end of `remainderFromArias`, with `c := proj Q`).
* `approxDisk_of_ariasNorm : RSFormula → RSResidues → AriasNorm → ApproxDisk X` and the matching `Λ ≤ 0.13963`
  corollary: the chain no longer passes through a false statement.

PROVED here (no hypotheses beyond the displayed named Props): all of the above. Left for D4d-9 R1–R7: `AriasNorm`.
-/

open Complex MeasureTheory Set Filter Topology Metric ComplexConjugate
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.AriasNorm

section Remainder

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Summand
  DbnConverse.HeatFlow DbnConverse.HeatFlow.Phase DbnConverse.HeatFlow.Remainder

/-- `ariasB` with the `2^{−u}` coefficient `0.029` raised to `0.1`. -/
def ariasB' (a u : ℝ) : ℝ := ariasB a u + 0.071 / a * Real.exp (-Real.log 2 * u)

/-- **Named hypothesis (e'), replacing `AriasRS`**: the Riemann–Siegel bracket `Q_N(u) = I_N(u+iT')/(ω_N a^{−u})`
(`Phase.Qr`), `a = √(T'/2π)`, `N = ⌊a⌋`, has modulus at most `1/2 + ariasB' a u` for `a ≥ 69000` and every real `u`.
Implied by Arias de Reyna's expansion with his own constants; float-checked in SCOPE_D4d9.md (not a published
statement: it is the part of Polymath Prop. 6.2 that HB's proof of eq (R) uses, with a corrected constant). -/
def AriasNorm : Prop :=
  ∀ T' : ℝ, 0 < T' → 69000 ≤ aOf T' → ∀ u : ℝ, ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u

/-- HB's (eps) with `0.04` raised to `0.11`. -/
def epsB' (σ a : ℝ) : ℝ := (0.3 * (9 : ℝ) ^ σ + 0.11 * (2 : ℝ) ^ (-σ)) / (a - 1) + 1 / 10 ^ 8

/-- **HB eq (R) with the corrected (eps)**: `RemainderR` with `epsB'` in place of `epsB`. -/
def RemainderR' : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) (1 / 5), ∀ x : ℝ, 6 * 10 ^ 10 ≤ x → ∀ σ ∈ Icc (-3 : ℝ) 4, ∃ C₀ ε : ℂ,
    Rt t ⌊aT t x⌋₊ (σ + (x / 2 : ℝ) * I) = ωN ⌊aT t x⌋₊ (Tp t x) * cexp ((π * σ / 4 : ℝ) * I) *
      (Real.exp (t * π ^ 2 / 64) : ℂ) * M0 (Tp t x * I) * (C₀ + ε) ∧
    ‖C₀‖ ≤ 1 / 2 ∧ ‖ε‖ ≤ epsB' σ (aT t x)

lemma ariasB'_nonneg {a u : ℝ} (ha : 1 ≤ a) : 0 ≤ ariasB' a u := by
  unfold ariasB' ariasB
  have := tailG_nonneg u
  have h1 : 0 ≤ 0.2 / (a - 0.865) := div_nonneg (by norm_num) (by linarith)
  have h2 : 0 ≤ 0.029 / a := div_nonneg (by norm_num) (by linarith)
  have h3 : 0 ≤ 0.071 / a := div_nonneg (by norm_num) (by linarith)
  have := Real.exp_pos (Real.log 9 * u)
  have := Real.exp_pos (-Real.log 2 * u)
  positivity

/-- The radial projection is within `B` of `z` when `‖z‖ ≤ 1/2 + B`. -/
lemma norm_sub_proj_le_of {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ‖z‖ ≤ 1 / 2 + B) : ‖z - proj z‖ ≤ B := by
  unfold proj; split_ifs with h1
  · simpa using hB
  · push_neg at h1
    have hz : 0 < ‖z‖ := by linarith
    have e : z - (((1 / 2) / ‖z‖ : ℝ) : ℂ) * z = (((1 - (1 / 2) / ‖z‖) : ℝ) : ℂ) * z := by
      push_cast; ring
    have h2 : 0 ≤ 1 - (1 / 2) / ‖z‖ := by
      rw [sub_nonneg, div_le_one hz]; linarith
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
    have : (1 - (1 / 2) / ‖z‖) * ‖z‖ = ‖z‖ - 1 / 2 := by field_simp
    rw [this]; linarith

/-- The integrand majorant with the corrected `2^{−u}` coefficient. -/
def Φb' (A a t σ v : ℝ) : ℝ := Φb A a t σ v + 0.071 / a * gq (1 / A) (-Real.log 2) t σ v

lemma hD1_of {A t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hA : 1 ≤ A) : 0 < 1 - 1 / A * t := by
  have : 1 / A * t ≤ 1 / 5 := by
    calc 1 / A * t ≤ 1 * (1 / 5) := mul_le_mul (by rw [div_le_one (by linarith)]; exact hA) ht ht0.le
          (by norm_num)
      _ = 1 / 5 := by ring
  linarith

lemma integrable_Φb' {A a t σ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hA : 1 ≤ A) :
    Integrable (Φb' A a t σ) :=
  (integrable_Φb ht0 ht hA).add ((integrable_gq ht0.le (hD1_of ht0 ht hA)).const_mul _)

lemma integral_Φb' {A a t σ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hA : 1 ≤ A) :
    (Real.sqrt π)⁻¹ * ∫ v, Φb' A a t σ v =
      0.2 / (a - 0.865) * GE (1 / A) (Real.log 9) t σ + 0.029 / a * GE (1 / A) (-Real.log 2) t σ +
        1 / 10 ^ 12 * GE (1 / A) 0 t σ + (GE (2 / A) 0 t σ - 1) + Real.exp (-1000) * Real.sqrt 2 +
        0.071 / a * GE (1 / A) (-Real.log 2) t σ := by
  have i2 := integrable_gq (l := -Real.log 2) (σ := σ) ht0.le (hD1_of ht0 ht hA)
  have g2 := integral_gq (l := -Real.log 2) (σ := σ) ht0.le (hD1_of ht0 ht hA)
  unfold Φb'
  rw [integral_add (integrable_Φb ht0 ht hA) (i2.const_mul _), integral_const_mul, mul_add,
    integral_Φb ht0 ht hA, ← g2]
  ring

/-- **`AriasNorm → RemainderR'`** (HB main.tex:396-466 with the corrected constants). The proof is the end of
`remainderFromArias` with the comparison point `c := proj (Q_N(U))` in place of Arias's `C₀(ρ, U)`. -/
theorem remainderR'_of_ariasNorm (hAN : AriasNorm) : RemainderR' := by
  intro t ht x hx σ hσ
  have ht0 : 0 < t := ht.1
  have ht5 : t ≤ 1 / 5 := ht.2
  have hx4 : 4 ≤ x := by linarith
  set T' := Tp t x with hT'
  have hT'x : x / 2 ≤ T' := by rw [hT']; unfold Tp; have := Real.pi_pos; nlinarith
  have hT'0 : 0 < T' := by linarith
  set a := aOf T' with ha_def
  have haT : aT t x = a := rfl
  have ha : 69000 ≤ a := by
    rw [ha_def, aOf, Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  set N := ⌊a⌋₊ with hN
  set A := x / 2 - 3 with hA
  have hA1 : 3 * 10 ^ 10 - 3 ≤ A := by rw [hA]; linarith
  set h : ℝ → ℂ := fun v => cexp (Eexp T' (σ + Real.sqrt t * v)) * Qr N T' (σ + Real.sqrt t * v) with hh
  set f : ℝ → ℂ := fun v => cexp (-(v : ℂ) ^ 2) * h v with hf
  have hRt := Phase.Rt_ratio ht0 N σ hx4
  rw [haT]
  have hσ4 : |σ| ≤ 4 := abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have ha1 : 1 < a := by linarith
  have heps0 : 0 ≤ epsB' σ a := by
    unfold epsB'
    have : 0 ≤ (0.3 * (9 : ℝ) ^ σ + 0.11 * (2 : ℝ) ^ (-σ)) / (a - 1) := by
      apply div_nonneg _ (by linarith); positivity
    positivity
  by_cases hfi : Integrable f
  swap
  · refine ⟨0, 0, ?_, by simp, by simpa using heps0⟩
    rw [hRt]
    have : ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (cexp (Eexp T' (σ + Real.sqrt t * v)) * Qr N T' (σ + Real.sqrt t * v))
        = 0 := integral_undef hfi
    rw [this]; simp
  set g : ℝ → ℂ := fun v => cexp (-(v : ℂ) ^ 2) * proj (h v) with hg
  have hhm : AEStronglyMeasurable h := by
    have e : h = fun v : ℝ => cexp ((v : ℂ) ^ 2) * f v := by
      funext v; rw [hf]
      rw [← mul_assoc, ← Complex.exp_add]; simp
    rw [e]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hfi.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_proj.comp_aemeasurable hhm.aemeasurable).aestronglyMeasurable
  have hgb : ∀ v, ‖g v‖ ≤ 1 / 2 * Real.exp (-1 * v ^ 2) := by
    intro v; rw [hg]
    rw [norm_mul, norm_cexp_neg_sq]
    have := norm_proj_le (h v)
    have : Real.exp (-1 * v ^ 2) = Real.exp (-v ^ 2) := by ring_nf
    rw [this]; nlinarith [Real.exp_pos (-v ^ 2)]
  have hgi : Integrable g :=
    Integrable.mono' ((integrable_exp_neg_mul_sq one_pos).const_mul (1 / 2)) hgm
      (Filter.Eventually.of_forall hgb)
  refine ⟨((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, g v, ((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, (f v - g v), ?_, ?_, ?_⟩
  · have hJ : (∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (cexp (Eexp (Tp t x) (σ + Real.sqrt t * v)) *
        Qr N (Tp t x) (σ + Real.sqrt t * v))) = (∫ v : ℝ, g v) + ∫ v : ℝ, (f v - g v) := by
      have hfg : Integrable (fun v : ℝ => f v - g v) := hfi.sub hgi
      rw [← integral_add hgi hfg]
      congr 1; funext v; simp only [hf, hh]; ring
    rw [hRt, hJ]; ring
  · have hs : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hI : ‖∫ v : ℝ, g v‖ ≤ ∫ v : ℝ, 1 / 2 * Real.exp (-1 * v ^ 2) :=
      norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq one_pos).const_mul (1 / 2))
        (Filter.Eventually.of_forall hgb)
    rw [integral_const_mul, integral_gaussian] at hI
    simp only [div_one] at hI
    rw [inv_mul_le_iff₀ hs]; linarith
  · have hs : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    have hA100 : 100 ≤ A := by linarith
    have hpt : ∀ v, ‖f v - g v‖ ≤ Φb' A a t σ v := by
      intro v
      set U := σ + Real.sqrt t * v with hU
      have e1 : f v - g v = cexp (-(v : ℂ) ^ 2) * (h v - proj (h v)) := by rw [hf, hg]; ring
      rw [e1, norm_mul, norm_cexp_neg_sq]
      set c := proj (Qr N T' U) with hcdef
      have hc : ‖c‖ ≤ 1 / 2 := norm_proj_le _
      have hp := norm_sub_proj_le (h v) c hc
      have hE : ‖Eexp T' U‖ ≤ (U ^ 2 + 1) / A := Phase.norm_Eexp_le_A (by linarith) hT'x U
      have hq := norm_expQ_sub_le (Q := Qr N T' U) hE hc
      have hAr : ‖Qr N T' U - c‖ ≤ ariasB' a U :=
        norm_sub_proj_le_of (ariasB'_nonneg (by linarith)) (hAN T' hT'0 ha U)
      have hev : 0 < Real.exp (-v ^ 2) := Real.exp_pos _
      have htl := tail_le (σ := σ) (A := A) (v := v) ht0 ht5 (by linarith [hσ.1]) hA100
      have chain : ‖h v - proj (h v)‖ ≤
          Real.exp ((U ^ 2 + 1) / A) * ariasB' a U + (Real.exp (2 * ((U ^ 2 + 1) / A)) - 1) := by
        refine hp.trans (hq.trans ?_)
        exact add_le_add (mul_le_mul_of_nonneg_left hAr (Real.exp_pos ((U ^ 2 + 1) / A)).le) le_rfl
      refine (mul_le_mul_of_nonneg_left chain hev.le).trans ?_
      · unfold Φb' Φb gq ariasB' ariasB
        have e9 : Real.exp (1 / A * (U ^ 2 + 1) + Real.log 9 * U) =
            Real.exp ((U ^ 2 + 1) / A) * Real.exp (Real.log 9 * U) := by rw [← Real.exp_add]; ring_nf
        have e2 : Real.exp (1 / A * (U ^ 2 + 1) + -Real.log 2 * U) =
            Real.exp ((U ^ 2 + 1) / A) * Real.exp (-Real.log 2 * U) := by rw [← Real.exp_add]; ring_nf
        have e0 : Real.exp (1 / A * (U ^ 2 + 1) + 0 * U) = Real.exp ((U ^ 2 + 1) / A) := by ring_nf
        have e0' : Real.exp (2 / A * (U ^ 2 + 1) + 0 * U) = Real.exp (2 * ((U ^ 2 + 1) / A)) := by ring_nf
        have e1' : Real.exp (-1 * v ^ 2) = Real.exp (-v ^ 2) := by ring_nf
        rw [e9, e2, e0, e0', e1']
        have hT := htl
        rw [← hU] at hT
        linarith [hT]
    have hI : ‖∫ v : ℝ, (f v - g v)‖ ≤ ∫ v : ℝ, Φb' A a t σ v :=
      norm_integral_le_of_norm_le (integrable_Φb' ht0 ht5 (by linarith)) (Filter.Eventually.of_forall hpt)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hs.le)).trans ?_
    rw [integral_Φb' ht0 ht5 (by linarith)]
    have hk1 : 0 ≤ 1 / A := by positivity
    have hk1' : 1 / A ≤ 1 / 10 ^ 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hk2 : 0 ≤ 2 / A := by positivity
    have hk2' : 2 / A ≤ 1 / 10 ^ 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have b9 := GE_log9_le hk1 hk1' ht0 ht5 hσ4
    have b2 := GE_log2_le hk1 hk1' ht0 ht5 hσ4
    have b0 := GE_zero_le hk1 hk1' ht0 ht5 hσ4
    have b0' := GE_zero_le hk2 hk2' ht0 ht5 hσ4
    have hδ : Real.exp (-1000) * Real.sqrt 2 ≤ 1 / 10 ^ 9 := by
      have h1 : Real.exp (-1000) ≤ 1 / 10 ^ 10 := by
        have h2 : Real.exp 1000 = Real.exp 1 ^ 1000 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have h4 : (2 : ℝ) ^ 1000 ≤ Real.exp 1 ^ 1000 := pow_le_pow_left₀ (by norm_num) h3 1000
        have h5 : (10 : ℝ) ^ 10 ≤ 2 ^ 1000 :=
          calc (10 : ℝ) ^ 10 ≤ 2 ^ 34 := by norm_num
            _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have hE : (10 : ℝ) ^ 10 ≤ Real.exp 1000 := by rw [h2]; exact h5.trans h4
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hE
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have := Real.exp_pos (-1000)
      nlinarith [Real.sqrt_nonneg 2]
    unfold epsB'
    rw [rpow9, rpow2]
    have e9p := Real.exp_pos (Real.log 9 * σ)
    have e2p := Real.exp_pos (-Real.log 2 * σ)
    have hq9 : 0.2 / (a - 0.865) * GE (1 / A) (Real.log 9) t σ ≤ 0.3 * Real.exp (Real.log 9 * σ) / (a - 1) := by
      calc 0.2 / (a - 0.865) * GE (1 / A) (Real.log 9) t σ ≤ 0.2 / (a - 0.865) * (1.5 * Real.exp (Real.log 9 * σ)) :=
            mul_le_mul_of_nonneg_left b9 (div_nonneg (by norm_num) (by linarith))
        _ = 0.3 * Real.exp (Real.log 9 * σ) / (a - 0.865) := by ring
        _ ≤ 0.3 * Real.exp (Real.log 9 * σ) / (a - 1) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hq2 : 0.029 / a * GE (1 / A) (-Real.log 2) t σ + 0.071 / a * GE (1 / A) (-Real.log 2) t σ ≤
        0.11 * Real.exp (-Real.log 2 * σ) / (a - 1) := by
      calc 0.029 / a * GE (1 / A) (-Real.log 2) t σ + 0.071 / a * GE (1 / A) (-Real.log 2) t σ
            = 0.1 / a * GE (1 / A) (-Real.log 2) t σ := by ring
        _ ≤ 0.1 / a * (1.03 * Real.exp (-Real.log 2 * σ)) :=
            mul_le_mul_of_nonneg_left b2 (div_nonneg (by norm_num) (by linarith))
        _ = 0.103 * Real.exp (-Real.log 2 * σ) / a := by ring
        _ ≤ 0.11 * Real.exp (-Real.log 2 * σ) / a := by gcongr; norm_num
        _ ≤ 0.11 * Real.exp (-Real.log 2 * σ) / (a - 1) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hsplit : (0.3 * Real.exp (Real.log 9 * σ) + 0.11 * Real.exp (-Real.log 2 * σ)) / (a - 1) =
        0.3 * Real.exp (Real.log 9 * σ) / (a - 1) + 0.11 * Real.exp (-Real.log 2 * σ) / (a - 1) := by ring
    rw [hsplit]
    have hc3 : 1 / 10 ^ 12 * GE (1 / A) 0 t σ ≤ 1 / 10 ^ 12 * (1 + 1 / (4 * 10 ^ 8)) :=
      mul_le_mul_of_nonneg_left b0 (by norm_num)
    linarith

end Remainder

section Chain

open DeBruijnNewman DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb DbnConverse.HeatFlow.Assembly
  DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow
  DbnConverse.HeatFlow.Approx

/-- HB's "final inequality" for the corrected (eps): `< 1/25` on `−3 ≤ σ ≤ 4`, `a ≥ 60000`. -/
lemma epsB'_lt {σ a : ℝ} (hσ : σ ∈ Icc (-3 : ℝ) 4) (ha : 60000 ≤ a) : epsB' σ a < 1 / 25 := by
  have h9 : (9 : ℝ) ^ σ ≤ 9 ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ.2
  have h2 : (2 : ℝ) ^ (-σ) ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hσ.1])
  have h9' : (9 : ℝ) ^ (4 : ℝ) = 6561 := by norm_num
  have h2' : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  have hn : 0.3 * (9 : ℝ) ^ σ + 0.11 * (2 : ℝ) ^ (-σ) ≤ 1969.2 := by
    rw [h9'] at h9; rw [h2'] at h2; linarith
  unfold epsB'
  have hd : (0.3 * (9 : ℝ) ^ σ + 0.11 * (2 : ℝ) ^ (-σ)) / (a - 1) ≤ 1969.2 / 59999 := by
    have hpos : 0 ≤ 0.3 * (9 : ℝ) ^ σ + 0.11 * (2 : ℝ) ^ (-σ) := by positivity
    calc (0.3 * (9 : ℝ) ^ σ + 0.11 * (2 : ℝ) ^ (-σ)) / (a - 1) ≤ 1969.2 / (a - 1) :=
          div_le_div_of_nonneg_right hn (by linarith)
      _ ≤ 1969.2 / 59999 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have : (1969.2 : ℝ) / 59999 + 1 / 10 ^ 8 < 1 / 25 := by norm_num
  linarith

/-- One remainder integral from `RemainderR'`: `|R_{t,N}(σ+iT)| ≤ (1/2 + 1/25) e^{tπ²/64}|M₀(iT')|`. -/
lemma norm_Rt_le' (hR : RemainderR') {t x σ : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 5)) (hx : 6 * 10 ^ 10 ≤ x)
    (hσ : σ ∈ Icc (-3 : ℝ) 4) :
    ‖Rt t (Nz t x) (σ + (x / 2 : ℝ) * I)‖ ≤ 27 / 50 * (Real.exp (t * π ^ 2 / 64) * ‖M0 (Tp t x * I)‖) := by
  obtain ⟨C₀, ε, he, hC, hε⟩ := hR t ht x hx σ hσ
  have hε' : ‖ε‖ < 1 / 25 := lt_of_le_of_lt hε (epsB'_lt hσ (aT_ge ht.1.le hx))
  rw [Nz_eq_floor, he]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ωN, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖C₀ + ε‖ ≤ 27 / 50 := by
    refine (norm_add_le _ _).trans ?_; linarith
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos (t * π ^ 2 / 64)).le (norm_nonneg (M0 (Tp t x * I))))
  linarith

/-- Both remainder integrals over `B_t` from `RemainderR'`: `≤ 2.16/Q` (as `Approx.remainder_le`). -/
theorem remainder_le' (hR : RemainderR') (hNo : NormaliseR) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 5)) {z : ℂ}
    (hz : Band z) :
    ‖(Rt t (Nz t z.re) (vOf z) + starF (Rt t (Nz t z.re)) (wOf z)) / Bt t z‖ ≤ 2.16 / (z.re / (4 * π)) := by
  obtain ⟨hx, hy3, hy6⟩ := hz
  set x := z.re
  set y := z.im
  have hσ1 : (1 - y) / 2 ∈ Icc (-3 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have hσ2 : (1 + y) / 2 ∈ Icc (-3 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have r1 := norm_Rt_le' hR ht hx hσ1
  have r2 := norm_Rt_le' hR ht hx hσ2
  rw [← vOf_eq] at r1
  rw [← conj_wOf_eq] at r2
  have hn := hNo t ⟨ht.1.le, ht.2⟩ x hx y ⟨hy3, by linarith⟩
  rw [← conj_wOf_eq] at hn
  have hwim : (wOf z).im ≠ 0 := by rw [im_wOf]; intro h; linarith
  have hB : ‖Bt t z‖ = ‖Mt t (conj (wOf z))‖ := by
    rw [Mt_conj t hwim, Complex.norm_conj]; rfl
  have hBpos : 0 < ‖Bt t z‖ := norm_pos_iff.2 (Bt_ne_zero t (by linarith))
  have hQ := Q_pos hx
  have hQ1 : 1 ≤ x / (4 * π) := by nlinarith [Q_ge_sq hx]
  have hpow : (x / (4 * π)) ^ (-((1 + y) / 4)) ≤ (x / (4 * π))⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hexp : Real.exp (-(t * Lq x ^ 2 / 16)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := ht.1.le; have := sq_nonneg (Lq x); nlinarith
  set K := Real.exp (t * π ^ 2 / 64) * ‖M0 (Tp t x * I)‖
  have hK : K ≤ 2 * (x / (4 * π))⁻¹ * ‖Bt t z‖ := by
    rw [hB]
    refine hn.trans ?_
    have hM := norm_nonneg (Mt t (conj (wOf z)))
    have hp0 : 0 ≤ (x / (4 * π)) ^ (-((1 + y) / 4)) := by positivity
    have := mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    nlinarith
  rw [norm_div, div_le_iff₀ hBpos]
  have hsum : ‖Rt t (Nz t x) (vOf z) + starF (Rt t (Nz t x)) (wOf z)‖ ≤ 2 * (27 / 50 * K) := by
    refine (norm_add_le _ _).trans ?_
    have : ‖starF (Rt t (Nz t x)) (wOf z)‖ = ‖Rt t (Nz t x) (conj (wOf z))‖ := by
      simp [starF]
    rw [this]; linarith
  have e : 2.16 / (x / (4 * π)) * ‖Bt t z‖ = 2 * (27 / 50 * (2 * (x / (4 * π))⁻¹ * ‖Bt t z‖)) := by
    rw [div_eq_mul_inv]; ring
  rw [e]; nlinarith

/-- HB's Lemma approx for `0 < t ≤ 1/5` from `RemainderR'` (as `Approx.approx_pos`). -/
theorem approx_pos' (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hR : RemainderR')
    (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 5)) {z : ℂ} (hz : Band z) :
    ‖Eerr t (Nz t z.re) z‖ ≤ 2 / 10 ^ 8 := by
  have hx := hz.1
  set N := Nz t z.re
  set e := Real.exp (dX z.re) - 1
  obtain ⟨hd0, hd1⟩ := dX_lt hx
  have he : e ≤ 2 / 10 ^ 10 := by
    have h := Real.abs_exp_sub_one_le (x := dX z.re) (by rw [abs_of_nonneg hd0]; linarith)
    rw [abs_of_nonneg hd0] at h
    have := le_abs_self (Real.exp (dX z.re) - 1); linarith
  have he0 : 0 ≤ e := by have := Real.add_one_le_exp (dX z.re); simp only [e]; linarith
  rw [Eerr_decomp hRS hRes hG ht.1 hz N]
  refine (norm_add₃_le).trans ?_
  have hb : ∀ n ∈ Finset.Icc 1 N, ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ +
      ‖gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 2.01 * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    obtain ⟨w1, w2⟩ := hW t ⟨ht.1.le, ht.2⟩ z hz n hn
    linarith
  have s1 : ‖∑ n ∈ Finset.Icc 1 N, (starF (rt t n) (wOf z) / Bt t z - (hw t n : ℂ) / (n : ℂ) ^ sB t z)‖ +
      ‖∑ n ∈ Finset.Icc 1 N, (rt t n (vOf z) / Bt t z - gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z))‖ ≤
      e * (2.01 * 1.645) := by
    refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, e * (2.01 * (1 / (n : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨a1, a2⟩ := hS t ht z hz n hn
          have := hb n hn
          nlinarith
      _ = e * (2.01 * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ e * (2.01 * 1.645) := by
          have := (sum_inv_sq_le N).trans pi_sq_le
          gcongr
  have s2 := remainder_le' hR hNo ht hz
  have hQ : 2.16 / (z.re / (4 * π)) ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ (Q_pos hx)]
    have := Q_ge_sq hx
    nlinarith
  nlinarith

/-- HB's Lemma approx for `0 ≤ t ≤ 1/5` from `RemainderR'` (as `Approx.approx`). -/
theorem approx' (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hR : RemainderR')
    (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) {z : ℂ} (hz : Band z) :
    ‖Eerr t (Nz t z.re) z‖ ≤ 2 / 10 ^ 8 := by
  rcases ht.1.lt_or_eq with h | h
  · exact approx_pos' hRS hRes hG hR hNo hS hW ⟨h, ht.2⟩ hz
  subst h
  have hQ : 0 ≤ z.re / (4 * π) := (Q_pos hz.1).le
  have hc := (continuous_Eerr_t (Nz 0 z.re) (z := z) (by linarith [hz.2.1])).norm
  have hlim : Tendsto (fun t : ℝ => ‖Eerr t (Nz 0 z.re) z‖) (𝓝[>] 0) (𝓝 ‖Eerr 0 (Nz 0 z.re) z‖) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  have h5 : Ioo (0 : ℝ) (1 / 5) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [Nz_eventually z.re hQ, h5] with t hN ht5
  rw [← hN]
  exact approx_pos' hRS hRes hG hR hNo hS hW ⟨ht5.1, ht5.2.le⟩ hz

/-- **`ApproxDisk X` from `RemainderR'`** and the other named statements (as `Approx.approxDisk_of_props`). -/
theorem approxDisk_of_remainderR' (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hR : RemainderR')
    (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) (hF : FrozenWeights) : ApproxDisk X := by
  intro t ht x hx
  have hx6 : 6 * 10 ^ 10 ≤ x := le_trans PointBounds.X_ge hx
  have hX : (6 * 10 ^ 10 : ℝ) + 1 ≤ X := by norm_num [X]
  have hc : Band ⟨x, p⟩ := ⟨hx6, by norm_num [p], by norm_num [p]⟩
  have key := approx' hRS hRes hG hR hNo hS hW ht hc
  refine ⟨key.trans (by norm_num), fun z hz => ?_⟩
  obtain ⟨r1, r2, i1, i2⟩ := disk_re_im hz
  have hzr : 6 * 10 ^ 10 ≤ z.re := by linarith
  have hzB : Band z := ⟨hzr, i1, by linarith⟩
  have hEz := approx' hRS hRes hG hR hNo hS hW ht hzB
  set N1 := Nz t z.re
  set N0 := Nz t x
  have hN0 : N0 ≤ N1 + 1 := Nz_near ht.1 hzr (by rw [abs_le]; constructor <;> linarith)
  have hN1 : N1 ≤ N0 + 1 := Nz_near ht.1 hx6 (by rw [abs_le]; constructor <;> linarith)
  have hN1g : 60000 ≤ N1 := Nz_ge60 ht.1 hzr
  have extra : ∀ n : ℕ, 60000 ≤ n → ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ ≤ 1 / (n : ℝ) ^ 2 →
      ‖gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 1.02 * ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ →
      ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z + gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 3 / 60000 ^ 2 := by
    intro n hn h1 h2
    have hn' : (60000 : ℝ) ≤ n := by exact_mod_cast hn
    have hinv : 1 / (n : ℝ) ^ 2 ≤ 1 / 60000 ^ 2 := by gcongr
    refine (norm_add_le _ _).trans ?_
    nlinarith [norm_nonneg ((hw t n : ℂ) / (n : ℂ) ^ sB t z)]
  have hfin : (2 : ℝ) / 10 ^ 8 + 3 / 60000 ^ 2 ≤ 2 / 10 ^ 6 := by norm_num
  rcases Nat.lt_trichotomy N0 N1 with h | h | h
  · have e : N1 = N0 + 1 := by omega
    have hE := Eerr_succ t N0 z
    rw [← e] at hE
    have hm := hW t ht z hzB N1 (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    have hx1 := extra N1 hN1g hm.1 (hm.2.trans (by gcongr; norm_num))
    have : Eerr t N0 z = Eerr t N1 z + ((hw t N1 : ℂ) / (N1 : ℂ) ^ sB t z +
        gam t z * ((hw t N1 : ℂ) / (N1 : ℂ) ^ sA t z)) := by rw [hE]; ring
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [h]; exact hEz.trans (by norm_num)
  · have e : N0 = N1 + 1 := by omega
    rw [e, Eerr_succ]
    obtain ⟨f1, f2⟩ := hF t ht z hzr i1 (by linarith)
    have hx1 := extra (N1 + 1) (by omega) f1 f2
    refine (norm_sub_le _ _).trans ?_
    linarith

/-- **`ApproxDisk X` from three named statements**, none of them false as far as float checks show:
the Riemann–Siegel formula, its residue expansion, and `AriasNorm`. -/
theorem approxDisk_of_ariasNorm (hRS : RSFormula) (hRes : RSResidues) (hAN : AriasNorm) : ApproxDisk X :=
  approxDisk_of_remainderR' hRS hRes SubGaussian.subGaussian (remainderR'_of_ariasNorm hAN)
    Normalise.normaliseR Summand.summandErr Weights.mainWeights Weights.frozenWeights

/-- D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` replaced by `RSFormula`, `RSResidues` and `AriasNorm`. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_ariasNorm {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma X)
    (hRS : RSFormula) (hRes : RSResidues) (hAN : AriasNorm)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Rows.deBruijnNewmanConstant_le_heatFlow_of_rows hb1 hb2 hb hhead
    (approxDisk_of_ariasNorm hRS hRes hAN) hs hk

end Chain

end DbnConverse.HeatFlow.AriasNorm
