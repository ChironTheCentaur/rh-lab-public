import LeanClassics.SelbergAux

/-!
# Selberg's mean square under RH: the zero sum in mean square

For a function `ĝ` with `|ĝ(r)| ≤ M'/(1 + r²)` and `|ĝ(r)|² ≤ M δ²/(1 + δ²r²)`, put
`S(u) = ∑_ρ m_ρ ĝ(γ_ρ) e^{iγ_ρ u}` (over the nontrivial zeros `ρ = 1/2 + iγ_ρ`, absolutely convergent).
`integral_norm_sq_Sz_le`: under RH, for every real `U`,

  `∫_U^{U+3/2} |S(u)|² du ≤ 96 M CK² (2π + 2 Jc) δ (log(1/δ) + 1)²`

with `CK` the constant of `zero_kernel_bound`.

Proof. `∫_U^{U+3/2} F ≤ 2 ∫_0^2 ∫_0^2 F(U − 1/2 + t + s) ds dt` for `F ≥ 0` (`box_le`). Expanding
`|S|² = ∑_{ρ,ρ'} a_ρ ā_ρ' e^{i(γ − γ')u}` (`a_ρ = m_ρ ĝ(γ_ρ)`) and integrating term by term (dominated
convergence) gives `∑_{ρ,ρ'} a_ρ ā_ρ' e^{i(γ−γ')(U−1/2)} E(γ − γ')²` with `E(v) = ∫_0^2 e^{ivs} ds`,
`|E(v)|² ≤ 8/(1 + v²)`. Then `|a_ρ||a_ρ'| ≤ m_ρ m_ρ' (|ĝ(γ)|² + |ĝ(γ')|²)/2` and symmetry bound the
double sum by `8 ∑_ρ m_ρ |ĝ(γ)|² ∑_ρ' m_ρ'/(1 + (γ − γ')²)`, and `zero_kernel_bound` and `tsum_wd_le`
finish. This replaces the unit-interval kernel `min(1, 1/|γ − γ'|)` (which loses a factor `log`) by
`1/(1 + (γ − γ')²)`.
-/

open Complex Real Set MeasureTheory Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.Selberg

/-! ### The box average -/

/-- For `F ≥ 0` continuous, `∫_U^{U+3/2} F ≤ 2 ∫_0^2 ∫_0^2 F(U − 1/2 + t + s) ds dt`. -/
lemma box_le {F : ℝ → ℝ} (hF : Continuous F) (hF0 : ∀ u, 0 ≤ F u) (U : ℝ) :
    ∫ u in U..U + 3 / 2, F u ≤ 2 * ∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, F (U - 1 / 2 + t + s) := by
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..2, F (U - 1 / 2 + t + s) with hI
  have hIc : Continuous I :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s => F (U - 1 / 2 + t + s)) (by fun_prop) 0 2
  have hIeq : ∀ t, I t = ∫ u in U - 1 / 2 + t..U - 1 / 2 + t + 2, F u := fun t => by
    simp only [hI]
    have := intervalIntegral.integral_comp_add_left F (a := 0) (b := 2) (U - 1 / 2 + t)
    simpa using this
  have hI0 : ∀ t, 0 ≤ I t := fun t => by
    rw [hIeq]; exact intervalIntegral.integral_nonneg (by linarith) fun u _ => hF0 u
  have hIlow : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∫ u in U..U + 3 / 2, F u ≤ I t := fun t ht => by
    rw [hIeq]
    exact intervalIntegral.integral_mono_interval (by linarith [ht.2]) (by linarith)
      (by linarith [ht.1]) (Eventually.of_forall fun u => hF0 u) (hF.intervalIntegrable _ _)
  have h1 : ∫ t in (0 : ℝ)..1 / 2, I t ≤ ∫ t in (0 : ℝ)..2, I t :=
    intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
      (Eventually.of_forall hI0) (hIc.intervalIntegrable _ _)
  have h2 : ∫ t in (0 : ℝ)..1 / 2, (∫ u in U..U + 3 / 2, F u) ≤ ∫ t in (0 : ℝ)..1 / 2, I t :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hIc.intervalIntegrable _ _) hIlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

/-! ### `E(v) = ∫_0^2 e^{ivs} ds` -/

/-- `E(v) = ∫_0^2 e^{ivs} ds`. -/
def Ez (v : ℝ) : ℂ := ∫ s in (0 : ℝ)..2, cexp (I * v * s)

lemma norm_cexp_I_mul (x : ℝ) : ‖cexp (I * x)‖ = 1 := by
  rw [show I * (x : ℂ) = (x : ℂ) * I by ring]; exact Complex.norm_exp_ofReal_mul_I x

lemma norm_cexp_I_mul_mul (v s : ℝ) : ‖cexp (I * v * s)‖ = 1 := by
  rw [mul_assoc, ← Complex.ofReal_mul]; exact norm_cexp_I_mul _

lemma norm_Ez_le_two (v : ℝ) : ‖Ez v‖ ≤ 2 := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2) (C := 1)
    (f := fun s : ℝ => cexp (I * v * s)) (fun s _ => (norm_cexp_I_mul_mul v s).le)
  simpa [Ez] using this

lemma norm_Ez_sq_le (v : ℝ) : ‖Ez v‖ ^ 2 * (1 + v ^ 2) ≤ 8 := by
  have h2 := norm_Ez_le_two v
  have h0 := norm_nonneg (Ez v)
  rcases eq_or_ne v 0 with rfl | hv
  · nlinarith
  have hc : I * (v : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hv)
  have he : Ez v = (cexp (I * v * 2) - cexp (I * v * 0)) / (I * v) := by
    simp only [Ez]
    have := integral_exp_mul_complex (a := 0) (b := 2) hc
    simpa using this
  have hn : ‖Ez v‖ * |v| ≤ 2 := by
    rw [he, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_mul_cancel₀ _ (abs_pos.mpr hv).ne']
    refine (norm_sub_le _ _).trans ?_
    rw [show I * (v : ℂ) * 2 = I * ((v * 2 : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul]
    norm_num
  have : ‖Ez v‖ ^ 2 * v ^ 2 ≤ 4 := by
    have := mul_le_mul hn hn (by positivity) (by norm_num)
    rw [show ‖Ez v‖ * |v| * (‖Ez v‖ * |v|) = ‖Ez v‖ ^ 2 * v ^ 2 by rw [← sq_abs v]; ring] at this
    linarith
  nlinarith

/-! ### The zero sum `S` -/

section zeros

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

instance : Countable C := LeanClassics.ZeroSum.carrier_countable.to_subtype

variable (gh : ℝ → ℂ)

/-- `a_ρ = m_ρ ĝ(γ_ρ)`. -/
def za (ρ : C) : ℂ := (zeroMult (ρ : ℂ) : ℂ) * gh (ρ : ℂ).im

/-- `S(u) = ∑_ρ a_ρ e^{iγ_ρ u}`. -/
def Sz (u : ℝ) : ℂ := ∑' ρ : C, za gh ρ * cexp (I * (ρ : ℂ).im * u)

/-- The pair term `a_ρ ā_ρ' e^{i(γ − γ')w}`. -/
def zt (p : C × C) (w : ℝ) : ℂ :=
  za gh p.1 * (starRingEnd ℂ) (za gh p.2) * cexp (I * ((p.1 : ℂ).im - (p.2 : ℂ).im) * w)

variable {gh} {M' : ℝ} (hM' : ∀ r, ‖gh r‖ ≤ M' / (1 + r ^ 2))
include hM'

lemma norm_za_le (ρ : C) :
    ‖za gh ρ‖ ≤ M' * ((zeroMult (ρ : ℂ) : ℝ) * (1 ^ 2 / (1 ^ 2 + (ρ : ℂ).im ^ 2))) := by
  rw [za, norm_mul, Complex.norm_natCast]
  calc (zeroMult (ρ : ℂ) : ℝ) * ‖gh (ρ : ℂ).im‖ ≤ (zeroMult (ρ : ℂ) : ℝ) * (M' / (1 + (ρ : ℂ).im ^ 2)) :=
        mul_le_mul_of_nonneg_left (hM' _) (Nat.cast_nonneg _)
    _ = _ := by ring

lemma summable_norm_za : Summable fun ρ : C => ‖za gh ρ‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_za_le hM')
    ((Cramer.summable_carrier_wT 1).mul_left M')

lemma continuous_Sz : Continuous (Sz gh) := by
  refine continuous_tsum (fun ρ => by fun_prop) (summable_norm_za hM') (fun ρ u => ?_)
  rw [norm_mul, norm_cexp_I_mul_mul, mul_one]

lemma summable_norm_pair : Summable fun p : C × C => ‖za gh p.1‖ * ‖za gh p.2‖ :=
  (summable_norm_za hM').mul_of_nonneg (summable_norm_za hM') (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)

omit hM' in
lemma norm_zt (p : C × C) (w : ℝ) : ‖zt gh p w‖ = ‖za gh p.1‖ * ‖za gh p.2‖ := by
  rw [zt, norm_mul, norm_mul, Complex.norm_conj, ← Complex.ofReal_sub, mul_assoc I,
    ← Complex.ofReal_mul, norm_cexp_I_mul, mul_one]

/-- `|S(w)|² = ∑_{ρ,ρ'} a_ρ ā_ρ' e^{i(γ − γ')w}`. -/
lemma normSq_Sz_eq (w : ℝ) : ((‖Sz gh w‖ ^ 2 : ℝ) : ℂ) = ∑' p : C × C, zt gh p w := by
  have hs := summable_norm_za hM'
  have h1 : Summable fun ρ : C => ‖za gh ρ * cexp (I * (ρ : ℂ).im * w)‖ := by
    refine hs.congr fun ρ => ?_; rw [norm_mul, norm_cexp_I_mul_mul, mul_one]
  have h2 : Summable fun ρ : C => ‖(starRingEnd ℂ) (za gh ρ * cexp (I * (ρ : ℂ).im * w))‖ := by
    refine h1.congr fun ρ => ?_; rw [Complex.norm_conj]
  have hconj : (starRingEnd ℂ) (Sz gh w)
      = ∑' ρ : C, (starRingEnd ℂ) (za gh ρ * cexp (I * (ρ : ℂ).im * w)) := by
    rw [Sz]; exact Complex.conj_tsum _
  push_cast
  rw [← Complex.mul_conj', hconj, Sz, tsum_mul_tsum_of_summable_norm h1 h2]
  refine tsum_congr fun p => ?_
  rw [zt, map_mul, ← Complex.exp_conj]
  have e : (starRingEnd ℂ) (I * (p.2 : ℂ).im * w) = -(I * (p.2 : ℂ).im * w) := by
    simp [Complex.conj_ofReal]
  rw [e]
  have e2 : I * ((p.1 : ℂ).im - (p.2 : ℂ).im : ℂ) * w
      = I * (p.1 : ℂ).im * w + -(I * (p.2 : ℂ).im * w) := by ring
  rw [e2, Complex.exp_add]; ring

omit hM' in
/-- Term-by-term integration of a uniformly summable family over `[0, 2]`. -/
lemma hasSum_integral_of_summable {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {b : ι → ℝ}
    (hF : ∀ i, Continuous (F i)) (hb : ∀ i t, ‖F i t‖ ≤ b i) (hbs : Summable b) :
    HasSum (fun i => ∫ t in (0 : ℝ)..2, F i t) (∫ t in (0 : ℝ)..2, ∑' i, F i t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => b i)
    (fun i => (hF i).aestronglyMeasurable) (fun i => Eventually.of_forall fun t _ => hb i t)
    (Eventually.of_forall fun _ _ => hbs) intervalIntegrable_const
    (Eventually.of_forall fun t _ => ?_)
  exact (Summable.of_norm_bounded hbs (fun i => hb i t)).hasSum

/-- The box integral of `|S|²` as a sum over pairs. -/
lemma box_eq (V : ℝ) :
    ((∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, ‖Sz gh (V + t + s)‖ ^ 2 : ℝ) : ℂ)
      = ∑' p : C × C, za gh p.1 * (starRingEnd ℂ) (za gh p.2)
          * cexp (I * ((p.1 : ℂ).im - (p.2 : ℂ).im) * V)
          * (Ez ((p.1 : ℂ).im - (p.2 : ℂ).im) * Ez ((p.1 : ℂ).im - (p.2 : ℂ).im)) := by
  set c : C × C → ℂ := fun p => za gh p.1 * (starRingEnd ℂ) (za gh p.2) with hc
  set v : C × C → ℝ := fun p => (p.1 : ℂ).im - (p.2 : ℂ).im with hv
  have hcn : ∀ p, ‖c p‖ = ‖za gh p.1‖ * ‖za gh p.2‖ := fun p => by
    rw [hc, norm_mul, Complex.norm_conj]
  have hps := summable_norm_pair hM'
  -- inner integral
  have inner : ∀ t : ℝ, ∫ s in (0 : ℝ)..2, ((‖Sz gh (V + t + s)‖ ^ 2 : ℝ) : ℂ)
      = ∑' p, c p * cexp (I * v p * (V + t)) * Ez (v p) := by
    intro t
    have hval : ∀ p : C × C, ∫ s in (0 : ℝ)..2, zt gh p (V + t + s)
        = c p * cexp (I * v p * (V + t)) * Ez (v p) := fun p => by
      have e : ∀ s : ℝ, zt gh p (V + t + s) = c p * cexp (I * v p * (V + t)) * cexp (I * v p * s) :=
        fun s => by
          rw [zt, mul_assoc (c p), ← Complex.exp_add]; simp only [hc, hv]; push_cast; ring_nf
      simp_rw [e]; rw [intervalIntegral.integral_const_mul]; rfl
    have hS := hasSum_integral_of_summable (F := fun p s => zt gh p (V + t + s))
      (b := fun p => ‖za gh p.1‖ * ‖za gh p.2‖) (fun p => by unfold zt; fun_prop)
      (fun p s => (norm_zt p _).le) hps
    simp_rw [hval] at hS
    rw [hS.tsum_eq]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact normSq_Sz_eq hM' _
  have outer : ∫ t in (0 : ℝ)..2, ∑' p, c p * cexp (I * v p * (V + t)) * Ez (v p)
      = ∑' p, c p * cexp (I * v p * V) * (Ez (v p) * Ez (v p)) := by
    have hval : ∀ p : C × C, ∫ t in (0 : ℝ)..2, c p * cexp (I * v p * (V + t)) * Ez (v p)
        = c p * cexp (I * v p * V) * (Ez (v p) * Ez (v p)) := fun p => by
      have e : ∀ t : ℝ, c p * cexp (I * v p * (V + t)) * Ez (v p)
          = (c p * cexp (I * v p * V) * Ez (v p)) * cexp (I * v p * t) := fun t => by
        rw [show I * (v p : ℂ) * ((V : ℂ) + t) = I * v p * V + I * v p * t by ring,
          Complex.exp_add]; ring
      simp_rw [e]; rw [intervalIntegral.integral_const_mul]; rw [← Ez]; ring
    have hS := hasSum_integral_of_summable
      (F := fun p t => c p * cexp (I * v p * (V + t)) * Ez (v p))
      (b := fun p => (‖za gh p.1‖ * ‖za gh p.2‖) * 2) (fun p => by fun_prop)
      (fun p t => by
        rw [norm_mul, norm_mul, hcn, show I * (v p : ℂ) * ((V : ℂ) + t)
          = I * ((v p * (V + t) : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul, mul_one]
        exact mul_le_mul_of_nonneg_left (norm_Ez_le_two _) (by positivity))
      (hps.mul_right 2)
    simp_rw [hval] at hS
    exact hS.tsum_eq.symm
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [← intervalIntegral.integral_ofReal]
  simp_rw [inner]
  rw [outer]
  simp only [hc, hv, Complex.ofReal_sub]

/-- The box integral is at most `∑_{ρ,ρ'} |a_ρ||a_ρ'| · 8/(1 + (γ − γ')²)`. -/
lemma box_le_pairs (V : ℝ) :
    ∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, ‖Sz gh (V + t + s)‖ ^ 2
      ≤ ∑' p : C × C, ‖za gh p.1‖ * ‖za gh p.2‖ * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) := by
  set II := ∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, ‖Sz gh (V + t + s)‖ ^ 2
  have hps := summable_norm_pair hM'
  have hb : ∀ p : C × C, ‖za gh p.1 * (starRingEnd ℂ) (za gh p.2)
        * cexp (I * ((p.1 : ℂ).im - (p.2 : ℂ).im) * V)
        * (Ez ((p.1 : ℂ).im - (p.2 : ℂ).im) * Ez ((p.1 : ℂ).im - (p.2 : ℂ).im))‖
      ≤ ‖za gh p.1‖ * ‖za gh p.2‖ * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) := fun p => by
    set w := (p.1 : ℂ).im - (p.2 : ℂ).im
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_mul,
      show I * (((p.1 : ℂ).im : ℂ) - ((p.2 : ℂ).im : ℂ)) * (V : ℂ) = I * ((w * V : ℝ) : ℂ) by simp only [w]; push_cast; ring, norm_cexp_I_mul,
      mul_one, ← sq]
    have := norm_Ez_sq_le w
    have h8 : ‖Ez w‖ ^ 2 ≤ 8 / (1 + w ^ 2) := by rw [le_div_iff₀ (by positivity)]; exact this
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have hbs : Summable fun p : C × C =>
      ‖za gh p.1‖ * ‖za gh p.2‖ * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) :=
    Summable.of_nonneg_of_le (fun p => by positivity)
      (fun p => mul_le_mul_of_nonneg_left (div_le_self (by norm_num)
        (by nlinarith [sq_nonneg ((p.1 : ℂ).im - (p.2 : ℂ).im)])) (by positivity))
      (hps.mul_right 8)
  have hns := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hbs
  have hII0 : 0 ≤ II := intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => by positivity
  have e := box_eq hM' V
  have : II = ‖((II : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hII0]
  rw [this, e]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hb hbs)

omit hM' in
/-- `m_ρ |ĝ(γ_ρ)|² m_ρ'/(1 + (γ_ρ − γ_ρ')²)`. -/
def zq (gh : ℝ → ℂ) (p : C × C) : ℝ := (zeroMult (p.1 : ℂ) : ℝ) * ‖gh (p.1 : ℂ).im‖ ^ 2 * kz (p.1 : ℂ).im p.2

omit hM' in
lemma zq_nonneg (gh : ℝ → ℂ) (p : C × C) : 0 ≤ zq gh p := by
  unfold zq; have := kz_nonneg (p.1 : ℂ).im p.2; positivity

omit hM' in
lemma pair_le (gh : ℝ → ℂ) (p : C × C) :
    ‖za gh p.1‖ * ‖za gh p.2‖ * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2))
      ≤ 4 * (zq gh p + zq gh p.swap) := by
  rw [za, za, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  unfold zq kz
  simp only [Prod.fst_swap, Prod.snd_swap]
  set m₁ := (zeroMult (p.1 : ℂ) : ℝ)
  set m₂ := (zeroMult (p.2 : ℂ) : ℝ)
  set u₁ := ‖gh (p.1 : ℂ).im‖
  set u₂ := ‖gh (p.2 : ℂ).im‖
  set v := (p.1 : ℂ).im - (p.2 : ℂ).im with hv_def
  have hv : ((p.2 : ℂ).im - (p.1 : ℂ).im) ^ 2 = v ^ 2 := by rw [hv_def]; ring
  rw [hv]
  have hd : 0 < 1 + v ^ 2 := by positivity
  have hm₁ : 0 ≤ m₁ := Nat.cast_nonneg _
  have hm₂ : 0 ≤ m₂ := Nat.cast_nonneg _
  have e1 : m₁ * u₁ * (m₂ * u₂) * (8 / (1 + v ^ 2)) = 8 * (m₁ * m₂) * (u₁ * u₂) / (1 + v ^ 2) := by
    ring
  have e2 : 4 * (m₁ * u₁ ^ 2 * (m₂ / (1 + v ^ 2)) + m₂ * u₂ ^ 2 * (m₁ / (1 + v ^ 2)))
      = 4 * (m₁ * m₂) * (u₁ ^ 2 + u₂ ^ 2) / (1 + v ^ 2) := by ring
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ hd.le
  have : 2 * (u₁ * u₂) ≤ u₁ ^ 2 + u₂ ^ 2 := by nlinarith [sq_nonneg (u₁ - u₂)]
  have hmm : 0 ≤ m₁ * m₂ := mul_nonneg hm₁ hm₂
  nlinarith

/-- **The zero sum in mean square under RH.** -/
theorem integral_norm_sq_Sz_le (hRH : RiemannHypothesis) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ t : ℝ, Summable (kz t) ∧ ∑' ρ, kz t ρ ≤ CK * Real.log (|t| + 3))
    {δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM0 : 0 ≤ M)
    (hM : ∀ r, ‖gh r‖ ^ 2 ≤ M * (δ ^ 2 / (1 + δ ^ 2 * r ^ 2))) (U : ℝ) :
    ∫ u in U..U + 3 / 2, ‖Sz gh u‖ ^ 2
      ≤ 96 * M * CK ^ 2 * (2 * Real.pi + 2 * Jc) * δ * (Real.log (1 / δ) + 1) ^ 2 := by
  obtain ⟨hwS, hwT⟩ := tsum_wd_le hRH hCK0 hCK hδ hδ1
  have hJ := (integral_wJ_le hδ hδ1).2
  -- the fibre sums
  have hfib : ∀ ρ : C, ∑' ρ' : C, zq gh (ρ, ρ')
      ≤ M * CK * ((zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im) := fun ρ => by
    simp only [zq]
    rw [tsum_mul_left]
    have hk := (hCK (ρ : ℂ).im).2
    have hu := hM (ρ : ℂ).im
    have hm : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
    have hK0 : 0 ≤ ∑' ρ', kz (ρ : ℂ).im ρ' := tsum_nonneg (kz_nonneg _)
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖gh (ρ : ℂ).im‖ ^ 2 * ∑' ρ', kz (ρ : ℂ).im ρ'
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (M * (δ ^ 2 / (1 + δ ^ 2 * (ρ : ℂ).im ^ 2)))
            * (CK * Real.log (|(ρ : ℂ).im| + 3)) := by gcongr
      _ = M * CK * ((zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im) := by unfold wd; ring
  have hqs : Summable (zq gh) := by
    refine (summable_prod_of_nonneg (zq_nonneg gh)).mpr ⟨fun ρ => ?_, ?_⟩
    · simp only [zq]; exact (hCK _).1.mul_left _
    · exact Summable.of_nonneg_of_le (fun ρ => tsum_nonneg fun ρ' => zq_nonneg gh _) hfib
        (hwS.mul_left (M * CK))
  have hqs' : Summable fun p : C × C => zq gh p.swap :=
    (Equiv.prodComm C C).summable_iff.mpr hqs
  have hq : ∑' p, zq gh p ≤ 6 * M * CK ^ 2 * (2 * Real.pi + 2 * Jc) * δ
      * (Real.log (1 / δ) + 1) ^ 2 := by
    rw [hqs.tsum_prod' (fun ρ => by simp only [zq]; exact (hCK _).1.mul_left _)]
    calc ∑' ρ, ∑' ρ', zq gh (ρ, ρ') ≤ ∑' ρ : C, M * CK * ((zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im) :=
          (Summable.of_nonneg_of_le (fun ρ => tsum_nonneg fun ρ' => zq_nonneg gh _) hfib
            (hwS.mul_left (M * CK))).tsum_le_tsum hfib (hwS.mul_left (M * CK))
      _ = M * CK * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im := tsum_mul_left
      _ ≤ M * CK * (6 * CK * ((2 * Real.pi + 2 * Jc) * δ * (Real.log (1 / δ) + 1) ^ 2)) := by
          gcongr
          exact hwT.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
      _ = _ := by ring
  have hpairs : ∑' p : C × C, ‖za gh p.1‖ * ‖za gh p.2‖
        * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) ≤ 8 * ∑' p, zq gh p := by
    have hsum := (hqs.add hqs').mul_left 4
    have hps : Summable fun p : C × C => ‖za gh p.1‖ * ‖za gh p.2‖
        * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) :=
      Summable.of_nonneg_of_le (fun p => by positivity) (pair_le gh) hsum
    refine (hps.tsum_le_tsum (pair_le gh) hsum).trans (le_of_eq ?_)
    have hsw : ∑' b : C × C, zq gh b.swap = ∑' b, zq gh b := (Equiv.prodComm C C).tsum_eq (zq gh)
    rw [tsum_mul_left, hqs.tsum_add hqs', hsw]
    ring
  have hbox := box_le (F := fun u => ‖Sz gh u‖ ^ 2) ((continuous_Sz hM').norm.pow 2)
    (fun u => by positivity) U
  have hb2 := box_le_pairs hM' (U - 1 / 2)
  calc ∫ u in U..U + 3 / 2, ‖Sz gh u‖ ^ 2
      ≤ 2 * ∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, ‖Sz gh (U - 1 / 2 + t + s)‖ ^ 2 := hbox
    _ ≤ 2 * (8 * (6 * M * CK ^ 2 * (2 * Real.pi + 2 * Jc) * δ * (Real.log (1 / δ) + 1) ^ 2)) := by
        gcongr
        exact hb2.trans (hpairs.trans (by gcongr))
    _ = _ := by ring

end zeros

end LeanClassics.Selberg
