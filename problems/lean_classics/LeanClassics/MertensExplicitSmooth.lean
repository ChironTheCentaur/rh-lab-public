/-
Explicit M(x), rung 3 (part 2): the smoothed Möbius sum with a named constant.

For a C¹ bump ν on [1/2, 2] with |ν| ≤ A and |ν′| ≤ A′:
* `mellin_nu_le`: |𝓜ν(w)| ≤ 3A on 0 ≤ Re w ≤ 2 (replaces `MertensRH.mellin_nu_bound`'s compactness constant);
* `mellin_nu_deriv_le`: |𝓜ν(w)| ≤ 6A′/|w| on 0 < Re w ≤ 2 (PNT+'s `MellinOfPsi` with its maximum named);
* `mellin_smooth_le`: the two bounds for the smoothed kernel, C₀ = 3A and C₂ = 6A′.
Then `phi_bound_explicit` and `smoothed_bound_explicit` are `MertensB.φ_bound_b` / `smoothed_bound_b` with
these constants, CG from `MertensExplicitG`, and ∫(1 + |t|)^{−(1+η)} dt = 2/η.
-/
import LeanClassics.MertensExplicitG

open Complex Real Set Filter Topology MeasureTheory
open LeanClassics.RHLindelof LeanClassics.MertensB LeanClassics.MertensRH LeanClassics.SBMGen
open LeanClassics.MertensExplicitK LeanClassics.MertensExplicitG
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MertensExplicitSmooth

local notation "𝓜" => mellin

/-- An integral over (0, ∞) of a function supported in [1/2, 2] and bounded by B there is at most (3/2)B. -/
lemma norm_integral_Ioi_supp_le {g : ℝ → ℂ} {B : ℝ} (hsupp : ∀ x ∉ Icc (1 / 2 : ℝ) 2, g x = 0)
    (hg : ∀ x ∈ Icc (1 / 2 : ℝ) 2, ‖g x‖ ≤ B) : ‖∫ x in Ioi (0 : ℝ), g x‖ ≤ B * (3 / 2) := by
  have e1 : ∫ x in Ioi (0 : ℝ), g x = ∫ x, g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hsupp x fun h => hx (by
      show 0 < x; linarith [h.1])
  have e2 : ∫ x in Icc (1 / 2 : ℝ) 2, g x = ∫ x, g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp
  rw [e1, ← e2]
  have hv : (volume : Measure ℝ).real (Icc (1 / 2 : ℝ) 2) = 3 / 2 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  calc ‖∫ x in Icc (1 / 2 : ℝ) 2, g x‖ ≤ B * (volume : Measure ℝ).real (Icc (1 / 2 : ℝ) 2) :=
        norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hg
    _ = B * (3 / 2) := by rw [hv]

lemma rpow_le_of_mem {x a : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) (ha0 : -1 ≤ a) (ha1 : a ≤ 2) :
    x ^ a ≤ 4 := by
  have hx0 : 0 < x := by linarith [hx.1]
  rcases le_total x 1 with h1 | h1
  · calc x ^ a ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 h1 ha0
      _ = x⁻¹ := Real.rpow_neg_one x
      _ ≤ 2 := by rw [inv_le_comm₀ hx0 (by norm_num)]; linarith [hx.1]
      _ ≤ 4 := by norm_num
  · calc x ^ a ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 ha1
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow hx0.le hx.2 (by norm_num)
      _ = 4 := by norm_num

lemma rpow_le_two_of_mem {x a : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) (ha0 : -1 ≤ a) (ha1 : a ≤ 1) :
    x ^ a ≤ 2 := by
  have hx0 : 0 < x := by linarith [hx.1]
  rcases le_total x 1 with h1 | h1
  · calc x ^ a ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 h1 ha0
      _ = x⁻¹ := Real.rpow_neg_one x
      _ ≤ 2 := by rw [inv_le_comm₀ hx0 (by norm_num)]; linarith [hx.1]
  · calc x ^ a ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 ha1
      _ = x := Real.rpow_one x
      _ ≤ 2 := hx.2

lemma not_mem_supp {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) {x : ℝ} (hx : x ∉ Icc (1 / 2 : ℝ) 2) :
    ν x = 0 := by
  by_contra h; exact hx (suppν h)

/-- |𝓜ν(w)| ≤ 3A on 0 ≤ Re w ≤ 2. -/
lemma mellin_nu_le {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) {A : ℝ} (hA : ∀ x, |ν x| ≤ A)
    {w : ℂ} (hw0 : 0 ≤ w.re) (hw2 : w.re ≤ 2) : ‖𝓜 (fun x ↦ (ν x : ℂ)) w‖ ≤ 3 * A := by
  unfold mellin
  have h := norm_integral_Ioi_supp_le (g := fun x : ℝ => (x : ℂ) ^ (w - 1) • (ν x : ℂ)) (B := 2 * A)
    (fun x hx => by simp [not_mem_supp suppν hx]) (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
      simp only [Complex.sub_re, Complex.one_re]
      have hp : x ^ (w.re - 1) ≤ 2 := rpow_le_two_of_mem hx (by linarith) (by linarith)
      exact mul_le_mul hp (hA x) (abs_nonneg _) (by norm_num))
  linarith

/-- |𝓜ν(w)| ≤ 6A′/|w| on 0 < Re w ≤ 2 (integration by parts, PNT+'s `MellinOfPsi_aux`). -/
lemma mellin_nu_deriv_le {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    {A' : ℝ} (hA' : ∀ x, |deriv ν x| ≤ A') {w : ℂ} (hw0 : 0 < w.re) (hw2 : w.re ≤ 2) :
    ‖𝓜 (fun x ↦ (ν x : ℂ)) w‖ ≤ 6 * A' * ‖w‖⁻¹ := by
  have hw : w ≠ 0 := by intro h; rw [h] at hw0; simp at hw0
  have hdsupp : ∀ x ∉ Icc (1 / 2 : ℝ) 2, deriv ν x = 0 := fun x hx => by
    by_contra h; exact hx (Function.support_deriv_subset_Icc suppν h)
  have e : 𝓜 (fun x ↦ (ν x : ℂ)) w = -(1 / w) * ∫ x in Ioi (0 : ℝ), ((deriv ν x : ℝ) : ℂ) * (x : ℂ) ^ w := by
    rw [← MellinOfPsi_aux diffν suppν hw]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [smul_eq_mul]; ring
  rw [e, norm_mul, norm_neg, norm_div, norm_one]
  have h := norm_integral_Ioi_supp_le (g := fun x : ℝ => ((deriv ν x : ℝ) : ℂ) * (x : ℂ) ^ w) (B := 4 * A')
    (fun x hx => by simp [hdsupp x hx]) (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
      have hp : x ^ w.re ≤ 4 := rpow_le_of_mem hx (by linarith) hw2
      have : 0 ≤ x ^ w.re := by positivity
      nlinarith [hA' x, abs_nonneg (deriv ν x)])
  calc 1 / ‖w‖ * ‖∫ x in Ioi (0 : ℝ), ((deriv ν x : ℝ) : ℂ) * (x : ℂ) ^ w‖ ≤ 1 / ‖w‖ * (4 * A' * (3 / 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 6 * A' * ‖w‖⁻¹ := by ring

/-- The two Mellin bounds of the smoothed kernel with named constants C₀ = 3A, C₂ = 6A′. -/
lemma mellin_smooth_le {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    {A A' : ℝ} (hA : ∀ x, |ν x| ≤ A) (hA' : ∀ x, |deriv ν x| ≤ A') {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {s : ℂ} (hs0 : 0 < s.re) (hs2 : s.re ≤ 2) :
    ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ 3 * A * ‖s‖⁻¹ ∧
      ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ 6 * A' * (ε * ‖s‖ ^ 2)⁻¹ := by
  rw [MellinOfSmooth1a diffν suppν hε hs0, norm_mul, norm_inv]
  have hre : ((ε : ℂ) * s).re = ε * s.re := by simp
  have h0 : 0 < ((ε : ℂ) * s).re := by rw [hre]; positivity
  have h2 : ((ε : ℂ) * s).re ≤ 2 := by rw [hre]; nlinarith
  have hn : ‖(ε : ℂ) * s‖ = ε * ‖s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (mellin_nu_le suppν hA h0.le h2) (by positivity)
  · have := mellin_nu_deriv_le diffν suppν hA' h0 h2
    rw [hn] at this
    calc ‖s‖⁻¹ * ‖𝓜 (fun x ↦ (ν x : ℂ)) (↑ε * s)‖ ≤ ‖s‖⁻¹ * (6 * A' * (ε * ‖s‖)⁻¹) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 6 * A' * (ε * ‖s‖ ^ 2)⁻¹ := by
          rw [mul_inv, mul_inv, sq, mul_inv]; ring

/-! ### The φ bound and the smoothed sum -/

/-- ∫_{(0,∞)} (1 + x)^{−(1+η)} dx = 1/η. -/
lemma integral_Ioi_one_add_rpow {η : ℝ} (hη : 0 < η) :
    ∫ x in Ioi (0 : ℝ), (1 + x) ^ (-(1 + η)) = 1 / η := by
  have hint : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1 + η))) :=
    integrable_one_add_norm (by simp; linarith)
  have hint' : IntegrableOn (fun x : ℝ => (1 + x) ^ (-(1 + η))) (Ioi 0) := by
    refine (hint.integrableOn (s := Ioi 0)).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < x from hx)]
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / η) * (1 + x) ^ (-η))
      ((1 + x) ^ (-(1 + η))) x := by
    intro x hx
    have hx0 : (0 : ℝ) < 1 + x := by have : (0 : ℝ) < x := hx; linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := (h1.rpow_const (p := -η) (Or.inl hx0.ne')).const_mul (-(1 / η))
    convert h2 using 1
    rw [show -η - 1 = -(1 + η) by ring]
    field_simp
  have hcont : ContinuousWithinAt (fun x : ℝ => -(1 / η) * (1 + x) ^ (-η)) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by norm_num))))
  have hlim : Tendsto (fun x : ℝ => -(1 / η) * (1 + x) ^ (-η)) atTop (𝓝 (-(1 / η) * 0)) := by
    refine Tendsto.const_mul _ ?_
    exact (tendsto_rpow_neg_atTop hη).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint' hlim]
  simp

/-- ∫_ℝ (1 + |t|)^{−(1+η)} dt = 2/η. -/
lemma integral_one_add_abs_rpow {η : ℝ} (hη : 0 < η) :
    ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) = 2 / η := by
  have := integral_comp_abs (f := fun x : ℝ => (1 + x) ^ (-(1 + η)))
  rw [this, integral_Ioi_one_add_rpow hη]; ring

/-- The named constant of the φ bound: K_φ = CG · (3A)^{1−2η} (6A′)^{2η} · 4^{1+2η}. -/
def Kphi (b δ η A A' : ℝ) : ℝ :=
  CG b δ η * ((3 * A) ^ (1 - 2 * η) * (6 * A') ^ (2 * η)) * 4 ^ (1 + 2 * η)

lemma phi_bound_explicit (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Icc (1 / 2) 2) {A A' : ℝ} (hA0 : 0 < A) (hA'0 : 0 < A')
    (hA : ∀ x, |ν x| ≤ A) (hA' : ∀ x, |deriv ν x| ≤ A') {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {X : ℝ} (hX : 0 < X)
    {σ t : ℝ} (hσ0 : b + 2 * δ ≤ σ) (hσ1 : σ ≤ 2) :
    ‖φ ν ε X (σ + t * I)‖ ≤ Kphi b δ η A A' * ε ^ (-(2 * η)) * X ^ σ * (1 + |t|) ^ (-(1 + η)) := by
  set l : ℝ := 2 * η with hl
  set s : ℂ := σ + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  set u : ℝ := 1 + |t| with hu
  have hu1 : 1 ≤ u := by linarith [abs_nonneg t]
  have hsn : u / 4 ≤ ‖s‖ := by
    have h1 : |t| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
    have h2 : σ ≤ ‖s‖ := by
      rw [← hsre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm s)
    rw [hu]; linarith
  have hsn0 : 0 < ‖s‖ := by linarith
  have hσpos : 0 < σ := by linarith
  obtain ⟨hM1, hM2⟩ := mellin_smooth_le diffν suppν hA hA' hε hε1 (s := s) (by rw [hsre]; exact hσpos)
    (by rw [hsre]; exact hσ1)
  have hMg := min_le_geom (norm_nonneg _) (by positivity : 0 ≤ l) (by linarith : l ≤ 1) hM1 hM2
  rw [interp_alg (by positivity) (by positivity) hε hsn0] at hMg
  have hspow : ‖s‖ ^ (-(1 + l)) ≤ 4 ^ (1 + l) * u ^ (-(1 + l)) := by
    calc ‖s‖ ^ (-(1 + l)) ≤ (u / 4) ^ (-(1 + l)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsn (by linarith)
      _ = 4 ^ (1 + l) * u ^ (-(1 + l)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            div_eq_mul_inv, inv_inv, mul_comm]
  have hM' : ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤
      (3 * A) ^ (1 - l) * (6 * A') ^ l * ε ^ (-l) * (4 ^ (1 + l) * u ^ (-(1 + l))) :=
    hMg.trans (mul_le_mul_of_nonneg_left hspow (by positivity))
  have hX' : ‖(X : ℂ) ^ s‖ = X ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hsre]
  have hGs : ‖G s‖ ≤ CG b δ η * u ^ η :=
    G_bound_explicit hH hb₀ hb₁ hδ0 hδ hη (by linarith) hσ0 hσ1
  have hupow : u ^ η * u ^ (-(1 + l)) = u ^ (-(1 + η)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; rw [hl]; ring
  have hCG := CG_nonneg b δ η
  unfold φ
  rw [norm_mul, norm_mul, hX']
  calc ‖G s‖ * ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ * X ^ σ
      ≤ (CG b δ η * u ^ η) * ((3 * A) ^ (1 - l) * (6 * A') ^ l * ε ^ (-l) *
          (4 ^ (1 + l) * u ^ (-(1 + l)))) * X ^ σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hGs hM' (norm_nonneg _) (by positivity))
          (by positivity)
    _ = CG b δ η * ((3 * A) ^ (1 - l) * (6 * A') ^ l) * 4 ^ (1 + l) * ε ^ (-l) * X ^ σ *
          (u ^ η * u ^ (-(1 + l))) := by ring
    _ = _ := by rw [hupow, Kphi]

lemma Kphi_nonneg (b δ η : ℝ) {A A' : ℝ} (hA0 : 0 < A) (hA'0 : 0 < A') : 0 ≤ Kphi b δ η A A' := by
  have := CG_nonneg b δ η
  unfold Kphi; positivity

/-- **Rung 3.** Given no zeros right of b, for a C¹ bump ν on [1/2, 2] with mass one, |ν| ≤ A, |ν′| ≤ A′:
|∑ μ(n) Smooth1(n/X)| ≤ (K_φ/(πη)) ε^{−2η} X^{b+2δ} for X ≥ 1 and 0 < ε < 1. -/
theorem smoothed_bound_explicit (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {A A' : ℝ} (hA0 : 0 < A) (hA'0 : 0 < A')
    (hA : ∀ x, |ν x| ≤ A) (hA' : ∀ x, |deriv ν x| ≤ A') {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {X : ℝ} (hX : 1 ≤ X) :
    ‖∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / X) : ℂ)‖ ≤
      Kphi b δ η A A' / (π * η) * ε ^ (-(2 * η)) * X ^ (b + 2 * δ) := by
  set K := Kphi b δ η A A' with hKdef
  have hK : 0 ≤ K := Kphi_nonneg b δ η hA0 hA'0
  have hb : ∀ σ t : ℝ, b + 2 * δ ≤ σ → σ ≤ 2 →
      ‖φ ν ε X (σ + t * I)‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ * (1 + |t|) ^ (-(1 + η)) :=
    fun σ t h0 h1 => phi_bound_explicit hH hb₀ hb₁ diffν suppν hA0 hA'0 hA hA' hδ0 hδ hη hη1 hε hε1
      (by linarith) h0 h1
  have hint : Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + η))) := by
    have : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1 + η))) volume :=
      integrable_one_add_norm (by simp; linarith)
    simpa [Real.norm_eq_abs] using this
  set Iη : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) with hIη
  have hIηv : Iη = 2 / η := integral_one_add_abs_rpow hη
  have hX0 : 0 < X := by linarith
  set σ₀ : ℝ := b + 2 * δ with hσ₀
  have hcont : ∀ σ : ℝ, b < σ → Continuous (fun t : ℝ => φ ν ε X (σ + t * I)) := by
    intro σ hσ
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    exact ContinuousAt.comp (g := φ ν ε X) (f := fun t : ℝ => (σ : ℂ) + t * I)
      (φ_differentiableAt_b hH hb₀ hb₁ diffν νpos suppν mass_one hε hε1 hX0 (by simpa using hσ)).continuousAt
      hc
  have hlineint : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 2 → Integrable (fun t : ℝ => φ ν ε X (σ + t * I)) := by
    intro σ h0 h1
    refine (hint.const_mul (K * ε ^ (-(2 * η)) * X ^ σ)).mono'
      (hcont σ (by linarith)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    exact hb σ t h0 h1
  have hshift := vertical_shift (f := φ ν ε X) (a := σ₀) (b := 2) (by linarith)
    (fun s h0 h1 => φ_differentiableAt_b hH hb₀ hb₁ diffν νpos suppν mass_one hε hε1 hX0 (by linarith))
    (hlineint σ₀ le_rfl (by linarith)) (hlineint 2 (by linarith) le_rfl) (by
      intro η' hη'
      set A₁ : ℝ := K * ε ^ (-(2 * η)) * X ^ (2 : ℝ) with hA₁
      have hA0' : 0 ≤ A₁ := by positivity
      refine ⟨A₁ / η', fun T hT σ hσ => ?_⟩
      have h1 := hb σ T hσ.1 hσ.2
      have hXσ : X ^ σ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hσ.2
      have hu : (1 + |T|) ^ (-(1 + η)) ≤ (1 + |T|)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg T]) (by linarith)
      have hTpos : 0 < 1 + |T| := by linarith [abs_nonneg T]
      calc ‖φ ν ε X (σ + T * I)‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ * (1 + |T|) ^ (-(1 + η)) := h1
        _ ≤ A₁ * (1 + |T|)⁻¹ := by
            rw [hA₁]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hXσ (by positivity)) hu (by positivity)
              (by positivity)
        _ ≤ η' := by
            rw [← div_eq_mul_inv, div_le_iff₀ hTpos]
            have : A₁ ≤ η' * |T| := by rwa [div_le_iff₀ hη', mul_comm] at hT
            nlinarith)
  have hper := smoothed_moebius_dirichlet diffν νpos suppν mass_one hX0 hε hε1
    (σ := 2) (by norm_num) le_rfl
  have hint2 : (∫ t : ℝ, (riemannZeta ((2 : ℝ) + t * I))⁻¹ *
      𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) ((2 : ℝ) + t * I) * (X : ℂ) ^ ((2 : ℝ) + t * I)) =
      ∫ t : ℝ, φ ν ε X ((2 : ℝ) + t * I) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hne : ((2 : ℝ) : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp only [φ, G_eq hne]
  rw [← hper, hint2, ← hshift]
  set Zi := ∫ t : ℝ, φ ν ε X (σ₀ + t * I) with hZi
  have hZ : ‖Zi‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ₀ * Iη := by
    rw [hIη, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hint.const_mul _)
      (ae_of_all _ fun t => hb σ₀ t le_rfl (by linarith))
  have e : 1 / (2 * π * I) * (I * Zi) = Zi / (2 * π) := by
    field_simp [Complex.I_ne_zero]
  have hpi : ‖(2 * (π : ℂ))‖ = 2 * π := by
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [e, norm_div, hpi, div_le_iff₀ (by positivity)]
  calc ‖Zi‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ₀ * Iη := hZ
    _ = K / (π * η) * ε ^ (-(2 * η)) * X ^ σ₀ * (2 * π) := by
        rw [hIηv]; field_simp

end LeanClassics.MertensExplicitSmooth
