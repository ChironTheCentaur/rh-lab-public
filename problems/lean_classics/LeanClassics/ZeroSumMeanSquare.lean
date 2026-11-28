import LeanClassics.SelbergZero
import LeanClassics.SelbergGamma
import Zeta23.WeilEF.ZeroSummability
import Zeta23.Tail

/-!
# Zero sums and Γ-integrals in mean square, for any zero configuration

The analytic core of Selberg's short-interval mean square (`LeanClassics.Selberg`, written there for the
zeros of `ζ` under RH), made generic so that it applies to `L(s, χ)` (rung R2 of the mod-4 Chebyshev-bias
ladder, shared with the weighted-bias rung W3).

For a `Zeta23.ZeroConfig` `Z` (distinct zeros `ρ` with multiplicities `m_ρ`) satisfying the two-sided local
count `N(t, t + 1] ≤ A₀ log(|t| + 3)`:

* `kernel_bound`: `K(t) = ∑_ρ m_ρ/(1 + (t − Im ρ)²) ≤ CK log(|t| + 3)` for every real `t`, with
  `CK = 8 A₀ W` (`W = ∑_{n ∈ ℤ} log(|n| + 3)/(1 + n²)`, zeta23's `totalWeight`). No hypothesis on the real
  parts: the ordinates are `Im ρ`.
* `integral_norm_sq_Sz_le`: for `ĝ` with `|ĝ(r)| ≤ M'/(1 + r²)` and `|ĝ(r)|² ≤ M δ²/(1 + δ²r²)`,
  `S(u) = ∑_ρ m_ρ ĝ(Im ρ) e^{i Im ρ · u}` satisfies, for every real `U`,
  `∫_U^{U+3/2} |S(u)|² du ≤ 96 M CK² (2π + 2 Jc) δ (log(1/δ) + 1)²`
  (the proof of `Selberg.integral_norm_sq_Sz_le`, verbatim, with `ζ`'s zeros replaced by `Z`).
* `integral_norm_sq_Hz_le`: the same for the archimedean term `H(v) = (1/2π) ∫ ĝ(r) G(r) e^{irv} dr`,
  for any continuous bracket `G` with `|G(r)| ≤ Cd log(2 + |r|)` (Plancherel; the proof of
  `Selberg.integral_norm_sq_Hz_le` with `ζ`'s `gammaBracket` replaced by `G`).
-/

open Complex Real Set MeasureTheory Filter Topology FourierTransform
open scoped Interval

noncomputable section

namespace LeanClassics.ZeroMS

open Zeta23
open LeanClassics.Selberg (box_le Ez norm_Ez_sq_le norm_Ez_le_two
  hasSum_integral_of_summable Jc Jc_nonneg wJ integral_wJ_le wd wd_nonneg wd_mul_log wd_le_integral
  integrable_wd_div one_le_log_add_three integrable_hfun hfun_le)

/-! ### The local zero kernel -/

section kernel

variable (Z : ZeroConfig)

local notation "𝒞" => Z.carrier

instance carrier_countable : Countable 𝒞 := by
  have h : ∀ n : ℤ, (Z.carrier ∩ {ρ | (n : ℝ) < ρ.im ∧ ρ.im ≤ n + 1}).Countable :=
    fun n => (Z.finite_window n (n + 1)).countable
  refine (Set.Countable.mono ?_ (Set.countable_iUnion h)).to_subtype
  intro ρ hρ
  refine Set.mem_iUnion.mpr ⟨⌈ρ.im⌉ - 1, hρ, ?_, ?_⟩
  · push_cast; linarith [Int.ceil_lt_add_one ρ.im]
  · push_cast; linarith [Int.le_ceil ρ.im]

/-- `m_ρ/(1 + (t − Im ρ)²)`. -/
def kz (t : ℝ) (ρ : 𝒞) : ℝ := (Z.mult (ρ : ℂ) : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)

lemma kz_nonneg (t : ℝ) (ρ : 𝒞) : 0 ≤ kz Z t ρ := by unfold kz; positivity

/-- `log(|t + n| + 3) ≤ 2 log(|t| + 3) log(|n| + 3)`. -/
lemma log_shift_le (t n : ℝ) :
    Real.log (|t + n| + 3) ≤ 2 * (Real.log (|t| + 3) * Real.log (|n| + 3)) := by
  have ha := one_le_log_add_three t
  have hb := one_le_log_add_three n
  have h1 : Real.log (|t + n| + 3) ≤ Real.log ((|t| + 3) * (|n| + 3)) := by
    refine Real.log_le_log (by positivity) ?_
    have := abs_add_le t n
    nlinarith [abs_nonneg t, abs_nonneg n]
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  nlinarith

/-- **The local zero kernel from the local count**: `∑_ρ m_ρ/(1 + (t − Im ρ)²) ≤ CK log(|t| + 3)`. -/
theorem kernel_bound {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ t : ℝ, Summable (kz Z t) ∧ ∑' ρ, kz Z t ρ ≤ CK * Real.log (|t| + 3) := by
  classical
  have hLC := Tail.LocalCount.ofWindowCount Z hA₀ hloc
  have hW := WeilEF.summable_weight
  have hW0 : 0 ≤ WeilEF.totalWeight := tsum_nonneg fun n =>
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (by positivity)
  refine ⟨8 * A₀ * WeilEF.totalWeight, by positivity, fun t => ?_⟩
  have hfin : ∀ s : Finset 𝒞, ∑ ρ ∈ s, kz Z t ρ
      ≤ 8 * A₀ * WeilEF.totalWeight * Real.log (|t| + 3) := by
    intro s
    set κ : 𝒞 → ℤ := fun ρ => WeilEF.key ((ρ : ℂ).im - t) with hκ
    rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
      (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
    have hfiber : ∀ n ∈ s.image κ, ∑ ρ ∈ s with κ ρ = n, kz Z t ρ
        ≤ 8 * A₀ * Real.log (|t| + 3) * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by
      intro n _
      have hwin := hLC.window (t + n) (s.filter fun ρ => κ ρ = n) (fun ρ hρ => by
        simp only [Finset.mem_filter] at hρ
        have h1 := WeilEF.key_lt ((ρ : ℂ).im - t)
        have h2 := WeilEF.le_key_add_one ((ρ : ℂ).im - t)
        rw [show WeilEF.key ((ρ : ℂ).im - t) = n from hρ.2] at h1 h2
        exact ⟨by linarith, by linarith⟩)
      have hpt : ∀ ρ ∈ s.filter (fun ρ => κ ρ = n),
          kz Z t ρ ≤ (4 / (1 + (n : ℝ) ^ 2)) * (Z.mult ρ : ℝ) := by
        intro ρ hρ
        simp only [Finset.mem_filter] at hρ
        have h1 := WeilEF.key_lt ((ρ : ℂ).im - t)
        have h2 := WeilEF.le_key_add_one ((ρ : ℂ).im - t)
        rw [show WeilEF.key ((ρ : ℂ).im - t) = n from hρ.2] at h1 h2
        have hge := WeilEF.one_add_sq_ge h1 h2
        have hm : (0 : ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
        have hsq : (t - (ρ : ℂ).im) ^ 2 = ((ρ : ℂ).im - t) ^ 2 := by ring
        unfold kz
        rw [hsq, div_le_iff₀ (by positivity)]
        have : (Z.mult (ρ : ℂ) : ℝ) * (1 + (n : ℝ) ^ 2)
            ≤ (Z.mult (ρ : ℂ) : ℝ) * (4 * (1 + ((ρ : ℂ).im - t) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hm
        have e : 4 / (1 + (n : ℝ) ^ 2) * (Z.mult (ρ : ℂ) : ℝ) * (1 + ((ρ : ℂ).im - t) ^ 2)
            = (Z.mult (ρ : ℂ) : ℝ) * (4 * (1 + ((ρ : ℂ).im - t) ^ 2)) / (1 + (n : ℝ) ^ 2) := by
          ring
        rw [e, le_div_iff₀ (by positivity)]
        linarith
      have hlog := log_shift_le t n
      calc ∑ ρ ∈ s with κ ρ = n, kz Z t ρ
          ≤ ∑ ρ ∈ s with κ ρ = n, (4 / (1 + (n : ℝ) ^ 2)) * (Z.mult ρ : ℝ) := Finset.sum_le_sum hpt
        _ = (4 / (1 + (n : ℝ) ^ 2)) * ∑ ρ ∈ s with κ ρ = n, (Z.mult ρ : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (4 / (1 + (n : ℝ) ^ 2)) * (A₀ * Real.log (|t + n| + 3)) :=
            mul_le_mul_of_nonneg_left hwin (by positivity)
        _ ≤ (4 / (1 + (n : ℝ) ^ 2)) * (A₀ * (2 * (Real.log (|t| + 3) * Real.log (|(n : ℝ)| + 3)))) := by
            gcongr
        _ = 8 * A₀ * Real.log (|t| + 3) * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by ring
    have hL0 : 0 ≤ Real.log (|t| + 3) := (one_le_log_add_three t).trans' zero_le_one
    calc ∑ n ∈ s.image κ, ∑ ρ ∈ s with κ ρ = n, kz Z t ρ
        ≤ ∑ n ∈ s.image κ, 8 * A₀ * Real.log (|t| + 3)
            * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := Finset.sum_le_sum hfiber
      _ = 8 * A₀ * Real.log (|t| + 3)
            * ∑ n ∈ s.image κ, Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ 8 * A₀ * Real.log (|t| + 3) * WeilEF.totalWeight := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hW.sum_le_tsum _ fun n _ =>
            div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (by positivity)
      _ = 8 * A₀ * WeilEF.totalWeight * Real.log (|t| + 3) := by ring
  exact ⟨summable_of_sum_le (kz_nonneg Z t) hfin, Real.tsum_le_of_sum_le (kz_nonneg Z t) hfin⟩

/-! ### Sums of a slowly varying weight over the zeros -/

/-- **Weighted zero sums under RH**:
`∑_ρ m_ρ δ² log(|γ| + 3)/(1 + δ²γ²) ≤ 6 CK ∫ δ² log²(|t| + 3)/(1 + δ²t²) dt`. -/
theorem tsum_wd_le {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ t : ℝ, Summable (kz Z t) ∧ ∑' ρ, kz Z t ρ ≤ CK * Real.log (|t| + 3))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Summable (fun ρ : 𝒞 => (Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im) ∧
      ∑' ρ : 𝒞, (Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im ≤ 6 * CK * ∫ t, wJ δ t := by
  have hJ := (integral_wJ_le hδ hδ1).1
  have hfin : ∀ F : Finset 𝒞, ∑ ρ ∈ F, (Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im
      ≤ 6 * CK * ∫ t, wJ δ t := by
    intro F
    have hi : ∀ ρ ∈ F, Integrable fun t => (Z.mult (ρ : ℂ) : ℝ) *
        (wd δ t / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
      fun ρ _ => (integrable_wd_div hδ hδ1 _).const_mul _
    calc ∑ ρ ∈ F, (Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im
        ≤ ∑ ρ ∈ F, (Z.mult (ρ : ℂ) : ℝ) * (6 * ∫ t, wd δ t / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
          Finset.sum_le_sum fun ρ _ =>
            mul_le_mul_of_nonneg_left (wd_le_integral hδ hδ1 _) (Nat.cast_nonneg _)
      _ = 6 * ∫ t, ∑ ρ ∈ F, (Z.mult (ρ : ℂ) : ℝ) * (wd δ t / (1 + (t - (ρ : ℂ).im) ^ 2)) := by
          rw [integral_finsetSum F hi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [integral_const_mul]; ring
      _ ≤ 6 * ∫ t, CK * wJ δ t := by
          gcongr
          · exact integrable_finsetSum F hi
          · exact hJ.const_mul _
          · intro t
            have e : ∑ ρ ∈ F, (Z.mult (ρ : ℂ) : ℝ) * (wd δ t / (1 + (t - (ρ : ℂ).im) ^ 2))
                = wd δ t * ∑ ρ ∈ F, kz Z t ρ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
              unfold kz; ring
            dsimp only
            rw [e, ← wd_mul_log]
            have hs : ∑ ρ ∈ F, kz Z t ρ ≤ CK * Real.log (|t| + 3) :=
              ((hCK t).1.sum_le_tsum F (fun ρ _ => kz_nonneg Z t ρ)).trans (hCK t).2
            calc wd δ t * ∑ ρ ∈ F, kz Z t ρ ≤ wd δ t * (CK * Real.log (|t| + 3)) :=
                  mul_le_mul_of_nonneg_left hs (wd_nonneg δ t)
              _ = CK * (wd δ t * Real.log (|t| + 3)) := by ring
      _ = 6 * CK * ∫ t, wJ δ t := by rw [integral_const_mul]; ring
  have hnn : ∀ ρ : 𝒞, 0 ≤ (Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im :=
    fun ρ => mul_nonneg (Nat.cast_nonneg _) (wd_nonneg δ _)
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩


end kernel

/-! ### The zero sum in mean square -/

section zeros

variable (Z : ZeroConfig)

local notation "𝒞" => Z.carrier

variable (gh : ℝ → ℂ)

/-- `a_ρ = m_ρ ĝ(γ_ρ)`. -/
def za (ρ : 𝒞) : ℂ := (Z.mult (ρ : ℂ) : ℂ) * gh (ρ : ℂ).im

/-- `S(u) = ∑_ρ a_ρ e^{iγ_ρ u}`. -/
def Sz (u : ℝ) : ℂ := ∑' ρ : 𝒞, za Z gh ρ * cexp (I * (ρ : ℂ).im * u)

/-- The pair term `a_ρ ā_ρ' e^{i(γ − γ')w}`. -/
def zt (p : 𝒞 × 𝒞) (w : ℝ) : ℂ :=
  za Z gh p.1 * (starRingEnd ℂ) (za Z gh p.2) * cexp (I * ((p.1 : ℂ).im - (p.2 : ℂ).im) * w)

variable {gh} {M' : ℝ} (hM' : ∀ r, ‖gh r‖ ≤ M' / (1 + r ^ 2)) (hs0 : Summable (kz Z 0))
include hM' hs0

omit hs0 in
lemma norm_za_le (ρ : 𝒞) : ‖za Z gh ρ‖ ≤ M' * kz Z 0 ρ := by
  rw [za, norm_mul, Complex.norm_natCast, kz, zero_sub, neg_sq]
  calc (Z.mult (ρ : ℂ) : ℝ) * ‖gh (ρ : ℂ).im‖ ≤ (Z.mult (ρ : ℂ) : ℝ) * (M' / (1 + (ρ : ℂ).im ^ 2)) :=
        mul_le_mul_of_nonneg_left (hM' _) (Nat.cast_nonneg _)
    _ = _ := by ring

lemma summable_norm_za : Summable fun ρ : 𝒞 => ‖za Z gh ρ‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_za_le Z hM')
    (hs0.mul_left M')

lemma continuous_Sz : Continuous (Sz Z gh) := by
  refine continuous_tsum (fun ρ => by fun_prop) (summable_norm_za Z hM' hs0) (fun ρ u => ?_)
  rw [norm_mul, Selberg.norm_cexp_I_mul_mul, mul_one]

lemma summable_norm_pair : Summable fun p : 𝒞 × 𝒞 => ‖za Z gh p.1‖ * ‖za Z gh p.2‖ :=
  (summable_norm_za Z hM' hs0).mul_of_nonneg (summable_norm_za Z hM' hs0) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)

omit hM' hs0 in
lemma norm_zt (p : 𝒞 × 𝒞) (w : ℝ) : ‖zt Z gh p w‖ = ‖za Z gh p.1‖ * ‖za Z gh p.2‖ := by
  rw [zt, norm_mul, norm_mul, Complex.norm_conj, ← Complex.ofReal_sub, mul_assoc I,
    ← Complex.ofReal_mul, Selberg.norm_cexp_I_mul, mul_one]

/-- `|S(w)|² = ∑_{ρ,ρ'} a_ρ ā_ρ' e^{i(γ − γ')w}`. -/
lemma normSq_Sz_eq (w : ℝ) : ((‖Sz Z gh w‖ ^ 2 : ℝ) : ℂ) = ∑' p : 𝒞 × 𝒞, zt Z gh p w := by
  have hs := summable_norm_za Z hM' hs0
  have h1 : Summable fun ρ : 𝒞 => ‖za Z gh ρ * cexp (I * (ρ : ℂ).im * w)‖ := by
    refine hs.congr fun ρ => ?_; rw [norm_mul, Selberg.norm_cexp_I_mul_mul, mul_one]
  have h2 : Summable fun ρ : 𝒞 => ‖(starRingEnd ℂ) (za Z gh ρ * cexp (I * (ρ : ℂ).im * w))‖ := by
    refine h1.congr fun ρ => ?_; rw [Complex.norm_conj]
  have hconj : (starRingEnd ℂ) (Sz Z gh w)
      = ∑' ρ : 𝒞, (starRingEnd ℂ) (za Z gh ρ * cexp (I * (ρ : ℂ).im * w)) := by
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

/-- The box integral of `|S|²` as a sum over pairs. -/
lemma box_eq (V : ℝ) :
    ((∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, ‖Sz Z gh (V + t + s)‖ ^ 2 : ℝ) : ℂ)
      = ∑' p : 𝒞 × 𝒞, za Z gh p.1 * (starRingEnd ℂ) (za Z gh p.2)
          * cexp (I * ((p.1 : ℂ).im - (p.2 : ℂ).im) * V)
          * (Ez ((p.1 : ℂ).im - (p.2 : ℂ).im) * Ez ((p.1 : ℂ).im - (p.2 : ℂ).im)) := by
  set c : 𝒞 × 𝒞 → ℂ := fun p => za Z gh p.1 * (starRingEnd ℂ) (za Z gh p.2) with hc
  set v : 𝒞 × 𝒞 → ℝ := fun p => (p.1 : ℂ).im - (p.2 : ℂ).im with hv
  have hcn : ∀ p, ‖c p‖ = ‖za Z gh p.1‖ * ‖za Z gh p.2‖ := fun p => by
    rw [hc, norm_mul, Complex.norm_conj]
  have hps := summable_norm_pair Z hM' hs0
  -- inner integral
  have inner : ∀ t : ℝ, ∫ s in (0 : ℝ)..2, ((‖Sz Z gh (V + t + s)‖ ^ 2 : ℝ) : ℂ)
      = ∑' p, c p * cexp (I * v p * (V + t)) * Ez (v p) := by
    intro t
    have hval : ∀ p : 𝒞 × 𝒞, ∫ s in (0 : ℝ)..2, zt Z gh p (V + t + s)
        = c p * cexp (I * v p * (V + t)) * Ez (v p) := fun p => by
      have e : ∀ s : ℝ, zt Z gh p (V + t + s) = c p * cexp (I * v p * (V + t)) * cexp (I * v p * s) :=
        fun s => by
          rw [zt, mul_assoc (c p), ← Complex.exp_add]; simp only [hc, hv]; push_cast; ring_nf
      simp_rw [e]; rw [intervalIntegral.integral_const_mul]; rfl
    have hS := hasSum_integral_of_summable (F := fun p s => zt Z gh p (V + t + s))
      (b := fun p => ‖za Z gh p.1‖ * ‖za Z gh p.2‖) (fun p => by unfold zt; fun_prop)
      (fun p s => (norm_zt Z p _).le) hps
    simp_rw [hval] at hS
    rw [hS.tsum_eq]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact normSq_Sz_eq Z hM' hs0 _
  have outer : ∫ t in (0 : ℝ)..2, ∑' p, c p * cexp (I * v p * (V + t)) * Ez (v p)
      = ∑' p, c p * cexp (I * v p * V) * (Ez (v p) * Ez (v p)) := by
    have hval : ∀ p : 𝒞 × 𝒞, ∫ t in (0 : ℝ)..2, c p * cexp (I * v p * (V + t)) * Ez (v p)
        = c p * cexp (I * v p * V) * (Ez (v p) * Ez (v p)) := fun p => by
      have e : ∀ t : ℝ, c p * cexp (I * v p * (V + t)) * Ez (v p)
          = (c p * cexp (I * v p * V) * Ez (v p)) * cexp (I * v p * t) := fun t => by
        rw [show I * (v p : ℂ) * ((V : ℂ) + t) = I * v p * V + I * v p * t by ring,
          Complex.exp_add]; ring
      simp_rw [e]; rw [intervalIntegral.integral_const_mul]; rw [← Ez]; ring
    have hS := hasSum_integral_of_summable
      (F := fun p t => c p * cexp (I * v p * (V + t)) * Ez (v p))
      (b := fun p => (‖za Z gh p.1‖ * ‖za Z gh p.2‖) * 2) (fun p => by fun_prop)
      (fun p t => by
        rw [norm_mul, norm_mul, hcn, show I * (v p : ℂ) * ((V : ℂ) + t)
          = I * ((v p * (V + t) : ℝ) : ℂ) by push_cast; ring, Selberg.norm_cexp_I_mul, mul_one]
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
    ∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, ‖Sz Z gh (V + t + s)‖ ^ 2
      ≤ ∑' p : 𝒞 × 𝒞, ‖za Z gh p.1‖ * ‖za Z gh p.2‖ * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) := by
  set II := ∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, ‖Sz Z gh (V + t + s)‖ ^ 2
  have hps := summable_norm_pair Z hM' hs0
  have hb : ∀ p : 𝒞 × 𝒞, ‖za Z gh p.1 * (starRingEnd ℂ) (za Z gh p.2)
        * cexp (I * ((p.1 : ℂ).im - (p.2 : ℂ).im) * V)
        * (Ez ((p.1 : ℂ).im - (p.2 : ℂ).im) * Ez ((p.1 : ℂ).im - (p.2 : ℂ).im))‖
      ≤ ‖za Z gh p.1‖ * ‖za Z gh p.2‖ * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) := fun p => by
    set w := (p.1 : ℂ).im - (p.2 : ℂ).im
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_mul,
      show I * (((p.1 : ℂ).im : ℂ) - ((p.2 : ℂ).im : ℂ)) * (V : ℂ) = I * ((w * V : ℝ) : ℂ) by simp only [w]; push_cast; ring, Selberg.norm_cexp_I_mul,
      mul_one, ← sq]
    have := norm_Ez_sq_le w
    have h8 : ‖Ez w‖ ^ 2 ≤ 8 / (1 + w ^ 2) := by rw [le_div_iff₀ (by positivity)]; exact this
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have hbs : Summable fun p : 𝒞 × 𝒞 =>
      ‖za Z gh p.1‖ * ‖za Z gh p.2‖ * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) :=
    Summable.of_nonneg_of_le (fun p => by positivity)
      (fun p => mul_le_mul_of_nonneg_left (div_le_self (by norm_num)
        (by nlinarith [sq_nonneg ((p.1 : ℂ).im - (p.2 : ℂ).im)])) (by positivity))
      (hps.mul_right 8)
  have hns := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hbs
  have hII0 : 0 ≤ II := intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => by positivity
  have e := box_eq Z hM' hs0 V
  have : II = ‖((II : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hII0]
  rw [this, e]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hb hbs)

omit hM' hs0 in
/-- `m_ρ |ĝ(γ_ρ)|² m_ρ'/(1 + (γ_ρ − γ_ρ')²)`. -/
def zq (gh : ℝ → ℂ) (p : 𝒞 × 𝒞) : ℝ := (Z.mult (p.1 : ℂ) : ℝ) * ‖gh (p.1 : ℂ).im‖ ^ 2 * kz Z (p.1 : ℂ).im p.2

omit hM' hs0 in
lemma zq_nonneg (gh : ℝ → ℂ) (p : 𝒞 × 𝒞) : 0 ≤ zq Z gh p := by
  unfold zq; have := kz_nonneg Z (p.1 : ℂ).im p.2; positivity

omit hM' hs0 in
lemma pair_le (gh : ℝ → ℂ) (p : 𝒞 × 𝒞) :
    ‖za Z gh p.1‖ * ‖za Z gh p.2‖ * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2))
      ≤ 4 * (zq Z gh p + zq Z gh p.swap) := by
  rw [za, za, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  unfold zq kz
  simp only [Prod.fst_swap, Prod.snd_swap]
  set m₁ := (Z.mult (p.1 : ℂ) : ℝ)
  set m₂ := (Z.mult (p.2 : ℂ) : ℝ)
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
theorem integral_norm_sq_Sz_le {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ t : ℝ, Summable (kz Z t) ∧ ∑' ρ, kz Z t ρ ≤ CK * Real.log (|t| + 3))
    {δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM0 : 0 ≤ M)
    (hM : ∀ r, ‖gh r‖ ^ 2 ≤ M * (δ ^ 2 / (1 + δ ^ 2 * r ^ 2))) (U : ℝ) :
    ∫ u in U..U + 3 / 2, ‖Sz Z gh u‖ ^ 2
      ≤ 96 * M * CK ^ 2 * (2 * Real.pi + 2 * Jc) * δ * (Real.log (1 / δ) + 1) ^ 2 := by
  obtain ⟨hwS, hwT⟩ := tsum_wd_le Z hCK0 hCK hδ hδ1
  have hJ := (integral_wJ_le hδ hδ1).2
  -- the fibre sums
  have hfib : ∀ ρ : 𝒞, ∑' ρ' : 𝒞, zq Z gh (ρ, ρ')
      ≤ M * CK * ((Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im) := fun ρ => by
    simp only [zq]
    rw [tsum_mul_left]
    have hk := (hCK (ρ : ℂ).im).2
    have hu := hM (ρ : ℂ).im
    have hm : (0 : ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
    have hK0 : 0 ≤ ∑' ρ', kz Z (ρ : ℂ).im ρ' := tsum_nonneg (kz_nonneg Z _)
    calc (Z.mult (ρ : ℂ) : ℝ) * ‖gh (ρ : ℂ).im‖ ^ 2 * ∑' ρ', kz Z (ρ : ℂ).im ρ'
        ≤ (Z.mult (ρ : ℂ) : ℝ) * (M * (δ ^ 2 / (1 + δ ^ 2 * (ρ : ℂ).im ^ 2)))
            * (CK * Real.log (|(ρ : ℂ).im| + 3)) := by gcongr
      _ = M * CK * ((Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im) := by unfold wd; ring
  have hqs : Summable (zq Z gh) := by
    refine (summable_prod_of_nonneg (zq_nonneg Z gh)).mpr ⟨fun ρ => ?_, ?_⟩
    · simp only [zq]; exact (hCK _).1.mul_left _
    · exact Summable.of_nonneg_of_le (fun ρ => tsum_nonneg fun ρ' => zq_nonneg Z gh _) hfib
        (hwS.mul_left (M * CK))
  have hqs' : Summable fun p : 𝒞 × 𝒞 => zq Z gh p.swap :=
    (Equiv.prodComm 𝒞 𝒞).summable_iff.mpr hqs
  have hq : ∑' p, zq Z gh p ≤ 6 * M * CK ^ 2 * (2 * Real.pi + 2 * Jc) * δ
      * (Real.log (1 / δ) + 1) ^ 2 := by
    rw [hqs.tsum_prod' (fun ρ => by simp only [zq]; exact (hCK _).1.mul_left _)]
    calc ∑' ρ, ∑' ρ', zq Z gh (ρ, ρ') ≤ ∑' ρ : 𝒞, M * CK * ((Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im) :=
          (Summable.of_nonneg_of_le (fun ρ => tsum_nonneg fun ρ' => zq_nonneg Z gh _) hfib
            (hwS.mul_left (M * CK))).tsum_le_tsum hfib (hwS.mul_left (M * CK))
      _ = M * CK * ∑' ρ : 𝒞, (Z.mult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im := tsum_mul_left
      _ ≤ M * CK * (6 * CK * ((2 * Real.pi + 2 * Jc) * δ * (Real.log (1 / δ) + 1) ^ 2)) := by
          gcongr
          exact hwT.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
      _ = _ := by ring
  have hpairs : ∑' p : 𝒞 × 𝒞, ‖za Z gh p.1‖ * ‖za Z gh p.2‖
        * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) ≤ 8 * ∑' p, zq Z gh p := by
    have hsum := (hqs.add hqs').mul_left 4
    have hps : Summable fun p : 𝒞 × 𝒞 => ‖za Z gh p.1‖ * ‖za Z gh p.2‖
        * (8 / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) :=
      Summable.of_nonneg_of_le (fun p => by positivity) (pair_le Z gh) hsum
    refine (hps.tsum_le_tsum (pair_le Z gh) hsum).trans (le_of_eq ?_)
    have hsw : ∑' b : 𝒞 × 𝒞, zq Z gh b.swap = ∑' b, zq Z gh b := (Equiv.prodComm 𝒞 𝒞).tsum_eq (zq Z gh)
    rw [tsum_mul_left, hqs.tsum_add hqs', hsw]
    ring
  have hbox := box_le (F := fun u => ‖Sz Z gh u‖ ^ 2) ((continuous_Sz Z hM' hs0).norm.pow 2)
    (fun u => by positivity) U
  have hb2 := box_le_pairs Z hM' hs0 (U - 1 / 2)
  calc ∫ u in U..U + 3 / 2, ‖Sz Z gh u‖ ^ 2
      ≤ 2 * ∫ t in (0 : ℝ)..2, ∫ s in (0 : ℝ)..2, ‖Sz Z gh (U - 1 / 2 + t + s)‖ ^ 2 := hbox
    _ ≤ 2 * (8 * (6 * M * CK ^ 2 * (2 * Real.pi + 2 * Jc) * δ * (Real.log (1 / δ) + 1) ^ 2)) := by
        gcongr
        exact hb2.trans (hpairs.trans (by gcongr))
    _ = _ := by ring

end zeros

/-! ### The archimedean term in mean square -/

section gamma

variable (G : ℝ → ℝ) (gh : ℝ → ℂ)

/-- `φ = ĝ · gB`. -/
def φg (r : ℝ) : ℂ := gh r * (G r : ℂ)

/-- `H(v) = (1/2π) ∫ φ(r) e^{irv} dr`. -/
def Hz (v : ℝ) : ℂ := (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, φg G gh r * cexp (I * r * v)

lemma Hz_eq_fourier (v : ℝ) : Hz G gh v = (1 / (2 * Real.pi) : ℂ) * 𝓕 (φg G gh) (-(1 / (2 * Real.pi)) * v) := by
  rw [Hz, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

variable {G gh} {M' Cd : ℝ} (hGc : Continuous G) (hgh : Continuous gh) (hM' : ∀ r, ‖gh r‖ ≤ M' / (1 + r ^ 2))
  (hCd : 0 < Cd) (hG : ∀ r : ℝ, |G r| ≤ Cd * Real.log (2 + |r|))
include hGc hgh hM' hCd hG

omit hM' hCd hG in
lemma continuous_φg : Continuous (φg G gh) := by
  unfold φg; fun_prop

omit hGc hgh in
lemma norm_φg_le (r : ℝ) :
    ‖φg G gh r‖ ≤ M' * Cd * (Real.log (|r| + 3) ^ 2 / (1 + r ^ 2)) := by
  rw [φg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hL := one_le_log_add_three r
  have hl : Real.log (2 + |r|) ≤ Real.log (|r| + 3) ^ 2 := by
    have := Real.log_le_log (by positivity) (show 2 + |r| ≤ |r| + 3 by linarith)
    nlinarith
  have hM'0 : 0 ≤ M' := by
    have h1 := hM' 0; have h2 := norm_nonneg (gh 0); simp at h1; linarith
  calc ‖gh r‖ * |G r| ≤ (M' / (1 + r ^ 2)) * (Cd * Real.log (|r| + 3) ^ 2) :=
        mul_le_mul (hM' r) ((hG r).trans (mul_le_mul_of_nonneg_left hl hCd.le)) (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma integrable_φg : Integrable (φg G gh) :=
  (integrable_hfun.const_mul (M' * Cd)).mono' (continuous_φg hGc hgh).aestronglyMeasurable
    (Eventually.of_forall (norm_φg_le hM' hCd hG))

lemma memLp_φg : MemLp (φg G gh) 2 := by
  have hm : AEStronglyMeasurable (φg G gh) volume := (continuous_φg hGc hgh).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hM'0 : 0 ≤ M' := by
    have h1 := hM' 0; have h2 := norm_nonneg (gh 0); simp at h1; linarith
  refine ((integrable_φg hGc hgh hM' hCd hG).norm.const_mul (M' * Cd * 64)).mono'
    (hm.norm.pow 2) (Eventually.of_forall fun r => ?_)
  have h1 := norm_φg_le hM' hCd hG r
  have h2 : Real.log (|r| + 3) ^ 2 / (1 + r ^ 2) ≤ 64 := by
    refine (hfun_le r).trans ?_
    have : (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by rw [div_one]; linarith [abs_nonneg r]) (by norm_num)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  calc ‖φg G gh r‖ * ‖φg G gh r‖ ≤ (M' * Cd * 64) * ‖φg G gh r‖ :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (norm_nonneg _)
    _ = _ := rfl

/-- **The Γ-integral in mean square.** -/
theorem integral_norm_sq_Hz_le {δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM0 : 0 ≤ M)
    (hM : ∀ r, ‖gh r‖ ^ 2 ≤ M * (δ ^ 2 / (1 + δ ^ 2 * r ^ 2))) :
    Continuous (Hz G gh) ∧ Integrable (fun v => ‖Hz G gh v‖ ^ 2) ∧
      ∫ v, ‖Hz G gh v‖ ^ 2 ≤ 1 / (2 * Real.pi) * (M * Cd ^ 2 * ((2 * Real.pi + 2 * Jc) * δ
        * (Real.log (1 / δ) + 1) ^ 2)) := by
  have hi := integrable_φg hGc hgh hM' hCd hG
  have hm := memLp_φg hGc hgh hM' hCd hG
  have hP := Nyman.Plancherel.integral_norm_sq_fourier hi hm
  have hFc : Continuous (𝓕 (φg G gh)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi
  have hsq : Integrable fun r => ‖φg G gh r‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hm
  have hFi : Integrable fun ξ => ‖𝓕 (φg G gh) ξ‖ ^ 2 := by
    by_contra hni
    have h0 : ∫ x, ‖φg G gh x‖ ^ 2 = 0 := by rw [← hP, integral_undef hni]
    have hae : (fun x => ‖φg G gh x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hsq).mp h0
    have hz : ∀ ξ, 𝓕 (φg G gh) ξ = 0 := fun ξ => by
      rw [Real.fourier_real_eq]
      have : (fun v : ℝ => 𝐞 (-(v * ξ)) • φg G gh v) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hae] with v hv
        have : φg G gh v = 0 := by simpa using hv
        rw [this, smul_zero]
      rw [integral_congr_ae this, integral_zero]
    exact hni (by simp_rw [hz]; simp)
  set c : ℝ := -(1 / (2 * Real.pi)) with hc
  have hc0 : c ≠ 0 := by rw [hc]; have := Real.pi_pos; exact neg_ne_zero.mpr (by positivity)
  have hHc : Continuous (Hz G gh) := by
    have e : Hz G gh = fun v => (1 / (2 * Real.pi) : ℂ) * 𝓕 (φg G gh) (c * v) :=
      funext (Hz_eq_fourier G gh)
    rw [e]; fun_prop
  have hnorm : ∀ v, ‖Hz G gh v‖ ^ 2 = (1 / (2 * Real.pi)) ^ 2 * ‖𝓕 (φg G gh) (c * v)‖ ^ 2 := fun v => by
    rw [Hz_eq_fourier, norm_mul, mul_pow]
    congr 2
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hHi : Integrable fun v => ‖Hz G gh v‖ ^ 2 := by
    simp_rw [hnorm]; exact (hFi.comp_mul_left' hc0).const_mul _
  refine ⟨hHc, hHi, ?_⟩
  have hval : ∫ v, ‖Hz G gh v‖ ^ 2 = 1 / (2 * Real.pi) * ∫ r, ‖φg G gh r‖ ^ 2 := by
    simp_rw [hnorm]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun ξ => ‖𝓕 (φg G gh) ξ‖ ^ 2) c, hP,
      smul_eq_mul, hc]
    have := Real.pi_pos
    rw [abs_of_neg (by rw [inv_neg]; exact neg_neg_of_pos (by positivity))]
    field_simp
  rw [hval]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hJ := integral_wJ_le hδ hδ1
  have hpt : ∀ r, ‖φg G gh r‖ ^ 2 ≤ M * Cd ^ 2 * wJ δ r := fun r => by
    rw [φg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hg2 := hM r
    have hgB : G r ^ 2 ≤ Cd ^ 2 * Real.log (|r| + 3) ^ 2 := by
      have h1 := hG r
      have hl : Real.log (2 + |r|) ≤ Real.log (|r| + 3) :=
        Real.log_le_log (by positivity) (by linarith)
      have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
      have : |G r| ≤ Cd * Real.log (|r| + 3) :=
        h1.trans (mul_le_mul_of_nonneg_left hl hCd.le)
      have h0 : 0 ≤ Cd * Real.log (|r| + 3) := le_trans (abs_nonneg _) this
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    calc ‖gh r‖ ^ 2 * G r ^ 2
        ≤ (M * (δ ^ 2 / (1 + δ ^ 2 * r ^ 2))) * (Cd ^ 2 * Real.log (|r| + 3) ^ 2) :=
          mul_le_mul hg2 hgB (sq_nonneg _) (by positivity)
      _ = M * Cd ^ 2 * wJ δ r := by unfold wJ; ring
  calc ∫ r, ‖φg G gh r‖ ^ 2 ≤ ∫ r, M * Cd ^ 2 * wJ δ r :=
        integral_mono hsq (hJ.1.const_mul _) hpt
    _ = M * Cd ^ 2 * ∫ r, wJ δ r := integral_const_mul _ _
    _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left hJ.2 (by positivity)


end gamma

end LeanClassics.ZeroMS
