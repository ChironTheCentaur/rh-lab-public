/-
**Speiser's converse below a clear height**, by the maximum principle.

For a zero `ρ = β + iγ` of `ξ` call `D(ρ) = {s : |s - (1/2 + iγ)| < |β - 1/2|}` its *disc* (empty for
a zero on the line). SPL1's pair lemma says `Re ξ'/ξ(s) ≤ 0` at every `s` with `Re s < 1/2` outside
every disc (`re_L_nonpos`, the closed form of `SpeiserLean.re_logDeriv_riemannXi_nonpos`), and
`Re G(s) > 0` for `0 < σ ≤ 1/2`, `|t| ≥ 8` (`Speiser.Line.re_gammaFactor_pos'`); with `ζ'/ζ = ξ'/ξ - G`
this gives `Re ζ'/ζ < 0` there.

Call `T` a *clear height* if the line `Im s = T` meets no disc: `(β - 1/2)² ≤ (T - γ)²` for every
nontrivial zero. Suppose `ζ' ≠ 0` on `0 < Re s < 1/2` (Speiser's condition) and `ζ(ρ₀) = 0` with
`0 < β₀ < 1/2` between two clear heights `8 ≤ T₁ < γ₀ < T₂`. Let `K` be the connected component of
`W = (⋃ D(ρ)) ∩ {0 < σ < 1/2, T₁ < t < T₂}` that contains the segment `ρ₀ + (0, 1/2 - β₀)`.
`h = ζ/ζ'` is holomorphic on `K` (Speiser's condition) and continuous on its closure (on the line a
zero of `ζ'` is a zero of `ζ`, Spira, and `ζ/ζ' → 0` there). On the frontier of `K` either
`σ = 1/2` or the point lies outside every disc, so `Re h ≤ 0` there, hence `|exp h| ≤ 1` on `K` by
the maximum modulus principle. But `h(ρ₀) = 0`, `h'(ρ₀) = 1`, so `Re h(ρ₀ + ε) > 0` for small
`ε > 0`: a contradiction. So no zero of `ζ` lies off the line between two clear heights `≥ 8`.

No argument principle, no zero counting and no estimate of `ζ` on horizontal segments is used; the
price is the clear-height hypothesis, which is where Levinson–Montgomery's counting enters.
-/
import Speiser.Line

open Complex ComplexConjugate Filter Topology Set Complex.Hadamard

noncomputable section

namespace Speiser.Converse

/-- **Speiser's condition**: `ζ'` has no zero in `0 < Re s < 1/2`. -/
def SpeiserCondition : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → deriv riemannZeta s ≠ 0

/-- `T` is a **clear height**: the horizontal line `Im s = T` meets the disc
`|s - (1/2 + i Im ρ)| < |Re ρ - 1/2|` of no zero `ρ` of `ζ` in the critical strip. -/
def ClearHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → (ρ.re - 1 / 2) ^ 2 ≤ (T - ρ.im) ^ 2

/-- `s` lies in the open disc of `ρ`. -/
def InDisc (s ρ : ℂ) : Prop :=
  (s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2 < (ρ.re - 1 / 2) ^ 2

/-! ### ξ and ζ zeros -/

theorem riemannXi_eq_zero_of_riemannZeta {ρ : ℂ} (hζ : riemannZeta ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) : riemannXi ρ = 0 := by
  have hs0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have hs1 : ρ ≠ 1 := by rintro rfl; simp at h1
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
  have : completedRiemannZeta ρ = Gammaℝ ρ * riemannZeta ρ := by
    rw [riemannZeta_def_of_ne_zero hs0]
    field_simp [Gammaℝ_ne_zero_of_re_pos h0]
  rw [this, hζ]; ring

theorem clear_xi {T : ℝ} (hT : ClearHeight T) {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    (ρ.re - 1 / 2) ^ 2 ≤ (T - ρ.im) ^ 2 :=
  hT ρ (SpeiserLean.riemannZeta_eq_zero_of_riemannXi hρ (SpeiserLean.riemannXi_zero_re_pos hρ))
    (SpeiserLean.riemannXi_zero_re_pos hρ) (SpeiserLean.riemannXi_zero_re_lt_one hρ)

theorem riemannXi_refl_zero {ρ : ℂ} (hρ : riemannXi ρ = 0) : riemannXi (1 - conj ρ) = 0 := by
  rw [riemannXi_one_sub, SpeiserLean.riemannXi_conj, hρ, map_zero]

/-! ### The closed pair lemma -/

theorem pair_real_nonpos (x h d : ℝ) (hx : x < 0) (hc : h ^ 2 ≤ x ^ 2 + d ^ 2)
    (hA : 0 < (x - h) ^ 2 + d ^ 2) (hB : 0 < (x + h) ^ 2 + d ^ 2) :
    (x - h) / ((x - h) ^ 2 + d ^ 2) + (x + h) / ((x + h) ^ 2 + d ^ 2) ≤ 0 := by
  rw [div_add_div _ _ hA.ne' hB.ne', div_nonpos_iff]
  right
  refine ⟨?_, by positivity⟩
  have : (x - h) * ((x + h) ^ 2 + d ^ 2) + ((x - h) ^ 2 + d ^ 2) * (x + h)
      = 2 * x * (x ^ 2 - h ^ 2 + d ^ 2) := by ring
  rw [this]
  have : 0 ≤ x ^ 2 - h ^ 2 + d ^ 2 := by linarith
  nlinarith

theorem pair_complex_nonpos (s ρ : ℂ) (hs : s.re < 1 / 2)
    (hc : (ρ.re - 1 / 2) ^ 2 ≤ (s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2)
    (h1 : s ≠ ρ) (h2 : 1 - conj s ≠ ρ) :
    (1 / (s - ρ)).re - (1 / ((1 - conj s) - ρ)).re ≤ 0 := by
  have hA0 := Complex.normSq_pos.mpr (sub_ne_zero.mpr h1)
  have hB0 := Complex.normSq_pos.mpr (sub_ne_zero.mpr h2)
  rw [Complex.normSq_apply] at hA0 hB0
  rw [SpeiserLean.re_one_div, SpeiserLean.re_one_div]
  have e1 : (s - ρ).re = (s.re - 1 / 2) - (ρ.re - 1 / 2) := by simp
  have e2 : (s - ρ).im = s.im - ρ.im := by simp
  have e3 : ((1 - conj s) - ρ).re = -((s.re - 1 / 2) + (ρ.re - 1 / 2)) := by simp; ring
  have e4 : ((1 - conj s) - ρ).im = s.im - ρ.im := by simp
  rw [e1, e2, e3, e4]
  rw [e1, e2] at hA0
  rw [e3, e4] at hB0
  have hA : 0 < ((s.re - 1 / 2) - (ρ.re - 1 / 2)) ^ 2 + (s.im - ρ.im) ^ 2 := by nlinarith
  have hB : 0 < ((s.re - 1 / 2) + (ρ.re - 1 / 2)) ^ 2 + (s.im - ρ.im) ^ 2 := by nlinarith
  have key := pair_real_nonpos (s.re - 1 / 2) (ρ.re - 1 / 2) (s.im - ρ.im) (by linarith) hc hA hB
  have : -((s.re - 1 / 2) + (ρ.re - 1 / 2)) / ((-((s.re - 1 / 2) + (ρ.re - 1 / 2))) ^ 2 +
      (s.im - ρ.im) ^ 2) = -(((s.re - 1 / 2) + (ρ.re - 1 / 2)) /
      (((s.re - 1 / 2) + (ρ.re - 1 / 2)) ^ 2 + (s.im - ρ.im) ^ 2)) := by
    rw [neg_sq, neg_div]
  rw [this]
  linarith

/-- `Re ξ'/ξ(s) ≤ 0` for `Re s < 1/2` outside every (open) zero disc: SPL1's step 2 with the
pair condition closed. -/
theorem re_L_nonpos (s : ℂ) (hxi : riemannXi s ≠ 0) (hs : s.re < 1 / 2)
    (hzeros : ∀ ρ : ℂ, riemannXi ρ = 0 →
      (ρ.re - 1 / 2) ^ 2 ≤ (s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2) :
    (logDeriv riemannXi s).re ≤ 0 := by
  obtain ⟨P, hdeg, hfac⟩ := riemannXi_hadamard_factorization_no_monomial
  set s' : ℂ := 1 - conj s with hs'
  have hxi' : riemannXi s' ≠ 0 := by
    rw [hs', riemannXi_one_sub, SpeiserLean.riemannXi_conj]
    exact (map_ne_zero _).mpr hxi
  have hz : ∀ p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ), s ≠ divisorZeroIndex₀_val p := by
    intro p h; exact hxi (h ▸ SpeiserLean.riemannXi_divisorZeroIndex₀_val p)
  have hz' : ∀ p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ), s' ≠ divisorZeroIndex₀_val p := by
    intro p h; exact hxi' (h ▸ SpeiserLean.riemannXi_divisorZeroIndex₀_val p)
  have e1 := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hz
  have e2 := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hz'
  have hsum1 := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hz
  have hsum2 := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hz'
  have hdiff : logDeriv riemannXi s - logDeriv riemannXi s' =
      ∑' p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
        (1 / (s - divisorZeroIndex₀_val p) - 1 / (s' - divisorZeroIndex₀_val p)) := by
    rw [e1, e2, SpeiserLean.polynomial_derivative_eval_eq hdeg s' s, add_sub_add_left_eq_sub,
      ← hsum1.tsum_sub hsum2]
    exact tsum_congr (fun p => by ring)
  have hsumd : Summable (fun p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      1 / (s - divisorZeroIndex₀_val p) - 1 / (s' - divisorZeroIndex₀_val p)) := by
    refine (hsum1.sub hsum2).congr (fun p => ?_)
    ring
  have hrefl : (logDeriv riemannXi s').re = -(logDeriv riemannXi s).re := by
    rw [hs', SpeiserLean.logDeriv_riemannXi_one_sub_conj]; simp
  have hre : 2 * (logDeriv riemannXi s).re = ∑' p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
      ((1 / (s - divisorZeroIndex₀_val p)).re - (1 / (s' - divisorZeroIndex₀_val p)).re) := by
    have := congrArg Complex.re hdiff
    rw [Complex.sub_re, hrefl, Complex.re_tsum hsumd] at this
    simp only [Complex.sub_re] at this
    linarith
  have hnonpos : ∑' p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
      ((1 / (s - divisorZeroIndex₀_val p)).re - (1 / (s' - divisorZeroIndex₀_val p)).re) ≤ 0 :=
    tsum_nonpos (fun p => pair_complex_nonpos s _ hs
      (hzeros _ (SpeiserLean.riemannXi_divisorZeroIndex₀_val p)) (hz p) (hz' p))
  linarith

/-! ### Sign of `Re (ζ/ζ')` -/

theorem re_div_nonpos_of_re_inv {a b : ℂ} (h : (b / a).re ≤ 0) : (a / b).re ≤ 0 := by
  rw [← inv_div, Complex.inv_re]
  exact div_nonpos_of_nonpos_of_nonneg h (Complex.normSq_nonneg _)

/-- Off the line: `Re (ζ/ζ') ≤ 0` at a point of `0 < σ < 1/2`, `|t| ≥ 8` outside every disc. -/
theorem re_h_nonpos_off {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1 / 2) (ht : 8 ≤ |z.im|)
    (hzeros : ∀ ρ : ℂ, riemannXi ρ = 0 →
      (ρ.re - 1 / 2) ^ 2 ≤ (z.re - 1 / 2) ^ 2 + (z.im - ρ.im) ^ 2) :
    (riemannZeta z / deriv riemannZeta z).re ≤ 0 := by
  by_cases hζ : riemannZeta z = 0
  · simp [hζ]
  have hz1 : z ≠ 1 := by rintro rfl; norm_num at h1
  have hxi := SpeiserLean.riemannXi_ne_zero_of_riemannZeta h0 hz1 hζ
  have hL := re_L_nonpos z hxi h1 hzeros
  have hG := Speiser.Line.re_gammaFactor_pos' z h0 h1.le ht
  have heq := SpeiserLean.logDeriv_riemannZeta_eq h0 hz1 hζ
  apply re_div_nonpos_of_re_inv
  rw [heq, Complex.sub_re]
  linarith

/-- On the line, `|t| ≥ 8`: `Re (ζ/ζ') ≤ 0`. -/
theorem re_h_nonpos_line {z : ℂ} (hs : z.re = 1 / 2) (ht : 8 ≤ |z.im|) :
    (riemannZeta z / deriv riemannZeta z).re ≤ 0 := by
  by_cases hζ : riemannZeta z = 0
  · simp [hζ]
  exact re_div_nonpos_of_re_inv (Speiser.Line.re_logDeriv_riemannZeta_neg_line hs ht hζ).le

/-! ### Analytic facts about `ζ/ζ'` -/

theorem analyticAt_riemannZeta {z : ℂ} (hz : z ≠ 1) : AnalyticAt ℂ riemannZeta z := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  exact hd.analyticAt (hopen.mem_nhds hz)

theorem riemannZeta_not_eventually_zero (z : ℂ) (hz : z ≠ 1) :
    ¬ (riemannZeta =ᶠ[𝓝 z] 0) := by
  intro hev
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1).isPreconnected
  have hA : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun w hw => analyticAt_riemannZeta hw
  have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz hev
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re) this

/-- `f / f' → 0` at a zero of an analytic `f` that is not locally zero. -/
theorem tendsto_div_deriv_zero {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) (hp : f p = 0)
    (hne : ¬ (f =ᶠ[𝓝 p] 0)) : Tendsto (fun z => f z / deriv f z) (𝓝 p) (𝓝 0) := by
  have hne' : ¬ ∀ᶠ z in 𝓝 p, f z = 0 := fun h => hne h
  obtain ⟨n, g, hg, hgp, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne'
  have hn : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp at this
    exact hgp (by rw [← this]; exact hp)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hfg' : f =ᶠ[𝓝 p] fun z => (z - p) ^ (m + 1) * g z := by
    filter_upwards [hfg] with z hz; rw [hz, smul_eq_mul]
  have hder : deriv f =ᶠ[𝓝 p]
      fun z => (z - p) ^ m * ((m + 1 : ℂ) * g z + (z - p) * deriv g z) := by
    filter_upwards [hfg'.eventuallyEq_nhds, hg.eventually_analyticAt] with z hz hgz
    rw [hz.deriv_eq]
    show deriv ((fun z => (z - p) ^ (m + 1)) * g) z = _
    have h1 : HasDerivAt (fun z => (z - p) ^ (m + 1)) ((m + 1 : ℕ) * (z - p) ^ m * 1) z :=
      ((hasDerivAt_id z).sub_const p).pow (m + 1)
    have h2 := h1.mul hgz.differentiableAt.hasDerivAt
    rw [h2.deriv]
    push_cast
    ring
  have hcont : ContinuousAt (fun z => (z - p) * g z / ((m + 1 : ℂ) * g z + (z - p) * deriv g z)) p := by
    apply ContinuousAt.div
    · exact ((continuous_id.sub continuous_const).continuousAt).mul hg.continuousAt
    · exact (continuousAt_const.mul hg.continuousAt).add
        (((continuous_id.sub continuous_const).continuousAt).mul hg.deriv.continuousAt)
    · simp only [sub_self, zero_mul, add_zero]
      exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) hgp
  have hlim := hcont.tendsto
  simp only [sub_self, zero_mul, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [hfg', hder] with z hz hdz
  rw [hz, hdz]
  by_cases hzp : z = p
  · subst hzp; simp
  · have hzp' : (z - p) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzp)
    rw [pow_succ, mul_assoc, mul_div_mul_left _ _ hzp']

/-- `ζ/ζ'` is continuous at a point of the line `|t| ≥ 8`. -/
theorem continuousAt_h_line {z : ℂ} (hs : z.re = 1 / 2) (ht : 8 ≤ |z.im|) :
    ContinuousAt (fun w => riemannZeta w / deriv riemannZeta w) z := by
  have hz1 : z ≠ 1 := by rintro rfl; norm_num at hs
  have hA := analyticAt_riemannZeta hz1
  by_cases hd : deriv riemannZeta z = 0
  · have hζ := Speiser.Line.riemannZeta_eq_zero_of_deriv_eq_zero_line hs ht hd
    have := tendsto_div_deriv_zero hA hζ (riemannZeta_not_eventually_zero z hz1)
    rw [ContinuousAt, hζ, zero_div]
    exact this
  · exact hA.continuousAt.div hA.deriv.continuousAt hd

/-! ### Topology of the disc union -/

/-- The region `W(T₁, T₂)`: points of `0 < σ < 1/2`, `T₁ < t < T₂` in some zero disc. -/
def W (T₁ T₂ : ℝ) : Set ℂ :=
  {s | 0 < s.re ∧ s.re < 1 / 2 ∧ T₁ < s.im ∧ s.im < T₂} ∩
    ⋃ ρ ∈ {ρ : ℂ | riemannXi ρ = 0}, {s | InDisc s ρ}

theorem isOpen_W (T₁ T₂ : ℝ) : IsOpen (W T₁ T₂) := by
  refine IsOpen.inter ?_ (isOpen_biUnion fun ρ _ => ?_)
  · refine (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re
      continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)))
  · exact isOpen_lt (by fun_prop) continuous_const

/-- Zeros of `ξ` of bounded height have real part bounded away from `0`. -/
theorem exists_re_lower (M : ℝ) :
    ∃ δ > 0, ∀ ρ : ℂ, riemannXi ρ = 0 → |ρ.im| ≤ M → δ ≤ ρ.re := by
  set S : Set ℂ := {ρ | riemannXi ρ = 0} ∩ {ρ | |ρ.im| ≤ M} with hS
  have hcl : IsClosed S :=
    (isClosed_eq differentiable_riemannXi.continuous continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
  have hbd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 + M, fun ρ hρ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 := SpeiserLean.riemannXi_zero_re_pos hρ.1
    have h1 := SpeiserLean.riemannXi_zero_re_lt_one hρ.1
    have := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_pos h0] at this
    have h2 : |ρ.im| ≤ M := hρ.2
    linarith
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun ρ hρ hM => ?_⟩
    have : ρ ∈ S := ⟨hρ, hM⟩
    rw [hE] at this; exact absurd this (Set.notMem_empty _)
  · obtain ⟨ρm, hρm, hmin⟩ :=
      (Metric.isCompact_of_isClosed_isBounded hcl hbd).exists_isMinOn hne
        continuous_re.continuousOn
    exact ⟨ρm.re, SpeiserLean.riemannXi_zero_re_pos hρm.1, fun ρ hρ hM => hmin ⟨hρ, hM⟩⟩

/-- Every point of `W(T₁, T₂)` with `T₁ > 0` has real part at least the `δ` of height `T₂ + 1`. -/
theorem re_ge_of_mem_W {T₁ T₂ δ : ℝ} (hT₁ : 0 < T₁)
    (hδ : ∀ ρ : ℂ, riemannXi ρ = 0 → |ρ.im| ≤ T₂ + 1 → δ ≤ ρ.re) {s : ℂ} (hs : s ∈ W T₁ T₂) :
    δ ≤ s.re := by
  obtain ⟨⟨h0, h1, h2, h3⟩, hU⟩ := hs
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hU
  obtain ⟨ρ, hρ, hD⟩ := hU
  unfold InDisc at hD
  have hb0 := SpeiserLean.riemannXi_zero_re_pos hρ
  have hb1 := SpeiserLean.riemannXi_zero_re_lt_one hρ
  have hy : (s.im - ρ.im) ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (s.re - 1 / 2)]
  have hy' : |s.im - ρ.im| < 1 / 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; nlinarith
  have hγ : |ρ.im| ≤ T₂ + 1 := by
    rw [abs_lt] at hy'; rw [abs_le]; constructor <;> linarith
  have hx : |s.re - 1 / 2| < |ρ.re - 1 / 2| := by
    rw [← sq_lt_sq]; nlinarith [sq_nonneg (s.im - ρ.im)]
  rw [abs_of_neg (by linarith : s.re - 1 / 2 < 0)] at hx
  rcases le_or_gt ρ.re (1 / 2) with hb | hb
  · rw [abs_of_nonpos (by linarith)] at hx
    linarith [hδ ρ hρ hγ]
  · rw [abs_of_pos (by linarith)] at hx
    have h' := hδ (1 - conj ρ) (riemannXi_refl_zero hρ) (by simpa using hγ)
    simp at h'
    linarith

/-- The closed box containing `W(T₁, T₂)`. -/
def Box (δ T₁ T₂ : ℝ) : Set ℂ := {s | δ ≤ s.re ∧ s.re ≤ 1 / 2 ∧ T₁ ≤ s.im ∧ s.im ≤ T₂}

theorem isClosed_Box (δ T₁ T₂ : ℝ) : IsClosed (Box δ T₁ T₂) :=
  (isClosed_le continuous_const continuous_re).inter ((isClosed_le continuous_re
    continuous_const).inter ((isClosed_le continuous_const continuous_im).inter
    (isClosed_le continuous_im continuous_const)))

/-- A frontier point of a connected component of an open set is not in the set. -/
theorem notMem_of_mem_frontier_component {U : Set ℂ} (hU : IsOpen U) {x z : ℂ}
    (hz : z ∈ frontier (connectedComponentIn U x)) : z ∉ U := by
  intro hzU
  have hK : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  rw [hK.frontier_eq] at hz
  obtain ⟨hzc, hzK⟩ := hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
  obtain ⟨y, hyK, hyz⟩ := Metric.mem_closure_iff.mp hzc ε hε
  have hyB : y ∈ Metric.ball z ε := by rw [Metric.mem_ball, dist_comm]; exact hyz
  have hsub := (convex_ball z ε).isPreconnected.subset_connectedComponentIn hyB hball
  rw [← connectedComponentIn_eq hyK] at hsub
  exact hzK (hsub (Metric.mem_ball_self hε))

/-! ### The main step -/

/-- `h = ζ/ζ'` has derivative `1` at a simple zero. -/
theorem hasDerivAt_h {ρ : ℂ} (hρ1 : ρ ≠ 1) (hζ : riemannZeta ρ = 0)
    (hd : deriv riemannZeta ρ ≠ 0) :
    HasDerivAt (fun w => riemannZeta w / deriv riemannZeta w) 1 ρ := by
  have hA := analyticAt_riemannZeta hρ1
  have h := hA.differentiableAt.hasDerivAt.div hA.deriv.differentiableAt.hasDerivAt hd
  have e : (deriv riemannZeta ρ * deriv riemannZeta ρ - riemannZeta ρ * deriv (deriv riemannZeta) ρ) /
      deriv riemannZeta ρ ^ 2 = 1 := by
    rw [hζ, zero_mul, sub_zero, ← sq, div_self (pow_ne_zero 2 hd)]
  rw [e] at h
  exact h

/-- **Speiser's converse between clear heights.** If `ζ'` has no zero in `0 < Re s < 1/2`, then
no zero of `ζ` with `0 < Re ρ < 1/2` lies strictly between two clear heights `8 ≤ T₁ < T₂`. -/
theorem no_left_zero_between (hS : SpeiserCondition) {T₁ T₂ : ℝ} (hT₁ : 8 ≤ T₁)
    (hc₁ : ClearHeight T₁) (hc₂ : ClearHeight T₂) {ρ₀ : ℂ} (hζ : riemannZeta ρ₀ = 0)
    (hb0 : 0 < ρ₀.re) (hb1 : ρ₀.re < 1 / 2) (hγ1 : T₁ < ρ₀.im) (hγ2 : ρ₀.im < T₂) : False := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_re_lower (T₂ + 1)
  set d₀ : ℝ := 1 / 2 - ρ₀.re with hd₀
  have hd₀pos : 0 < d₀ := by rw [hd₀]; linarith
  have hξ₀ : riemannXi ρ₀ = 0 := riemannXi_eq_zero_of_riemannZeta hζ hb0 (by linarith)
  -- the segment `ρ₀ + (0, d₀)` lies in `W`
  have hseg : ∀ ε : ℝ, ε ∈ Ioo 0 d₀ → ρ₀ + (ε : ℂ) ∈ W T₁ T₂ := by
    intro ε ⟨he0, he1⟩
    refine ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨ρ₀, hξ₀, ?_⟩
    unfold InDisc
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
      sub_self]
    nlinarith
  set x : ℂ := ρ₀ + ((d₀ / 2 : ℝ) : ℂ) with hx
  have hxW : x ∈ W T₁ T₂ := hseg _ ⟨by linarith, by linarith⟩
  set K := connectedComponentIn (W T₁ T₂) x with hK
  have hKopen : IsOpen K := (isOpen_W T₁ T₂).connectedComponentIn
  have hKW : K ⊆ W T₁ T₂ := connectedComponentIn_subset _ _
  have hsegK : ∀ ε : ℝ, ε ∈ Ioo 0 d₀ → ρ₀ + (ε : ℂ) ∈ K := by
    have hpre : IsPreconnected ((fun ε : ℝ => ρ₀ + (ε : ℂ)) '' Ioo 0 d₀) :=
      isPreconnected_Ioo.image _ (by fun_prop)
    have hsub := hpre.subset_connectedComponentIn (x := x)
      ⟨d₀ / 2, ⟨by linarith, by linarith⟩, rfl⟩ (by rintro _ ⟨ε, he, rfl⟩; exact hseg ε he)
    exact fun ε he => hsub ⟨ε, he, rfl⟩
  -- closure of `K` lies in the box
  have hWbox : W T₁ T₂ ⊆ Box δ T₁ T₂ := by
    intro s hs
    have hr := re_ge_of_mem_W (by linarith) hδ hs
    obtain ⟨⟨_, h1, h2, h3⟩, _⟩ := hs
    exact ⟨hr, h1.le, h2.le, h3.le⟩
  have hclK : closure K ⊆ Box δ T₁ T₂ :=
    (closure_mono hKW).trans (closure_minimal hWbox (isClosed_Box δ T₁ T₂))
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1 / 2 + |T₁| + |T₂|, fun s hs => ?_⟩
    obtain ⟨hr0, hr1, hi1, hi2⟩ := hWbox (hKW hs)
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith)] at this
    have : |s.im| ≤ |T₁| + |T₂| := by
      rw [abs_le]; constructor <;> cases abs_cases T₁ <;> cases abs_cases T₂ <;> linarith
    linarith
  -- `F = exp ∘ (ζ/ζ')` is differentiable on `K` and continuous on its closure
  set h : ℂ → ℂ := fun w => riemannZeta w / deriv riemannZeta w with hh
  have hcontAt : ∀ z ∈ closure K, ContinuousAt h z := by
    intro z hz
    obtain ⟨hr0, hr1, hi1, hi2⟩ := hclK hz
    have ht : 8 ≤ |z.im| := by rw [abs_of_pos (by linarith)]; linarith
    rcases eq_or_lt_of_le hr1 with hline | hoff
    · exact continuousAt_h_line hline ht
    · have hz1 : z ≠ 1 := by rintro rfl; norm_num at hoff
      have hA := analyticAt_riemannZeta hz1
      exact hA.continuousAt.div hA.deriv.continuousAt (hS z (by linarith) hoff)
  have hdiff : DifferentiableOn ℂ h K := by
    intro z hz
    obtain ⟨⟨h0, h1, _, _⟩, _⟩ := hKW hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at h1
    have hA := analyticAt_riemannZeta hz1
    exact (hA.differentiableAt.div hA.deriv.differentiableAt (hS z h0 h1)).differentiableWithinAt
  have hDC : DiffContOnCl ℂ (fun w => Complex.exp (h w)) K :=
    ⟨fun z hz => ((hdiff z hz).differentiableAt (hKopen.mem_nhds hz)).cexp.differentiableWithinAt,
      fun z hz => ((hcontAt z hz).cexp).continuousWithinAt⟩
  -- on the frontier, `Re h ≤ 0`
  have hfront : ∀ z ∈ frontier K, ‖Complex.exp (h z)‖ ≤ 1 := by
    intro z hz
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hzW : z ∉ W T₁ T₂ := notMem_of_mem_frontier_component (isOpen_W T₁ T₂) hz
    obtain ⟨hr0, hr1, hi1, hi2⟩ := hclK (frontier_subset_closure hz)
    have ht : 8 ≤ |z.im| := by rw [abs_of_pos (by linarith)]; linarith
    rcases eq_or_lt_of_le hr1 with hline | hoff
    · exact re_h_nonpos_line hline ht
    · refine re_h_nonpos_off (by linarith) hoff ht (fun ρ hρ => ?_)
      by_contra hcon
      push Not at hcon
      rcases eq_or_lt_of_le hi1 with he1 | hl1
      · have := clear_xi hc₁ hρ
        rw [he1] at this
        nlinarith [sq_nonneg (z.re - 1 / 2)]
      rcases eq_or_lt_of_le hi2 with he2 | hl2
      · have := clear_xi hc₂ hρ
        rw [← he2] at this
        nlinarith [sq_nonneg (z.re - 1 / 2)]
      apply hzW
      refine ⟨⟨by linarith, hoff, hl1, hl2⟩, ?_⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨ρ, hρ, hcon⟩
  -- maximum modulus: `Re h ≤ 0` on the segment
  have hmax : ∀ ε : ℝ, ε ∈ Ioo 0 d₀ → (h (ρ₀ + ε)).re ≤ 0 := by
    intro ε he
    have := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hDC hfront
      (subset_closure (hsegK ε he))
    rwa [Complex.norm_exp, Real.exp_le_one_iff] at this
  -- but `h(ρ₀) = 0`, `h'(ρ₀) = 1`
  have hρ1 : ρ₀ ≠ 1 := by rintro rfl; norm_num at hb1
  have hder := hasDerivAt_h hρ1 hζ (hS ρ₀ hb0 hb1)
  have hder' : HasDerivAt (fun w : ℂ => h (ρ₀ + w)) 1 (↑(0 : ℝ)) := by
    have hder0 : HasDerivAt (fun w => riemannZeta w / deriv riemannZeta w) 1 (ρ₀ + 0) := by
      rwa [add_zero]
    have := hder0.comp_const_add ρ₀ 0
    simpa using this
  have hφ := hder'.real_of_complex
  have hφ0 : (h (ρ₀ + ((0 : ℝ) : ℂ))).re = 0 := by simp [hh, hζ]
  have hslope := hasDerivAt_iff_tendsto_slope.mp hφ
  have hslope' : Tendsto (slope (fun x : ℝ => (h (ρ₀ + (x : ℂ))).re) 0) (𝓝[>] 0) (𝓝 (1 : ℂ).re) :=
    hslope.mono_left (nhdsWithin_mono _ (fun y (hy : y ∈ Ioi (0 : ℝ)) => ne_of_gt hy))
  simp only [Complex.one_re] at hslope'
  have hev1 := hslope'.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 d₀ := Ioo_mem_nhdsGT hd₀pos
  obtain ⟨ε, hε1, hε2⟩ := (hev1.and hev2).exists
  rw [slope_def_field, hφ0, sub_zero, sub_zero] at hε1
  have hpos : 0 < (h (ρ₀ + ε)).re := by
    have := (div_pos_iff.mp hε1)
    rcases this with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact ha
    · exact absurd hb (not_lt.mpr hε2.1.le)
  exact absurd (hmax ε hε2) (not_le.mpr hpos)

/-- **RH below a clear height.** Under Speiser's condition every zero of `ζ` in the critical strip
with `T₁ < Im ρ < T₂`, between two clear heights `8 ≤ T₁ < T₂`, lies on the critical line. -/
theorem re_eq_half_between (hS : SpeiserCondition) {T₁ T₂ : ℝ} (hT₁ : 8 ≤ T₁)
    (hc₁ : ClearHeight T₁) (hc₂ : ClearHeight T₂) {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hγ1 : T₁ < ρ.im) (hγ2 : ρ.im < T₂) : ρ.re = 1 / 2 := by
  rcases lt_trichotomy ρ.re (1 / 2) with hl | he | hg
  · exact (no_left_zero_between hS hT₁ hc₁ hc₂ hζ h0 hl hγ1 hγ2).elim
  · exact he
  · have hξ := riemannXi_refl_zero (riemannXi_eq_zero_of_riemannZeta hζ h0 h1)
    have hre : (1 - conj ρ).re = 1 - ρ.re := by simp
    have hζ' := SpeiserLean.riemannZeta_eq_zero_of_riemannXi hξ (by rw [hre]; linarith)
    exact (no_left_zero_between hS hT₁ hc₁ hc₂ hζ' (by rw [hre]; linarith) (by rw [hre]; linarith)
      (by simpa using hγ1) (by simpa using hγ2)).elim

end Speiser.Converse
