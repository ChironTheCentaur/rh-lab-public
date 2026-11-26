import LeanClassics.LittlewoodELI

/-!
# The main term with both signs and a `(1 − 4η)` coefficient

`LittlewoodELI.false_of_rate_gen` bounds `Σ_g r_g` below by `(1/5) Σ_{1<γ≤T/2} m/γ`. Two losses (L2, L3 of
littlewood-sharp-2026-10-28/PLAN.md):

* `norm_aa_ge_sharp`: `‖a_T(γ)‖ ≥ (1 − 4η)/γ` for `1/η ≤ γ ≤ ηT` (in place of `1/(5γ)` on `[1, T/2]`): there
  `tri ≥ 1 − η`, the phase `γ(x − δ/2)` of `K̂_δ` is at most `η/4`, and `|1/2 + iγ|² ≤ (1 + η) γ²`.
* `sum_ge_two_mul`: `r_g` counts the zeros at `+g` AND `−g` (conjugate pairs, equal multiplicity), so a window sum
  over the zeros with `|γ| < T` is at least TWICE the sum over `a < γ ≤ b`.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.SharpPair

open LeanClassics.PiLiTest LeanClassics.PiLiFejer LeanClassics.LittlewoodELI
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "𝒵" => zetaZeroConfig.carrier

/-- **`‖a_T(γ)‖ ≥ (1 − 4η)/γ` for `1/η ≤ γ ≤ ηT`**, `0 < η ≤ 1`, `δ = 1/(2T)`. -/
lemma norm_aa_ge_sharp {T γ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hγ1 : 1 / η ≤ γ) (hγT : γ ≤ η * T) :
    (1 - 4 * η) / γ ≤ ‖aa T (1 / (2 * T)) γ‖ := by
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ1
  have hγη : 1 ≤ γ * η := by rw [div_le_iff₀ hη] at hγ1; linarith
  have hγ1' : 1 ≤ γ := by nlinarith
  have hT : 0 < T := by
    have : 0 < η * T := lt_of_lt_of_le hγ0 hγT
    exact pos_of_mul_pos_right this hη.le
  have hTγ : γ ≤ T := hγT.trans (by nlinarith)
  set δ := 1 / (2 * T) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]; linarith
  set N := γ * (1 - η) with hN
  -- `Re(K̂ e^{iγw}(1/2 − iγ)) ≥ γ(1 − η)` at `w = π/(2γ) − δ/2`
  set w := π / (2 * γ) - δ / 2 with hw
  have hre : N ≤ (Khat δ γ * cexp (I * γ * w) * ((1 / 2 : ℂ) - I * γ)).re := by
    rw [re_Khat_mul hδ hδ1]
    have hb : ∀ x, K δ x * N ≤
        K δ x * (Real.cos (γ * (x + w)) / 2 + γ * Real.sin (γ * (x + w))) := by
      intro x
      by_cases hx : x ∈ Icc 0 δ
      · refine mul_le_mul_of_nonneg_left ?_ (K_nonneg hδ x)
        set t := γ * (x - δ / 2) with ht
        have hθ : γ * (x + w) = t + π / 2 := by
          have h2 : γ * (π / (2 * γ)) = π / 2 := by field_simp
          rw [ht, hw]; linear_combination h2
        have hta : |t| ≤ η / 4 := by
          rw [ht, abs_mul, abs_of_pos hγ0]
          have h1 : |x - δ / 2| ≤ δ / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          have h2 : γ * (δ / 2) ≤ η / 4 := by
            rw [hδdef]
            have : γ * (1 / (2 * T) / 2) = γ / (4 * T) := by field_simp; norm_num
            rw [this, div_le_iff₀ (by positivity)]; nlinarith
          calc γ * |x - δ / 2| ≤ γ * (δ / 2) := mul_le_mul_of_nonneg_left h1 hγ0.le
            _ ≤ η / 4 := h2
        rw [hθ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        have hs : Real.sin t ≤ η / 4 := (le_abs_self _).trans ((Real.abs_sin_le_abs (x := t)).trans hta)
        have hc : 1 - η ^ 2 / 32 ≤ Real.cos t := by
          have := Real.one_sub_sq_div_two_le_cos (x := t)
          have hsq : t ^ 2 ≤ η ^ 2 / 16 := by
            have := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) hta 2
            linarith
          linarith
        -- `−sin t/2 + γ cos t ≥ −η/8 + γ(1 − η²/32) ≥ γ(1 − η)`
        have h3 : η / 8 ≤ γ * (η - η ^ 2 / 32) := by nlinarith
        rw [hN]; nlinarith
      · simp [K_eq_zero hδ hx]
    have hi1 : Integrable fun x => K δ x * N := (integrable_K hδ hδ1).mul_const _
    have hi2 : Integrable fun x => K δ x * (Real.cos (γ * (x + w)) / 2 + γ * Real.sin (γ * (x + w))) :=
      (contDiff_K.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        ((Zeta23.hasCompactSupport_of_support_subset_abs (Λ := 1) fun x hx => K_support hδ hδ1 x
          (by simpa [KC] using hx)).mul_right)
    refine le_trans ?_ (integral_mono hi1 hi2 hb)
    rw [integral_mul_const]
    have := one_le_integral_K hδ hδ1
    have hN0 : 0 ≤ N := by rw [hN]; nlinarith
    nlinarith
  have hnorm : N ≤ ‖Khat δ γ‖ * ‖(1 / 2 : ℂ) - I * γ‖ := by
    refine hre.trans ((Complex.re_le_norm _).trans (le_of_eq ?_))
    rw [norm_mul, norm_mul, show I * (γ : ℂ) * (w : ℂ) = ((γ * w : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs : ‖(1 / 2 : ℂ) - I * γ‖ = ‖(1 / 2 : ℂ) + I * γ‖ := by
    rw [← Complex.norm_conj ((1 / 2 : ℂ) + I * γ)]
    congr 1; simp [map_add, Complex.conj_I, map_ofNat]; ring
  have hsq : ‖(1 / 2 : ℂ) + I * γ‖ ^ 2 = 1 / 4 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  set s := ‖(1 / 2 : ℂ) + I * γ‖ with hsdef
  have hs0 : 0 < s := by
    have : 0 < s ^ 2 := by rw [hsq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; simp at this)
  have hs2 : s ^ 2 ≤ (1 + η) * γ ^ 2 := by rw [hsq]; nlinarith
  have htri : 1 - η ≤ tri T γ := by
    rw [tri_eq hT (by rw [abs_of_pos hγ0]; exact hTγ), abs_of_pos hγ0]
    have : γ / T ≤ η := by rw [div_le_iff₀ hT]; linarith
    linarith
  rw [aa, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _), ← hsdef]
  rw [hs] at hnorm
  -- `‖K̂‖/s ≥ N/s² ≥ (1 − η)/((1 + η)γ)`
  have hK : N / s ≤ ‖Khat δ γ‖ := by rw [div_le_iff₀ hs0]; exact hnorm
  have hK2 : (1 - η) / ((1 + η) * γ) ≤ ‖Khat δ γ‖ / s := by
    rw [le_div_iff₀ hs0]
    have h1 : (1 - η) / ((1 + η) * γ) * s ≤ N / s := by
      rw [le_div_iff₀ hs0, mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity), hN]
      have h1η : 0 ≤ 1 - η := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hs2 h1η]
    linarith
  rcases le_or_gt (1 - 4 * η) 0 with h4 | h4
  · have ht0 := tri_nonneg (T := T) γ
    exact (div_nonpos_of_nonpos_of_nonneg h4 hγ0.le).trans (by positivity)
  · have hfin : (1 - 4 * η) / γ ≤ (1 - η) * ((1 - η) / ((1 + η) * γ)) := by
      rw [div_le_iff₀ hγ0, show (1 - η) * ((1 - η) / ((1 + η) * γ)) * γ = (1 - η) ^ 2 / (1 + η) by
        field_simp]
      rw [le_div_iff₀ (by linarith)]; nlinarith
    calc (1 - 4 * η) / γ ≤ (1 - η) * ((1 - η) / ((1 + η) * γ)) := hfin
      _ ≤ tri T γ * (‖Khat δ γ‖ / s) :=
          mul_le_mul htri hK2 (div_nonneg (by linarith) (by positivity)) (tri_nonneg _)
      _ = tri T γ * ‖Khat δ γ‖ / s := by ring

/-- The conjugate of a zero in the carrier. -/
def conjC (ρ : 𝒵) : 𝒵 :=
  ⟨(starRingEnd ℂ) (ρ : ℂ), by
    have h2 : IsNontrivialZero (ρ : ℂ) := ρ.2
    exact ⟨by rw [_root_.riemannZeta_conj, h2.1, map_zero], by simpa using h2.2.1, by simpa using h2.2.2⟩⟩

@[simp] lemma conjC_val (ρ : 𝒵) : ((conjC ρ : 𝒵) : ℂ) = (starRingEnd ℂ) (ρ : ℂ) := rfl

lemma conjC_conjC (ρ : 𝒵) : conjC (conjC ρ) = ρ := Subtype.ext (by simp)

lemma zeroMult_conjC (ρ : 𝒵) : zeroMult ((conjC ρ : 𝒵) : ℂ) = zeroMult (ρ : ℂ) := by
  have h2 : IsNontrivialZero (ρ : ℂ) := ρ.2
  have hne : (ρ : ℂ) ≠ 1 := fun h => by have := h2.2.2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this
  simp only [zeroMult, conjC_val, Zeta23.analyticOrderAt_zeta_conj hne]

/-- **Both signs.** For the window `S = {|γ| < T}`, `F ≥ 0` and `0 ≤ a`, `b < T`:
`Σ_{ρ ∈ S} m_ρ F(|γ|) ≥ 2 Σ_{ρ ∈ S, a < γ ≤ b} m_ρ F(γ)`. -/
lemma sum_ge_two_mul {T a b : ℝ} (ha : 0 ≤ a) (S : Finset 𝒵) (hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T)
    (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    2 * ∑ ρ ∈ S.filter (fun ρ : 𝒵 => a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b), (zeroMult (ρ : ℂ) : ℝ) * F (ρ : ℂ).im ≤
      ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) * F |(ρ : ℂ).im| := by
  set Pp := S.filter (fun ρ : 𝒵 => a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b)
  set Pn := S.filter (fun ρ : 𝒵 => -b ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im < -a)
  have hpos : ∀ ρ ∈ Pp, 0 < (ρ : ℂ).im := fun ρ h => by
    have := (Finset.mem_filter.mp h).2.1; linarith
  have hdisj : Disjoint Pp Pn := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have := (Finset.mem_filter.mp h1).2.1
    have := (Finset.mem_filter.mp h2).2.2
    linarith
  have hsub : Pp ∪ Pn ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hnn : ∀ ρ ∈ S, 0 ≤ (zeroMult (ρ : ℂ) : ℝ) * F |(ρ : ℂ).im| := fun ρ _ =>
    mul_nonneg (Nat.cast_nonneg _) (hF _)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ h _ => hnn ρ h
  rw [Finset.sum_union hdisj] at h1
  have hP : ∑ ρ ∈ Pp, (zeroMult (ρ : ℂ) : ℝ) * F |(ρ : ℂ).im| =
      ∑ ρ ∈ Pp, (zeroMult (ρ : ℂ) : ℝ) * F (ρ : ℂ).im :=
    Finset.sum_congr rfl fun ρ h => by rw [abs_of_pos (hpos ρ h)]
  have hN : ∑ ρ ∈ Pn, (zeroMult (ρ : ℂ) : ℝ) * F |(ρ : ℂ).im| =
      ∑ ρ ∈ Pp, (zeroMult (ρ : ℂ) : ℝ) * F (ρ : ℂ).im := by
    refine Finset.sum_nbij' conjC conjC (fun ρ h => ?_) (fun ρ h => ?_) (fun ρ _ => conjC_conjC ρ)
      (fun ρ _ => conjC_conjC ρ) (fun ρ h => ?_)
    · obtain ⟨hS', h1, h2⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨(hS _).mpr ?_, ?_, ?_⟩
      · simpa using (hS _).mp hS'
      · simp; linarith
      · simp; linarith
    · obtain ⟨hS', h1, h2⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨(hS _).mpr ?_, ?_, ?_⟩
      · simpa using (hS _).mp hS'
      · simp; linarith
      · simp; linarith
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
      have hneg : (ρ : ℂ).im < 0 := by linarith
      rw [zeroMult_conjC, conjC_val, Complex.conj_im, abs_of_neg hneg]
  rw [hP, hN] at h1
  linarith

end LeanClassics.SharpPair
