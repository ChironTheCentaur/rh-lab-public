import LeanClassics.PartialLiCount
import LeanClassics.ZeroDensityAlmostAll

/-!
Partial Li, P3 rung D (D1b): the off-line zeros of the partial-Li sums, counted by `N(σ; 0, T)`.

`offcount_le`: the weight of the zeros ρ with t₁ < |Im ρ| ≤ t₂ and κ < |2 Re ρ − 1| is at most
4·N((1 + κ)/2; 0, t₂). The factor 4 is the two signs of Im ρ (conjugation) times the two sides of the line
(reflection ρ ↦ 1 − ρ̄, `Density.nsigma_reflect`). This is how a zero-density theorem, stated for `Density.Nsigma`,
bounds the cumulative counts that `PartialLiLayer.abel_cells` asks for.
-/

open Complex Set

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum Zeta23 LeanClassics.Density

/-- Upper half, right of the line: Σ_{t₁ < Im ρ, |Im ρ| ≤ t₂, σ ≤ Re ρ} m_ρ ≤ N(σ; 0, t₂). -/
lemma sum_upper_right_le {σ t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) :
    ∑ ρ ∈ (window t₂).filter (fun ρ => t₁ < ρ.1.im ∧ σ ≤ ρ.1.re), mult ρ ≤ (Nsigma σ 0 t₂ : ℝ) := by
  have hs : (zerosIn 0 t₂ ∩ {ρ | σ ≤ ρ.re}).Finite := (zerosIn_finite 0 t₂).subset inter_subset_left
  unfold Nsigma
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  push_cast
  have himg : ∑ ρ ∈ (window t₂).filter (fun ρ : StripZero => t₁ < ρ.1.im ∧ σ ≤ ρ.1.re), mult ρ =
      ∑ z ∈ ((window t₂).filter (fun ρ : StripZero => t₁ < ρ.1.im ∧ σ ≤ ρ.1.re)).image Subtype.val, (zeroMult z : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    rfl
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro z hz
  rw [Finset.mem_image] at hz
  obtain ⟨ρ, hρ, rfl⟩ := hz
  rw [Finset.mem_filter, mem_window] at hρ
  rw [Set.Finite.mem_toFinset]
  exact ⟨⟨ρ.2, by linarith [hρ.2.1], (le_abs_self _).trans hρ.1⟩, hρ.2.2⟩

/-- Upper half, left of the line: Σ_{t₁ < Im ρ, |Im ρ| ≤ t₂, Re ρ ≤ 1 − σ} m_ρ ≤ N(σ; 0, t₂). -/
lemma sum_upper_left_le {σ t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) :
    ∑ ρ ∈ (window t₂).filter (fun ρ => t₁ < ρ.1.im ∧ ρ.1.re ≤ 1 - σ), mult ρ ≤ (Nsigma σ 0 t₂ : ℝ) := by
  rw [← nsigma_reflect]
  have hs : (zerosIn 0 t₂ ∩ {ρ | ρ.re ≤ 1 - σ}).Finite := (zerosIn_finite 0 t₂).subset inter_subset_left
  unfold NsigmaLeft
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  push_cast
  have himg : ∑ ρ ∈ (window t₂).filter (fun ρ : StripZero => t₁ < ρ.1.im ∧ ρ.1.re ≤ 1 - σ), mult ρ =
      ∑ z ∈ ((window t₂).filter (fun ρ : StripZero => t₁ < ρ.1.im ∧ ρ.1.re ≤ 1 - σ)).image Subtype.val, (zeroMult z : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    rfl
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro z hz
  rw [Finset.mem_image] at hz
  obtain ⟨ρ, hρ, rfl⟩ := hz
  rw [Finset.mem_filter, mem_window] at hρ
  rw [Set.Finite.mem_toFinset]
  exact ⟨⟨ρ.2, by linarith [hρ.2.1], (le_abs_self _).trans hρ.1⟩, hρ.2.2⟩

/-- Conjugation keeps Re ρ and flips Im ρ: the lower half carries the same weight as the upper half. -/
lemma sum_lower_eq (P : ℝ → Prop) [DecidablePred P] (t₁ t₂ : ℝ) :
    ∑ ρ ∈ (window t₂).filter (fun ρ => ρ.1.im < -t₁ ∧ P ρ.1.re), mult ρ
      = ∑ ρ ∈ (window t₂).filter (fun ρ => t₁ < ρ.1.im ∧ P ρ.1.re), mult ρ := by
  refine Finset.sum_nbij' conjZ conjZ (fun ρ hρ => ?_) (fun ρ hρ => ?_) (fun ρ _ => conjZ_conjZ ρ)
    (fun ρ _ => conjZ_conjZ ρ) (fun ρ _ => (mult_conjZ ρ).symm)
  · rw [Finset.mem_filter] at hρ ⊢
    refine ⟨conjZ_mem_window hρ.1, ?_, ?_⟩
    · simp only [conjZ_val, Complex.conj_im]; linarith [hρ.2.1]
    · simpa only [conjZ_val, Complex.conj_re] using hρ.2.2
  · rw [Finset.mem_filter] at hρ ⊢
    refine ⟨conjZ_mem_window hρ.1, ?_, ?_⟩
    · simp only [conjZ_val, Complex.conj_im]; linarith [hρ.2.1]
    · simpa only [conjZ_val, Complex.conj_re] using hρ.2.2

/-- **Off-line count.** For 0 ≤ t₁ and 0 ≤ κ, the zeros with t₁ < |Im ρ| ≤ t₂ and κ < |2 Re ρ − 1| carry weight
at most 4·N((1 + κ)/2; 0, t₂). -/
theorem offcount_le {κ t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) :
    ∑ ρ ∈ (window t₂).filter (fun ρ => t₁ < |ρ.1.im| ∧ κ < |2 * ρ.1.re - 1|), mult ρ ≤
      4 * (Nsigma ((1 + κ) / 2) 0 t₂ : ℝ) := by
  classical
  set σ := (1 + κ) / 2
  set S := window t₂
  set f : StripZero → ℝ := mult
  have hf : ∀ ρ, 0 ≤ f ρ := fun ρ => by positivity
  -- pointwise: the off-line indicator is at most the sum of the four quadrant indicators
  have hpt : ∀ ρ : StripZero,
      (if t₁ < |ρ.1.im| ∧ κ < |2 * ρ.1.re - 1| then f ρ else 0) ≤
        (if t₁ < ρ.1.im ∧ σ ≤ ρ.1.re then f ρ else 0) + (if t₁ < ρ.1.im ∧ ρ.1.re ≤ 1 - σ then f ρ else 0) +
        (if ρ.1.im < -t₁ ∧ σ ≤ ρ.1.re then f ρ else 0) + (if ρ.1.im < -t₁ ∧ ρ.1.re ≤ 1 - σ then f ρ else 0) := by
    intro ρ
    have h1 := hf ρ
    have e1 : 0 ≤ (if t₁ < ρ.1.im ∧ σ ≤ ρ.1.re then f ρ else 0) := by split_ifs <;> linarith
    have e2 : 0 ≤ (if t₁ < ρ.1.im ∧ ρ.1.re ≤ 1 - σ then f ρ else 0) := by split_ifs <;> linarith
    have e3 : 0 ≤ (if ρ.1.im < -t₁ ∧ σ ≤ ρ.1.re then f ρ else 0) := by split_ifs <;> linarith
    have e4 : 0 ≤ (if ρ.1.im < -t₁ ∧ ρ.1.re ≤ 1 - σ then f ρ else 0) := by split_ifs <;> linarith
    by_cases hA : t₁ < |ρ.1.im| ∧ κ < |2 * ρ.1.re - 1|
    · rw [if_pos hA]
      obtain ⟨him, hre⟩ := hA
      rcases lt_abs.1 him with hi | hi <;> rcases lt_abs.1 hre with hr | hr
      · have : t₁ < ρ.1.im ∧ σ ≤ ρ.1.re := ⟨hi, by simp only [σ]; linarith⟩
        rw [if_pos this]; linarith
      · have : t₁ < ρ.1.im ∧ ρ.1.re ≤ 1 - σ := ⟨hi, by simp only [σ]; linarith⟩
        rw [if_pos this]; linarith
      · have : ρ.1.im < -t₁ ∧ σ ≤ ρ.1.re := ⟨by linarith, by simp only [σ]; linarith⟩
        rw [if_pos this]; linarith
      · have : ρ.1.im < -t₁ ∧ ρ.1.re ≤ 1 - σ := ⟨by linarith, by simp only [σ]; linarith⟩
        rw [if_pos this]; linarith
    · rw [if_neg hA]; linarith
  have hsum := Finset.sum_le_sum (s := S) (fun ρ _ => hpt ρ)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  have hL1 := sum_lower_eq (fun r => σ ≤ r) t₁ t₂
  have hL2 := sum_lower_eq (fun r => r ≤ 1 - σ) t₁ t₂
  have hU1 := sum_upper_right_le (σ := σ) (t₂ := t₂) h0
  have hU2 := sum_upper_left_le (σ := σ) (t₂ := t₂) h0
  simp only [f, S] at hsum hL1 hL2
  linarith

end LeanClassics.PartialLi
