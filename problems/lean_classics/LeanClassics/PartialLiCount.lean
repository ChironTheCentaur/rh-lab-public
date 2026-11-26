import LeanClassics.PartialLiZeta
import LeanClassics.RvMExplicit

/-!
# The explicit two-sided zero count of partial Li, proved

`zcount_sub_le`: for `4 ≤ t₁ ≤ t₂`, the two-sided count `zcount t = Σ_{|Im ρ| ≤ t} m_ρ` satisfies

  `|zcount t₂ − zcount t₁ − 2(M(t₂) − M(t₁))| ≤ 2(Ex t₁ + Ex t₂)`,   `Ex t = 110 log t + 1`,

with `M = Mf` the Riemann–von Mangoldt main term of `PartialLiSums`. This is the difference form of the
hypothesis `hN` of `PartialLiZeta`, with explicit but cruder constants (`hN` has `0.4 log t + 11`, from
Hasanalizade–Shen–Wong).

Proof: `zcount t₂ − zcount t₁` is the weight of the zeros with `t₁ < |Im ρ| ≤ t₂`; those with
`Im ρ > 0` give `N(t₁, t₂]` (`sum_upper`), and conjugation maps them onto those with `Im ρ < 0`
(`sum_lower`). Then `RvMExplicit.Ncount_sub_F`, and `Mf = F` (`Mf_eq_F`).
-/

open Complex Filter

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum Zeta23 Zeta23.RvM

/-- The explicit error, `110 log t + 1`. -/
def Ex (t : ℝ) : ℝ := 110 * Real.log t + 1

lemma Mf_eq_F {t : ℝ} (ht : 0 < t) : Mf t = LeanClassics.RvM.F t := by
  unfold Mf LeanClassics.RvM.F
  rw [Real.log_div ht.ne' (by positivity)]

/-- The zeros with `t₁ < Im ρ`, `|Im ρ| ≤ t₂` carry weight `N(t₁, t₂]`. -/
lemma sum_upper {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) :
    ∑ ρ ∈ (window t₂).filter (fun ρ => t₁ < ρ.1.im), mult ρ = (Ncount t₁ t₂ : ℝ) := by
  unfold Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite t₁ t₂)]
  push_cast
  refine Finset.sum_bij (fun ρ _ => ρ.1) (fun ρ hρ => ?_) (fun ρ₁ _ ρ₂ _ h => Subtype.ext h)
    (fun z hz => ?_) (fun ρ _ => rfl)
  · rw [Finset.mem_filter, mem_window] at hρ
    rw [Set.Finite.mem_toFinset]
    exact ⟨ρ.2, hρ.2, (le_abs_self _).trans hρ.1⟩
  · rw [Set.Finite.mem_toFinset] at hz
    refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
    rw [Finset.mem_filter, mem_window]
    exact ⟨by rw [abs_of_pos (by linarith [hz.2.1])]; exact hz.2.2, hz.2.1⟩

/-- Conjugation: the zeros with `Im ρ < −t₁` carry the same weight. -/
lemma sum_lower (t₁ t₂ : ℝ) :
    ∑ ρ ∈ (window t₂).filter (fun ρ => ρ.1.im < -t₁), mult ρ
      = ∑ ρ ∈ (window t₂).filter (fun ρ => t₁ < ρ.1.im), mult ρ := by
  refine Finset.sum_nbij' conjZ conjZ (fun ρ hρ => ?_) (fun ρ hρ => ?_) (fun ρ _ => conjZ_conjZ ρ)
    (fun ρ _ => conjZ_conjZ ρ) (fun ρ _ => (mult_conjZ ρ).symm)
  · rw [Finset.mem_filter] at hρ ⊢
    refine ⟨conjZ_mem_window hρ.1, ?_⟩
    simp only [conjZ_val, Complex.conj_im]
    linarith [hρ.2]
  · rw [Finset.mem_filter] at hρ ⊢
    refine ⟨conjZ_mem_window hρ.1, ?_⟩
    simp only [conjZ_val, Complex.conj_im]
    linarith [hρ.2]

/-- `zcount t₂ − zcount t₁ = 2 N(t₁, t₂]` for `0 ≤ t₁ ≤ t₂`. -/
theorem zcount_sub_eq {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    zcount t₂ - zcount t₁ = 2 * (Ncount t₁ t₂ : ℝ) := by
  set S := window t₂
  have hsplit1 := Finset.sum_filter_add_sum_filter_not S (fun ρ : StripZero => t₁ < ρ.1.im) mult
  have hsplit2 := Finset.sum_filter_add_sum_filter_not (S.filter fun ρ : StripZero => ¬ t₁ < ρ.1.im)
    (fun ρ : StripZero => ρ.1.im < -t₁) mult
  have hA : (S.filter fun ρ : StripZero => ¬ t₁ < ρ.1.im).filter (fun ρ => ρ.1.im < -t₁)
      = S.filter (fun ρ => ρ.1.im < -t₁) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun ρ _ => ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
  have hB : (S.filter fun ρ : StripZero => ¬ t₁ < ρ.1.im).filter (fun ρ => ¬ ρ.1.im < -t₁)
      = window t₁ := by
    ext ρ
    simp only [S, Finset.mem_filter, mem_window, not_lt]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact abs_le.2 ⟨h2, h1⟩
    · intro h
      have := abs_le.1 h
      exact ⟨⟨h.trans h12, this.2⟩, this.1⟩
  rw [hA, hB] at hsplit2
  have hz2 : zcount t₂ = ∑ ρ ∈ S, mult ρ := rfl
  have hz1 : zcount t₁ = ∑ ρ ∈ window t₁, mult ρ := rfl
  rw [hz2, hz1, ← hsplit1, ← hsplit2, sum_lower, sum_upper h0]
  ring

/-- **The explicit two-sided count, difference form.** For `4 ≤ t₁ ≤ t₂`,
`|zcount t₂ − zcount t₁ − 2(M(t₂) − M(t₁))| ≤ 2(Ex t₁ + Ex t₂)`. -/
theorem zcount_sub_le {t₁ t₂ : ℝ} (h4 : 4 ≤ t₁) (h12 : t₁ ≤ t₂) :
    |zcount t₂ - zcount t₁ - 2 * (Mf t₂ - Mf t₁)| ≤ 2 * (Ex t₁ + Ex t₂) := by
  have h := LeanClassics.RvMExplicit.Ncount_sub_F h4 h12
  rw [zcount_sub_eq (by linarith) h12, Mf_eq_F (by linarith), Mf_eq_F (by linarith)]
  have e : 2 * (Ncount t₁ t₂ : ℝ) - 2 * (LeanClassics.RvM.F t₂ - LeanClassics.RvM.F t₁)
      = 2 * ((Ncount t₁ t₂ : ℝ) - (LeanClassics.RvM.F t₂ - LeanClassics.RvM.F t₁)) := by ring
  rw [e, abs_mul, abs_two]
  unfold Ex
  linarith

end LeanClassics.PartialLi
