/-
**The low part of the third-order zero sum from a zero-count table** (θ sharpening S1c).

`PsiHeightSplitS.zero_sum_split_S` weights each zero with `|γ| ≤ T` by `m_ρ · w(|γ|)`,
`w(t) = min(I1/t, I2/t², I3/t³)`. Since `w` is antitone on `t > 0` (for `I1, I2, I3 ≥ 0`), a zero in the window
`(t_i, t_{i+1}]` costs at most `w(t_i)`. So `CountTable t c n` gives

    ∑_ρ lowW I1 I2 I3 (t_n) ρ ≤ 2 ∑_{i<n} c_i · w(t_i)

(`tsum_lowW_le_table`; the 2 is conjugation). This is `PsiLowSum.tsum_lowTerm_le_table` with the weight `1/t`
replaced by the min weight. No hypothesis on the zeros beyond the table.
-/
import LeanClassics.PsiLowSum
import LeanClassics.PsiHeightSplitS

open Complex Set
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate

noncomputable section

namespace LeanClassics.PsiLowSumS

open LeanClassics.RvM LeanClassics.PsiLowSum
open LeanClassics.PsiHeightSplitS (w lowW)

local notation "C" => zetaZeroConfig.carrier

variable {I1 I2 I3 : ℝ}

/-- `w` is antitone on `t > 0`. -/
lemma w_anti (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    w I1 I2 I3 t ≤ w I1 I2 I3 s := by
  have ht : 0 < t := hs.trans_le hst
  unfold w
  apply min_le_min (div_le_div_of_nonneg_left h1 hs hst)
  apply min_le_min
  · exact div_le_div_of_nonneg_left h2 (by positivity) (pow_le_pow_left₀ hs.le hst 2)
  · exact div_le_div_of_nonneg_left h3 (by positivity) (pow_le_pow_left₀ hs.le hst 3)

lemma w_nonneg' (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ w I1 I2 I3 t :=
  le_min (by positivity) (le_min (by positivity) (by positivity))

/-- The zero weight `m_ρ · w(Im ρ)`. -/
def wz (I1 I2 I3 : ℝ) (ρ : ℂ) : ℝ := (zeroMult ρ : ℝ) * w I1 I2 I3 ρ.im

/-- One window: `W(wz; t, u] ≤ N(t, u] · w(t)`. -/
lemma Wz_window_le (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) {t u : ℝ} (ht : 0 < t) :
    W (wz I1 I2 I3) t u ≤ (Zeta23.Ncount t u : ℝ) * w I1 I2 I3 t := by
  rw [Ncount_eq_sum, Finset.sum_mul, W]
  apply Finset.sum_le_sum
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  unfold wz
  exact mul_le_mul_of_nonneg_left (w_anti h1 h2 h3 ht hρ.2.1.le) (Nat.cast_nonneg _)

lemma Wz_le_table (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) {t : ℕ → ℝ} {c : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ i ≤ n, 0 < t i) (hmono : ∀ i < n, t i ≤ t (i + 1)) (h : CountTable t c n) :
    W (wz I1 I2 I3) 0 (t n) ≤ ∑ i ∈ Finset.range n, (c i : ℝ) * w I1 I2 I3 (t i) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    unfold W
    apply le_of_eq
    have hs : ∑ ρ ∈ (zerosIn_finite 0 (t 0)).toFinset, (zeroMult ρ : ℝ) = 0 := by
      rw [← Ncount_eq_sum, h.1, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro ρ hρ
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.cast_nonneg _)).mp hs ρ hρ
    unfold wz
    rw [hz, zero_mul]
  | succ n ih =>
    have hpos' : ∀ i ≤ n, 0 < t i := fun i hi => hpos i (by omega)
    have hmono' : ∀ i < n, t i ≤ t (i + 1) := fun i hi => hmono i (by omega)
    have h' : CountTable t c n := ⟨h.1, fun i hi => h.2 i (by omega)⟩
    have htn := hpos n (by omega)
    rw [W_add (wz I1 I2 I3) (b := t n) htn.le (hmono n (by omega)), Finset.sum_range_succ]
    have hw := Wz_window_le h1 h2 h3 (u := t (n + 1)) htn
    have hc : (Zeta23.Ncount (t n) (t (n + 1)) : ℝ) * w I1 I2 I3 (t n) ≤ (c n : ℝ) * w I1 I2 I3 (t n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h.2 n (by omega)) (w_nonneg' h1 h2 h3 htn.le)
    linarith [ih hpos' hmono' h']

section upper

open LeanClassics.InghamLayers

/-- The weight up to height `T`: `w(|γ|)` for `|γ| ≤ T`, else 0. -/
def psiW (I1 I2 I3 T : ℝ) (z : ℂ) : ℝ := if |z.im| ≤ T then w I1 I2 I3 |z.im| else 0

lemma psiW_nonneg (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (T : ℝ) (z : ℂ) : 0 ≤ psiW I1 I2 I3 T z := by
  unfold psiW; split_ifs
  · exact w_nonneg' h1 h2 h3 (abs_nonneg _)
  · exact le_rfl

lemma psiW_conj (T : ℝ) (z : ℂ) : psiW I1 I2 I3 T (conj z) = psiW I1 I2 I3 T z := by
  unfold psiW; rw [Complex.conj_im, abs_neg]

lemma Wz_nonneg (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (T : ℝ) : 0 ≤ W (wz I1 I2 I3) 0 T := by
  unfold W
  refine Finset.sum_nonneg fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ
  unfold wz
  exact mul_nonneg (Nat.cast_nonneg _) (w_nonneg' h1 h2 h3 hρ.2.1.le)

lemma tsum_upper_lowW_le (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (T : ℝ) :
    ∑' ρ : UZ, um ρ * psiW I1 I2 I3 T ρ.1 ≤ W (wz I1 I2 I3) 0 T := by
  refine tsum_le_of_sum_le' (Wz_nonneg h1 h2 h3 T) (fun F => ?_)
  have hterm : ∀ ρ : UZ, um ρ * psiW I1 I2 I3 T ρ.1 = if ρ.1.im ≤ T then wz I1 I2 I3 ρ.1 else 0 :=
    fun ρ => by
    have hpos := ρ.2.2.2.2
    unfold psiW wz um
    rw [abs_of_pos hpos]
    by_cases h : ρ.1.im ≤ T
    · simp only [h, ite_true]; unfold zeroMult; ring
    · simp only [h, ite_false, mul_zero]
  have hsub : (F.filter fun ρ : UZ => ρ.1.im ≤ T).map (Function.Embedding.subtype _) ⊆
      (zerosIn_finite 0 T).toFinset := by
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [Finset.mem_filter] at hx
    rw [Set.Finite.mem_toFinset]
    exact mem_zerosIn_of_upper x hx.2
  have hnn : ∀ z ∈ (zerosIn_finite 0 T).toFinset, 0 ≤ wz I1 I2 I3 z := fun z hz => by
    rw [Set.Finite.mem_toFinset] at hz
    unfold wz
    exact mul_nonneg (Nat.cast_nonneg _) (w_nonneg' h1 h2 h3 hz.2.1.le)
  calc ∑ ρ ∈ F, um ρ * psiW I1 I2 I3 T ρ.1
      = ∑ ρ ∈ F.filter (fun ρ : UZ => ρ.1.im ≤ T), wz I1 I2 I3 ρ.1 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ => hterm ρ
    _ = ∑ z ∈ (F.filter fun ρ : UZ => ρ.1.im ≤ T).map (Function.Embedding.subtype _), wz I1 I2 I3 z := by
        rw [Finset.sum_map]; rfl
    _ ≤ W (wz I1 I2 I3) 0 T := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z h _ => hnn z h)

/-- `∑_{|γ| ≤ T} m_ρ w(|γ|) ≤ 2 W(m·w; 0, T]`. -/
theorem tsum_lowW_le (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) {T : ℝ} (hT0 : 0 ≤ T) :
    ∑' ρ : C, lowW I1 I2 I3 T ρ ≤ 2 * W (wz I1 I2 I3) 0 T := by
  have he : ∀ ρ : C, lowW I1 I2 I3 T ρ = (zeroMult (ρ : ℂ) : ℝ) * psiW I1 I2 I3 T ρ := fun ρ => by
    unfold lowW psiW
    split_ifs <;> simp
  have hs : Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * psiW I1 I2 I3 T ρ :=
    (PsiHeightSplitS.summable_lowW h1 h2 h3 hT0).congr he
  rw [tsum_congr he]
  calc ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * psiW I1 I2 I3 T ρ
      ≤ 2 * ∑' ρ : UZ, um ρ * psiW I1 I2 I3 T ρ.1 :=
        tsum_carrier_le_two_upper (psiW I1 I2 I3 T) (psiW_nonneg h1 h2 h3 T) (psiW_conj T) hs
    _ ≤ 2 * W (wz I1 I2 I3) 0 T := by linarith [tsum_upper_lowW_le h1 h2 h3 T]

/-- **The low sum from a count table, min weight**: `∑_{|γ| ≤ t_n} m_ρ w(|γ|) ≤ 2 ∑_{i<n} c_i w(t_i)`. -/
theorem tsum_lowW_le_table (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) {t : ℕ → ℝ} {c : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ i ≤ n, 0 < t i) (hmono : ∀ i < n, t i ≤ t (i + 1)) (h : CountTable t c n) :
    ∑' ρ : C, lowW I1 I2 I3 (t n) ρ ≤ 2 * ∑ i ∈ Finset.range n, (c i : ℝ) * w I1 I2 I3 (t i) := by
  have := tsum_lowW_le h1 h2 h3 (hpos n le_rfl).le
  have := Wz_le_table h1 h2 h3 hpos hmono h
  linarith

end upper

end LeanClassics.PsiLowSumS
