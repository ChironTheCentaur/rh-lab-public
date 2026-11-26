/-
**The low part of the Weil zero sum from a zero-count table** (explicit-PNT E3b S3c).

`PsiHeightSplit.zero_sum_split` weights the zeros with `|γ| ≤ T` by `lowTerm T ρ = m_ρ/|γ|`. Here:

* `RHUpTo T` (every zero with `0 < Im ρ ≤ T` in the strip has `Re ρ = 1/2`, the RHUPTO certificate's claim) implies
  `PsiHeightSplit.RHUpToC T` (the same for `|Im ρ| ≤ T`), by conjugation (`rhUpToC_of`);
* `CountTable t c n` (`N(0, t_0] = 0` and `N(t_i, t_{i+1}] ≤ c_i` for `i < n`) gives, for increasing positive `t`,
  `∑_ρ lowTerm (t_n) ρ ≤ 2 ∑_{i<n} c_i/t_i` (`tsum_lowTerm_le_table`; the 2 is conjugation).

The table itself is `RHUpToTable` (generated from the certificate by problems/certb/rhupto_table.py).
-/
import LeanClassics.PsiHeightSplit
import LeanClassics.PsiSharpConst
import LeanClassics.InghamLayers

open Complex Set
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate

noncomputable section

namespace LeanClassics.PsiLowSum

open LeanClassics.RvM

local notation "C" => zetaZeroConfig.carrier

/-- **RH up to height `T`**, as the RHUPTO certificate states it: every zero of ζ in the critical strip with
`0 < Im ρ ≤ T` has `Re ρ = 1/2`. -/
def RHUpTo (T : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ T → ρ.re = 1 / 2

lemma rhUpToC_of {T : ℝ} (h : RHUpTo T) : PsiHeightSplit.RHUpToC T := by
  intro ρ hρ
  have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
  have hne1 : (ρ : ℂ) ≠ 1 := fun e => by
    have := ρ.2.2.2; rw [e, Complex.one_re] at this; exact lt_irrefl _ this
  rcases lt_or_gt_of_ne (LeanClassics.VonKoch.im_ne_zero ρ) with hneg | hpos
  · have hc := h (conj (ρ : ℂ)) (by rw [riemannZeta_conj hne1, hz, map_zero])
      (by rw [Complex.conj_re]; exact ρ.2.2.1) (by rw [Complex.conj_re]; exact ρ.2.2.2)
      (by rw [Complex.conj_im]; linarith)
      (by rw [Complex.conj_im]; rw [abs_of_neg hneg] at hρ; exact hρ)
    rwa [Complex.conj_re] at hc
  · exact h ρ hz ρ.2.2.1 ρ.2.2.2 hpos (by rwa [abs_of_pos hpos] at hρ)

/-- **A zero-count table**: `N(0, t_0] = 0` and `N(t_i, t_{i+1}] ≤ c_i` for `i < n` (counted with multiplicity). -/
def CountTable (t : ℕ → ℝ) (c : ℕ → ℕ) (n : ℕ) : Prop :=
  Zeta23.Ncount 0 (t 0) = 0 ∧ ∀ i < n, Zeta23.Ncount (t i) (t (i + 1)) ≤ c i

lemma W1_le {t : ℕ → ℝ} {c : ℕ → ℕ} {n : ℕ} (hpos : ∀ i ≤ n, 0 < t i)
    (hmono : ∀ i < n, t i ≤ t (i + 1)) (h : CountTable t c n) :
    W (wa 1) 0 (t n) ≤ ∑ i ∈ Finset.range n, (c i : ℝ) / t i := by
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
    unfold wa
    rw [hz, zero_div]
  | succ n ih =>
    have hpos' : ∀ i ≤ n, 0 < t i := fun i hi => hpos i (by omega)
    have hmono' : ∀ i < n, t i ≤ t (i + 1) := fun i hi => hmono i (by omega)
    have h' : CountTable t c n := ⟨h.1, fun i hi => h.2 i (by omega)⟩
    have htn := hpos n (by omega)
    rw [W_add (wa 1) (b := t n) htn.le (hmono n (by omega)), Finset.sum_range_succ]
    have hw := PsiSharpConst.W_window_le (a := 1) (t := t n) (u := t (n + 1)) zero_le_one htn
    rw [Real.rpow_one] at hw
    have hc : (Zeta23.Ncount (t n) (t (n + 1)) : ℝ) / t n ≤ (c n : ℝ) / t n :=
      div_le_div_of_nonneg_right (by exact_mod_cast h.2 n (by omega)) htn.le
    linarith [ih hpos' hmono' h']

section upper

open LeanClassics.InghamLayers

/-- The weight up to height `T`: `1/|γ|` for `|γ| ≤ T`, else 0. -/
def psiT (T : ℝ) (z : ℂ) : ℝ := if |z.im| ≤ T then 1 / |z.im| else 0

lemma psiT_nonneg (T : ℝ) (z : ℂ) : 0 ≤ psiT T z := by
  unfold psiT; split_ifs <;> positivity

lemma psiT_conj (T : ℝ) (z : ℂ) : psiT T (conj z) = psiT T z := by
  unfold psiT; rw [Complex.conj_im, abs_neg]

lemma W1_nonneg (T : ℝ) : 0 ≤ W (wa 1) 0 T := by
  unfold W
  refine Finset.sum_nonneg fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ
  have := hρ.2.1
  unfold wa; positivity

lemma tsum_upper_low_le (T : ℝ) : ∑' ρ : UZ, um ρ * psiT T ρ.1 ≤ W (wa 1) 0 T := by
  refine tsum_le_of_sum_le' (W1_nonneg T) (fun F => ?_)
  have hterm : ∀ ρ : UZ, um ρ * psiT T ρ.1 = if ρ.1.im ≤ T then wa 1 ρ.1 else 0 := fun ρ => by
    have hpos := ρ.2.2.2.2
    unfold psiT wa um
    rw [abs_of_pos hpos, Real.rpow_one]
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
  have hnn : ∀ z ∈ (zerosIn_finite 0 T).toFinset, 0 ≤ wa 1 z := fun z hz => by
    rw [Set.Finite.mem_toFinset] at hz
    have := hz.2.1
    unfold wa; positivity
  calc ∑ ρ ∈ F, um ρ * psiT T ρ.1
      = ∑ ρ ∈ F.filter (fun ρ : UZ => ρ.1.im ≤ T), wa 1 ρ.1 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ => hterm ρ
    _ = ∑ z ∈ (F.filter fun ρ : UZ => ρ.1.im ≤ T).map (Function.Embedding.subtype _), wa 1 z := by
        rw [Finset.sum_map]; rfl
    _ ≤ W (wa 1) 0 T := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z h _ => hnn z h)

/-- `∑_{|γ| ≤ T} m_ρ/|γ| ≤ 2 W(m/γ; 0, T]`. -/
theorem tsum_lowTerm_le {T : ℝ} (hT0 : 0 ≤ T) :
    ∑' ρ : C, PsiHeightSplit.lowTerm T ρ ≤ 2 * W (wa 1) 0 T := by
  have he : ∀ ρ : C, PsiHeightSplit.lowTerm T ρ = (zeroMult (ρ : ℂ) : ℝ) * psiT T ρ := fun ρ => by
    unfold PsiHeightSplit.lowTerm psiT
    split_ifs <;> simp [div_eq_mul_inv]
  have hs : Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * psiT T ρ :=
    (PsiHeightSplit.summable_lowTerm hT0).congr he
  rw [tsum_congr he]
  calc ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * psiT T ρ
      ≤ 2 * ∑' ρ : UZ, um ρ * psiT T ρ.1 :=
        tsum_carrier_le_two_upper (psiT T) (psiT_nonneg T) (psiT_conj T) hs
    _ ≤ 2 * W (wa 1) 0 T := by linarith [tsum_upper_low_le T]

/-- **The low sum from a count table**: `∑_{|γ| ≤ t_n} m_ρ/|γ| ≤ 2 ∑_{i<n} c_i/t_i`. -/
theorem tsum_lowTerm_le_table {t : ℕ → ℝ} {c : ℕ → ℕ} {n : ℕ} (hpos : ∀ i ≤ n, 0 < t i)
    (hmono : ∀ i < n, t i ≤ t (i + 1)) (h : CountTable t c n) :
    ∑' ρ : C, PsiHeightSplit.lowTerm (t n) ρ ≤ 2 * ∑ i ∈ Finset.range n, (c i : ℝ) / t i := by
  have := tsum_lowTerm_le (hpos n le_rfl).le
  have := W1_le hpos hmono h
  linarith

end upper

end LeanClassics.PsiLowSum
