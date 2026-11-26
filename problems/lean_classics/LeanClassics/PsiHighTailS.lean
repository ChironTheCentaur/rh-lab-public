/-
**The third-order tail of the Weil zero sum above height `T`** (θ sharpening S1c).

`PsiHeightSplitS.zero_sum_split_S` weights the zeros above `T` by `highTerm3 T ρ = m_ρ/|γ|³`. Here, for `T ≥ 12`:

    ∑_ρ highTerm3 T ρ ≤ 2 · tailB3 T,
    tailB3 T = ((2/3) ell1 T + (2/9) log 2)/(π T²) + ((8/7)(220 log T + 110 log 2 + 2) + (1760/49) log 2)/T³,

with `ell1 T = log(T/2π) + 2 log 2 − 1`. Proof: the dyadic windows of `PsiHighTail` (same explicit
Riemann–von Mangoldt count `count_window_T`), each divided by `(T 2^j)³`: a series in `j/4^j` plus one in `j/8^j`.
The factor 2 is conjugation. No hypothesis on the zeros.
-/
import LeanClassics.PsiHighTail
import LeanClassics.PsiHeightSplitS

open Complex Set
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate

noncomputable section

namespace LeanClassics.PsiHighTailS

open LeanClassics.RvM LeanClassics.PsiHighTail

/-- The weight `m_ρ/γ³`. -/
def w3 (ρ : ℂ) : ℝ := (zeroMult ρ : ℝ) / ρ.im ^ 3

/-- One window of `∑ m_ρ/γ³`: a term of a `j r^j` series with `r = 1/4` plus one with `r = 1/8`. -/
lemma W3_window {T : ℝ} (hT : 4 ≤ T) (j : ℕ) :
    W w3 (Uj T j) (Uj T (j + 1)) ≤
      (ell1 T / (2 * Real.pi * T ^ 2) + Real.log 2 / (2 * Real.pi * T ^ 2) * j) * (1 / 4 : ℝ) ^ j
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T ^ 3 + 220 * Real.log 2 / T ^ 3 * j)
          * (1 / 8 : ℝ) ^ j := by
  have hT0 : 0 < T := by linarith
  have hU0 : 0 < Uj T j := Uj_pos hT0 j
  have hle : W w3 (Uj T j) (Uj T (j + 1))
      ≤ (Zeta23.Ncount (Uj T j) (Uj T (j + 1)) : ℝ) / (Uj T j) ^ 3 := by
    rw [Ncount_eq_sum, Finset.sum_div, W]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    unfold w3
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact pow_le_pow_left₀ hU0.le hρ.2.1.le 3
  have hN := count_window_T hT j
  rw [ell1_Uj hT0, log_Uj hT0] at hN
  refine hle.trans ?_
  calc (Zeta23.Ncount (Uj T j) (Uj T (j + 1)) : ℝ) / (Uj T j) ^ 3
      ≤ (Uj T j * (ell1 T + Real.log 2 * j) / (2 * Real.pi)
          + (220 * (Real.log T + Real.log 2 * j) + 110 * Real.log 2 + 2)) / (Uj T j) ^ 3 :=
        div_le_div_of_nonneg_right hN (by positivity)
    _ = _ := by
        unfold Uj
        rw [div_pow, div_pow, one_pow,
          show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          show (8 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp
        ring

/-- The third-order tail bound for the zeros with `γ > 0` (without the conjugation factor 2). -/
def tailB3 (T : ℝ) : ℝ :=
  (2 / 3 * ell1 T + 2 / 9 * Real.log 2) / (Real.pi * T ^ 2)
    + (8 / 7 * (220 * Real.log T + 110 * Real.log 2 + 2) + 1760 / 49 * Real.log 2) / T ^ 3

lemma W3_le {T : ℝ} (hT : 12 ≤ T) (n : ℕ) : W w3 T (Uj T n) ≤ tailB3 T := by
  have hT0 : 0 < T := by linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell := ell1_nonneg hT
  have hsum : W w3 T (Uj T n) ≤ ∑ j ∈ Finset.range n,
      ((ell1 T / (2 * Real.pi * T ^ 2) + Real.log 2 / (2 * Real.pi * T ^ 2) * j) * (1 / 4 : ℝ) ^ j
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T ^ 3 + 220 * Real.log 2 / T ^ 3 * j)
          * (1 / 8 : ℝ) ^ j) := by
    induction n with
    | zero =>
      rw [Uj_zero, Finset.sum_range_zero]
      unfold W
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      exact absurd hρ.2.2 (not_le.mpr hρ.2.1)
    | succ n ih =>
      rw [W_add w3 (b := Uj T n) (le_Uj hT0.le n) (by rw [Uj_succ]; linarith [Uj_pos hT0 n]),
        Finset.sum_range_succ]
      have := W3_window (by linarith : (4 : ℝ) ≤ T) n
      linarith
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib]
  have g1 := sum_geom_le (r := 1 / 4) (by norm_num) (by norm_num)
    (A := ell1 T / (2 * Real.pi * T ^ 2)) (B := Real.log 2 / (2 * Real.pi * T ^ 2))
    (by positivity) (by positivity) n
  have g2 := sum_geom_le (r := 1 / 8) (by norm_num) (by norm_num)
    (A := (220 * Real.log T + 110 * Real.log 2 + 2) / T ^ 3) (B := 220 * Real.log 2 / T ^ 3)
    (by positivity) (by positivity) n
  have e : tailB3 T = ell1 T / (2 * Real.pi * T ^ 2) * (1 - 1 / 4)⁻¹
        + Real.log 2 / (2 * Real.pi * T ^ 2) * ((1 / 4) / (1 - 1 / 4) ^ 2)
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T ^ 3 * (1 - 1 / 8)⁻¹
        + 220 * Real.log 2 / T ^ 3 * ((1 / 8) / (1 - 1 / 8) ^ 2)) := by
    unfold tailB3
    field_simp
    ring
  rw [e]
  exact add_le_add g1 g2

section upper

open LeanClassics.InghamLayers

/-- The weight above height `T`: `1/|γ|³` for `|γ| > T`, else 0. -/
def phiT3 (T : ℝ) (z : ℂ) : ℝ := if |z.im| ≤ T then 0 else 1 / |z.im| ^ 3

lemma phiT3_nonneg (T : ℝ) (z : ℂ) : 0 ≤ phiT3 T z := by
  unfold phiT3; split_ifs <;> positivity

lemma phiT3_conj (T : ℝ) (z : ℂ) : phiT3 T (conj z) = phiT3 T z := by
  unfold phiT3; rw [Complex.conj_im, abs_neg]

lemma tsum_upper_tail3_le {T : ℝ} (hT : 12 ≤ T) :
    ∑' ρ : UZ, um ρ * phiT3 T ρ.1 ≤ tailB3 T := by
  have hT0 : 0 < T := by linarith
  have hB0 : 0 ≤ tailB3 T := by
    have := (W3_le hT 0)
    refine le_trans ?_ this
    unfold W
    exact Finset.sum_nonneg fun ρ hρ => by
      rw [Set.Finite.mem_toFinset] at hρ
      unfold w3
      have : 0 < ρ.im := by linarith [hρ.2.1]
      positivity
  refine tsum_le_of_sum_le' hB0 (fun F => ?_)
  set Msum := ∑ ρ ∈ F, ρ.1.im with hMsum
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Msum / T) (by norm_num : (1 : ℝ) < 2)
  have himn : ∀ ρ ∈ F, ρ.1.im ≤ Uj T n := fun ρ hρ => by
    have h1 : ρ.1.im ≤ Msum :=
      Finset.single_le_sum (f := fun ρ : UZ => ρ.1.im) (fun ρ _ => ρ.2.2.2.2.le) hρ
    have h2 : Msum < 2 ^ n * T := by rwa [div_lt_iff₀ hT0] at hn
    unfold Uj; linarith
  have hterm : ∀ ρ : UZ, um ρ * phiT3 T ρ.1 = if T < ρ.1.im then w3 ρ.1 else 0 := fun ρ => by
    have hpos := ρ.2.2.2.2
    unfold phiT3 w3 um
    rw [abs_of_pos hpos]
    by_cases h : T < ρ.1.im
    · simp only [not_le.mpr h, h, ite_true, ite_false]; unfold zeroMult; ring
    · simp only [not_lt.mp h, h, ite_true, ite_false, mul_zero]
  have hsub : (F.filter fun ρ : UZ => T < ρ.1.im).map (Function.Embedding.subtype _) ⊆
      (zerosIn_finite T (Uj T n)).toFinset := by
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [Finset.mem_filter] at hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨(mem_zerosIn_of_upper x (himn x hx.1)).1, hx.2, himn x hx.1⟩
  have hnn : ∀ z ∈ (zerosIn_finite T (Uj T n)).toFinset, 0 ≤ w3 z := fun z hz => by
    rw [Set.Finite.mem_toFinset] at hz
    unfold w3
    have : 0 < z.im := by linarith [hz.2.1]
    positivity
  calc ∑ ρ ∈ F, um ρ * phiT3 T ρ.1
      = ∑ ρ ∈ F.filter (fun ρ : UZ => T < ρ.1.im), w3 ρ.1 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ => hterm ρ
    _ = ∑ z ∈ (F.filter fun ρ : UZ => T < ρ.1.im).map (Function.Embedding.subtype _), w3 z := by
        rw [Finset.sum_map]; rfl
    _ ≤ W w3 T (Uj T n) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z h _ => hnn z h)
    _ ≤ tailB3 T := W3_le hT n

local notation "C" => zetaZeroConfig.carrier

/-- **The third-order tail above height `T`**: `∑_{|γ| > T} m_ρ/|γ|³ ≤ 2 · tailB3 T` for `T ≥ 12`.
Unconditional. -/
theorem tsum_highTerm3_le {T : ℝ} (hT : 12 ≤ T) :
    ∑' ρ : C, PsiHeightSplitS.highTerm3 T ρ ≤ 2 * tailB3 T := by
  have he : ∀ ρ : C, PsiHeightSplitS.highTerm3 T ρ = (zeroMult (ρ : ℂ) : ℝ) * phiT3 T ρ := fun ρ => by
    unfold PsiHeightSplitS.highTerm3 phiT3
    split_ifs <;> simp [div_eq_mul_inv]
  have hs : Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * phiT3 T ρ :=
    (PsiHeightSplitS.summable_highTerm3 T).congr he
  rw [tsum_congr he]
  calc ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * phiT3 T ρ
      ≤ 2 * ∑' ρ : UZ, um ρ * phiT3 T ρ.1 :=
        tsum_carrier_le_two_upper (phiT3 T) (phiT3_nonneg T) (phiT3_conj T) hs
    _ ≤ 2 * tailB3 T := by linarith [tsum_upper_tail3_le hT]

end upper

end LeanClassics.PsiHighTailS
