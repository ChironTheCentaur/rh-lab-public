/-
**The tail of the Weil zero sum above height `T`** (explicit-PNT E3b S3b).

`PsiHeightSplit.zero_sum_split` splits the zero sum at height `T`; the part above `T` is weighted by
`highTerm T ρ = m_ρ/|γ|²` for `|γ| > T`. Here, for `T ≥ 12`:

    ∑_ρ highTerm T ρ ≤ 2 · tailB T,
    tailB T = (ell1 T + log 2)/(π T) + ((4/3)(220 log T + 110 log 2 + 2) + (880/9) log 2)/T²,

with `ell1 T = log(T/2π) + 2 log 2 − 1`. Proof: dyadic windows `(T 2^j, T 2^{j+1}]` counted by the explicit
Riemann–von Mangoldt formula `RvMExplicit.Ncount_sub_F` (the PsiSharpConst pattern, started at `T` instead of 12);
the main term `T 2^j ell1(T 2^j)/(2π)` divided by `(T 2^j)²` is a series in `j/2^j`, the count error a series in
`j/4^j`. The factor 2 is conjugation (`InghamLayers.tsum_carrier_le_two_upper`). No hypothesis on the zeros.
-/
import LeanClassics.PsiHeightSplit
import LeanClassics.PsiSharpConst
import LeanClassics.InghamLayers

open Complex Set
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate

noncomputable section

namespace LeanClassics.PsiHighTail

open LeanClassics.RvM

/-! ### Dyadic windows from `T` -/

/-- `U_j = T · 2^j`. -/
def Uj (T : ℝ) (j : ℕ) : ℝ := T * 2 ^ j

lemma Uj_zero (T : ℝ) : Uj T 0 = T := by simp [Uj]

lemma Uj_succ (T : ℝ) (j : ℕ) : Uj T (j + 1) = 2 * Uj T j := by unfold Uj; ring

lemma le_Uj {T : ℝ} (hT : 0 ≤ T) (j : ℕ) : T ≤ Uj T j := by
  unfold Uj
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

lemma Uj_pos {T : ℝ} (hT : 0 < T) (j : ℕ) : 0 < Uj T j := by unfold Uj; positivity

lemma log_Uj {T : ℝ} (hT : 0 < T) (j : ℕ) :
    Real.log (Uj T j) = Real.log T + Real.log 2 * j := by
  unfold Uj; rw [Real.log_mul hT.ne' (by positivity), Real.log_pow]; ring

lemma ell1_Uj {T : ℝ} (hT : 0 < T) (j : ℕ) : ell1 (Uj T j) = ell1 T + Real.log 2 * j := by
  have hU := Uj_pos hT j
  unfold ell1 l
  rw [Real.log_div hU.ne' (by positivity), Real.log_div hT.ne' (by positivity), log_Uj hT]
  ring

/-- The explicit count on the window `(U_j, U_{j+1}]`. -/
lemma count_window_T {T : ℝ} (hT : 4 ≤ T) (j : ℕ) :
    (Zeta23.Ncount (Uj T j) (Uj T (j + 1)) : ℝ) ≤ Uj T j * ell1 (Uj T j) / (2 * Real.pi)
      + (220 * Real.log (Uj T j) + 110 * Real.log 2 + 2) := by
  have hU0 : 0 < Uj T j := Uj_pos (by linarith) j
  have hU4 : 4 ≤ Uj T j := le_trans hT (le_Uj (by linarith) j)
  have h := LeanClassics.RvMExplicit.Ncount_sub_F (t₁ := Uj T j) (t₂ := 2 * Uj T j) hU4
    (by linarith)
  rw [F_two_mul_sub hU0] at h
  rw [Uj_succ]
  have hl : Real.log (2 * Uj T j) = Real.log 2 + Real.log (Uj T j) :=
    Real.log_mul (by norm_num) hU0.ne'
  rw [hl] at h
  have := (abs_le.mp h).2
  linarith

/-- One window of `∑ m_ρ/γ²`: a term of a `j r^j` series with `r = 1/2` plus one with `r = 1/4`. -/
lemma W2_window {T : ℝ} (hT : 4 ≤ T) (j : ℕ) :
    W w2 (Uj T j) (Uj T (j + 1)) ≤
      (ell1 T / (2 * Real.pi * T) + Real.log 2 / (2 * Real.pi * T) * j) * (1 / 2 : ℝ) ^ j
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T ^ 2 + 220 * Real.log 2 / T ^ 2 * j)
          * (1 / 4 : ℝ) ^ j := by
  have hT0 : 0 < T := by linarith
  have hU0 : 0 < Uj T j := Uj_pos hT0 j
  have hle : W w2 (Uj T j) (Uj T (j + 1))
      ≤ (Zeta23.Ncount (Uj T j) (Uj T (j + 1)) : ℝ) / (Uj T j) ^ 2 := by
    rw [Ncount_eq_sum, Finset.sum_div, W]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    unfold w2
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact pow_le_pow_left₀ hU0.le hρ.2.1.le 2
  have hN := count_window_T hT j
  rw [ell1_Uj hT0, log_Uj hT0] at hN
  refine hle.trans ?_
  calc (Zeta23.Ncount (Uj T j) (Uj T (j + 1)) : ℝ) / (Uj T j) ^ 2
      ≤ (Uj T j * (ell1 T + Real.log 2 * j) / (2 * Real.pi)
          + (220 * (Real.log T + Real.log 2 * j) + 110 * Real.log 2 + 2)) / (Uj T j) ^ 2 :=
        div_le_div_of_nonneg_right hN (by positivity)
    _ = _ := by
        unfold Uj
        rw [div_pow, div_pow, one_pow, show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp
        ring

/-! ### The geometric sums -/

lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, (A + B * j) * r ^ j ≤ A * (1 - r)⁻¹ + B * (r / (1 - r) ^ 2) := by
  have hnr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h1 : Summable fun j : ℕ => r ^ j := summable_geometric_of_lt_one hr0 hr1
  have h2 : Summable fun j : ℕ => (j : ℝ) * r ^ j := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnr
  have hfun : (fun j : ℕ => (A + B * j) * r ^ j) = fun j : ℕ => A * r ^ j + B * ((j : ℝ) * r ^ j) :=
    funext fun j => by ring
  have hs : Summable fun j : ℕ => (A + B * j) * r ^ j := by
    rw [hfun]; exact (h1.mul_left A).add (h2.mul_left B)
  have e : ∑' j : ℕ, (A + B * j) * r ^ j = A * (1 - r)⁻¹ + B * (r / (1 - r) ^ 2) := by
    rw [hfun, (h1.mul_left A).tsum_add (h2.mul_left B), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hr0 hr1, tsum_coe_mul_geometric_of_norm_lt_one hnr]
  rw [← e]
  exact hs.sum_le_tsum _ (fun j _ => by positivity)

/-- The tail bound for the zeros with `γ > 0` (without the conjugation factor 2). -/
def tailB (T : ℝ) : ℝ :=
  (ell1 T + Real.log 2) / (Real.pi * T)
    + (4 / 3 * (220 * Real.log T + 110 * Real.log 2 + 2) + 880 / 9 * Real.log 2) / T ^ 2

lemma ell1_nonneg {T : ℝ} (hT : 12 ≤ T) : 0 ≤ ell1 T := by
  unfold ell1 l
  have h6 : Real.log 1 ≤ Real.log (T / (2 * Real.pi)) :=
    Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])
  rw [Real.log_one] at h6
  have := PsiSharpConst.log_two_gt
  linarith

lemma W2_le {T : ℝ} (hT : 12 ≤ T) (n : ℕ) : W w2 T (Uj T n) ≤ tailB T := by
  have hT0 : 0 < T := by linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell := ell1_nonneg hT
  have hsum : W w2 T (Uj T n) ≤ ∑ j ∈ Finset.range n,
      ((ell1 T / (2 * Real.pi * T) + Real.log 2 / (2 * Real.pi * T) * j) * (1 / 2 : ℝ) ^ j
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T ^ 2 + 220 * Real.log 2 / T ^ 2 * j)
          * (1 / 4 : ℝ) ^ j) := by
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
      rw [W_add w2 (b := Uj T n) (le_Uj hT0.le n) (by rw [Uj_succ]; linarith [Uj_pos hT0 n]),
        Finset.sum_range_succ]
      have := W2_window (by linarith : (4 : ℝ) ≤ T) n
      linarith
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib]
  have g1 := sum_geom_le (r := 1 / 2) (by norm_num) (by norm_num)
    (A := ell1 T / (2 * Real.pi * T)) (B := Real.log 2 / (2 * Real.pi * T))
    (by positivity) (by positivity) n
  have g2 := sum_geom_le (r := 1 / 4) (by norm_num) (by norm_num)
    (A := (220 * Real.log T + 110 * Real.log 2 + 2) / T ^ 2) (B := 220 * Real.log 2 / T ^ 2)
    (by positivity) (by positivity) n
  have e : tailB T = ell1 T / (2 * Real.pi * T) * (1 - 1 / 2)⁻¹
        + Real.log 2 / (2 * Real.pi * T) * ((1 / 2) / (1 - 1 / 2) ^ 2)
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T ^ 2 * (1 - 1 / 4)⁻¹
        + 220 * Real.log 2 / T ^ 2 * ((1 / 4) / (1 - 1 / 4) ^ 2)) := by
    unfold tailB
    field_simp
    ring
  rw [e]
  exact add_le_add g1 g2

/-! ### The upper zeros, then the carrier -/

section upper

open LeanClassics.InghamLayers

/-- The weight above height `T`: `1/|γ|²` for `|γ| > T`, else 0. -/
def phiT (T : ℝ) (z : ℂ) : ℝ := if |z.im| ≤ T then 0 else 1 / |z.im| ^ 2

lemma phiT_nonneg (T : ℝ) (z : ℂ) : 0 ≤ phiT T z := by
  unfold phiT; split_ifs <;> positivity

lemma phiT_conj (T : ℝ) (z : ℂ) : phiT T (conj z) = phiT T z := by
  unfold phiT; rw [Complex.conj_im, abs_neg]

lemma tsum_upper_tail_le {T : ℝ} (hT : 12 ≤ T) :
    ∑' ρ : UZ, um ρ * phiT T ρ.1 ≤ tailB T := by
  have hT0 : 0 < T := by linarith
  have hB0 : 0 ≤ tailB T := by
    have := (W2_le hT 0)
    refine le_trans ?_ this
    unfold W
    exact Finset.sum_nonneg fun ρ hρ => by unfold w2; positivity
  refine tsum_le_of_sum_le' hB0 (fun F => ?_)
  set Msum := ∑ ρ ∈ F, ρ.1.im with hMsum
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Msum / T) (by norm_num : (1 : ℝ) < 2)
  have himn : ∀ ρ ∈ F, ρ.1.im ≤ Uj T n := fun ρ hρ => by
    have h1 : ρ.1.im ≤ Msum :=
      Finset.single_le_sum (f := fun ρ : UZ => ρ.1.im) (fun ρ _ => ρ.2.2.2.2.le) hρ
    have h2 : Msum < 2 ^ n * T := by rwa [div_lt_iff₀ hT0] at hn
    unfold Uj; linarith
  -- each term is `w2` on the zeros above `T`, and 0 below
  have hterm : ∀ ρ : UZ, um ρ * phiT T ρ.1 = if T < ρ.1.im then w2 ρ.1 else 0 := fun ρ => by
    have hpos := ρ.2.2.2.2
    unfold phiT w2 um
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
  have hnn : ∀ z ∈ (zerosIn_finite T (Uj T n)).toFinset, 0 ≤ w2 z := fun z _ => by
    unfold w2; positivity
  calc ∑ ρ ∈ F, um ρ * phiT T ρ.1
      = ∑ ρ ∈ F.filter (fun ρ : UZ => T < ρ.1.im), w2 ρ.1 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ => hterm ρ
    _ = ∑ z ∈ (F.filter fun ρ : UZ => T < ρ.1.im).map (Function.Embedding.subtype _), w2 z := by
        rw [Finset.sum_map]; rfl
    _ ≤ W w2 T (Uj T n) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z h _ => hnn z h)
    _ ≤ tailB T := W2_le hT n

local notation "C" => zetaZeroConfig.carrier

/-- **The tail above height `T`**: `∑_{|γ| > T} m_ρ/γ² ≤ 2 · tailB T` for `T ≥ 12`. Unconditional. -/
theorem tsum_highTerm_le {T : ℝ} (hT : 12 ≤ T) :
    ∑' ρ : C, PsiHeightSplit.highTerm T ρ ≤ 2 * tailB T := by
  have he : ∀ ρ : C, PsiHeightSplit.highTerm T ρ = (zeroMult (ρ : ℂ) : ℝ) * phiT T ρ := fun ρ => by
    unfold PsiHeightSplit.highTerm phiT
    split_ifs <;> simp [div_eq_mul_inv]
  have hs : Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * phiT T ρ :=
    (PsiHeightSplit.summable_highTerm T).congr he
  rw [tsum_congr he]
  calc ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * phiT T ρ
      ≤ 2 * ∑' ρ : UZ, um ρ * phiT T ρ.1 :=
        tsum_carrier_le_two_upper (phiT T) (phiT_nonneg T) (phiT_conj T) hs
    _ ≤ 2 * tailB T := by linarith [tsum_upper_tail_le hT]

end upper

end LeanClassics.PsiHighTail
