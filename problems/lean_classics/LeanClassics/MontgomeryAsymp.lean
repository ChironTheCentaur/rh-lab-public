import LeanClassics.MontgomeryMean

/-!
# Pair correlation, rung 4: the asymptotic mean square of the zero sum

Under RH, for `g ∈ C²` supported in `[−a, a]` (`a ≥ 0`), with `Z(t) = ∑_ρ m_ρ e^{i(γ_ρ − t)L} ĝ(γ_ρ − t)`
(`MontgomeryMean.Zr`):

* `zero_sum_mean_sq_rate`: there is `C = C(g, a)` such that for every `L ≥ a + 1` and `T > 0`,
    `|(1/(T L)) ∫_0^T |Z(t)|² dt − ∫ ‖g‖²| ≤ C (1/√L + L² e^L / T)`.
* `tendsto_zero_sum_mean_sq`: hence `∫_0^T |Z|² = T L ∫ ‖g‖² (1 + o(1))` along any filter on which `L → ∞`
  and `L² e^L / T → 0` (and eventually `T > 0`).
* `tendsto_zero_sum_mean_sq_alpha`: in particular, for fixed `0 < α < 1` and `L = α log T`,
    `(1/(α T log T)) ∫_0^T |Z(t)|² dt → ∫ ‖g‖²`  as `T → ∞`,
  which is Montgomery's `F(α) = α` for `0 < α < 1`, tested against these kernels (whose transforms are
  smooth bumps in the `α`-variable around `L/log T`; the `T^{−2α} log T` spike at `α = 0` is invisible to them).

Proof of the rate: `MontgomeryMean.zero_sum_mean_sq` with `ε = 1/√L`; its diagonal error is
`O(e^{−L/2} L²)` by `MontgomeryPrime.Ng_WL_le`, and `L³ e^{−L/2} ≤ 48`.

This formalizes a classical result (Montgomery 1973, "The pair correlation of zeros of the zeta function",
smoothed form); nothing here is new mathematics.
-/

open Complex Filter Topology MeasureTheory Set

noncomputable section

namespace LeanClassics.MontgomeryAsymp

open Zeta23 LeanClassics.MontgomeryEF LeanClassics.MontgomeryPrime LeanClassics.MontgomeryMean

/-- `L³ e^{−L/2} ≤ 48` for `L ≥ 0` (from `(L/2)³/3! ≤ e^{L/2}`). -/
lemma pow_three_mul_exp_neg_le {L : ℝ} (hL : 0 ≤ L) : L ^ 3 * Real.exp (-(L / 2)) ≤ 48 := by
  have h := Real.pow_div_factorial_le_exp (x := L / 2) (by positivity) 3
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- The diagonal error of `MontgomeryPrime.diag_rh`, times `L`, is bounded uniformly in `L ≥ max 1 a`. -/
lemma diag_error_le {g : ℝ → ℂ} {a L M K : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hK : 0 ≤ K) (hL1 : 1 ≤ L) :
    L * (Ng (WL (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
        + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))))
      ≤ 48 * ((Ng (Aw fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) + Ng (Bw fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)))
              * (K + 2 * Real.exp a) + 2 * M ^ 2 * Real.exp (3 * a / 2) * (1 + a) ^ 2) := by
  set φ : ℝ → ℂ := fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ) with hφdef
  have hφe : φ = fun v => g v * (starRingEnd ℂ) (g v) := by
    funext v; rw [hφdef, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hφ : ContDiff ℝ 2 φ := by
    rw [hφe]; exact hg.mul (Complex.conjCLE.contDiff.comp hg)
  have hφs : ∀ v, φ v ≠ 0 → |v| ≤ a := by
    intro v hv; refine hsupp v fun h => hv ?_; simp [hφdef, h]
  have hL0 : 0 ≤ L := by linarith
  have hW := Ng_WL_le hφ hφs hL0
  set A := Ng (Aw φ)
  set B := Ng (Bw φ)
  have hA : 0 ≤ A := Ng_nonneg _
  have hB : 0 ≤ B := Ng_nonneg _
  have hW0 : 0 ≤ Ng (WL φ L) := Ng_nonneg _
  set e := Real.exp (-(L / 2))
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE := pow_three_mul_exp_neg_le hL0
  have hea : 0 < Real.exp a := Real.exp_pos a
  -- the first term
  have hK2 : K + 2 * Real.exp a * e ≤ K + 2 * Real.exp a := by nlinarith
  have hAB : A + L * B ≤ (A + B) * L ^ 2 := by
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have hLL : L ≤ L ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hL2 hA
    have := mul_le_mul_of_nonneg_left hLL hB
    nlinarith
  have h1 : L * (Ng (WL φ L) * (K + 2 * Real.exp a * e)) ≤ 48 * ((A + B) * (K + 2 * Real.exp a)) := by
    have hk0 : 0 ≤ K + 2 * Real.exp a * e := by positivity
    have s1 : Ng (WL φ L) * (K + 2 * Real.exp a * e) ≤ e * (A + L * B) * (K + 2 * Real.exp a) :=
      mul_le_mul hW hK2 hk0 (by positivity)
    have s2 : L * (e * (A + L * B)) ≤ (L ^ 3 * e) * (A + B) := by
      have := mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ L * e)
      nlinarith
    have s3 : (L ^ 3 * e) * (A + B) ≤ 48 * (A + B) := mul_le_mul_of_nonneg_right hE (by positivity)
    have hK' : 0 ≤ K + 2 * Real.exp a := by positivity
    calc L * (Ng (WL φ L) * (K + 2 * Real.exp a * e))
        ≤ L * (e * (A + L * B) * (K + 2 * Real.exp a)) := mul_le_mul_of_nonneg_left s1 hL0
      _ = (L * (e * (A + L * B))) * (K + 2 * Real.exp a) := by ring
      _ ≤ (48 * (A + B)) * (K + 2 * Real.exp a) := mul_le_mul_of_nonneg_right (s2.trans s3) hK'
      _ = 48 * ((A + B) * (K + 2 * Real.exp a)) := by ring
  -- the second term
  have hexp : Real.exp (-(L - a)) * Real.exp ((L + a) / 2) = Real.exp (3 * a / 2) * e := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have e2 : M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a)))
      = 2 * M ^ 2 * Real.exp (3 * a / 2) * e * (L + a) ^ 2 := by
    linear_combination (2 * M ^ 2 * (L + a) ^ 2) * hexp
  have hLa : (L + a) ^ 2 ≤ (1 + a) ^ 2 * L ^ 2 := by
    have : L + a ≤ (1 + a) * L := by nlinarith
    have h0 : 0 ≤ L + a := by linarith
    calc (L + a) ^ 2 ≤ ((1 + a) * L) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = (1 + a) ^ 2 * L ^ 2 := by ring
  have h2 : L * (2 * M ^ 2 * Real.exp (3 * a / 2) * e * (L + a) ^ 2)
      ≤ 48 * (2 * M ^ 2 * Real.exp (3 * a / 2) * (1 + a) ^ 2) := by
    have hc : 0 ≤ 2 * M ^ 2 * Real.exp (3 * a / 2) := by positivity
    have s1 : L * (L + a) ^ 2 * e ≤ (1 + a) ^ 2 * (L ^ 3 * e) := by
      have := mul_le_mul_of_nonneg_left hLa (by positivity : 0 ≤ L * e)
      nlinarith
    have s2 : (1 + a) ^ 2 * (L ^ 3 * e) ≤ (1 + a) ^ 2 * 48 :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    calc L * (2 * M ^ 2 * Real.exp (3 * a / 2) * e * (L + a) ^ 2)
        = (2 * M ^ 2 * Real.exp (3 * a / 2)) * (L * (L + a) ^ 2 * e) := by ring
      _ ≤ (2 * M ^ 2 * Real.exp (3 * a / 2)) * ((1 + a) ^ 2 * 48) :=
          mul_le_mul_of_nonneg_left (s1.trans s2) hc
      _ = 48 * (2 * M ^ 2 * Real.exp (3 * a / 2) * (1 + a) ^ 2) := by ring
  rw [e2, mul_add]
  linarith

/-- **Montgomery's mean square with a rate, under RH.** For `g ∈ C²` supported in `[−a, a]` there is
`C = C(g, a)` with
  `|(1/(T L)) ∫_0^T |Z(t)|² dt − ∫ ‖g‖²| ≤ C (1/√L + L² e^L / T)`   for all `L ≥ a + 1`, `T > 0`. -/
theorem zero_sum_mean_sq_rate (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g)
    (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L T : ℝ}, a + 1 ≤ L → 0 < T →
      |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * L) - ∫ v : ℝ, ‖g v‖ ^ 2|
        ≤ C * (1 / Real.sqrt L + L ^ 2 * Real.exp L / T) := by
  obtain ⟨K, hK0, hK⟩ := zero_sum_mean_sq hRH
  have hgc : HasCompactSupport g := Zeta23.hasCompactSupport_of_support_subset_abs hsupp
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
  set I2 := ∫ v : ℝ, ‖g v‖ ^ 2
  set I1 := ∫ v : ℝ, v * ‖g v‖ ^ 2
  set N := Ng g
  set φ : ℝ → ℂ := fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)
  set c1 := (Ng (Aw φ) + Ng (Bw φ)) * (K + 2 * Real.exp a) + 2 * M ^ 2 * Real.exp (3 * a / 2) * (1 + a) ^ 2
  have hI2 : 0 ≤ I2 := integral_nonneg fun v => by positivity
  have hc1 : 0 ≤ c1 := by
    have := Ng_nonneg (Aw φ); have := Ng_nonneg (Bw φ); positivity
  set C1 := 2 * |I1| + 96 * c1 + I2 + 4 * N ^ 2 * KG ^ 2
  set C2 := 104 * M ^ 2 * (1 + a) ^ 2 * Real.exp a + 128 * N ^ 2 * Real.exp (2 * a)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro L T hL hT
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have haL : a < L := by linarith
  set s := Real.sqrt L with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hL1
  have hs0 : 0 < s := by linarith
  have hss : s * s = L := Real.mul_self_sqrt hL0.le
  have hsL : s ≤ L := by nlinarith
  have hε : (0 : ℝ) < 1 / s := by positivity
  have hmain := hK hg ha hsupp hM haL hT.le hε
  set X := ∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2
  set Dd := Ng (WL φ L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
    + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a)))
  set Er := 52 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a)
  have hDd : L * Dd ≤ 48 * c1 := diag_error_le (M := M) hg ha hsupp hK0 hL1
  have hDd0 : 0 ≤ Dd := by
    have := Ng_nonneg (WL φ L)
    have : 0 ≤ L + a := by linarith
    positivity
  have hEL : 0 < Real.exp L := Real.exp_pos L
  set Q := L ^ 3 * Real.exp L
  -- the pieces, each against `T s` or `Q`
  have p1 : (1 + 1 / s) * (T * Dd) ≤ 96 * c1 * (T * s) := by
    have hD1 : Dd ≤ 48 * c1 := by
      have : Dd ≤ L * Dd := le_mul_of_one_le_left hDd0 hL1
      linarith
    have h2 : 1 + 1 / s ≤ 2 := by
      have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs1
      linarith
    have hTD : 0 ≤ T * Dd := by positivity
    have hTs : T ≤ T * s := le_mul_of_one_le_right hT.le hs1
    calc (1 + 1 / s) * (T * Dd) ≤ 2 * (T * Dd) := mul_le_mul_of_nonneg_right h2 hTD
      _ ≤ 2 * (T * (48 * c1)) := by gcongr
      _ = 96 * c1 * T := by ring
      _ ≤ 96 * c1 * (T * s) := mul_le_mul_of_nonneg_left hTs (by positivity)
  have p2 : (1 + 1 / s) * Er ≤ 104 * M ^ 2 * (1 + a) ^ 2 * Real.exp a * Q := by
    have h2 : 1 + 1 / s ≤ 2 := by
      have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs1
      linarith
    have hLa : (L + a) ^ 2 ≤ (1 + a) ^ 2 * L ^ 3 := by
      have : L + a ≤ (1 + a) * L := by nlinarith
      have h0 : 0 ≤ L + a := by linarith
      have h3 : L ^ 2 ≤ L ^ 3 := by nlinarith
      calc (L + a) ^ 2 ≤ ((1 + a) * L) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = (1 + a) ^ 2 * L ^ 2 := by ring
        _ ≤ (1 + a) ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hEr : Er ≤ 52 * M ^ 2 * (1 + a) ^ 2 * Real.exp a * Q := by
      have h0 : 0 ≤ 52 * M ^ 2 * (Real.exp L * Real.exp a) := by positivity
      calc Er = 52 * M ^ 2 * (Real.exp L * Real.exp a) * (L + a) ^ 2 := by
            simp only [Er]; rw [Real.exp_add]; ring
        _ ≤ 52 * M ^ 2 * (Real.exp L * Real.exp a) * ((1 + a) ^ 2 * L ^ 3) :=
            mul_le_mul_of_nonneg_left hLa h0
        _ = 52 * M ^ 2 * (1 + a) ^ 2 * Real.exp a * Q := by simp only [Q]; ring
    have hEr0 : 0 ≤ Er := by positivity
    calc (1 + 1 / s) * Er ≤ 2 * Er := mul_le_mul_of_nonneg_right h2 hEr0
      _ ≤ 2 * (52 * M ^ 2 * (1 + a) ^ 2 * Real.exp a * Q) := by gcongr
      _ = 104 * M ^ 2 * (1 + a) ^ 2 * Real.exp a * Q := by ring
  have hTs : 0 ≤ T * s := by positivity
  have hs_le : 1 / s ≤ s := by
    have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs1
    linarith
  have hMn : 1 / s * T * (L * I2 + I1) ≤ (I2 + |I1|) * (T * s) := by
    have e1 : 1 / s * T * (L * I2) = I2 * (T * s) := by
      rw [← hss]; field_simp
    have h0 : 0 ≤ T * |I1| := by positivity
    have h3 : 1 / s * (T * |I1|) ≤ s * (T * |I1|) := mul_le_mul_of_nonneg_right hs_le h0
    have h4 : 1 / s * T * I1 ≤ 1 / s * T * |I1| :=
      mul_le_mul_of_nonneg_left (le_abs_self I1) (by positivity)
    have e3 : 1 / s * T * (L * I2 + I1) = 1 / s * T * (L * I2) + 1 / s * T * I1 := by ring
    have e4 : 1 / s * T * |I1| = 1 / s * (T * |I1|) := by ring
    have e5 : (I2 + |I1|) * (T * s) = I2 * (T * s) + s * (T * |I1|) := by ring
    linarith
  have p4 : (1 + 1 / (1 / s)) * (2 * N ^ 2 * KG ^ 2 * T + 64 * N ^ 2 * Real.exp (2 * a) * Real.exp L)
      ≤ 4 * N ^ 2 * KG ^ 2 * (T * s) + 128 * N ^ 2 * Real.exp (2 * a) * Q := by
    rw [one_div_one_div]
    have h2 : 1 + s ≤ 2 * s := by linarith
    have hQ : s * Real.exp L ≤ Q := by
      have : s ≤ L ^ 3 := by
        have h1 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
        have : L ≤ L ^ 3 := by
          have := mul_le_mul_of_nonneg_left h1 hL0.le
          calc L = L * 1 := (mul_one L).symm
            _ ≤ L * L ^ 2 := this
            _ = L ^ 3 := by ring
        linarith
      exact mul_le_mul_of_nonneg_right this hEL.le
    have h0 : 0 ≤ 2 * N ^ 2 * KG ^ 2 * T + 64 * N ^ 2 * Real.exp (2 * a) * Real.exp L := by positivity
    have h6 := mul_le_mul_of_nonneg_right h2 h0
    have h5 : 0 ≤ 128 * (N ^ 2 * Real.exp (2 * a)) := by positivity
    have h7 := mul_le_mul_of_nonneg_left hQ h5
    have e : 2 * s * (2 * N ^ 2 * KG ^ 2 * T + 64 * N ^ 2 * Real.exp (2 * a) * Real.exp L)
        = 4 * N ^ 2 * KG ^ 2 * (T * s) + 128 * (N ^ 2 * Real.exp (2 * a)) * (s * Real.exp L) := by ring
    have e' : 128 * (N ^ 2 * Real.exp (2 * a)) * Q = 128 * N ^ 2 * Real.exp (2 * a) * Q := by ring
    linarith
  -- assemble
  have hX : |X - T * L * I2| ≤ C1 * (T * s) + C2 * Q := by
    have h1 : |X - T * L * I2| ≤ |X - T * (L * I2 + I1)| + |I1| * (T * s) := by
      have e : X - T * L * I2 = (X - T * (L * I2 + I1)) + T * I1 := by ring
      rw [e]
      have h3 := abs_add_le (X - T * (L * I2 + I1)) (T * I1)
      have h4 : |T * I1| = T * |I1| := by rw [abs_mul, abs_of_pos hT]
      have : T ≤ T * s := le_mul_of_one_le_right hT.le hs1
      have := mul_le_mul_of_nonneg_right this (abs_nonneg I1)
      have e5 : T * s * |I1| = |I1| * (T * s) := by ring
      linarith
    have hmain' : |X - T * (L * I2 + I1)|
        ≤ (1 + 1 / s) * (T * Dd + Er) + 1 / s * T * (L * I2 + I1)
          + (1 + 1 / (1 / s)) * (2 * N ^ 2 * KG ^ 2 * T + 64 * N ^ 2 * Real.exp (2 * a) * Real.exp L) := hmain
    have e : (1 + 1 / s) * (T * Dd + Er) = (1 + 1 / s) * (T * Dd) + (1 + 1 / s) * Er := by ring
    have eC : C1 * (T * s) + C2 * Q = 2 * |I1| * (T * s) + 96 * c1 * (T * s) + I2 * (T * s)
        + 4 * N ^ 2 * KG ^ 2 * (T * s) + 104 * M ^ 2 * (1 + a) ^ 2 * Real.exp a * Q
        + 128 * N ^ 2 * Real.exp (2 * a) * Q := by simp only [C1, C2]; ring
    have e2 : (I2 + |I1|) * (T * s) = I2 * (T * s) + |I1| * (T * s) := by ring
    linarith
  -- divide by `T L`
  have hTL : 0 < T * L := by positivity
  have e : X / (T * L) - I2 = (X - T * L * I2) / (T * L) := by field_simp
  rw [e, abs_div, abs_of_pos hTL, div_le_iff₀ hTL]
  have e2 : (C1 + C2) * (1 / s + L ^ 2 * Real.exp L / T) * (T * L)
      = (C1 + C2) * (T * s) + (C1 + C2) * Q := by
    simp only [Q]
    field_simp
    rw [← hss]; ring
  rw [e2]
  have h1 := mul_nonneg hC2 hTs
  have h2 := mul_nonneg hC1 (by positivity : 0 ≤ Q)
  have e3 : (C1 + C2) * (T * s) + (C1 + C2) * Q = C1 * (T * s) + C2 * Q + (C2 * (T * s) + C1 * Q) := by ring
  linarith

/-- **`∫_0^T |Z|² ~ T L ∫ ‖g‖²` under RH**, along any filter on which `L → ∞`, `L² e^L / T → 0` and
eventually `T > 0`. -/
theorem tendsto_zero_sum_mean_sq (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g)
    (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) {ι : Type*} {l : Filter ι} {Lf Tf : ι → ℝ}
    (hL : Tendsto Lf l atTop) (hLT : Tendsto (fun i => Lf i ^ 2 * Real.exp (Lf i) / Tf i) l (𝓝 0))
    (hT : ∀ᶠ i in l, 0 < Tf i) :
    Tendsto (fun i => (∫ t in (0 : ℝ)..Tf i, ‖Zr g (Lf i) t‖ ^ 2) / (Tf i * Lf i)) l
      (𝓝 (∫ v : ℝ, ‖g v‖ ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := zero_sum_mean_sq_rate hRH hg ha hsupp
  have hsq : Tendsto (fun i => 1 / Real.sqrt (Lf i)) l (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hL)
    simpa only [one_div, Function.comp_def] using this
  have hb : Tendsto (fun i => C * (1 / Real.sqrt (Lf i) + Lf i ^ 2 * Real.exp (Lf i) / Tf i)) l (𝓝 0) := by
    simpa using (hsq.add hLT).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hb
  filter_upwards [hT, hL.eventually_ge_atTop (a + 1)] with i hTi hLi
  rw [Real.norm_eq_abs]
  exact hC hLi hTi

/-- `(α log T)² e^{α log T} / T → 0` for `0 < α < 1`. -/
lemma tendsto_alpha_aux {α : ℝ} (h1 : α < 1) :
    Tendsto (fun T : ℝ => (α * Real.log T) ^ 2 * Real.exp (α * Real.log T) / T) atTop (𝓝 0) := by
  -- `= α² (log T)² e^{(α−1) log T}`, and `x² e^{−βx} → 0` as `x = log T → ∞`
  set β := 1 - α
  have hβ : 0 < β := by simp only [β]; linarith
  have hx : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(β * x))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hβ)
    have h2 := h.const_mul (1 / β ^ 2)
    rw [mul_zero] at h2
    refine h2.congr' (Eventually.of_forall fun x => ?_)
    simp only [Function.comp, id]
    field_simp
  have hc := (hx.comp Real.tendsto_log_atTop).const_mul (α ^ 2)
  rw [mul_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp]
  have e : Real.exp (α * Real.log T) / T = Real.exp (-(β * Real.log T)) := by
    rw [div_eq_iff hT.ne', ← Real.exp_log hT, ← Real.exp_add, Real.exp_log hT]
    -- exp(-(β log T) + log T) = exp(α log T)
    congr 1; simp only [β]; ring
  rw [mul_div_assoc, e]; ring

/-- **Montgomery's `F(α) = α` for `0 < α < 1`, under RH, for these kernels:** with `L = α log T`,
`(1/(α T log T)) ∫_0^T |Z(t)|² dt → ∫ ‖g‖²` as `T → ∞`. -/
theorem tendsto_zero_sum_mean_sq_alpha (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g)
    (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖Zr g (α * Real.log T) t‖ ^ 2) / (T * (α * Real.log T))) atTop
      (𝓝 (∫ v : ℝ, ‖g v‖ ^ 2)) :=
  tendsto_zero_sum_mean_sq hRH hg ha hsupp (Real.tendsto_log_atTop.const_mul_atTop h0)
    (tendsto_alpha_aux h1) (eventually_gt_atTop 0)

end LeanClassics.MontgomeryAsymp
