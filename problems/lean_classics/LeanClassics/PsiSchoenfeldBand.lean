/-
**A Schoenfeld-form ψ bound from the band: `|ψ(x) − x| ≤ x^{bLiu} log² x / 100` for `x ≥ e^{72}`**
(banded θ pipeline, rung B2 part 2).

`PsiExplicitBand.psi_explicit_band_liu` with the closed schedule (`ℓ = log x`, `β = 1 − bLiu`, `Y = e^{βℓ}`)

    η = ℓ² / (1000 Y),   n = ⌈2ℓ/11 − 13⌉₊,   m = 13,   R = 1,

so that `U = 12800 · 2^n ≥ (25/16) Y` and `V = U · 2^13 ≥ 12800 Y` (`(2/11) log 2 ≥ β`). With `P = x^{bLiu}`, each
piece of the error is a multiple of `P ℓ²`:

* `x (e^η − 1) ≤ 1.0011 · 10⁻³ · P ℓ²` (the smoothing);
* first order on `(12800, U]`: `≤ e^{bη}(1 + e^{−ℓ/2}) · 4 log 2/(121 π) · P ℓ² ≤ 0.00731 P ℓ²`, from
  `bandB1(12800, n) ≤ log 2 · ℓ²/(121 π)` (needs `ell1 12800 < 12 log 2`);
* second order above `U`: `≤ 0.00075 P ℓ²` (`tailB U ≤ 0.35 log U/U`, `log U/U` antitone);
* everything else (Γ term, low zeros, third order above `V`, `ℓ + η + e^{1/2}`): `≤ 10⁻⁵ P ℓ²`.

Sum `≤ 0.00917 P ℓ² ≤ P ℓ²/100`. Hypotheses: `LiuHalfPlane`, `RHUpTo 12800`, `CertLowTable`. The constant is the
float model's rounded up; its limit as `ℓ → ∞` is `≈ 0.0083` with
this schedule.
-/
import LeanClassics.PsiExplicitBand
import LeanClassics.ThetaBudgetS
import LeanCert.Tactic

open Real

noncomputable section

namespace LeanClassics.PsiSchoenfeldBand

set_option leancert.trust "kernel"

open LeanClassics.PsiExplicitS (I2f I3f gammaFc lowF)
open LeanClassics.PsiHighTail (Uj tailB)

/-! ### Numerical constants -/

lemma bLiu_bounds : (874957 / 1000000 : ℝ) ≤ QuasiRH.bLiu ∧ QuasiRH.bLiu ≤ 874958 / 1000000 := by
  unfold QuasiRH.bLiu; constructor <;> norm_num

lemma log_two_bounds : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 6931471808 / 10000000000 := by
  constructor
  · have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  · have := Real.log_two_lt_d9; norm_num at this ⊢; linarith

lemma pi_bounds : (3141592 / 1000000 : ℝ) ≤ Real.pi ∧ Real.pi ≤ 3141593 / 1000000 := by
  constructor
  · have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  · have := Real.pi_lt_d6; norm_num at this ⊢; linarith

/-- `8 ≤ ell1 12800 ≤ 8.01`. -/
lemma ell1_bounds : (8 : ℝ) ≤ Zeta23.ell1 12800 ∧ Zeta23.ell1 12800 ≤ 801 / 100 := by
  unfold Zeta23.ell1 Zeta23.l
  obtain ⟨hp1, hp2⟩ := pi_bounds
  obtain ⟨h21, h22⟩ := log_two_bounds
  have hp := Real.pi_pos
  rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hp.ne']
  have l1 : Real.log (3141592 / 1000000) ≤ Real.log Real.pi := Real.log_le_log (by norm_num) hp1
  have l2 : Real.log Real.pi ≤ Real.log (3141593 / 1000000) := Real.log_le_log hp hp2
  have a1 : (114472 / 100000 : ℝ) ≤ Real.log (3141592 / 1000000) := by leancert
  have a2 : Real.log (3141593 / 1000000) ≤ 114473 / 100000 := by leancert
  have a3 : (94572 / 10000 : ℝ) ≤ Real.log 12800 := by leancert
  have a4 : Real.log 12800 ≤ 94573 / 10000 := by leancert
  constructor <;> linarith

/-! ### The tails as `log T / T` -/

lemma log_ge_nine {T : ℝ} (hT : 12800 ≤ T) : 9 ≤ Real.log T := by
  have a : (9 : ℝ) ≤ Real.log 12800 := by leancert
  exact a.trans (Real.log_le_log (by norm_num) hT)

/-- `ell1 T + log 2 ≤ log T` (as `8 ≤ 2π e`). -/
lemma ell1_add_log2_le {T : ℝ} (hT : 0 < T) : Zeta23.ell1 T + Real.log 2 ≤ Real.log T := by
  unfold Zeta23.ell1 Zeta23.l
  have hp := Real.pi_pos
  rw [Real.log_div hT.ne' (by positivity)]
  have h6 : Real.log 6 ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  have a : (179 / 100 : ℝ) ≤ Real.log 6 := by leancert
  obtain ⟨_, h22⟩ := log_two_bounds
  linarith

lemma tailB_le {T : ℝ} (hT : 12800 ≤ T) : tailB T ≤ 35 / 100 * (Real.log T / T) := by
  have hT0 : 0 < T := by linarith
  have hL := log_ge_nine hT
  set L := Real.log T with hLdef
  have he := ell1_add_log2_le hT0
  have hp := Real.pi_pos
  obtain ⟨hp1, _⟩ := pi_bounds
  obtain ⟨_, h22⟩ := log_two_bounds
  have hLT : 0 ≤ L / T := by positivity
  have t1 : (Zeta23.ell1 T + Real.log 2) / (Real.pi * T) ≤ 3184 / 10000 * (L / T) := by
    rw [div_le_iff₀ (by positivity)]
    have : 3184 / 10000 * (L / T) * (Real.pi * T) = 3184 / 10000 * Real.pi * L := by field_simp
    rw [this]; nlinarith
  have t2 : (4 / 3 * (220 * L + 110 * Real.log 2 + 2) + 880 / 9 * Real.log 2) / T ^ 2
      ≤ 316 / 10000 * (L / T) := by
    rw [div_le_iff₀ (by positivity)]
    have : 316 / 10000 * (L / T) * T ^ 2 = 316 / 10000 * L * T := by field_simp
    rw [this]; nlinarith
  unfold tailB
  linarith

lemma tailB3_le {T : ℝ} (hT : 12800 ≤ T) : PsiHighTailS.tailB3 T ≤ 35 / 100 * (Real.log T / T ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hL := log_ge_nine hT
  set L := Real.log T with hLdef
  have he := ell1_add_log2_le hT0
  have hp := Real.pi_pos
  obtain ⟨hp1, _⟩ := pi_bounds
  obtain ⟨h21, h22⟩ := log_two_bounds
  have t1 : (2 / 3 * Zeta23.ell1 T + 2 / 9 * Real.log 2) / (Real.pi * T ^ 2) ≤ 3184 / 10000 * (L / T ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have : 3184 / 10000 * (L / T ^ 2) * (Real.pi * T ^ 2) = 3184 / 10000 * Real.pi * L := by field_simp
    rw [this]; nlinarith
  have t2 : (8 / 7 * (220 * L + 110 * Real.log 2 + 2) + 1760 / 49 * Real.log 2) / T ^ 3
      ≤ 316 / 10000 * (L / T ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have : 316 / 10000 * (L / T ^ 2) * T ^ 3 = 316 / 10000 * L * T := by field_simp
    rw [this]; nlinarith
  unfold PsiHighTailS.tailB3
  linarith

/-- `log t / t` at `t ≥ T₀ ≥ e` is at most its value at `T₀`. -/
lemma log_div_le {T0 T : ℝ} (h0 : Real.exp 1 ≤ T0) (h : T0 ≤ T) : Real.log T / T ≤ Real.log T0 / T0 :=
  Real.log_div_self_antitoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (h0.trans h)) h

/-! ### The first-order band -/

/-- `bandB1(12800, n) ≤ log 2 · ℓ²/(121 π)` when `n ≤ 2ℓ/11 − 12` and `ℓ ≥ 72`. -/
lemma bandB1_le {l : ℝ} {n : ℕ} (hl : 72 ≤ l) (hn : (n : ℝ) ≤ 2 / 11 * l - 12) :
    PsiBandSplit.bandB1 12800 n ≤ Real.log 2 / (121 * Real.pi) * l ^ 2 := by
  obtain ⟨he1, he2⟩ := ell1_bounds
  obtain ⟨h21, h22⟩ := log_two_bounds
  obtain ⟨hp1, hp2⟩ := pi_bounds
  have hp := Real.pi_pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have a4 : Real.log 12800 ≤ 94573 / 10000 := by leancert
  set e := Zeta23.ell1 12800
  set ν := 2 / 11 * l - 12 with hν
  have hn2 : (n : ℝ) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ hn0 hn 2
  -- the constant part is at most 1
  have hC : 2 * ((220 * Real.log 12800 + 110 * Real.log 2 + 2) / 12800) + 2 * (220 * Real.log 2 / 12800) ≤ 1 := by
    have : (0 : ℝ) ≤ Real.log 12800 := Real.log_nonneg (by norm_num)
    linarith
  -- `π · (main part) ≤ log 2 · ℓ²/121 − π`
  have hmain : (n : ℝ) * e / 2 + Real.log 2 * ((n : ℝ) ^ 2 / 2) / 2 ≤ Real.log 2 * l ^ 2 / 121 - Real.pi := by
    have s1 : (n : ℝ) * e ≤ ν * e := mul_le_mul_of_nonneg_right hn (by linarith)
    have s2 : Real.log 2 * (n : ℝ) ^ 2 ≤ Real.log 2 * ν ^ 2 := mul_le_mul_of_nonneg_left hn2 (by linarith)
    -- ν e/2 + log2 ν²/4 = log2 ℓ²/121 + ℓ (e − 12 log 2)/11 + 36 log 2 − 6 e
    have hid : ν * e / 2 + Real.log 2 * ν ^ 2 / 4
        = Real.log 2 * l ^ 2 / 121 + l * (e - 12 * Real.log 2) / 11 + (36 * Real.log 2 - 6 * e) := by
      rw [hν]; ring
    have hneg : l * (e - 12 * Real.log 2) / 11 ≤ 0 := by
      have : e - 12 * Real.log 2 ≤ 0 := by linarith
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ l) this
      linarith
    nlinarith
  unfold PsiBandSplit.bandB1
  rw [show (n : ℝ) * e / (2 * Real.pi) + Real.log 2 / (2 * Real.pi) * ((n : ℝ) ^ 2 / 2)
      = ((n : ℝ) * e / 2 + Real.log 2 * ((n : ℝ) ^ 2 / 2) / 2) / Real.pi by field_simp]
  rw [show Real.log 2 / (121 * Real.pi) * l ^ 2 = (Real.log 2 * l ^ 2 / 121 - Real.pi) / Real.pi + 1 by
    field_simp; ring]
  have := div_le_div_of_nonneg_right hmain hp.le
  linarith

/-- `log 2/(121 π) ≤ 0.0018235`. -/
lemma band_const_le : Real.log 2 / (121 * Real.pi) ≤ 18235 / 10000000 := by
  obtain ⟨hp1, _⟩ := pi_bounds
  obtain ⟨_, h22⟩ := log_two_bounds
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-! ### The pieces, as inequalities between reals -/

/-- The first-order band piece. -/
lemma piece_band {E M P F Q B l : ℝ} (hEM : E * M = P * F) (hE : E ≤ P * F * Q) (hP : 0 < P) (hF0 : 0 < F)
    (hF : F ≤ 10011 / 10000) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 1000000000000000) (hB0 : 0 ≤ B)
    (hB : B ≤ 18235 / 10000000 * l ^ 2) :
    E * ((2 * M + 2) * (2 * B)) ≤ 731 / 100000 * (P * l ^ 2) := by
  have hEM2 : E * (2 * M + 2) ≤ 2 * (P * F) * (1 + Q) := by
    have : E * (2 * M + 2) = 2 * (E * M) + 2 * E := by ring
    rw [this, hEM]; linarith
  have hl2 : 0 ≤ l ^ 2 := by positivity
  calc E * ((2 * M + 2) * (2 * B)) = (E * (2 * M + 2)) * (2 * B) := by ring
    _ ≤ (2 * (P * F) * (1 + Q)) * (2 * (18235 / 10000000 * l ^ 2)) := by
        apply mul_le_mul hEM2 (by linarith) (by linarith) (by positivity)
    _ = 4 * (18235 / 10000000) * (F * (1 + Q)) * (P * l ^ 2) := by ring
    _ ≤ 4 * (18235 / 10000000) * ((10011 / 10000) * (1 + 1 / 1000000000000000)) * (P * l ^ 2) := by
        gcongr
    _ ≤ _ := by gcongr; norm_num

/-- The second-order piece above `U`. -/
lemma piece_second {E M P F Q Y l β I t : ℝ} (hEM : E * M = P * F) (hE : E ≤ P * F * Q) (hE0 : 0 ≤ E)
    (hP : 0 < P) (hF0 : 0 < F) (hF : F ≤ 10011 / 10000) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 1000000000000000)
    (hY : 8103 ≤ Y) (hl : 72 ≤ l) (hβ0 : 0 ≤ β) (hβ : β ≤ 125043 / 1000000)
    (hI : I ≤ (3 / 2 + 4375 * Y / l ^ 2) * M + 39 / 2) (ht0 : 0 ≤ t)
    (ht : t ≤ 35 / 100 * ((9 / 16 + β * l) / (25 / 16 * Y))) :
    E * (I * (2 * t)) ≤ 75 / 100000 * (P * l ^ 2) := by
  have hl0 : 0 < l := by linarith
  have hY0 : 0 < Y := by linarith
  have hl2 : 5184 ≤ l ^ 2 := by nlinarith
  have hEI : E * I ≤ P * F * (3 / 2 + 4375 * Y / l ^ 2 + 20 * Q) := by
    have h1 : E * I ≤ E * ((3 / 2 + 4375 * Y / l ^ 2) * M + 39 / 2) := mul_le_mul_of_nonneg_left hI hE0
    have h2 : E * ((3 / 2 + 4375 * Y / l ^ 2) * M + 39 / 2) = (3 / 2 + 4375 * Y / l ^ 2) * (E * M) + 39 / 2 * E := by
      ring
    have h3 : 39 / 2 * E ≤ 39 / 2 * (P * F * Q) := by linarith
    have h4 : 0 ≤ P * F * Q := by positivity
    rw [h2, hEM] at h1
    nlinarith
  have hr1 : (9 / 16 + β * l) / l ^ 2 ≤ 18453 / 10000000 := by
    rw [div_le_iff₀ (by positivity)]
    have : β * l ≤ 125043 / 1000000 * l := mul_le_mul_of_nonneg_right hβ hl0.le
    nlinarith
  have hYi : 1 / Y ≤ 1 / 8103 := one_div_le_one_div_of_le (by norm_num) hY
  have hr2 : 3 / 2 * (1 / Y) + 4375 / l ^ 2 + 20 * Q * (1 / Y) ≤ 8442 / 10000 := by
    have h1 : 4375 / l ^ 2 ≤ 4375 / 5184 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl2
    have h2 : 0 ≤ 1 / Y := by positivity
    have h3 : Q * (1 / Y) ≤ 1 / 1000000000000000 * (1 / 8103) := mul_le_mul hQ hYi h2 (by norm_num)
    linarith
  have hprod : E * (I * (2 * t))
      ≤ P * F * (3 / 2 + 4375 * Y / l ^ 2 + 20 * Q) * (2 * (35 / 100 * ((9 / 16 + β * l) / (25 / 16 * Y)))) := by
    calc E * (I * (2 * t)) = (E * I) * (2 * t) := by ring
      _ ≤ _ := mul_le_mul hEI (by linarith) (by linarith) (by positivity)
  have hre : P * F * (3 / 2 + 4375 * Y / l ^ 2 + 20 * Q) * (2 * (35 / 100 * ((9 / 16 + β * l) / (25 / 16 * Y))))
      = (448 / 1000) * F * ((9 / 16 + β * l) / l ^ 2) * (3 / 2 * (1 / Y) + 4375 / l ^ 2 + 20 * Q * (1 / Y))
        * (P * l ^ 2) := by
    field_simp; ring
  rw [hre] at hprod
  have hr10 : 0 ≤ (9 / 16 + β * l) / l ^ 2 := by positivity
  have hr20 : 0 ≤ 3 / 2 * (1 / Y) + 4375 / l ^ 2 + 20 * Q * (1 / Y) := by positivity
  calc _ ≤ _ := hprod
    _ ≤ (448 / 1000) * (10011 / 10000) * (18453 / 10000000) * (8442 / 10000) * (P * l ^ 2) := by
        gcongr
    _ ≤ _ := by gcongr; norm_num

/-- `I₃(M) ≤ 39 M K² + 270` for `K = 1/η ≥ 1`. -/
lemma I3f_le {M K η : ℝ} (hM : 0 ≤ M) (hK : 1 ≤ K) (hηK : 1 / η = K) :
    I3f M η ≤ 39 * M * K ^ 2 + 270 := by
  unfold I3f
  have e1 : 105 / 16 / η = 105 / 16 * K := by rw [show 105 / 16 / η = 105 / 16 * (1 / η) by ring, hηK]
  have e2 : 3006 / 100 / η ^ 2 = 3006 / 100 * K ^ 2 := by
    rw [show 3006 / 100 / η ^ 2 = 3006 / 100 * (1 / η) ^ 2 by ring, hηK]
  rw [e1, e2]
  have h1 : 1 + 105 / 16 * K + 3006 / 100 * K ^ 2 ≤ 39 * K ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right h1 hM
  nlinarith

/-- The third-order piece above `V`. -/
lemma piece_third {E M P F Q Y l β I t K : ℝ} (hEM : E * M = P * F) (hE : E ≤ P * F * Q) (hE0 : 0 ≤ E)
    (hP : 0 < P) (hF0 : 0 < F) (hF : F ≤ 10011 / 10000) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 1000000000000000)
    (hY : 8103 ≤ Y) (hl : 72 ≤ l) (hβ0 : 0 ≤ β) (hβ : β ≤ 125043 / 1000000) (hK : K = 1000 * Y / l ^ 2)
    (hI : I ≤ 39 * M * K ^ 2 + 270) (ht0 : 0 ≤ t)
    (ht : t ≤ 35 / 100 * ((Real.log 12800 + β * l) / (12800 * Y) / (12800 * Y))) :
    E * (I * (2 * t)) ≤ 1 / 1000000 * (P * l ^ 2) := by
  have hl0 : 0 < l := by linarith
  have hY0 : 0 < Y := by linarith
  have hl2 : 5184 ≤ l ^ 2 := by nlinarith
  have a4 : Real.log 12800 ≤ 10 := by
    have : Real.log 12800 ≤ 94573 / 10000 := by leancert
    linarith
  have hL0 : 0 ≤ Real.log 12800 := Real.log_nonneg (by norm_num)
  have hEI : E * I ≤ P * F * (39 * K ^ 2 + 270 * Q) := by
    have h1 : E * I ≤ E * (39 * M * K ^ 2 + 270) := mul_le_mul_of_nonneg_left hI hE0
    have h2 : E * (39 * M * K ^ 2 + 270) = 39 * K ^ 2 * (E * M) + 270 * E := by ring
    have h3 : 270 * E ≤ 270 * (P * F * Q) := by linarith
    rw [h2, hEM] at h1
    linarith
  have hprod : E * (I * (2 * t))
      ≤ P * F * (39 * K ^ 2 + 270 * Q) * (2 * (35 / 100 * ((Real.log 12800 + β * l) / (12800 * Y) / (12800 * Y)))) := by
    calc E * (I * (2 * t)) = (E * I) * (2 * t) := by ring
      _ ≤ _ := mul_le_mul hEI (by linarith) (by linarith) (by positivity)
  have hre : P * F * (39 * K ^ 2 + 270 * Q)
        * (2 * (35 / 100 * ((Real.log 12800 + β * l) / (12800 * Y) / (12800 * Y))))
      = (7 / 10) * F * (Real.log 12800 + β * l) * (39000000 / (l ^ 2) ^ 2 + 270 * (Q / Y ^ 2)) / 12800 ^ 2 * P := by
    rw [hK]; field_simp; ring
  rw [hre] at hprod
  have hLl : Real.log 12800 + β * l ≤ l ^ 2 := by
    have : β * l ≤ l := by nlinarith
    nlinarith
  have hl4 : 39000000 / (l ^ 2) ^ 2 ≤ 2 := by
    have : (5184 : ℝ) ^ 2 ≤ (l ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hl2 2
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hQY : Q / Y ^ 2 ≤ 1 / 1000000000000000 := by
    have hY1 : 1 ≤ Y ^ 2 := by nlinarith
    calc Q / Y ^ 2 ≤ Q / 1 := div_le_div_of_nonneg_left hQ0 (by norm_num) hY1
      _ ≤ _ := by rw [div_one]; exact hQ
  have hb0 : 0 ≤ Real.log 12800 + β * l := by positivity
  have hc0 : 0 ≤ 39000000 / (l ^ 2) ^ 2 + 270 * (Q / Y ^ 2) := by positivity
  have hA : 7 / 10 * F * (Real.log 12800 + β * l) ≤ 7 / 10 * (10011 / 10000) * l ^ 2 := by
    have := mul_le_mul hF hLl hb0 (by norm_num)
    nlinarith
  have hB : 39000000 / (l ^ 2) ^ 2 + 270 * (Q / Y ^ 2) ≤ 2 + 270 * (1 / 1000000000000000) := by linarith
  have hAB := mul_le_mul hA hB hc0 (by positivity)
  have hAB2 := div_le_div_of_nonneg_right hAB (by norm_num : (0 : ℝ) ≤ 12800 ^ 2)
  have hAB3 := mul_le_mul_of_nonneg_right hAB2 hP.le
  calc _ ≤ _ := hprod
    _ ≤ (7 / 10) * (10011 / 10000) * l ^ 2 * (2 + 270 * (1 / 1000000000000000)) / 12800 ^ 2 * P := hAB3
    _ = ((7 / 10) * (10011 / 10000) * (2 + 270 * (1 / 1000000000000000)) / 12800 ^ 2) * (P * l ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The Γ term and the low zeros. -/
lemma piece_rest {M P G Y l η K : ℝ} (hP : 0 < P) (hM0 : 0 < M) (hG0 : 0 < G) (_hY0 : 0 < Y) (hl : 72 ≤ l)
    (hK : K = 1000 * Y / l ^ 2) (hK1 : 1 ≤ K) (hηK : 1 / η = K)
    (hM : M ≤ 2 * (P * G)) (hG : G ≤ 1 / 100000000000) (hGY : G * Y ≤ 1 / 10000000)
    (hGY2 : G * Y ^ 2 ≤ 1 / 1000) (hP20 : 100000000000000000000 ≤ P) :
    gammaFc 1 (19 / 4) M η 1 + lowF M η ≤ 1 / 1000000 * (P * l ^ 2) := by
  have hl0 : 0 < l := by linarith
  have hl2 : 5184 ≤ l ^ 2 := by nlinarith
  have hL := ThetaBudgetQ.L0_le
  have hL0 := PsiExplicitQ.L0c_nonneg (c₁ := 1) (c₀ := 19 / 4) (by norm_num) (by norm_num)
  have hpi : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hI2 : I2f M η ≤ 6 * K * M + 20 := by
    unfold I2f
    have e : 35 / 8 / η = 35 / 8 * K := by rw [show 35 / 8 / η = 35 / 8 * (1 / η) by ring, hηK]
    rw [e]
    have : (3 / 2 + 35 / 8 * K) * M ≤ 6 * K * M := by
      apply mul_le_mul_of_nonneg_right _ hM0.le; linarith
    linarith
  have hI20 : 0 ≤ I2f M η := by
    unfold I2f
    have : 0 < η := by
      have : 0 < 1 / η := by rw [hηK]; linarith
      exact one_div_pos.mp this
    positivity
  have hI3 := I3f_le hM0.le hK1 hηK
  have hg : gammaFc 1 (19 / 4) M η 1 ≤ 12 * M + 7 * I2f M η := by
    unfold gammaFc
    simp only [Real.log_one, mul_zero, zero_add, add_zero, div_one, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div]
    have hin : 0 ≤ 2 * M * PsiGammaSharp.L0 1 (19 / 4) + I2f M η * (PsiGammaSharp.L0 1 (19 / 4) + 1) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_right hpi hin
    have h2 : 2 * M * PsiGammaSharp.L0 1 (19 / 4) ≤ 2 * M * 6 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    have h3 : I2f M η * (PsiGammaSharp.L0 1 (19 / 4) + 1) ≤ I2f M η * 7 := by
      apply mul_le_mul_of_nonneg_left _ hI20; linarith
    linarith
  obtain ⟨hS1, hS2, hS3⟩ := ThetaBudgetS.S_vals
  have hlw : lowF M η ≤ 4 * M + 4 + 2 * I2f M η + 2 / 1000000 * I3f M η := by
    unfold lowF; rw [hS1, hS2, hS3]
    have hI30 : 0 ≤ I3f M η := by
      unfold I3f
      have : 0 < η := by
        have : 0 < 1 / η := by rw [hηK]; linarith
        exact one_div_pos.mp this
      positivity
    have e1 : (2 * M + 2) * (1179 / 1250) ≤ 2 * M + 2 := mul_le_of_le_one_right (by linarith) (by norm_num)
    have e2 : I2f M η * (53 / 20000) ≤ I2f M η := mul_le_of_le_one_right hI20 (by norm_num)
    have e3 : I3f M η * (4389 / 10000000000) ≤ I3f M η * (1 / 1000000) :=
      mul_le_mul_of_nonneg_left (by norm_num) hI30
    linarith
  have hKG : K * G ≤ 1 / 10000000 := by
    have e : K * G = 1000 * (G * Y) / l ^ 2 := by rw [hK]; ring
    rw [e, div_le_iff₀ (by positivity)]; nlinarith
  have hK2G : K ^ 2 * G ≤ 1 / 10000 := by
    have e : K ^ 2 * G = 1000000 * (G * Y ^ 2) / (l ^ 2) ^ 2 := by rw [hK]; ring
    have hl4 : (5184 : ℝ) ^ 2 ≤ (l ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hl2 2
    rw [e, div_le_iff₀ (by positivity)]; nlinarith
  have hKM : K * M ≤ 2 * P * (1 / 10000000) := by
    calc K * M ≤ K * (2 * (P * G)) := mul_le_mul_of_nonneg_left hM (by linarith)
      _ = 2 * P * (K * G) := by ring
      _ ≤ _ := by gcongr
  have hK2M : K ^ 2 * M ≤ 2 * P * (1 / 10000) := by
    calc K ^ 2 * M ≤ K ^ 2 * (2 * (P * G)) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2 * P * (K ^ 2 * G) := by ring
      _ ≤ _ := by gcongr
  have hMs : M ≤ 2 * P * (1 / 100000000000) := by
    calc M ≤ 2 * (P * G) := hM
      _ = 2 * P * G := by ring
      _ ≤ _ := by gcongr
  have hPl : 5184 * P ≤ P * l ^ 2 := by nlinarith
  have hcm : 6 * K * M = 6 * (K * M) := by ring
  have hcm2 : 39 * M * K ^ 2 = 39 * (K ^ 2 * M) := by ring
  -- 16 M + 54 K M + 78·10⁻⁹ K² M + 185 + 540·10⁻⁹
  linarith

/-! ### The Schoenfeld-form corollary -/

set_option maxHeartbeats 8000000 in
/-- **`|ψ(x) − x| ≤ x^{bLiu} log² x / 100` for `x ≥ e^{72}`**, given Liu's half-plane, `RHUpTo 12800` and the
certified low table. -/
theorem psi_schoenfeld_band_liu {x : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : Real.exp 72 ≤ x) :
    |Chebyshev.psi x - x| ≤ 1 / 100 * x ^ QuasiRH.bLiu * Real.log x ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set l := Real.log x with hldef
  have hxe : Real.exp l = x := Real.exp_log hx0
  have hl : 72 ≤ l := by
    rw [hldef, ← Real.log_exp 72]; exact Real.log_le_log (Real.exp_pos _) hx
  have hl0 : 0 < l := by linarith
  have hx16 : 16 ≤ x := by
    have := Real.add_one_le_exp (72 : ℝ); linarith
  obtain ⟨hb1, hb2⟩ := bLiu_bounds
  obtain ⟨h21, h22⟩ := log_two_bounds
  set b := QuasiRH.bLiu with hbdef
  set β := 1 - b with hβdef
  have hβ1 : (1 / 8 : ℝ) ≤ β := by rw [hβdef]; linarith
  have hβ2 : β ≤ 125043 / 1000000 := by rw [hβdef]; linarith
  -- `Y = e^{βℓ}`, `P = e^{bℓ}`, `x = P Y`
  set Y := Real.exp (β * l) with hYdef
  set P := Real.exp (b * l) with hPdef
  have hY0 : 0 < Y := Real.exp_pos _
  have hP0 : 0 < P := Real.exp_pos _
  have hxPY : x = P * Y := by rw [← hxe, hPdef, hYdef, ← Real.exp_add]; congr 1; rw [hβdef]; ring
  have he9 : (8103 : ℝ) ≤ Real.exp 9 := by leancert
  have hY9 : Real.exp 9 ≤ Y := Real.exp_le_exp.mpr (by nlinarith)
  have hYl : l ^ 2 ≤ Y := by
    -- `ℓ ≤ 72 e^{ℓ/72 − 1}`, so `ℓ² ≤ 5184 e^{ℓ/36 − 2} ≤ e^9 e^{ℓ/36 − 2} ≤ e^{ℓ/8} ≤ Y`
    have h1 : l / 72 ≤ Real.exp (l / 72 - 1) := by linarith [Real.add_one_le_exp (l / 72 - 1)]
    have h2 : (l / 72) ^ 2 ≤ Real.exp (l / 72 - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : Real.exp (l / 72 - 1) ^ 2 = Real.exp (l / 36 - 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : Real.exp (l / 36 - 2) * Real.exp 9 ≤ Y := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hA := Real.exp_pos (l / 36 - 2)
    rw [h3] at h2
    nlinarith
  -- the schedule
  set η := l ^ 2 / (1000 * Y) with hηdef
  have hη0 : 0 < η := by positivity
  have hηk : η ≤ 1 / 1000 := by
    rw [hηdef, div_le_iff₀ (by positivity)]; linarith
  have hη1 : η ≤ 1 := by linarith
  set K := 1000 * Y / l ^ 2 with hKdef
  have hinvη : 1 / η = K := by rw [hηdef, hKdef]; field_simp
  have hK1 : 1 ≤ K := by rw [hKdef, le_div_iff₀ (by positivity)]; linarith
  set n := ⌈2 / 11 * l - 13⌉₊ with hndef
  have hn2 : (n : ℝ) ≤ 2 / 11 * l - 12 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / 11 * l - 13 by linarith)
    rw [← hndef] at this; linarith
  -- `U ≥ (25/16) Y`, `V ≥ 12800 Y`
  have h2n : Y / 8192 ≤ (2 : ℝ) ^ n := by
    have hn1 : 2 / 11 * l - 13 ≤ (n : ℝ) := Nat.le_ceil _
    have e1 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have e2 : Y / 8192 = Real.exp (β * l - 13 * Real.log 2) := by
      rw [Real.exp_sub, hYdef]
      congr 1
      rw [show (13 : ℝ) * Real.log 2 = ((13 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
        Real.exp_log (by norm_num)]; norm_num
    rw [e1, e2]
    apply Real.exp_le_exp.mpr
    have : β * l ≤ 2 / 11 * Real.log 2 * l := mul_le_mul_of_nonneg_right (by linarith) hl0.le
    nlinarith
  set U := Uj 12800 n with hUdef
  set V := Uj U 13 with hVdef
  have hU : 25 / 16 * Y ≤ U := by
    rw [hUdef]; unfold Uj; linarith
  have hU128 : 12800 ≤ U := PsiHighTail.le_Uj (by norm_num) n
  have hV : 12800 * Y ≤ V := by
    rw [hVdef]; unfold Uj; norm_num; linarith
  have hV128 : 12800 ≤ V := le_trans hU128 (PsiHighTail.le_Uj (by linarith) 13)
  -- apply the band form
  have hψ := PsiExplicitBand.psi_explicit_band_liu n 13 H hT hC hx16 hη0 hη1 (le_refl (1 : ℝ))
  rw [← hldef] at hψ
  have hrpow : x ^ b = P := by rw [Real.rpow_def_of_pos hx0, ← hldef, mul_comm]
  rw [hrpow]
  refine hψ.trans ?_
  -- exponential bookkeeping
  set M := VonKochS.M l η with hMdef
  set E := Real.exp ((b - 1 / 2) * (l + η)) with hEdef
  set F := Real.exp (b * η) with hFdef
  set Q := Real.exp (-l / 2) with hQdef
  set G := Real.exp (-(37 / 100) * l) with hGdef
  have hM0 : 0 < M := Real.exp_pos _
  have hE0 : 0 < E := Real.exp_pos _
  have hF0 : 0 < F := Real.exp_pos _
  have hQ0 : 0 < Q := Real.exp_pos _
  have hG0 : 0 < G := Real.exp_pos _
  have hexpk : Real.exp (1 / 1000) ≤ 10011 / 10000 := by leancert
  have hF : F ≤ 10011 / 10000 :=
    (Real.exp_le_exp.mpr (by nlinarith : b * η ≤ 1 / 1000)).trans hexpk
  have hEM : E * M = P * F := by
    rw [hEdef, hMdef, VonKochS.M, hPdef, hFdef, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hE : E ≤ P * F * Q := by
    rw [hEdef, hPdef, hFdef, hQdef, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr; linarith
  have hM : M ≤ 2 * (P * G) := by
    have : M = P * G * Real.exp (η / 2 + ((b - 1 / 2) - 37 / 100) * -l) := by
      rw [hMdef, VonKochS.M, hPdef, hGdef, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [this]
    have h2 : Real.exp (η / 2 + ((b - 1 / 2) - 37 / 100) * -l) ≤ 2 := by
      have : η / 2 + ((b - 1 / 2) - 37 / 100) * -l ≤ 1 / 1000 := by nlinarith
      exact (Real.exp_le_exp.mpr this).trans (hexpk.trans (by norm_num))
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ P * G)
    linarith
  have hQ : Q ≤ 1 / 1000000000000000 := by
    have h1 : Real.exp (-(1 / 2) * 72) ≤ 1 / 1000000000000000 := by leancert
    have h2 : Q ≤ Real.exp (-(1 / 2) * 72) := by rw [hQdef]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hG : G ≤ 1 / 100000000000 := by
    have h1 : Real.exp (-(37 / 100) * 72) ≤ 1 / 100000000000 := by leancert
    have h2 : G ≤ Real.exp (-(37 / 100) * 72) := by rw [hGdef]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hGY : G * Y ≤ 1 / 10000000 := by
    have e : G * Y = Real.exp ((β - 37 / 100) * l) := by
      rw [hGdef, hYdef, ← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-(24 / 100) * 72) ≤ 1 / 10000000 := by leancert
    have h2 : Real.exp ((β - 37 / 100) * l) ≤ Real.exp (-(24 / 100) * 72) := Real.exp_le_exp.mpr (by nlinarith)
    rw [e]; linarith
  have hGY2 : G * Y ^ 2 ≤ 1 / 1000 := by
    have e : G * Y ^ 2 = Real.exp ((2 * β - 37 / 100) * l) := by
      rw [hGdef, hYdef, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-(10 / 100) * 72) ≤ 1 / 1000 := by leancert
    have h2 : Real.exp ((2 * β - 37 / 100) * l) ≤ Real.exp (-(10 / 100) * 72) := Real.exp_le_exp.mpr (by nlinarith)
    rw [e]; linarith
  have hPbig : (100000000000000000000 : ℝ) ≤ P := by
    have h1 : (100000000000000000000 : ℝ) ≤ Real.exp 62 := by leancert
    have h2 : Real.exp 62 ≤ P := by rw [hPdef]; exact Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hl2 : 5184 ≤ l ^ 2 := by nlinarith
  -- (1) the smoothing
  have k1 : x * (Real.exp η - 1) ≤ 10011 / 10000000 * (P * l ^ 2) := by
    have hE1 : Real.exp η - 1 ≤ η * Real.exp η := by
      have h := Real.add_one_le_exp (-η)
      have h' : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos η]
    have hEη : Real.exp η ≤ 10011 / 10000 := (Real.exp_le_exp.mpr hηk).trans hexpk
    have hxη : x * η = P * l ^ 2 / 1000 := by rw [hxPY, hηdef]; field_simp
    calc x * (Real.exp η - 1) ≤ x * (η * Real.exp η) := mul_le_mul_of_nonneg_left hE1 hx0.le
      _ = (x * η) * Real.exp η := by ring
      _ ≤ (P * l ^ 2 / 1000) * (10011 / 10000) := by
          rw [hxη]; exact mul_le_mul_of_nonneg_left hEη (by positivity)
      _ = _ := by ring
  -- (5) the first-order band
  have k5 : E * ((2 * M + 2) * (2 * PsiBandSplit.bandB1 12800 n)) ≤ 731 / 100000 * (P * l ^ 2) := by
    have hB1' : PsiBandSplit.bandB1 12800 n ≤ 18235 / 10000000 * l ^ 2 :=
      (bandB1_le hl hn2).trans (mul_le_mul_of_nonneg_right band_const_le (by positivity))
    exact piece_band hEM hE hP0 hF0 hF hQ0.le hQ
      (PsiExplicitBand.bandB1_nonneg (by norm_num : (12 : ℝ) ≤ 12800) n) hB1'
  -- (6) second order above `U`
  have hI2 : I2f M η ≤ (3 / 2 + 4375 * Y / l ^ 2) * M + 39 / 2 := by
    unfold I2f
    have : 35 / 8 / η = 4375 * Y / l ^ 2 := by
      rw [show 35 / 8 / η = 35 / 8 * (1 / η) by ring, hinvη, hKdef]; ring
    rw [this]
  have htU : tailB U ≤ 35 / 100 * ((9 / 16 + β * l) / (25 / 16 * Y)) := by
    have h0 : Real.exp 1 ≤ 25 / 16 * Y := by
      have : Real.exp 1 ≤ Real.exp 9 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hld := log_div_le h0 hU
    have hlog : Real.log (25 / 16 * Y) ≤ 9 / 16 + β * l := by
      rw [Real.log_mul (by norm_num) hY0.ne', hYdef, Real.log_exp]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 / 16 by norm_num)
      linarith
    have h3 : Real.log (25 / 16 * Y) / (25 / 16 * Y) ≤ (9 / 16 + β * l) / (25 / 16 * Y) :=
      div_le_div_of_nonneg_right hlog (by positivity)
    have h4 := tailB_le hU128
    have h5 : 35 / 100 * (Real.log U / U) ≤ 35 / 100 * ((9 / 16 + β * l) / (25 / 16 * Y)) :=
      mul_le_mul_of_nonneg_left (hld.trans h3) (by norm_num)
    linarith
  have k6 : E * (I2f M η * (2 * tailB U)) ≤ 75 / 100000 * (P * l ^ 2) :=
    piece_second hEM hE hE0.le hP0 hF0 hF hQ0.le hQ (by linarith) hl (by linarith) hβ2 hI2
      (PsiExplicitBand.tailB_nonneg (by linarith)) htU
  -- (7) third order above `V`
  have htV : PsiHighTailS.tailB3 V ≤ 35 / 100 * ((Real.log 12800 + β * l) / (12800 * Y) / (12800 * Y)) := by
    have h0 : Real.exp 1 ≤ 12800 * Y := by
      have : Real.exp 1 ≤ Real.exp 9 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hld := log_div_le h0 hV
    have hlog : Real.log (12800 * Y) = Real.log 12800 + β * l := by
      rw [Real.log_mul (by norm_num) hY0.ne', hYdef, Real.log_exp]
    rw [hlog] at hld
    have hV0 : 0 < V := by linarith
    have e : Real.log V / V ^ 2 = Real.log V / V / V := by field_simp
    have h1 : Real.log V / V / V ≤ (Real.log 12800 + β * l) / (12800 * Y) / V :=
      div_le_div_of_nonneg_right hld hV0.le
    have h2 : (Real.log 12800 + β * l) / (12800 * Y) / V
        ≤ (Real.log 12800 + β * l) / (12800 * Y) / (12800 * Y) := by
      apply div_le_div_of_nonneg_left _ (by positivity) hV
      have : (0 : ℝ) ≤ Real.log 12800 := Real.log_nonneg (by norm_num)
      have : 0 ≤ β * l := by positivity
      positivity
    have h3 := tailB3_le hV128
    rw [e] at h3
    have h4 : 35 / 100 * (Real.log V / V / V) ≤ 35 / 100 * ((Real.log 12800 + β * l) / (12800 * Y) / (12800 * Y)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
    linarith
  have k7 : E * (I3f M η * (2 * PsiHighTailS.tailB3 V)) ≤ 1 / 1000000 * (P * l ^ 2) :=
    piece_third hEM hE hE0.le hP0 hF0 hF hQ0.le hQ (by linarith) hl (by linarith) hβ2 hKdef
      (I3f_le hM0.le hK1 hinvη) (PsiExplicitBand.tailB3_nonneg' (by linarith)) htV
  -- (2)-(4) the rest
  have k2 : l + η + Real.exp (1 / 2) ≤ 1 / 10000000 * (P * l ^ 2) := by
    have h1 : Real.exp (1 / 2) ≤ 16488 / 10000 := by leancert
    have h2 : 100000000000000000000 * l ^ 2 ≤ P * l ^ 2 := mul_le_mul_of_nonneg_right hPbig (by positivity)
    have h3 : l ≤ l ^ 2 := by nlinarith
    linarith
  have k3 : gammaFc 1 (19 / 4) M η 1 + lowF M η ≤ 1 / 1000000 * (P * l ^ 2) :=
    piece_rest hP0 hM0 hG0 hY0 hl hKdef hK1 hinvη hM hG hGY hGY2 hPbig
  -- assemble
  unfold PsiExplicitBand.errBs PsiExplicitBand.errB PsiExplicitBand.highBand
  rw [← hMdef, ← hEdef, ← hUdef, ← hVdef]
  have hsplit : E * ((2 * M + 2) * (2 * PsiBandSplit.bandB1 12800 n) + I2f M η * (2 * tailB U)
        + I3f M η * (2 * PsiHighTailS.tailB3 V))
      = E * ((2 * M + 2) * (2 * PsiBandSplit.bandB1 12800 n)) + E * (I2f M η * (2 * tailB U))
        + E * (I3f M η * (2 * PsiHighTailS.tailB3 V)) := by ring
  rw [hsplit]
  have hPl : 0 ≤ P * l ^ 2 := by positivity
  linarith

/-- The Schoenfeld-form multiplier of the band corollary (registered in rh/constants as `CpsiBand`). -/
def CpsiBand : ℝ := 1 / 100

/-- `log X₀` for the band corollary (registered in rh/constants as `psiBandLogX0`). -/
def psiBandLogX0 : ℝ := 72

/-- **The band corollary with its registered constants**: `|ψ(x) − x| ≤ CpsiBand · x^{bLiu} log² x` for
`x ≥ e^{psiBandLogX0}`. -/
theorem psi_schoenfeld_band_liu' {x : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : Real.exp psiBandLogX0 ≤ x) :
    |Chebyshev.psi x - x| ≤ CpsiBand * x ^ QuasiRH.bLiu * Real.log x ^ 2 := by
  unfold psiBandLogX0 at hx
  unfold CpsiBand
  exact psi_schoenfeld_band_liu H hT hC hx

end LeanClassics.PsiSchoenfeldBand
