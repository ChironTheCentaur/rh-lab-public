import LeanClassics.LogZetaInvRH

/-!
# Littlewood's RH bounds with an explicit constant

The constants in `LeanClassics.LogZetaRH` and `LeanClassics.LogZetaInvRH` were `1 + 12(13M + 124)` and
`2 + 12(13M + 124)` with `M` an unevaluated bound for `|ζ′/ζ|` on `Re s ≥ 2`. Here `M = 4`
(`norm_logDeriv_le_four`: `|ζ′/ζ(z)| ≤ ∑ Λ(n)/n² ≤ 4`, by `Λ(n) ≤ log n ≤ 2(√n − 1)` and a telescoping sum),
so under RH, for every `T ≥ exp(exp 16)`:
* `log |ζ(1/2 + iT)| ≤ 2113 log T / log log T`;
* `|log |ζ(σ + iT)|| ≤ 2114 log T / log log T` and `log |1/ζ(σ + iT)| ≤ 2114 log T / log log T`
  for `σ ≥ 1/2 + 16 / log log T`.
These constants are far from sharp (Chandee–Soundararajan give `log 2/2 + o(1)` on the line); they are
explicit, which the earlier statements were not.
-/

open Complex
open scoped ArithmeticFunction.vonMangoldt

namespace LeanClassics.LogZetaExplicitRH

/-- For `m ≥ 2`: `Λ(m)/m² ≤ 4 (1/√(m−1) − 1/√m)`. -/
lemma vonMangoldt_div_sq_le {m : ℕ} (hm : 2 ≤ m) :
    Λ m / (m : ℝ) ^ 2 ≤ 4 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set a := Real.sqrt ((m : ℝ) - 1) with ha
  set b := Real.sqrt (m : ℝ) with hb
  have ha1 : 1 ≤ a := by rw [ha, Real.one_le_sqrt]; linarith
  have hb2 : b ^ 2 = m := Real.sq_sqrt (by linarith)
  have ha2 : a ^ 2 = m - 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb1 : 1 ≤ b := le_trans ha1 hab
  -- `log m = 2 log b ≤ 2 (b − 1)`
  have hlog : Λ m ≤ 2 * (b - 1) := by
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rw [← hb2, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < b by linarith)
    push_cast; linarith
  have hL0 : 0 ≤ Λ m := ArithmeticFunction.vonMangoldt_nonneg
  have hdiff : 1 / a - 1 / b = 1 / (a * b * (a + b)) := by
    field_simp
    nlinarith [ha2, hb2]
  rw [hdiff, ← hb2]
  have hpos : 0 < a * b * (a + b) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h1 : Λ m * (a * b * (a + b)) ≤ 2 * (b - 1) * (2 * b ^ 3) := by
    have : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith
    calc Λ m * (a * b * (a + b)) ≤ Λ m * (2 * b ^ 3) := by gcongr
      _ ≤ _ := by gcongr
  have h2 : 2 * (b - 1) * (2 * b ^ 3) ≤ 4 * (1 / (a * b * (a + b))) * (b ^ 2) ^ 2 * (a * b * (a + b)) := by
    rw [show 4 * (1 / (a * b * (a + b))) * (b ^ 2) ^ 2 * (a * b * (a + b)) = 4 * b ^ 4 by
      field_simp]
    nlinarith
  calc Λ m = Λ m * (a * b * (a + b)) / (a * b * (a + b)) := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ hpos]
      nlinarith [h1, h2]

/-- `∑_{n < N} Λ(n)/n² ≤ 4` (telescoping). -/
lemma sum_range_le (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ ≤ 4 := by
  have hterm : ∀ n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ = Λ n / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with h
    · simp [h]
    · simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      norm_num
  -- `∑_{n < k+2} ≤ 4 − 4/√(k+1)`
  have key : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 2), ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖
      ≤ 4 - 4 / Real.sqrt ((k : ℝ) + 1) := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ, hterm]
    | succ k ih =>
      rw [Finset.sum_range_succ, hterm]
      have h := vonMangoldt_div_sq_le (m := k + 2) (by omega)
      push_cast at h ih ⊢
      have e : ((k : ℝ) + 2 - 1) = (k : ℝ) + 1 := by ring
      rw [e] at h
      have e2 : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
      rw [e2]
      have e3 : 4 * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2))
          = 4 / Real.sqrt ((k : ℝ) + 1) - 4 / Real.sqrt ((k : ℝ) + 2) := by ring
      linarith
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N <;> simp [hterm]
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    have := key k
    have : 0 ≤ 4 / Real.sqrt ((k : ℝ) + 1) := by positivity
    linarith

/-- **An explicit `M`**: `|ζ′/ζ(z)| ≤ 4` on `Re z ≥ 2`. -/
theorem norm_logDeriv_le_four {z : ℂ} (hz : 2 ≤ z.re) : ‖logDeriv riemannZeta z‖ ≤ 4 := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hs2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt h2).norm
  have hz1 : 1 < z.re := by linarith
  rw [logDeriv_apply]
  have e := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1
  rw [← norm_neg, ← neg_div, ← e]
  have hle : ∀ n, ‖LSeries.term (fun n => (Λ n : ℂ)) z n‖ ≤
      ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ :=
    LSeries.norm_term_le_of_re_le_re _ (by simpa using hz)
  calc ‖LSeries (fun n => (Λ n : ℂ)) z‖
      ≤ ∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) z n‖ :=
        norm_tsum_le_tsum_norm (hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hle)
    _ ≤ ∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ :=
        (hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hle).tsum_le_tsum hle hs2
    _ ≤ 4 := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) sum_range_le

/-- The arithmetic of the choice `x = √(log T)`: for `T ≥ exp(exp 16)`, with `L = log T`, `λ = log L`,
`log x = λ/2 ≥ 8` and `x log x + (log(T+3) + 5)/log x ≤ 12 L/λ`. -/
lemma choice_arith {T : ℝ} (hT : Real.exp (Real.exp 16) ≤ T) :
    1 < Real.sqrt (Real.log T) ∧ Real.log (Real.sqrt (Real.log T)) = Real.log (Real.log T) / 2 ∧
    16 ≤ Real.log (Real.log T) ∧ 1 ≤ Real.log T / Real.log (Real.log T) ∧
    Real.sqrt (Real.log T) * Real.log (Real.sqrt (Real.log T))
      + (Real.log (T + 3) + 5) / Real.log (Real.sqrt (Real.log T))
      ≤ 12 * (Real.log T / Real.log (Real.log T)) := by
  have hTpos : 0 < T := by linarith [Real.exp_pos (Real.exp 16)]
  set L := Real.log T with hLdef
  have hL : Real.exp 16 ≤ L := by
    rw [hLdef, ← Real.log_exp (Real.exp 16)]
    exact Real.log_le_log (Real.exp_pos _) hT
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (16 : ℝ)]
  set lam := Real.log L with hlam
  have hlam16 : 16 ≤ lam := by
    rw [hlam, ← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hlam0 : 0 < lam := by linarith
  have hq1 : 1 ≤ L / lam := by
    rw [le_div_iff₀ hlam0, one_mul]
    have := Real.log_le_sub_one_of_pos (show 0 < L by linarith)
    linarith
  set x := Real.sqrt L with hxdef
  have hx1 : 1 < x := by
    rw [hxdef, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.add_one_le_exp (16 : ℝ)])
  have hℓ : Real.log x = lam / 2 := by rw [hxdef, Real.log_sqrt (by linarith)]
  have hsq := LeanClassics.SBound.log_sq_le_sqrt hL1
  rw [← hlam, ← hxdef] at hsq
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : x * x = L := Real.mul_self_sqrt (by linarith)
  have hA : x * Real.log x ≤ 8 * (L / lam) := by
    rw [hℓ, show 8 * (L / lam) = 8 * L / lam by ring, le_div_iff₀ hlam0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hx0]
  have hT2 : Real.exp 16 + 1 ≤ T := le_trans (Real.add_one_le_exp _) hT
  have hG : Real.log (T + 3) + 5 ≤ 2 * L := by
    have h1 : Real.log (T + 3) ≤ Real.log 2 + L := by
      rw [hLdef, ← Real.log_mul (by norm_num) hTpos.ne']
      exact Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp (16 : ℝ)])
    have := Real.log_two_lt_d9
    have : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    linarith
  have hB : (Real.log (T + 3) + 5) / Real.log x ≤ 4 * (L / lam) := by
    rw [hℓ, div_le_iff₀ (by linarith), show 4 * (L / lam) * (lam / 2) = 2 * L by field_simp; ring]
    exact hG
  exact ⟨hx1, hℓ, hlam16, hq1, by linarith⟩

/-- **Explicit constant, off the line, both signs**: under RH, for every `T ≥ exp(exp 16)` and
`σ ≥ 1/2 + 16/log log T`, `|log |ζ(σ + iT)|| ≤ 2114 log T / log log T`. -/
theorem abs_log_norm_zeta_le_explicit (hRH : RiemannHypothesis) {T : ℝ}
    (hT : Real.exp (Real.exp 16) ≤ T) {σ : ℝ} (hσ : 1 / 2 + 16 / Real.log (Real.log T) ≤ σ) :
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ 2114 * (Real.log T / Real.log (Real.log T)) := by
  obtain ⟨hx1, hℓ, hlam16, hq1, hsum⟩ := choice_arith hT
  have hℓ8 : 8 ≤ Real.log (Real.sqrt (Real.log T)) := by rw [hℓ]; linarith
  have hσ' : 1 / 2 + 8 / Real.log (Real.sqrt (Real.log T)) ≤ σ := by
    rw [hℓ, show 8 / (Real.log (Real.log T) / 2) = 16 / Real.log (Real.log T) by field_simp; ring]
    exact hσ
  have hT2 : (2 : ℝ) ≤ T := by
    have := Real.add_one_le_exp (Real.exp 16)
    have := Real.add_one_le_exp (16 : ℝ)
    linarith
  have hE := LeanClassics.LogZetaInvRH.abs_log_norm_le_explicit (T := T) hRH
    (fun z hz => norm_logDeriv_le_four hz) hx1 hℓ8 hT2 hσ'
  have e : LeanClassics.SBound.pt T σ = (σ : ℂ) + T * I := rfl
  rw [e] at hE
  nlinarith

/-- **Explicit `1/ζ` bound**: under RH, `log |1/ζ(σ + iT)| ≤ 2114 log T / log log T` and
`|1/ζ(σ + iT)| ≤ exp(2114 log T / log log T)` for `T ≥ exp(exp 16)`, `σ ≥ 1/2 + 16/log log T`. -/
theorem log_norm_inv_zeta_le_explicit (hRH : RiemannHypothesis) {T : ℝ}
    (hT : Real.exp (Real.exp 16) ≤ T) {σ : ℝ} (hσ : 1 / 2 + 16 / Real.log (Real.log T) ≤ σ) :
    Real.log ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ 2114 * (Real.log T / Real.log (Real.log T)) ∧
    ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ Real.exp (2114 * (Real.log T / Real.log (Real.log T))) := by
  have h := abs_log_norm_zeta_le_explicit hRH hT hσ
  have hlam : 0 < Real.log (Real.log T) := by
    have := (choice_arith hT).2.2.1; linarith
  have hσ0 : 1 / 2 < σ := by
    have : 0 < 16 / Real.log (Real.log T) := by positivity
    linarith
  have h0 : riemannZeta (σ + T * I) ≠ 0 :=
    LeanClassics.SBound.zeta_ne_zero_of_half_lt hRH (by simpa using hσ0)
  have hpos : 0 < ‖riemannZeta (σ + T * I)‖ := norm_pos_iff.mpr h0
  have hl : Real.log ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ 2114 * (Real.log T / Real.log (Real.log T)) := by
    rw [norm_inv, Real.log_inv]; exact (neg_le_abs _).trans h
  refine ⟨hl, ?_⟩
  rw [← Real.exp_log (norm_pos_iff.mpr (inv_ne_zero h0))]
  exact Real.exp_le_exp.mpr hl

/-- **Explicit constant on the line** (sharpening #155's existential `C`): under RH,
`log |ζ(1/2 + iT)| ≤ 2113 log T / log log T` for every `T ≥ exp(exp 16)`. -/
theorem log_norm_zeta_half_le_explicit (hRH : RiemannHypothesis) {T : ℝ}
    (hT : Real.exp (Real.exp 16) ≤ T) :
    Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ 2113 * (Real.log T / Real.log (Real.log T)) := by
  obtain ⟨hx1, hℓ, hlam16, hq1, hsum⟩ := choice_arith hT
  have hℓ8 : 8 ≤ Real.log (Real.sqrt (Real.log T)) := by rw [hℓ]; linarith
  have hT2 : (2 : ℝ) ≤ T := by
    have := Real.add_one_le_exp (Real.exp 16)
    have := Real.add_one_le_exp (16 : ℝ)
    linarith
  rcases eq_or_ne (riemannZeta (1 / 2 + T * I)) 0 with hz | h0
  · rw [hz, norm_zero, Real.log_zero]; positivity
  have e : LeanClassics.SBound.pt T (1 / 2) = 1 / 2 + T * I := by simp [LeanClassics.SBound.pt]
  have hE := LeanClassics.LogZetaRH.log_norm_le_explicit (T := T) hRH
    (fun z hz => norm_logDeriv_le_four hz) hx1 hℓ8 hT2 (by rw [e]; exact h0)
  rw [e] at hE
  nlinarith

end LeanClassics.LogZetaExplicitRH
