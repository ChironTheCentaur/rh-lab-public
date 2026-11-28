/- rh-lab attribution notice: this file contains text from another repository.
* two definitions and statement text, verbatim: from AlexKontorovich/PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit a4fb6989b07e9c76b511807ae93e33e25b820e9b,
  files `PrimeNumberTheoremAnd/Defs.lean`, `PrimeNumberTheoremAnd/IEANTN/Dusart.lean`.
  Copyright its contributors (the PrimeNumberTheoremAnd project). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.ThetaCorS

/-!
# PNT+ ready pack, part 1: Dusart Corollary 5.2 (a), (b) and Lemma 5.10 in PNT+'s own statement form

PrimeNumberTheoremAnd (AlexKontorovich/PrimeNumberTheoremAnd, Apache-2.0) states Dusart's explicit estimates in
`PrimeNumberTheoremAnd/IEANTN/Dusart.lean` with `sorry` bodies. At upstream main `a4fb6989` (2026-11-14) four of them
follow from what rh-lab main already proves (`ThetaCorS`, from `LiuHalfPlane`, `RHUpTo 12800` and `CertLowTable`):

| upstream (Dusart.lean line at a4fb6989) | statement | here |
|---|---|---|
| `Dusart.corollary_5_2_a` (235) | `x ≥ 17 → pi x ≥ x / log x` | `corollary_5_2_a` |
| `Dusart.corollary_5_2_b` (246) | `x > 1 → pi x ≤ 1.2551 * (x / log x)` | `corollary_5_2_b` |
| `Dusart.lemma_5_10a` (635) | `k ≥ 4 → nth_prime' k ≤ k * Real.log (nth_prime' k)` | `lemma_5_10a` |
| `Dusart.lemma_5_10b` (644) | `k ≥ 2 → Real.log (nth_prime' k) ≤ Real.log k + Real.log (Real.log k) + 1` | `lemma_5_10b` |

`pi` and `nth_prime'` are copied verbatim from upstream `PrimeNumberTheoremAnd/Defs.lean` (lines 67-68 and 22-23
at a4fb6989). Each theorem's binders and conclusion after our three hypotheses are upstream's text character for
character, elaborated under upstream's own `open Nat Real` (checked by `scripts/pntplus_ready/check_statements.py`
against the upstream snapshot `scripts/pntplus_ready/upstream_a4fb6989.txt`).

The proofs go through `_of` forms that take only the two `π` bounds as hypotheses (`HypGe`, `HypLe`), which are
upstream's own `corollary_5_2_a` and `corollary_5_2_b` with `pi` unfolded. So `lemma_5_10a_of` and `lemma_5_10b_of`
derive upstream's Lemma 5.10 (a), (b) from upstream's Corollary 5.2 (a) alone, with no other input.
-/

noncomputable section

namespace LeanClassics.PNTPlusDusart

/-- Upstream `pi` (PrimeNumberTheoremAnd/Defs.lean): the number of primes `≤ x`. -/
noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊

/-- Upstream `nth_prime'` (PrimeNumberTheoremAnd/Defs.lean): the `n`-th prime, counted from `1`. -/
noncomputable abbrev nth_prime' (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The lower `π` bound: upstream's `corollary_5_2_a` (`ThetaCorS.primeCounting_gt_S` proves it strictly). -/
def HypGe : Prop := ∀ x : ℝ, 17 ≤ x → x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- The upper `π` bound: upstream's `corollary_5_2_b` (`ThetaCorS.primeCounting_lt_S` proves it with `1.25506`). -/
def HypLe : Prop := ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 1.2551 * (x / Real.log x)

/-! ### Small primes -/

lemma nth_prime_three : Nat.nth Nat.Prime 3 = 7 := by
  have h : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)

lemma nth_prime_four : Nat.nth Nat.Prime 4 = 11 := by
  have h : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)

lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)

lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)

lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 := by
  have h : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)

lemma nth_prime_two : Nat.nth Nat.Prime 2 = 5 := by
  have h : Nat.count Nat.Prime 5 = 2 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)

/-! ### `_of` forms: from the two `π` bounds alone -/

theorem corollary_5_2_a_of (hgt : HypGe) {x : ℝ} (hx : x ≥ 17) : pi x ≥ x / Real.log x :=
  hgt x hx

theorem corollary_5_2_b_of (hle : HypLe) {x : ℝ} (hx : x > 1) : pi x ≤ 1.2551 * (x / Real.log x) :=
  hle x hx

/-- `p_k ≤ k log p_k` for `k ≥ 4`, from the lower `π` bound (at `p = p_k ≥ 17`) and three small primes. -/
theorem lemma_5_10a_of (hgt : HypGe) {k : ℕ} (hk : k ≥ 4) :
    (nth_prime' k : ℝ) ≤ k * Real.log (nth_prime' k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [nth_prime', Nat.add_sub_cancel]
  push_cast
  have h3 : 3 ≤ n := by omega
  rcases lt_or_ge n 6 with h6 | h6
  · interval_cases n
    · rw [nth_prime_three]
      have := ThetaDusartPiUpper.le_log_of_lo (q := 7) (r := 7 / 4) (by norm_num) (by decide +kernel)
      push_cast at this ⊢; linarith
    · rw [nth_prime_four]
      have := ThetaDusartPiUpper.le_log_of_lo (q := 11) (r := 11 / 5) (by norm_num) (by decide +kernel)
      push_cast at this ⊢; linarith
    · rw [nth_prime_five]
      have := ThetaDusartPiUpper.le_log_of_lo (q := 13) (r := 13 / 6) (by norm_num) (by decide +kernel)
      push_cast at this ⊢; linarith
  · set p := Nat.nth Nat.Prime n
    have h17 : 17 ≤ p := by
      rw [← nth_prime_six]; exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h6
    have hp : (17 : ℝ) ≤ p := by exact_mod_cast h17
    have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have h := hgt p hp
    rw [Nat.floor_natCast, ThetaDusartPiUpper.primeCounting_nth, div_le_iff₀ hL] at h
    push_cast at h
    exact h

/-- `t ↦ t - log t` is strictly increasing on `[1, ∞)`. -/
lemma sub_log_lt {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : a - Real.log a < b - Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb0 ha0
  have hne : b / a ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq ha0.ne'] at h; linarith
  have h1 := Real.log_lt_sub_one_of_pos hq hne
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have h2 : b / a - 1 ≤ b - a := by
    rw [div_sub_one ha0.ne', div_le_iff₀ ha0]; nlinarith
  linarith

/-- If `L ≤ u + log L` with `u ≥ log 2`, then `L ≤ u + log u + 1`. -/
lemma le_of_le_add_log {L u : ℝ} (hu : Real.log 2 ≤ u) (h : L ≤ u + Real.log L) :
    L ≤ u + Real.log u + 1 := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hu0 : 0 < u := by linarith
  -- `log u ≥ 1 - 1/u ≥ 1 - 1/0.69 > -0.45`, so `M = u + log u + 1 > 1`
  have hlu := Real.one_sub_inv_le_log_of_pos hu0
  have hinv : u⁻¹ ≤ 1 / 0.69 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set M := u + Real.log u + 1 with hM
  have hM1 : 1 ≤ M := by norm_num at hinv; linarith
  by_contra hcon
  push Not at hcon
  have hmono := sub_log_lt hM1 hcon
  -- `log M ≤ log u + 1` because `M ≤ e u` (`log u ≤ u - 1` and `e ≥ 2`)
  have hlogu := Real.log_le_sub_one_of_pos hu0
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hMeu : M ≤ u * Real.exp 1 := by nlinarith
  have hM0 : 0 < M := by linarith
  have hlogM : Real.log M ≤ Real.log u + 1 := by
    have := Real.log_le_log hM0 hMeu
    rwa [Real.log_mul hu0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
  linarith

/-- `log p_k ≤ log k + log log k + 1` for `k ≥ 2`, from `lemma_5_10a_of` (`k ≥ 4`) and two small primes. -/
theorem lemma_5_10b_of (hgt : HypGe) {k : ℕ} (hk : k ≥ 2) :
    Real.log (nth_prime' k) ≤ Real.log k + Real.log (Real.log k) + 1 := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rcases lt_or_ge k 4 with h4 | h4
  · interval_cases k
    · -- `p_2 = 3`: `log 3 ≤ 1.1`, `log log 2 ≥ 1 - 1/log 2 ≥ 1 - 1/0.69`
      have e : nth_prime' 2 = 3 := by simp only [nth_prime']; exact nth_prime_one
      rw [e]
      have h3 := ThetaDusartPiUpper.log_le_of_hi (q := 3) (r := 11 / 10) (by norm_num) (by decide +kernel)
      push_cast at h3 ⊢
      have hll := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < Real.log 2 by linarith)
      have hinv : (Real.log 2)⁻¹ ≤ 1 / 0.69 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      norm_num at hinv; linarith
    · -- `p_3 = 5`: `log 5 ≤ 1.61`, `log 3 ≥ 1.09`, `log log 3 ≥ 1 - 1/1.09`
      have e : nth_prime' 3 = 5 := by simp only [nth_prime']; exact nth_prime_two
      rw [e]
      have h5 := ThetaDusartPiUpper.log_le_of_hi (q := 5) (r := 161 / 100) (by norm_num) (by decide +kernel)
      have h3 := ThetaDusartPiUpper.le_log_of_lo (q := 3) (r := 109 / 100) (by norm_num) (by decide +kernel)
      push_cast at h5 h3 ⊢
      have hll := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < Real.log 3 by linarith)
      have hinv : (Real.log 3)⁻¹ ≤ 1 / 1.09 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      norm_num at hinv; linarith
  · have ha := lemma_5_10a_of hgt h4
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hp2 : (2 : ℝ) ≤ ((nth_prime' k : ℕ) : ℝ) := by exact_mod_cast (Nat.prime_nth_prime _).two_le
    set p : ℝ := ((nth_prime' k : ℕ) : ℝ)
    have hL0 : 0 < Real.log p := Real.log_pos (by linarith)
    have hstep : Real.log p ≤ Real.log k + Real.log (Real.log p) := by
      rw [← Real.log_mul hk0.ne' hL0.ne']
      exact Real.log_le_log (by linarith) ha
    have hu : Real.log 2 ≤ Real.log k :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ k by omega))
    exact le_of_le_add_log hu hstep

/-! ### Upstream's statements, under `LiuHalfPlane`, `RHUpTo 12800` and `CertLowTable`

Everything after the three hypotheses is upstream's text verbatim, under upstream's `open Nat Real`. -/

lemma hypGe_S (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable) :
    HypGe := fun _ hx => (ThetaCorS.primeCounting_gt_S H hT hC hx).le

lemma hypLe_S (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable) :
    HypLe := fun x hx => by
  have h := (ThetaCorS.primeCounting_lt_S H hT hC hx).le
  have hq : 0 ≤ x / Real.log x := div_nonneg (by linarith) (Real.log_nonneg hx.le)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hq)

open Nat Real

theorem corollary_5_2_a (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) {x : ℝ} (hx : x ≥ 17) : pi x ≥ x / log x :=
  corollary_5_2_a_of (hypGe_S H hT hC) hx

theorem corollary_5_2_b (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) {x : ℝ} (hx : x > 1) : pi x ≤ 1.2551 * (x / log x) :=
  corollary_5_2_b_of (hypLe_S H hT hC) hx

theorem lemma_5_10a (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) {k : ℕ} (hk : k ≥ 4) :
    nth_prime' k ≤ k * Real.log (nth_prime' k) :=
  lemma_5_10a_of (hypGe_S H hT hC) hk

theorem lemma_5_10b (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) {k : ℕ} (hk : k ≥ 2) :
    Real.log (nth_prime' k) ≤ Real.log k + Real.log (Real.log k) + 1 :=
  lemma_5_10b_of (hypGe_S H hT hC) hk

end LeanClassics.PNTPlusDusart
