import LeanClassics.LiFormula
import LeanClassics.PartialLiBound
import LeanClassics.PartialLiSums
import LeanClassics.PartialLiNumeric

/-!
Partial Li, rung L3 (problems/partial_li/LEAN_PLAN.md): RH up to height T plus an explicit zero count
gives λ_n > 0 for every n up to an explicit n*. The Lean form of PROOF.md Theorem A, with the constant
changes listed in `PartialLiBound.lean`.

Hypotheses, all explicit:
* `hRH`: every nontrivial zero with |Im ρ| ≤ T has Re ρ = 1/2 (RH(T); Platt–Trudgian: T = 3·10¹²).
* `hN`: for t ≥ e, |Σ_{|Im ρ| ≤ t} m_ρ − 2M(t)| ≤ 2E(t), M t = (t/2π) log(t/2πe), E t = 0.4 log t + 11.
  This is Hasanalizade–Shen–Wong, arXiv:2107.06506 Cor. 1.2, loosened (PROOF.md §1), for the two-sided
  count; it equals 2N(t) because ζ has no zeros on the real segment (0, 1). Imported, not proved here.
* `hcrit`: the criterion e^{n*/(2T²)}·S4two(T)/4 < (4/π²)·(Y²/(1 + Y²))·S2two(Y), a closed-form real
  inequality (rung L4 discharges it at one T).

`two_liCoeff_ge` is the quantitative bound 2λ_n ≥ n²·(positivity − loss); `liCoeff_pos_of_RH_upTo` is the
statement.
-/

open Complex Filter

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

/-- The two-sided zero count Σ_{|Im ρ| ≤ t} m_ρ. -/
def zcount (t : ℝ) : ℝ := ∑ ρ ∈ window t, mult ρ

/-- Pairing each zero with its reflection 1 − ρ̄: Σ m_ρ · pair n ρ = 2λ_n. -/
lemma hasSum_pair (n : ℕ) : HasSum (fun ρ : StripZero => mult ρ * pair n ρ.1) (2 * liCoeff n) := by
  have h2 : HasSum (fun ρ : StripZero => mult (reflZ ρ) * term n (reflZ ρ).1) (liCoeff n) :=
    (Equiv.hasSum_iff (Function.Involutive.toPerm reflZ reflZ_reflZ)).2 (hasSum_li n)
  convert (hasSum_li n).add h2 using 1
  · funext ρ; rw [mult_reflZ]; simp only [pair, term, reflZ]; ring
  · ring

lemma pow_four_abs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

theorem two_liCoeff_ge {n : ℕ} {Y T : ℝ} (hY : Real.exp 1 ≤ Y) (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi)
    (hT : 2 * Real.pi ≤ T) (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2)
    (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) :
    (n : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2two Y -
      Real.exp (n / (2 * T ^ 2)) / 4 * S4two T) ≤ 2 * liCoeff n := by
  have hpi := Real.pi_pos
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he : Real.exp 1 ≤ 2 * Real.pi := by
    linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  have hT0 : 0 < T := by linarith
  set h : StripZero → ℝ := fun ρ => |ρ.1.im|
  have hNf : ∀ t, Nf mult h finite_absIm_le t = zcount t := fun t => rfl
  -- the count bounds of L2, from hN
  have hup : ∀ t, T ≤ t → Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le T ≤
      2 * (Mf t - Mf T + Ef t + Ef T) := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hN t (he.trans (hT.trans ht)))
    have h2 := abs_le.1 (hN T (he.trans hT))
    linarith [h1.2, h2.1]
  have hlo : ∀ t, Y ≤ t → 2 * (Mf t - Mf Y - Ef t - Ef Y) ≤
      Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le Y := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hN t (hY.trans ht))
    have h2 := abs_le.1 (hN Y hY)
    linarith [h1.1, h2.2]
  -- the two zero sums
  set f2 : StripZero → ℝ := fun ρ => if Y < h ρ then mult ρ * (h ρ ^ 2)⁻¹ else 0
  set f4 : StripZero → ℝ := fun ρ => if T < h ρ then mult ρ * (h ρ ^ 4)⁻¹ else 0
  have hs2 : Summable f2 := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_mult_div_normSq.mul_left 2)
    · simp only [f2]; split_ifs
      · have := mult_nonneg ρ; positivity
      · exact le_rfl
    · simp only [f2, h]; split_ifs with hγ
      · have hm := mult_nonneg ρ
        have hg : 1 ≤ ρ.1.im ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) (hY1.trans hγ.le) 2
          rwa [one_pow, sq_abs] at this
        have hn : Complex.normSq ρ.1 ≤ 2 * ρ.1.im ^ 2 := by
          rw [Complex.normSq_apply]
          have := ρ.2.2.1; have := ρ.2.2.2
          nlinarith
        have hn0 : 0 < Complex.normSq ρ.1 := Complex.normSq_pos.2 (ne_zero ρ)
        rw [sq_abs, mul_div_assoc', le_div_iff₀ hn0]
        calc mult ρ * (ρ.1.im ^ 2)⁻¹ * Complex.normSq ρ.1
            ≤ mult ρ * (ρ.1.im ^ 2)⁻¹ * (2 * ρ.1.im ^ 2) :=
              mul_le_mul_of_nonneg_left hn (by positivity)
          _ = 2 * mult ρ := by
              have : ρ.1.im ≠ 0 := by intro h0; rw [h0] at hg; norm_num at hg
              field_simp
      · have := mult_nonneg ρ; have := Complex.normSq_nonneg ρ.1; positivity
  have hS2 := tsum_inv_sq_ge mult h finite_absIm_le mult_nonneg (by linarith : (0 : ℝ) < Y) hlo hs2
  obtain ⟨hs4, hS4⟩ := tsum_inv_pow_four_le mult h finite_absIm_le mult_nonneg hT hup
  -- termwise
  set c := 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2))
  set d := (n : ℝ) ^ 2 / 4 * Real.exp (n / (2 * T ^ 2))
  have hterm : ∀ ρ : StripZero, c * f2 ρ - d * f4 ρ ≤ mult ρ * pair n ρ.1 := fun ρ => by
    have hp := pair_ge ρ.2.2.1 ρ.2.2.2 hY1 hYn hT0 (hRH ρ)
    have hm := mult_nonneg ρ
    have e2 : c * f2 ρ = mult ρ * posT n Y ρ.1 := by
      simp only [f2, posT, h, c]; split_ifs <;> [rw [sq_abs]; skip] <;> ring
    have e4 : d * f4 ρ = mult ρ * lossT n T ρ.1 := by
      simp only [f4, lossT, h, d]; split_ifs <;> [rw [pow_four_abs]; skip] <;> ring
    rw [e2, e4, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hp hm
  have hsum := (hs2.mul_left c).sub (hs4.mul_left d)
  have hle := Summable.tsum_le_tsum hterm hsum (hasSum_pair n).summable
  rw [(hasSum_pair n).tsum_eq, (hs2.mul_left c).tsum_sub (hs4.mul_left d), tsum_mul_left,
    tsum_mul_left] at hle
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := by positivity
  have h2 := mul_le_mul_of_nonneg_left hS2 hc
  have h4 := mul_le_mul_of_nonneg_left hS4 hd
  have e : (n : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2two Y -
      Real.exp (n / (2 * T ^ 2)) / 4 * S4two T) = c * S2two Y - d * S4two T := by
    simp only [c, d]; ring
  linarith

/-- **Partial Li (Lean form of PROOF.md Theorem A).** RH up to T, the explicit zero count, and the closed-form
criterion at n* give λ_n > 0 for every 1 ≤ n ≤ n*. -/
theorem liCoeff_pos_of_RH_upTo {nstar : ℕ} {Y T : ℝ} (hY : Real.exp 1 ≤ Y)
    (hYn : nstar * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 2 * Real.pi ≤ T)
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2)
    (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t)
    (hcrit : Real.exp (nstar / (2 * T ^ 2)) / 4 * S4two T <
      4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2two Y)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ nstar) : 0 < liCoeff n := by
  have hpi := Real.pi_pos
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hden : 0 < Y ^ 2 - 1 / 4 := by nlinarith
  have hnR : (n : ℝ) ≤ nstar := by exact_mod_cast hn
  have hYn' : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnR (by linarith)) hden.le) hYn
  have hT0 : 0 < T := by linarith
  have hS4 : 0 < S4two T := by
    have hl : Real.log (2 * Real.pi) ≤ Real.log T := Real.log_le_log (by positivity) hT
    have hl0 : 0 < Real.log T := Real.log_pos (by linarith [Real.pi_gt_three])
    unfold S4two
    have : 0 < (Real.log T - Real.log (2 * Real.pi)) / 3 + 1 / 9 := by linarith
    positivity
  have hX : Real.exp (n / (2 * T ^ 2)) ≤ Real.exp (nstar / (2 * T ^ 2)) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right hnR (by positivity))
  have hmain := two_liCoeff_ge hY hYn' hT hRH hN
  have h4 := mul_le_mul_of_nonneg_right hX hS4.le
  have hpos : 0 < 4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2two Y -
      Real.exp (n / (2 * T ^ 2)) / 4 * S4two T := by
    have e1 : Real.exp (n / (2 * T ^ 2)) / 4 * S4two T = Real.exp (n / (2 * T ^ 2)) * S4two T / 4 := by ring
    have e2 : Real.exp (nstar / (2 * T ^ 2)) / 4 * S4two T =
        Real.exp (nstar / (2 * T ^ 2)) * S4two T / 4 := by ring
    rw [e2] at hcrit; rw [e1]; linarith
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  have := mul_pos hn2 hpos
  linarith

/-- **Partial Li at T = 3·10¹² (rung L4).** If every nontrivial zero with |Im ρ| ≤ 3·10¹² is on the critical
line (Platt–Trudgian 2021) and the explicit zero count `hN` holds (Hasanalizade–Shen–Wong), then λ_n > 0 for
every 1 ≤ n ≤ 4.86·10²⁶ (= 54·T², about 1.88·T² log T). -/
theorem liCoeff_pos_of_RH_3e12
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2)
    (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 486 * 10 ^ 24) : 0 < liCoeff n := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hY : Real.exp 1 ≤ Ypl := by
    have := Real.exp_one_lt_d9
    unfold Ypl; norm_num at this ⊢; linarith
  have hYn : (nstarPl : ℝ) * Ypl / (Ypl ^ 2 - 1 / 4) ≤ Real.pi := by
    have hY2 : (10 : ℝ) ^ 52 ≤ Ypl ^ 2 := by
      have h : (10 : ℝ) ^ 26 ≤ Ypl := by unfold Ypl; norm_num
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ Ypl ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have hden : 0 < Ypl ^ 2 - 1 / 4 := by nlinarith
    have hn : (nstarPl : ℝ) = 3.14159 * Ypl := by unfold nstarPl Ypl; push_cast; ring
    rw [div_le_iff₀ hden, hn]
    nlinarith
  have hT : 2 * Real.pi ≤ Tpl := by unfold Tpl; linarith
  exact liCoeff_pos_of_RH_upTo hY hYn hT (by simpa [Tpl] using hRH) hN crit_pl hn1
    (by unfold nstarPl; exact hn)

end LeanClassics.PartialLi
