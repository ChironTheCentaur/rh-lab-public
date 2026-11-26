import LeanClassics.PiLiOmega
import LeanClassics.Abscissa

/-!
# `π(x) − Li(x)` is `Ω±(x^θ)` below the real part of any zero; if RH fails it changes sign

With `Li(x) = ∫₂ˣ dt/log t` (as in `PiCriterion`) and `π(n)` Mathlib's `Nat.primeCounting`:

* `riemannZeta_ne_zero_of_lower`, `riemannZeta_ne_zero_of_upper`: a one-sided bound
  `π(n) − Li(n) ≥ −C n^θ` (`0 ≤ θ < 1`), or `π(n) − Li(n) ≤ C n^θ` (`1/2 < θ < 1`), for all large
  `n` rules out zeros of ζ with `Re s > θ`.
* `zeroFreeRight_of_lower`, `zeroFreeRight_of_upper`: the same for every line `b` (one-sided
  `O(n^{b+δ})` for every `δ > 0` ⇒ `SBMGen.ZeroFreeRight b`, i.e. `Θ ≤ b`); the upper form needs
  `b ≥ 1/2`.
* `primeCounting_sub_Li_omega_minus_of_zero`, `primeCounting_sub_Li_omega_plus_of_zero`: if
  `ζ(ρ) = 0` and `θ < Re ρ`, then `π(n) − Li(n) < −c n^θ` for infinitely many `n` (every `c`, `θ ≥ 0`),
  and `π(n) − Li(n) > c n^θ` for infinitely many `n` when `Re ρ > 1/2`.
* `primeCounting_sub_Li_omega_minus`: unconditionally `π(n) − Li(n) = Ω₋(n^θ)` for `θ < 1/2`
  (a zero on the critical line, `Hardy`); in particular `π(n) < Li(n)` infinitely often.
* `primeCounting_sub_Li_omega_pm_of_not_RH`, `primeCounting_sub_Li_sign_change_of_not_RH`: if RH fails,
  `π(n) − Li(n) = Ω±(n^θ)` for some `θ > 1/2`, so `π(n) − Li(n)` changes sign infinitely often. This is
  the RH-false half of Littlewood's 1914 theorem; the RH-true half is not proved here.

Proof. `Π(n) − π(n) = ∑_{p^k ≤ n, k ≥ 2} 1/k` lies in `[0, (ψ(n) − θ(n))/log 2]`, and Mathlib's
`Chebyshev.psi_sub_theta_le` bounds that by `2√n log n/log 2`; `0 ≤ S(n) − Li(n) ≤ 1/log 2` by
comparing the sum with the integral of the decreasing `1/log t`. So a one-sided bound for `π − Li`
gives one for `Π − S` (the lower side for free, the upper side at the cost of `√n log n`, which is
`O(n^θ)` only for `θ > 1/2`), and `PiLiOmega.riemannZeta_ne_zero_of_bound` applies.
-/

open Filter Topology

noncomputable section

namespace LeanClassics.PiLiOmegaPM

open LeanClassics.PiLiOmega (Pi S riemannZeta_ne_zero_of_bound)
open LeanClassics.SBMGen (ZeroFreeRight)
open ArithmeticFunction (vonMangoldt)

/-- `Li(x) = ∫₂ˣ dt/log t`. -/
def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-! ### `Π − π` -/

lemma primeCounting_eq_sum (n : ℕ) :
    (Nat.primeCounting n : ℝ) = ∑ k ∈ Finset.Icc 1 n, if k.Prime then (1 : ℝ) else 0 := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE, Nat.primesBelow_eq_filter_range,
    Finset.card_filter]
  push_cast
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.not_prime_zero, if_false, zero_add]
  rfl

lemma Pi_sub_primeCounting_eq (n : ℕ) :
    Pi n - Nat.primeCounting n =
      ∑ k ∈ Finset.Icc 1 n, if k.Prime then 0 else vonMangoldt k / Real.log k := by
  rw [primeCounting_eq_sum, Pi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hk,
      div_self (Real.log_pos (by exact_mod_cast hk.one_lt)).ne', sub_self]
  · ring

lemma Pi_sub_primeCounting_nonneg (n : ℕ) : 0 ≤ Pi n - Nat.primeCounting n := by
  rw [Pi_sub_primeCounting_eq]
  refine Finset.sum_nonneg fun k hk => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.1 hk).1))

lemma Pi_sub_primeCounting_le (n : ℕ) :
    Pi n - Nat.primeCounting n ≤ (Chebyshev.psi n - Chebyshev.theta n) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt : Chebyshev.psi n - Chebyshev.theta n =
      ∑ k ∈ Finset.Icc 1 n, if k.Prime then 0 else (vonMangoldt k : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    have : Finset.Ioc 0 n = Finset.Icc 1 n := by ext k; simp; omega
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp_all
  rw [Pi_sub_primeCounting_eq, hpt, Finset.sum_div]
  refine Finset.sum_le_sum fun k hk => ?_
  split_ifs
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp
    have hk2 : (2 : ℝ) ≤ k := by
      have := (Finset.mem_Icc.1 hk).1; exact_mod_cast (show 2 ≤ k by omega)
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hl2
      (Real.log_le_log (by norm_num) hk2)

lemma Pi_sub_primeCounting_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Pi n - Nat.primeCounting n ≤ 2 * √n * Real.log n / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (Pi_sub_primeCounting_le n).trans ?_
  gcongr
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

/-! ### `S − Li` -/

lemma S_eq_sum_range {n : ℕ} (hn : 2 ≤ n) :
    S n = ∑ i ∈ Finset.range (n - 2 + 1), 1 / Real.log (2 + (i : ℝ)) := by
  have h1 : Finset.Icc 1 n = insert 1 (Finset.Ico 2 (n + 1)) := by
    ext k; simp; omega
  rw [S, h1, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one, div_zero, zero_add,
    Finset.sum_Ico_eq_sum_range, show n + 1 - 2 = n - 2 + 1 by omega]
  push_cast; rfl

lemma S_sub_Li {n : ℕ} (hn : 2 ≤ n) : 0 ≤ S n - Li n ∧ S n - Li n ≤ 1 / Real.log 2 := by
  set m := n - 2 with hm
  set f : ℝ → ℝ := fun t => 1 / Real.log t with hf
  have hnm : (n : ℝ) = 2 + m := by rw [hm]; push_cast [Nat.cast_sub hn]; ring
  have hanti : AntitoneOn f (Set.Icc 2 (2 + (m : ℝ))) := by
    intro x hx y hy hxy
    have hx0 : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    exact one_div_le_one_div_of_le hx0 (Real.log_le_log (by linarith [hx.1]) hxy)
  have hI1 := hanti.integral_le_sum
  have hI2 := hanti.sum_le_integral
  have hS := S_eq_sum_range hn
  rw [← hm] at hS
  have hLi : Li n = ∫ x in (2 : ℝ)..2 + m, f x := by rw [Li, hnm]
  have hfn : 0 ≤ f (2 + m) := one_div_nonneg.mpr (Real.log_nonneg (by linarith))
  rw [Finset.sum_range_succ] at hS
  have hS' := S_eq_sum_range hn
  rw [← hm, Finset.sum_range_succ'] at hS'
  simp only [Nat.cast_zero, add_zero] at hS'
  constructor
  · rw [hLi, hS]; linarith
  · rw [hLi, hS']; push_cast at hI2 ⊢
    have : ∑ i ∈ Finset.range m, 1 / Real.log (2 + ((i : ℝ) + 1)) =
        ∑ i ∈ Finset.range m, f (2 + ((i + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_; simp [hf]
    linarith

/-! ### One-sided bounds rule out zeros -/

lemma one_le_rpow {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 ≤ θ) : 1 ≤ (n : ℝ) ^ θ :=
  Real.one_le_rpow (by exact_mod_cast hn) hθ

/-- A lower bound `π(n) − Li(n) ≥ −C n^θ` (`0 ≤ θ < 1`) rules out zeros with `Re s > θ`. -/
theorem riemannZeta_ne_zero_of_lower {θ C : ℝ} {N₀ : ℕ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (h : ∀ n, N₀ ≤ n → -(C * (n : ℝ) ^ θ) ≤ Nat.primeCounting n - Li n) {s : ℂ}
    (hs : θ < s.re) : riemannZeta s ≠ 0 := by
  refine riemannZeta_ne_zero_of_bound (c := |C| + 1 / Real.log 2) (N₀ := N₀ + 2) (ε := 1)
    one_ne_zero hθ0 hθ (fun n hn => ?_) hs
  have h1 := h n (by omega)
  have h2 := Pi_sub_primeCounting_nonneg n
  have h3 := (S_sub_Li (show 2 ≤ n by omega)).2
  have hpow := one_le_rpow (show 1 ≤ n by omega) hθ0
  have h4 : C * (n : ℝ) ^ θ ≤ |C| * (n : ℝ) ^ θ :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h5 : 1 / Real.log 2 ≤ 1 / Real.log 2 * (n : ℝ) ^ θ :=
    le_mul_of_one_le_right (by positivity) hpow
  rw [add_mul, one_mul]
  linarith

/-- `√n log n ≤ n^θ/(θ − 1/2)` for `θ > 1/2`. -/
lemma sqrt_mul_log_le {n : ℕ} {θ : ℝ} (hθ : 1 / 2 < θ) :
    √n * Real.log n ≤ (n : ℝ) ^ θ / (θ - 1 / 2) := by
  have hδ : 0 < θ - 1 / 2 := by linarith
  have h := Real.log_le_rpow_div (Nat.cast_nonneg n) hδ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc √n * Real.log n ≤ √n * ((n : ℝ) ^ (θ - 1 / 2) / (θ - 1 / 2)) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = (n : ℝ) ^ θ / (θ - 1 / 2) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc', ← Real.rpow_add hn0]; ring_nf

/-- An upper bound `π(n) − Li(n) ≤ C n^θ` (`1/2 < θ < 1`) rules out zeros with `Re s > θ`. -/
theorem riemannZeta_ne_zero_of_upper {θ C : ℝ} {N₀ : ℕ} (hθ0 : 1 / 2 < θ) (hθ : θ < 1)
    (h : ∀ n, N₀ ≤ n → (Nat.primeCounting n : ℝ) - Li n ≤ C * (n : ℝ) ^ θ) {s : ℂ}
    (hs : θ < s.re) : riemannZeta s ≠ 0 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < θ - 1 / 2 := by linarith
  refine riemannZeta_ne_zero_of_bound
    (c := |C| + 2 / (Real.log 2 * (θ - 1 / 2))) (N₀ := N₀ + 2) (ε := -1)
    (by norm_num) (by linarith) hθ (fun n hn => ?_) hs
  have h1 := h n (by omega)
  have h2 := Pi_sub_primeCounting_le_sqrt (show 1 ≤ n by omega)
  have h3 := (S_sub_Li (show 2 ≤ n by omega)).1
  have h4 : C * (n : ℝ) ^ θ ≤ |C| * (n : ℝ) ^ θ :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h5 : 2 * √n * Real.log n / Real.log 2 ≤ 2 / (Real.log 2 * (θ - 1 / 2)) * (n : ℝ) ^ θ := by
    have := sqrt_mul_log_le (n := n) hθ0
    rw [show 2 * √n * Real.log n / Real.log 2 = 2 / Real.log 2 * (√n * Real.log n) by ring,
      show 2 / (Real.log 2 * (θ - 1 / 2)) * (n : ℝ) ^ θ =
        2 / Real.log 2 * ((n : ℝ) ^ θ / (θ - 1 / 2)) by field_simp]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [add_mul]
  linarith

/-! ### Every line `b` -/

lemma rpow_le_rpow_max {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

/-- **Lower one-sided bounds, every line `b`.** If for every `δ > 0`,
`π(n) − Li(n) ≥ −C n^{b+δ}` for all large `n`, then ζ has no zeros with `Re s > b`. -/
theorem zeroFreeRight_of_lower (b : ℝ)
    (h : ∀ δ > 0, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      -(C * (n : ℝ) ^ (b + δ)) ≤ Nat.primeCounting n - Li n) : ZeroFreeRight b := by
  have key : ∀ θ : ℝ, max b 0 < θ → θ < 1 → ZeroFreeRight θ := by
    intro θ hθb hθ1 s hs
    by_contra hlt
    obtain ⟨C, N₀, hC⟩ := h (θ - b) (by linarith [le_max_left b 0])
    refine riemannZeta_ne_zero_of_lower (θ := θ) (C := C) (N₀ := N₀)
      (by linarith [le_max_right b 0]) hθ1 (fun n hn => ?_) (not_le.mp hlt) hs
    have := hC n hn
    rwa [show b + (θ - b) = θ by ring] at this
  by_cases hb : b < 1 / 2
  · exfalso
    set θ := (max b 0 + 1 / 2) / 2
    have hmax : max b 0 < 1 / 2 := max_lt hb (by norm_num)
    exact Abscissa.not_zeroFreeRight_of_lt_half (b := θ) (by simp only [θ]; linarith)
      (key θ (by simp only [θ]; linarith) (by simp only [θ]; linarith))
  · push Not at hb
    refine Abscissa.zeroFreeRight_of_forall_gt fun b' hb' => ?_
    rcases lt_or_ge b' 1 with h1 | h1
    · exact key b' (by rw [max_eq_left (by linarith)]; exact hb') h1
    · exact Abscissa.zeroFreeRight_of_one_le h1

/-- **Upper one-sided bounds, every line `b ≥ 1/2`.** If for every `δ > 0`,
`π(n) − Li(n) ≤ C n^{b+δ}` for all large `n`, then ζ has no zeros with `Re s > b`. -/
theorem zeroFreeRight_of_upper (b : ℝ) (hb : 1 / 2 ≤ b)
    (h : ∀ δ > 0, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      (Nat.primeCounting n : ℝ) - Li n ≤ C * (n : ℝ) ^ (b + δ)) : ZeroFreeRight b := by
  refine Abscissa.zeroFreeRight_of_forall_gt fun θ hθ => ?_
  rcases lt_or_ge θ 1 with hθ1 | hθ1
  · intro s hs
    by_contra hlt
    obtain ⟨C, N₀, hC⟩ := h (θ - b) (by linarith)
    refine riemannZeta_ne_zero_of_upper (θ := θ) (C := C) (N₀ := N₀) (by linarith) hθ1
      (fun n hn => ?_) (not_le.mp hlt) hs
    have := hC n hn
    rwa [show b + (θ - b) = θ by ring] at this
  · exact Abscissa.zeroFreeRight_of_one_le hθ1

/-! ### Ω± from a zero -/

lemma re_lt_one_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ

/-- If `ζ(ρ) = 0`, `0 ≤ θ < Re ρ` and `c` is real, then `π(n) − Li(n) < −c n^θ` for infinitely
many `n`. -/
theorem primeCounting_sub_Li_omega_minus_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < ρ.re) (c : ℝ) :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) - Li n < -(c * (n : ℝ) ^ θ) := by
  intro hev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact riemannZeta_ne_zero_of_lower (θ := θ) (C := c) (N₀ := N₀) hθ0
    (hθ.trans (re_lt_one_of_zero hρ)) (fun n hn => not_lt.mp (hN₀ n hn)) hθ hρ

/-- If `ζ(ρ) = 0` with `Re ρ > 1/2`, `θ < Re ρ` and `c` is real, then `π(n) − Li(n) > c n^θ` for
infinitely many `n`. -/
theorem primeCounting_sub_Li_omega_plus_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0)
    (hρ2 : 1 / 2 < ρ.re) {θ : ℝ} (hθ : θ < ρ.re) (c : ℝ) :
    ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < (Nat.primeCounting n : ℝ) - Li n := by
  intro hev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  set θ' := max θ ((1 / 2 + ρ.re) / 2) with hθ'
  have hθ'1 : 1 / 2 < θ' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hθ'ρ : θ' < ρ.re := max_lt hθ (by linarith)
  refine riemannZeta_ne_zero_of_upper (θ := θ') (C := |c|) (N₀ := N₀ + 1) hθ'1
    (hθ'ρ.trans (re_lt_one_of_zero hρ)) (fun n hn => ?_) hθ'ρ hρ
  have h1 := not_lt.mp (hN₀ n (by omega))
  have h2 : c * (n : ℝ) ^ θ ≤ |c| * (n : ℝ) ^ θ :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have h3 : |c| * (n : ℝ) ^ θ ≤ |c| * (n : ℝ) ^ θ' :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_max (by omega) (le_max_left _ _)) (abs_nonneg c)
  linarith

/-- **Unconditionally**, for `0 ≤ θ < 1/2` and every `c`, `π(n) − Li(n) < −c n^θ` for infinitely
many `n` (a zero on the critical line). -/
theorem primeCounting_sub_Li_omega_minus {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (c : ℝ) :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) - Li n < -(c * (n : ℝ) ^ θ) := by
  obtain ⟨ρ, hρ, hρre⟩ := Abscissa.exists_zero_re_half
  exact primeCounting_sub_Li_omega_minus_of_zero hρ hθ0 (by rw [hρre]; exact hθ) c

/-- **Unconditionally**, `π(n) < Li(n)` for infinitely many `n`. -/
theorem primeCounting_lt_Li_frequently : ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n := by
  refine (primeCounting_sub_Li_omega_minus le_rfl (by norm_num) 0).mono fun n hn => ?_
  simp at hn; linarith

/-- If RH fails, some zero has real part `> 1/2`. -/
lemma exists_zero_re_gt_half_of_not_RH (h : ¬ RiemannHypothesis) :
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 1 / 2 < ρ.re := by
  have hΘ : 1 / 2 < Abscissa.zeroAbscissa := lt_of_le_of_ne Abscissa.half_le_zeroAbscissa
    fun he => h (Abscissa.riemannHypothesis_iff_zeroAbscissa_eq_half.mpr he.symm)
  set b := (1 / 2 + Abscissa.zeroAbscissa) / 2
  have hnot : ¬ ZeroFreeRight b := fun hz => by
    have := (Abscissa.zeroFreeRight_iff_zeroAbscissa_le b).mp hz
    simp only [b] at this; linarith
  simp only [ZeroFreeRight, not_forall, not_le] at hnot
  obtain ⟨ρ, hρ, hre⟩ := hnot
  exact ⟨ρ, hρ, by simp only [b] at hre; linarith⟩

/-- **If RH fails**, `π(n) − Li(n) = Ω±(n^θ)` for some `θ > 1/2`. -/
theorem primeCounting_sub_Li_omega_pm_of_not_RH (h : ¬ RiemannHypothesis) :
    ∃ θ : ℝ, 1 / 2 < θ ∧ ∀ c : ℝ,
      (∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < (Nat.primeCounting n : ℝ) - Li n) ∧
      (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) - Li n < -(c * (n : ℝ) ^ θ)) := by
  obtain ⟨ρ, hρ, hre⟩ := exists_zero_re_gt_half_of_not_RH h
  refine ⟨(1 / 2 + ρ.re) / 2, by linarith, fun c => ⟨?_, ?_⟩⟩
  · exact primeCounting_sub_Li_omega_plus_of_zero hρ hre (by linarith) c
  · exact primeCounting_sub_Li_omega_minus_of_zero hρ (by linarith) (by linarith) c

/-- **Littlewood's sign changes, RH-false case.** If RH fails, `π(n) > Li(n)` for infinitely many
`n` and `π(n) < Li(n)` for infinitely many `n`. -/
theorem primeCounting_sub_Li_sign_change_of_not_RH (h : ¬ RiemannHypothesis) :
    (∃ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n) ∧
      (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n) := by
  obtain ⟨θ, -, hθ⟩ := primeCounting_sub_Li_omega_pm_of_not_RH h
  obtain ⟨h1, -⟩ := hθ 0
  refine ⟨h1.mono fun n hn => ?_, primeCounting_lt_Li_frequently⟩
  simp at hn; linarith

end LeanClassics.PiLiOmegaPM
