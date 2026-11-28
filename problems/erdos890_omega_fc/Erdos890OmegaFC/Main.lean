/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `erdos_890.variants.omega_limsup`, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjectures/ErdosProblems/890.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import Mathlib
import LeanClassics.RobinMertensExplicit

/-!
# Erdős 890, variant `omega_limsup`: `limsup ω(n) · log log n / log n = 1`, in formal-conjectures' wording

`Erdos890OmegaFC.erdos_890.variants.omega_limsup` is, token for token, the statement of
`Erdos890.erdos_890.variants.omega_limsup` in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/890.lean`, commit `ea8e3e19`, category research solved, proof `sorry`), under the
same `open Filter Finset Real` and `open scoped Nat.Prime ArithmeticFunction.omega`. formal-conjectures is on another
Lean toolchain and cannot be imported here.

Proof (classical, unconditional, Chebyshev-level). Write `g n = ω(n) · (log log n / log n)` (a real number; the
EReal product in the statement is the coercion of `g n`).

* Upper half. `ω(n)! ≤ n` for `n ≠ 0` (the prime factors of `n` are `ω(n)` distinct positive integers, so their
  product is at least `ω(n)!`, and it divides `n`), and `k log k − k ≤ log k!` (from `k^k / k! ≤ e^k`). So with
  `L = log n`, `k = ω(n)`: `k log k − k ≤ L`. If `k > y = (1+ε) L / log L`, then
  `k (log k − 1) ≥ y (log y − 1) ≥ (1 + ε/3) L > L` once `log log L` and `1` are below `c log L`,
  `c = ε / (3(1+ε))`. Hence eventually `g n ≤ 1 + ε`.
* Lower half. At the primorial `N = m#`, `ω(N) = π(m)`, `log N = θ(m)`, and `π(m) log m ≥ θ(m)`, so
  `g N ≥ log θ(m) / log m ≥ 1 − log 3 / log m` by `θ(m) ≥ m/3` for `m ≥ 2000`
  (`LeanClassics.RobinMertensExplicit.theta_ge_third`, from Mathlib's `Chebyshev.psi_ge`). Hence `g n ≥ 1 − ε`
  frequently.
-/

open Filter Finset Real
open scoped Nat.Prime ArithmeticFunction.omega

noncomputable section

namespace Erdos890OmegaFC

/-- The real-valued function whose `EReal` coercion is formal-conjectures' sequence. -/
def g (n : ℕ) : ℝ := (ω n : ℝ) * (log (log n) / log n)

theorem omega_eq_card (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- `k` distinct positive integers have product at least `k!`. -/
theorem factorial_card_le_prod (s : Finset ℕ) : (∀ x ∈ s, 0 < x) → s.card.factorial ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h0
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    have ih' := ih (fun x hx => h0 x (mem_insert_of_mem hx))
    have hcard : s.card + 1 ≤ a := by
      have hsub : insert a s ⊆ Icc 1 a := by
        intro x hx
        rw [mem_Icc]
        rcases mem_insert.mp hx with rfl | hx'
        · exact ⟨h0 _ (mem_insert_self _ _), le_rfl⟩
        · exact ⟨h0 x (mem_insert_of_mem hx'), (ha x hx').le⟩
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot, Nat.card_Icc] at this
      omega
    rw [card_insert_of_notMem hnot, prod_insert hnot, Nat.factorial_succ]
    exact Nat.mul_le_mul hcard ih'

/-- `ω(n)! ≤ n` for `n ≠ 0`. -/
theorem factorial_omega_le {n : ℕ} (hn : n ≠ 0) : (ω n).factorial ≤ n := by
  rw [omega_eq_card]
  calc (n.primeFactors.card).factorial ≤ ∏ p ∈ n.primeFactors, p :=
        factorial_card_le_prod _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

/-- `k log k − k ≤ log k!`. -/
theorem mul_log_sub_le_log_factorial (k : ℕ) :
    (k : ℝ) * log k - k ≤ log (k.factorial : ℝ) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  rw [div_le_iff₀ hf] at h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (exp_pos _).ne' hf.ne', Real.log_exp] at hl
  linarith

/-- `log x ≤ c x` eventually, for every `c > 0`. -/
theorem eventually_log_le (c : ℝ) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, log x ≤ c * x := by
  filter_upwards [isLittleO_log_id_atTop.bound hc, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have h0 : 0 ≤ log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, id, abs_of_nonneg (by linarith)] at hx
  exact hx

/-- The analytic core of the upper half, in the variable `L = log n`. -/
theorem upper_aux {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, (k : ℝ) * log k - k ≤ L → (k : ℝ) * (log L / L) ≤ 1 + ε := by
  set c : ℝ := ε / (3 * (1 + ε)) with hc
  have hcpos : 0 < c := by positivity
  have hℓ : ∀ᶠ ℓ : ℝ in atTop, log ℓ ≤ c * ℓ ∧ 1 / c ≤ ℓ :=
    (eventually_log_le c hcpos).and (eventually_ge_atTop _)
  filter_upwards [tendsto_log_atTop.eventually hℓ, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  obtain ⟨hlogℓ, hℓbig⟩ := hL
  set ℓ := log L with hℓdef
  have hcℓ : 1 ≤ c * ℓ := by
    rw [div_le_iff₀ hcpos] at hℓbig
    linarith
  have hℓpos : 0 < ℓ := by
    by_contra h
    push Not at h
    nlinarith
  have hLpos : 0 < L := by linarith
  intro k hk
  by_contra hcon
  push Not at hcon
  -- `(1+ε) L < k ℓ`
  have h1 : (1 + ε) * L < k * ℓ := by
    have h := mul_lt_mul_of_pos_right hcon hLpos
    rwa [mul_assoc, div_mul_cancel₀ _ hLpos.ne'] at h
  set y : ℝ := (1 + ε) * L / ℓ with hy
  have hypos : 0 < y := by positivity
  have hyk : y < k := by rw [hy, div_lt_iff₀ hℓpos]; linarith
  have hyℓ : y * ℓ = (1 + ε) * L := by rw [hy, div_mul_cancel₀ _ hℓpos.ne']
  have hlogy : log y = log (1 + ε) + ℓ - log ℓ := by
    rw [hy, Real.log_div (by positivity) hℓpos.ne', Real.log_mul (by positivity) hLpos.ne']
  have hlog1ε : 0 ≤ log (1 + ε) := Real.log_nonneg (by linarith)
  -- `log y − 1 ≥ ℓ (1 − 2c)`
  have hly : ℓ * (1 - 2 * c) ≤ log y - 1 := by rw [hlogy]; nlinarith
  have hc2 : (1 + ε) * (1 - 2 * c) = 1 + ε / 3 := by
    rw [hc]; field_simp; ring
  have hc1 : 2 * c < 1 := by
    rw [hc, mul_div_assoc', div_lt_one (by positivity)]; linarith
  have hly0 : 0 ≤ log y - 1 := le_trans (by nlinarith) hly
  have hlk : log y ≤ log k := Real.log_le_log hypos hyk.le
  -- `k (log k − 1) ≥ y (log y − 1) ≥ (1 + ε/3) L`
  have hk1 : y * (log y - 1) ≤ k * (log k - 1) :=
    mul_le_mul hyk.le (by linarith) hly0 (by positivity)
  have hk2 : (1 + ε / 3) * L ≤ y * (log y - 1) := by
    have := mul_le_mul_of_nonneg_left hly hypos.le
    calc (1 + ε / 3) * L = (1 + ε) * (1 - 2 * c) * L := by rw [hc2]
      _ = y * (ℓ * (1 - 2 * c)) := by
        rw [show y * (ℓ * (1 - 2 * c)) = (y * ℓ) * (1 - 2 * c) by ring, hyℓ]; ring
      _ ≤ y * (log y - 1) := this
  nlinarith

/-- **Upper half**: for every `ε > 0`, eventually `g n ≤ 1 + ε`. -/
theorem eventually_g_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, g n ≤ 1 + ε := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (upper_aux hε), eventually_ge_atTop 1] with n hn hn1
  apply hn
  have hf := factorial_omega_le (n := n) (by omega)
  have hfR : ((ω n).factorial : ℝ) ≤ n := by exact_mod_cast hf
  have hfpos : (0 : ℝ) < (ω n).factorial := by exact_mod_cast Nat.factorial_pos _
  exact (mul_log_sub_le_log_factorial (ω n)).trans (Real.log_le_log hfpos hfR)

/-- `ω(m#) = π(m)`, the number of primes `≤ m`. -/
theorem omega_primorial (m : ℕ) : ω (primorial m) = (Nat.primesLE m).card := by
  rw [omega_eq_card, primorial, ← Nat.primesLE_eq_filter_range,
    Nat.primeFactors_prod (fun p hp => (Nat.mem_primesLE.mp hp).2)]

/-- `θ(m) ≤ π(m) log m`. -/
theorem theta_le_card_mul_log (m : ℕ) :
    Chebyshev.theta m ≤ (Nat.primesLE m).card * log m := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro p hp
  have hp' := Nat.mem_primesLE.mp hp
  exact Real.log_le_log (by exact_mod_cast hp'.2.pos) (by exact_mod_cast hp'.1)

/-- **Lower bound at primorials**: `g(m#) ≥ 1 − log 3 / log m` for `m ≥ 2000`. -/
theorem g_primorial_ge {m : ℕ} (hm : 2000 ≤ m) : 1 - log 3 / log m ≤ g (primorial m) := by
  have hθ := LeanClassics.RobinMertensExplicit.theta_ge_third hm
  have hlogN : log (primorial m : ℝ) = Chebyshev.theta m := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hmR : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hlogm : 0 < log (m : ℝ) := Real.log_pos (by linarith)
  set T := Chebyshev.theta m with hT
  have hTpos : 0 < T := by linarith
  have hπ := theta_le_card_mul_log m
  rw [← hT] at hπ
  set P : ℝ := ((Nat.primesLE m).card : ℝ) with hP
  -- `log T ≥ log m − log 3`
  have hlogT : log (m : ℝ) - log 3 ≤ log T := by
    rw [← Real.log_div hmpos.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) hθ
  have hlogT0 : 0 ≤ log T := by
    have : log (3 : ℝ) < log m := Real.log_lt_log (by norm_num) (by linarith)
    linarith
  unfold g
  rw [omega_primorial, hlogN, ← hP]
  -- `P (log T / T) ≥ log T / log m`
  have hmain : log T / log m ≤ P * (log T / T) := by
    rw [div_le_iff₀ hlogm]
    calc log T = T * (log T / T) := by field_simp
      _ ≤ (P * log m) * (log T / T) := mul_le_mul_of_nonneg_right hπ (by positivity)
      _ = P * (log T / T) * log m := by ring
  have hstep : 1 - log 3 / log m ≤ log T / log m := by
    rw [one_sub_div hlogm.ne']
    exact div_le_div_of_nonneg_right hlogT hlogm.le
  linarith

/-- **Lower half**: for every `ε > 0`, `g n ≥ 1 − ε` frequently. -/
theorem frequently_g_ge {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n : ℕ in atTop, 1 - ε ≤ g n := by
  rw [frequently_atTop]
  intro a
  set m : ℕ := max 2000 (max (3 * a) ⌈exp (log 3 / ε)⌉₊) with hm
  have hm2000 : 2000 ≤ m := le_max_left _ _
  have hm3a : 3 * a ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmM : ⌈exp (log 3 / ε)⌉₊ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmR : (2000 : ℝ) ≤ m := by exact_mod_cast hm2000
  have hmpos : (0 : ℝ) < m := by linarith
  refine ⟨primorial m, ?_, ?_⟩
  · -- `m# ≥ exp(m/3) ≥ 1 + m/3 > a`
    have hθ := LeanClassics.RobinMertensExplicit.theta_ge_third hm2000
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hθ
    have hNpos : (0 : ℝ) < primorial m := by exact_mod_cast primorial_pos m
    have h1 : exp ((m : ℝ) / 3) ≤ primorial m := by
      rw [← Real.exp_log hNpos]; exact Real.exp_le_exp.mpr hθ
    have h2 := Real.add_one_le_exp ((m : ℝ) / 3)
    have h3 : (3 * a : ℝ) ≤ m := by exact_mod_cast hm3a
    have : (a : ℝ) < primorial m := by linarith
    exact_mod_cast this.le
  · have hlogm : 0 < log (m : ℝ) := Real.log_pos (by linarith)
    have hexp : exp (log 3 / ε) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hmM)
    have hlm : log 3 / ε ≤ log m := by
      rw [← Real.log_exp (log 3 / ε)]; exact Real.log_le_log (exp_pos _) hexp
    have hq : log 3 / log m ≤ ε := by
      rw [div_le_iff₀ hlogm]
      rw [div_le_iff₀ hε] at hlm
      linarith
    linarith [g_primorial_ge hm2000]

/-- **Erdős 890, variant `omega_limsup`** (formal-conjectures' exact statement). -/
theorem erdos_890.variants.omega_limsup :
    limsup (fun n ↦ (ω n : EReal) * (log (log n) / log n)) atTop = 1 := by
  have hfun : (fun n : ℕ ↦ (ω n : EReal) * (log (log n) / log n)) = fun n ↦ ((g n : ℝ) : EReal) := by
    funext n
    rw [g, EReal.coe_mul, EReal.coe_natCast, EReal.coe_div]
  rw [hfun]
  apply le_antisymm
  · by_contra h
    push Not at h
    obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hq1' : (1 : ℝ) < q := by exact_mod_cast hq1
    have hle : limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop ≤ (q : EReal) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_g_le (ε := q - 1) (by linarith)] with n hn
      exact_mod_cast (show g n ≤ q by linarith)
    exact absurd (lt_of_lt_of_le hq2 hle) (lt_irrefl _)
  · by_contra h
    push Not at h
    obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hq2' : q < (1 : ℝ) := by exact_mod_cast hq2
    have hle : (q : EReal) ≤ limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop := by
      refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      refine (frequently_g_ge (ε := 1 - q) (by linarith)).mono fun n hn => ?_
      exact_mod_cast (show q ≤ g n by linarith)
    exact absurd (lt_of_lt_of_le hq1 hle) (lt_irrefl _)

end Erdos890OmegaFC
