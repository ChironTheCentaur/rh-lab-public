import Mathlib

/-!
# Nicolas's criterion: the statement, restated from `LeanClassics.Nicolas`

This package is built on Lean v4.33.1 (the toolchain of kimihiro64/Robin1984), so it cannot import
`problems/lean_classics` (Lean v4.33.0-rc2, Mathlib 51e6992e). The four definitions below are copied
**verbatim** from `LeanClassics/Nicolas.lean` (rh-lab 61ccf0b4, lines 36-50), together with the proof of
`nicolasStatement_iff` (`NicolasStatement ↔ ∀ x ≥ 2, f(x) < 1`) and the lemmas it uses. The only
change is the namespace and a local copy of `Gronwall.mertensProd`.

`N_k` is `primorialK k = ∏_{i < k} Nat.nth Nat.Prime i` (so `N_1 = 2`), `φ` is `Nat.totient`,
`γ` is `Real.eulerMascheroniConstant`, `θ` is Mathlib's `Chebyshev.theta`.
-/

open Real Finset

noncomputable section

namespace NicolasRH

/-- `N_k`, the product of the first `k` primes (`N_0 = 1`, `N_1 = 2`, `N_2 = 6`). -/
def primorialK (k : ℕ) : ℕ := ∏ i ∈ range k, Nat.nth Nat.Prime i

/-- Nicolas's inequality at `N_k`: `e^γ log log N_k < N_k / φ(N_k)`. -/
def NicolasIneq (k : ℕ) : Prop :=
  exp eulerMascheroniConstant * log (log (primorialK k)) <
    (primorialK k : ℝ) / (primorialK k).totient

/-- The right-hand side of Nicolas's criterion: the inequality at every `N_k`, `k ≥ 1`. -/
def NicolasStatement : Prop := ∀ k, 1 ≤ k → NicolasIneq k

/-- Nicolas's function `f(x) = e^γ log θ(x) ∏_{p ≤ x} (1 − 1/p)`. -/
def nicolasFunction (x : ℝ) : ℝ :=
  exp eulerMascheroniConstant * log (Chebyshev.theta x) *
    ∏ p ∈ Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))

/-- `∏_{p ≤ x} (1 − 1/p)⁻¹` (copy of `LeanClassics.Gronwall.mertensProd`). -/
def mertensProd (x : ℝ) : ℝ := ∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹

lemma primes_infinite : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma nth_prime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite primes_infinite i

lemma nth_prime_injective : Function.Injective (Nat.nth Nat.Prime) :=
  (Nat.nth_strictMono primes_infinite).injective

/-- The primes `≤ m` are the first `π(m)` primes. -/
theorem primesLE_eq_image (m : ℕ) :
    Nat.primesLE m = (range (Nat.primeCounting m)).image (Nat.nth Nat.Prime) := by
  ext p
  simp only [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hpm, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    rw [Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_strict_mono hp hpm
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, nth_prime_prime i⟩
    rw [Nat.primeCounting, Nat.primeCounting'] at hi
    exact Nat.nth_lt_of_lt_count hi

/-- Mathlib's `primorial m` (product of the primes `≤ m`) is `N_{π(m)}`. -/
theorem primorial_eq_primorialK (m : ℕ) : primorial m = primorialK (Nat.primeCounting m) := by
  rw [primorialK, primorial_eq_prod_primesLE, primesLE_eq_image,
    prod_image fun i _ j _ h => nth_prime_injective h]

/-- `π(p_k) = k + 1` (`p_0 = 2`). -/
lemma primeCounting_nth (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
    Nat.count_nth_of_infinite primes_infinite, if_pos (nth_prime_prime k)]

/-- `n / φ(n) = ∏_{p ∣ n} (1 − 1/p)⁻¹`. -/
theorem div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
  have hQ := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at hQ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hQ, prod_inv_distrib, div_mul_eq_div_div, div_self hn0, one_div]
  simp only [one_div]

lemma inv_one_sub_pos {p : ℕ} (hp : p.Prime) : 0 < (1 - 1 / (p : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  exact inv_pos.mpr (by linarith)

lemma prod_one_sub_eq (x : ℝ) :
    ∏ p ∈ Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ)) = (mertensProd x)⁻¹ := by
  rw [mertensProd, prod_inv_distrib, inv_inv]

lemma mertensProd_pos (x : ℝ) : 0 < mertensProd x :=
  prod_pos fun _ hp => inv_one_sub_pos (mem_filter.mp hp).2

lemma filter_Icc_eq_primesLE (m : ℕ) : (Icc 0 m).filter Nat.Prime = Nat.primesLE m := by
  ext p
  simp [Nat.primesLE, Nat.primesBelow]

/-- For `m = ⌊x⌋₊`: `N_{π(m)} / φ(N_{π(m)}) = ∏_{p ≤ x} (1 − 1/p)⁻¹`. -/
lemma primorialK_div_totient_eq_mertensProd (x : ℝ) :
    (primorialK (Nat.primeCounting ⌊x⌋₊) : ℝ) / (primorialK (Nat.primeCounting ⌊x⌋₊)).totient =
      mertensProd x := by
  rw [← primorial_eq_primorialK, div_totient_eq_prod (primorial_ne_zero _),
    primeFactors_primorial, mertensProd, filter_Icc_eq_primesLE]

/-- For `m = ⌊x⌋₊`: `log N_{π(m)} = θ(x)`. -/
lemma log_primorialK_eq_theta (x : ℝ) :
    log (primorialK (Nat.primeCounting ⌊x⌋₊)) = Chebyshev.theta x := by
  rw [← primorial_eq_primorialK, Chebyshev.theta_eq_log_primorial]

/-- Nicolas's inequality at `N_{π(x)}` is `f(x) < 1`. -/
theorem nicolasIneq_iff (x : ℝ) :
    NicolasIneq (Nat.primeCounting ⌊x⌋₊) ↔ nicolasFunction x < 1 := by
  rw [NicolasIneq, primorialK_div_totient_eq_mertensProd, log_primorialK_eq_theta,
    nicolasFunction, prod_one_sub_eq, ← div_eq_mul_inv, div_lt_one (mertensProd_pos x)]

/-- **Nicolas's criterion, right-hand side**: the inequality at every `N_k` (`k ≥ 1`) is
`f(x) < 1` for every `x ≥ 2`. -/
theorem nicolasStatement_iff : NicolasStatement ↔ ∀ x : ℝ, 2 ≤ x → nicolasFunction x < 1 := by
  constructor
  · intro h x hx
    rw [← nicolasIneq_iff]
    apply h
    have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    calc 1 = Nat.primeCounting 2 := by decide
      _ ≤ Nat.primeCounting ⌊x⌋₊ := Nat.monotone_primeCounting h2
  · intro h k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hx := h (Nat.nth Nat.Prime j) (by exact_mod_cast (nth_prime_prime j).two_le)
    rw [← nicolasIneq_iff, Nat.floor_natCast, primeCounting_nth] at hx
    exact hx

end NicolasRH
