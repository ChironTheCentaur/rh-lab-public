/- rh-lab attribution notice: this file contains text from another repository.
* two definitions, bodies verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
  files `FormalConjectures/Wikipedia/ChebyshevBias.lean`, `FormalConjecturesForMathlib/NumberTheory/PrimesInAP.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.PiLiPrime

/-!
# The prime race modulo 4: definitions and the passage to `Σ χ₄(n) Λ(n)/log n`

Rung R1a of the mod-4 Chebyshev-bias ladder (`chebyshev-bias-mod4-2026-11-26/SCOPE.md`).

The race is stated as in google-deepmind/formal-conjectures `9097e2f9`,
`FormalConjectures/Wikipedia/ChebyshevBias.lean`, with `Nat.primeCountingMod` of
`FormalConjecturesForMathlib/NumberTheory/PrimesInAP.lean`; the two definitions below copy those bodies
character for character (under our own namespace, so nothing clashes if Mathlib or formal-conjectures is
imported later).

* `chi4`: formal-conjectures' character `ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)`, a Dirichlet character mod 4;
  `chi4_natCast` gives its values, `chi4_isPrimitive` and `chi4_ne_one`.
* `race n = π(n; 4, 1) − π(n; 4, 3)` (as a real number) equals `Σ_{p ≤ n prime} χ₄(p)` (`race_eq_sum_primes`).
* `PiChi n = Σ_{1 ≤ k ≤ n} χ₄(k) Λ(k)/log k`, the `χ₄`-twist of Riemann's `Π` (`PiLiOmega.Pi`).
* `abs_race_sub_PiChi_le`: `|race n − PiChi n| ≤ Π(n) − π(n)`, for every `n` (the prime powers `p^k`, `k ≥ 2`).
* `exists_abs_race_sub_PiChi_le`: hence `|race n − PiChi n| ≤ C √n / log n` for all large `n`
  (`PiLiPrime.Pi_sub_primeCounting_le`). This is the scale `√x / log x` of the race itself, so the explicit
  formula for `L(s, χ₄)` (through `PiChi`) controls the race up to a bounded normalised error.

No hypothesis. Everything later in the ladder (Ingham's method on `L(s, χ₄)`, Landau's one-sided theorem) works
with `PiChi`; this file is the bridge back to the formal-conjectures statement.
-/

open Filter
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.ChebyshevMod4

open LeanClassics.PiLiOmega (Pi)

/-! ### The formal-conjectures definitions -/

/-- $\pi(x; q, a)$: the number of primes $p \le x$ satisfying $p \equiv a \pmod q$
(formal-conjectures `Nat.primeCountingMod`, body verbatim). -/
def primeCountingMod (x q : ℕ) (a : ZMod q) : ℕ :=
  ((Finset.range (x + 1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a).card

/-- Integers $n \in \mathbb{N}$ where $\pi(n; 4, 3) > \pi(n; 4, 1)$
(formal-conjectures `ChebyshevBias.chebyshevModFourLeadSet`, body verbatim). -/
def chebyshevModFourLeadSet : Set ℕ :=
  {n : ℕ | primeCountingMod n 4 1 < primeCountingMod n 4 3}

/-- formal-conjectures' test: `10 ∈ chebyshevModFourLeadSet` (π(10;4,3) = 2 > 1 = π(10;4,1)). -/
theorem ten_mem_chebyshevModFourLeadSet : 10 ∈ chebyshevModFourLeadSet := by
  change primeCountingMod 10 4 1 < primeCountingMod 10 4 3
  decide

/-- formal-conjectures' test: `5 ∉ chebyshevModFourLeadSet` (π(5;4,3) = 1 = π(5;4,1)). -/
theorem five_notMem_chebyshevModFourLeadSet : 5 ∉ chebyshevModFourLeadSet := by
  change ¬ (primeCountingMod 5 4 1 < primeCountingMod 5 4 3)
  decide

/-! ### The character -/

/-- formal-conjectures' `χ₄`: `ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)`. -/
def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma chi4_apply (a : ZMod 4) : chi4 a = ((ZMod.χ₄ a : ℤ) : ℂ) := rfl

/-- `(n : ZMod 4) = 1 ↔ n % 4 = 1`. -/
lemma natCast_zmod4_eq_one_iff (n : ℕ) : (n : ZMod 4) = 1 ↔ n % 4 = 1 := by
  rw [← ZMod.natCast_mod n 4]
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 4 <;> decide

/-- `(n : ZMod 4) = 3 ↔ n % 4 = 3`. -/
lemma natCast_zmod4_eq_three_iff (n : ℕ) : (n : ZMod 4) = 3 ↔ n % 4 = 3 := by
  rw [← ZMod.natCast_mod n 4]
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 4 <;> decide

/-- `χ₄(n)` as an integer, by `n mod 4`. -/
lemma chi4Int_nat (n : ℕ) :
    ZMod.χ₄ (n : ZMod 4) = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  rw [← ZMod.natCast_mod n 4]
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hn : n % 4 <;> decide

lemma chi4_natCast (n : ℕ) :
    chi4 n = ((if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 : ℤ) : ℂ) := by
  rw [chi4_apply, chi4Int_nat]

/-- The real value `χ₄(n) ∈ {−1, 0, 1}`. -/
def c4 (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

lemma chi4_natCast_eq_c4 (n : ℕ) : chi4 n = (c4 n : ℂ) := by
  rw [chi4_apply, c4]; push_cast; rfl

lemma abs_c4_le_one (n : ℕ) : |c4 n| ≤ 1 := by
  rw [c4, chi4Int_nat]
  split_ifs <;> simp

lemma chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 => χ ((3 : ℕ) : ZMod 4)) h
  have hu : IsUnit ((3 : ℕ) : ZMod 4) := (ZMod.unitOfCoprime 3 (by norm_num : Nat.Coprime 3 4)).isUnit
  rw [chi4_natCast, MulChar.one_apply hu] at h3
  norm_num at h3

/-- `χ₄` is primitive: a character mod 4 that is not principal has conductor 4, since the only proper
divisors are 1 and 2 and every character mod 2 lifts to the principal character mod 4. -/
lemma chi4_isPrimitive : chi4.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd := DirichletCharacter.conductor_dvd_level chi4
  have hc1 : chi4.conductor ≠ 1 := fun h =>
    chi4_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := chi4)).mpr h)
  -- conductor 2: every character mod 2 is principal (`(ZMod 2)ˣ` is trivial), so `χ₄` would be
  have hc2 : chi4.conductor ≠ 2 := by
    intro h2
    have hf := DirichletCharacter.factorsThrough_conductor chi4
    rw [h2] at hf
    obtain ⟨hd, χ₂, hχ₂⟩ := hf
    have h1 : χ₂ = 1 := by
      ext u
      have hu : ∀ v : (ZMod 2)ˣ, v = 1 := by decide
      rw [hu u]; simp
    exact chi4_ne_one (by rw [hχ₂, h1, DirichletCharacter.changeLevel_one])
  have hpos : 0 < chi4.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero chi4)
  have hle : chi4.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : chi4.conductor
  · exact absurd rfl hc1
  · exact absurd rfl hc2
  · exact absurd hdvd (by decide)
  · rfl

/-! ### The race and `Σ χ₄(k) Λ(k)/log k` -/

/-- `π(n; 4, 1) − π(n; 4, 3)`, as a real number. -/
def race (n : ℕ) : ℝ := (primeCountingMod n 4 1 : ℝ) - primeCountingMod n 4 3

/-- `PiChi n = Σ_{1 ≤ k ≤ n} χ₄(k) Λ(k)/log k`. -/
def PiChi (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, c4 k * Λ k / Real.log k

lemma card_filter_eq_sum {s : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ k ∈ s, if P k then (1 : ℝ) else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `race n = Σ_{p ≤ n prime} χ₄(p)`, written over `[1, n]`. -/
lemma race_eq_sum_primes (n : ℕ) :
    race n = ∑ k ∈ Finset.Icc 1 n, if k.Prime then c4 k else 0 := by
  have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  unfold race primeCountingMod
  rw [card_filter_eq_sum, card_filter_eq_sum, hr, Finset.sum_insert h0, Finset.sum_insert h0]
  simp only [Nat.not_prime_zero, false_and, ite_false, zero_add]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [natCast_zmod4_eq_one_iff, natCast_zmod4_eq_three_iff, c4, chi4Int_nat]
  by_cases hp : k.Prime
  · by_cases h1 : k % 4 = 1
    · have h3 : ¬ k % 4 = 3 := by omega
      simp [hp, h1]
    · by_cases h3 : k % 4 = 3
      · simp [hp, h3]
      · simp [hp, h1, h3]
  · simp [hp]

/-- `Π(n) − π(n) = Σ_{1 ≤ k ≤ n, k not prime} Λ(k)/log k`. -/
lemma Pi_sub_primeCounting_eq (n : ℕ) :
    Pi n - Nat.primeCounting n = ∑ k ∈ Finset.Icc 1 n, if k.Prime then 0 else Λ k / Real.log k := by
  have hπ : (Nat.primeCounting n : ℝ) = ∑ k ∈ Finset.Icc 1 n, if k.Prime then (1 : ℝ) else 0 := by
    rw [← card_filter_eq_sum]
    congr 1
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hk, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    · rintro ⟨⟨_, hk⟩, hp⟩; exact ⟨by omega, hp⟩
  rw [hπ, Pi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : k.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, div_self (Real.log_pos (by exact_mod_cast
      hp.one_lt)).ne']
    simp [hp]
  · simp [hp]

/-- **The bridge.** `|π(n; 4, 1) − π(n; 4, 3) − Σ_{k ≤ n} χ₄(k) Λ(k)/log k| ≤ Π(n) − π(n)`. -/
theorem abs_race_sub_PiChi_le (n : ℕ) : |race n - PiChi n| ≤ Pi n - Nat.primeCounting n := by
  rw [race_eq_sum_primes, PiChi, ← Finset.sum_sub_distrib, Pi_sub_primeCounting_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  by_cases hp : k.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, mul_div_assoc, div_self (Real.log_pos
      (by exact_mod_cast hp.one_lt)).ne']
    simp [hp]
  · simp only [hp, ite_false, zero_sub, abs_neg]
    have hΛ : 0 ≤ Λ k := ArithmeticFunction.vonMangoldt_nonneg
    have hlog : 0 ≤ Real.log k := Real.log_natCast_nonneg k
    rw [mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg hΛ hlog)]
    exact mul_le_of_le_one_left (div_nonneg hΛ hlog) (abs_c4_le_one k)

/-- `|π(n; 4, 1) − π(n; 4, 3) − PiChi n| ≤ C √n / log n` for all large `n`. -/
theorem exists_abs_race_sub_PiChi_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    |race n - PiChi n| ≤ C * √(n : ℝ) / Real.log n := by
  obtain ⟨C, hC0, hC⟩ := LeanClassics.PiLiPrime.Pi_sub_primeCounting_le
  exact ⟨C, hC0, hC.mono fun n hn => (abs_race_sub_PiChi_le n).trans hn⟩

/-- The two sets of the Littlewood statement, in terms of `race`. -/
lemma mem_chebyshevModFourLeadSet_iff (n : ℕ) : n ∈ chebyshevModFourLeadSet ↔ race n < 0 := by
  simp only [chebyshevModFourLeadSet, Set.mem_ofPred_eq, race, sub_neg, Nat.cast_lt]

lemma race_pos_iff (n : ℕ) : primeCountingMod n 4 3 < primeCountingMod n 4 1 ↔ 0 < race n := by
  simp only [race, sub_pos, Nat.cast_lt]

end LeanClassics.ChebyshevMod4
