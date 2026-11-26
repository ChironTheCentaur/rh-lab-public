import LeanClassics.Gronwall
import LeanClassics.PNT

/-!
# Nicolas's criterion (1983): the unconditional half

Nicolas proved `RH ⇔ N_k / φ(N_k) > e^γ log log N_k` for every `k ≥ 1`, where `N_k = p_1 ⋯ p_k`
is the product of the first `k` primes. This file proves the unconditional parts of that theory;
neither direction of the equivalence with RH is proved here.

`N_k` is `primorialK k = ∏_{i < k} Nat.nth Nat.Prime i` (so `N_1 = 2`), `φ` is `Nat.totient`,
`γ` is `Real.eulerMascheroniConstant`, `θ` is Mathlib's `Chebyshev.theta`.

* `primesLE_eq_image`, `primorial_eq_primorialK`: the primes `≤ m` are the first `π(m)` primes, so
  Mathlib's `primorial m` is `N_{π(m)}`.
* `div_totient_eq_prod`: `n / φ(n) = ∏_{p ∣ n} (1 − 1/p)⁻¹` for `n ≠ 0`.
* `div_totient_le_primorialK`, `primorialK_le`: **primorials are the champions of `n/φ(n)`**: for
  `n ≠ 0` with `k = ω(n)` distinct prime factors, `n/φ(n) ≤ N_k/φ(N_k)` and `N_k ≤ n`.
* `nicolasIneq_iff`, `nicolasStatement_iff`: with Nicolas's function
  `f(x) = e^γ log θ(x) ∏_{p ≤ x}(1 − 1/p)`, the inequality at `N_{π(x)}` is `f(x) < 1`; so the
  criterion's right-hand side `NicolasStatement` is `∀ x ≥ 2, f(x) < 1`.
* `tendsto_nicolasFunction`: `f(x) → 1` (Mertens' third theorem and `θ(x) ~ x`).
* `tendsto_primorialK_div`: `N_k / (φ(N_k) log log N_k) → e^γ`.
* `eventually_div_totient_le`, `frequently_lt_div_totient`, `nicolas_constant_optimal`
  (Landau 1903): `limsup n/(φ(n) log log n) = e^γ`, in the two-sided form: for every `ε > 0`,
  eventually `n/φ(n) ≤ (e^γ + ε) log log n`, and `(e^γ − ε) log log n < n/φ(n)` for infinitely many
  `n`; for `c < e^γ`, `n/φ(n) ≤ c log log n` fails infinitely often.
-/

open Real Finset Filter Asymptotics Topology

noncomputable section

namespace LeanClassics.Nicolas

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

lemma primes_infinite : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma nth_prime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite primes_infinite i

lemma nth_prime_injective : Function.Injective (Nat.nth Nat.Prime) :=
  (Nat.nth_strictMono primes_infinite).injective

/-! ### Primorials as products of the first primes -/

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

/-- `N_{k+1} = primorial p_k`. -/
theorem primorialK_succ (k : ℕ) : primorialK (k + 1) = primorial (Nat.nth Nat.Prime k) := by
  rw [primorial_eq_primorialK, primeCounting_nth]

lemma primeFactors_primorialK (k : ℕ) :
    (primorialK k).primeFactors = (range k).image (Nat.nth Nat.Prime) := by
  have h : primorialK k = ∏ p ∈ (range k).image (Nat.nth Nat.Prime), p := by
    rw [prod_image fun i _ j _ h => nth_prime_injective h]; rfl
  rw [h]
  exact Nat.primeFactors_prod fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact nth_prime_prime i

/-- A sanity anchor for the definition: `N_5 = 2 · 3 · 5 · 7 · 11 = 2310`. -/
theorem primorialK_five : primorialK 5 = 2310 := by
  simp [primorialK, prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]

lemma primorialK_pos (k : ℕ) : 0 < primorialK k :=
  prod_pos fun i _ => (nth_prime_prime i).pos

/-! ### `n / φ(n)` as an Euler product -/

/-- `n / φ(n) = ∏_{p ∣ n} (1 − 1/p)⁻¹`. -/
theorem div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
  have hQ := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at hQ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hQ, prod_inv_distrib, div_mul_eq_div_div, div_self hn0, one_div]
  simp only [one_div]

lemma one_le_inv_one_sub {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ :=
  Gronwall.one_le_inv_one_sub hp

lemma inv_one_sub_pos {p : ℕ} (hp : p.Prime) : 0 < (1 - 1 / (p : ℝ))⁻¹ :=
  zero_lt_one.trans_le (one_le_inv_one_sub hp)

/-- `p ↦ (1 − 1/p)⁻¹` is antitone on primes. -/
lemma inv_one_sub_anti {p q : ℕ} (hp : p.Prime) (hpq : p ≤ q) :
    (1 - 1 / (q : ℝ))⁻¹ ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have h1 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  apply inv_anti₀ h1
  have : 1 / (q : ℝ) ≤ 1 / p := one_div_le_one_div_of_le (by linarith) hq
  linarith

/-- `N_k / φ(N_k) = ∏_{i < k} (1 − 1/p_i)⁻¹`. -/
theorem primorialK_div_totient (k : ℕ) :
    (primorialK k : ℝ) / (primorialK k).totient =
      ∏ i ∈ range k, (1 - 1 / (Nat.nth Nat.Prime i : ℝ))⁻¹ := by
  rw [div_totient_eq_prod (primorialK_pos k).ne', primeFactors_primorialK,
    prod_image fun i _ j _ h => nth_prime_injective h]

lemma primorialK_div_totient_mono {j k : ℕ} (h : j ≤ k) :
    (primorialK j : ℝ) / (primorialK j).totient ≤ (primorialK k : ℝ) / (primorialK k).totient := by
  rw [primorialK_div_totient, primorialK_div_totient]
  exact prod_le_prod_of_subset_of_one_le₀ (range_subset_range.mpr h)
    (fun i _ => (inv_one_sub_pos (nth_prime_prime i)).le)
    fun i _ _ => one_le_inv_one_sub (nth_prime_prime i)

/-! ### Primorials are the champions of `n / φ(n)` -/

/-- If `insert a s` is a set of primes with `a` above every element of `s`, then
`p_{|s|} ≤ a`. -/
lemma nth_card_le {s : Finset ℕ} {a : ℕ} (hs : ∀ x ∈ s, x < a)
    (hp : ∀ p ∈ insert a s, p.Prime) : Nat.nth Nat.Prime s.card ≤ a := by
  have ha : a ∉ s := fun h => lt_irrefl a (hs a h)
  have hsub : insert a s ⊆ (range (a + 1)).filter Nat.Prime := by
    intro x hx
    simp only [mem_filter, mem_range]
    refine ⟨?_, hp x hx⟩
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · have := hs x hx; omega
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem ha, ← Nat.count_eq_card_filter_range] at hcard
  have := (Nat.lt_nth_iff_count_lt primes_infinite).mp (Nat.lt_of_succ_le hcard)
  have : s.card < Nat.count Nat.Prime (a + 1) := Nat.lt_of_succ_le hcard
  exact Nat.lt_succ_iff.mp ((Nat.lt_nth_iff_count_lt primes_infinite).mp this)

/-- For a finite set `s` of primes: `N_{|s|} ≤ ∏_{p ∈ s} p` and
`∏_{p ∈ s} (1 − 1/p)⁻¹ ≤ ∏_{i < |s|} (1 − 1/p_i)⁻¹`. -/
theorem prod_primes_bounds (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    primorialK s.card ≤ ∏ p ∈ s, p ∧
      ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ ≤
        ∏ i ∈ range s.card, (1 - 1 / (Nat.nth Nat.Prime i : ℝ))⁻¹ := by
  induction s using Finset.induction_on_max with
  | empty => simp [primorialK]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ih' := ih fun p hp => hs p (mem_insert_of_mem hp)
    have hle := nth_card_le hlt hs
    have haP := hs a (mem_insert_self a s)
    rw [card_insert_of_notMem ha, prod_insert ha, prod_insert ha, primorialK, prod_range_succ,
      prod_range_succ]
    constructor
    · rw [mul_comm a]
      exact Nat.mul_le_mul ih'.1 hle
    · rw [mul_comm]
      exact mul_le_mul ih'.2 (inv_one_sub_anti (nth_prime_prime _) hle)
        (inv_one_sub_pos haP).le
        (prod_nonneg fun i _ => (inv_one_sub_pos (nth_prime_prime i)).le)

/-- **Primorials are champions**: `n / φ(n) ≤ N_k / φ(N_k)` with `k = ω(n)`, for `n ≠ 0`. -/
theorem div_totient_le_primorialK {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / n.totient ≤
      (primorialK n.primeFactors.card : ℝ) / (primorialK n.primeFactors.card).totient := by
  rw [div_totient_eq_prod hn, primorialK_div_totient]
  exact (prod_primes_bounds _ fun p hp => Nat.prime_of_mem_primeFactors hp).2

/-- `N_k ≤ n` with `k = ω(n)`, for `n ≠ 0`. -/
theorem primorialK_le {n : ℕ} (hn : n ≠ 0) : primorialK n.primeFactors.card ≤ n :=
  (prod_primes_bounds _ fun _ hp => Nat.prime_of_mem_primeFactors hp).1.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

/-! ### Nicolas's function -/

lemma prod_one_sub_eq (x : ℝ) :
    ∏ p ∈ Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ)) = (Gronwall.mertensProd x)⁻¹ := by
  rw [Gronwall.mertensProd, prod_inv_distrib, inv_inv]

lemma mertensProd_pos (x : ℝ) : 0 < Gronwall.mertensProd x :=
  prod_pos fun _ hp => inv_one_sub_pos (mem_filter.mp hp).2

lemma filter_Icc_eq_primesLE (m : ℕ) : (Icc 0 m).filter Nat.Prime = Nat.primesLE m := by
  ext p
  simp [Nat.primesLE, Nat.primesBelow]

/-- For `m = ⌊x⌋₊`: `N_{π(m)} / φ(N_{π(m)}) = ∏_{p ≤ x} (1 − 1/p)⁻¹`. -/
lemma primorialK_div_totient_eq_mertensProd (x : ℝ) :
    (primorialK (Nat.primeCounting ⌊x⌋₊) : ℝ) / (primorialK (Nat.primeCounting ⌊x⌋₊)).totient =
      Gronwall.mertensProd x := by
  rw [← primorial_eq_primorialK, div_totient_eq_prod (primorial_ne_zero _),
    primeFactors_primorial, Gronwall.mertensProd, filter_Icc_eq_primesLE]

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

/-- `f(x) → 1` as `x → ∞`, from Mertens' third theorem and `θ(x) ~ x`. -/
theorem tendsto_nicolasFunction : Tendsto nicolasFunction atTop (𝓝 1) := by
  -- `log θ(x) / log x → 1`
  have hθ : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
    have := (isEquivalent_iff_tendsto_one (eventually_ne_atTop 0)).mp PNT.theta_isEquivalent
    exact this
  have hlogθ : Tendsto (fun x => log (Chebyshev.theta x / x)) atTop (𝓝 0) := by
    have := (continuousAt_log one_ne_zero).tendsto.comp hθ
    simpa [Function.comp_def] using this
  have hratio : Tendsto (fun x => log (Chebyshev.theta x) / log x) atTop (𝓝 1) := by
    have h0 := hlogθ.div_atTop tendsto_log_atTop
    have h1 : Tendsto (fun x => 1 + log (Chebyshev.theta x / x) / log x) atTop (𝓝 1) := by
      simpa using h0.const_add 1
    refine h1.congr' ?_
    have hθpos : ∀ᶠ x in atTop, 0 < Chebyshev.theta x :=
      hθ.eventually (lt_mem_nhds one_pos) |>.and (eventually_gt_atTop 0) |>.mono
        fun x hx => by
          have := hx.1
          rw [lt_div_iff₀ hx.2, zero_mul] at this
          exact this
    filter_upwards [hθpos, eventually_gt_atTop 1] with x hθx hx
    have hx0 : 0 < x := by linarith
    have hl : log x ≠ 0 := (log_pos hx).ne'
    rw [log_div hθx.ne' hx0.ne']
    field_simp
    ring
  have hM := MertensThird.tendsto_prod_div_log
  have hE : exp eulerMascheroniConstant ≠ 0 := (exp_pos _).ne'
  have hlim := (hratio.const_mul (exp eulerMascheroniConstant)).div hM hE
  rw [mul_one, div_self hE] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : log x ≠ 0 := (log_pos hx).ne'
  have hMp := mertensProd_pos x
  rw [nicolasFunction, prod_one_sub_eq]
  change exp eulerMascheroniConstant * (log (Chebyshev.theta x) / log x) /
    (Gronwall.mertensProd x / log x) = _
  field_simp

lemma tendsto_nth_prime : Tendsto (fun k => ((Nat.nth Nat.Prime k : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono primes_infinite).tendsto_atTop

lemma log_log_primorialK_succ (k : ℕ) :
    log (log (primorialK (k + 1))) = log (Chebyshev.theta (Nat.nth Nat.Prime k)) := by
  have := log_primorialK_eq_theta (Nat.nth Nat.Prime k)
  rw [Nat.floor_natCast, primeCounting_nth] at this
  rw [this]

/-- **Landau**: `N_k / (φ(N_k) log log N_k) → e^γ`. -/
theorem tendsto_primorialK_div :
    Tendsto (fun k => (primorialK k : ℝ) / (primorialK k).totient / log (log (primorialK k)))
      atTop (𝓝 (exp eulerMascheroniConstant)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hf := tendsto_nicolasFunction.comp tendsto_nth_prime
  have h := (tendsto_const_nhds (x := exp eulerMascheroniConstant)).div hf one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  have hθ : ∀ᶠ k : ℕ in atTop, 1 < log (Chebyshev.theta (Nat.nth Nat.Prime k)) := by
    have h1 := (tendsto_log_atTop.comp (PNT.theta_isEquivalent.symm.tendsto_atTop
      tendsto_id)).comp tendsto_nth_prime
    exact h1.eventually (eventually_gt_atTop 1)
  filter_upwards [hθ] with k hk
  have hx := log_primorialK_eq_theta (Nat.nth Nat.Prime k)
  have hd := primorialK_div_totient_eq_mertensProd (Nat.nth Nat.Prime k)
  rw [Nat.floor_natCast, primeCounting_nth] at hx hd
  simp only [Pi.div_apply, Function.comp_apply, nicolasFunction, prod_one_sub_eq]
  rw [hd, hx]
  have hMp := mertensProd_pos (Nat.nth Nat.Prime k)
  have hl : log (Chebyshev.theta (Nat.nth Nat.Prime k)) ≠ 0 := by linarith
  field_simp

/-! ### Landau (1903): `limsup n / (φ(n) log log n) = e^γ` -/

lemma two_pow_le_primorialK (k : ℕ) : 2 ^ k ≤ primorialK k := by
  have := Finset.pow_card_le_prod (range k) (Nat.nth Nat.Prime) 2
    fun i _ => (nth_prime_prime i).two_le
  simpa [primorialK] using this

lemma tendsto_primorialK : Tendsto (fun k => (primorialK k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < 2 by norm_num))
  exact_mod_cast two_pow_le_primorialK k

lemma tendsto_log_log_primorialK :
    Tendsto (fun k => log (log (primorialK k : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_primorialK)

/-- For `c > e^γ`, eventually in `k`: `N_k / φ(N_k) < c log log N_k` and `0 < log log N_k`. -/
lemma eventually_primorialK_lt {c : ℝ} (hc : exp eulerMascheroniConstant < c) :
    ∀ᶠ k : ℕ in atTop, (primorialK k : ℝ) / (primorialK k).totient <
      c * log (log (primorialK k)) ∧ 0 < log (log (primorialK k)) := by
  filter_upwards [tendsto_primorialK_div.eventually (gt_mem_nhds hc),
    tendsto_log_log_primorialK.eventually (eventually_gt_atTop 0)] with k hk1 hk2
  exact ⟨(div_lt_iff₀ hk2).mp hk1, hk2⟩

/-- For `c < e^γ`, eventually in `k`: `c log log N_k < N_k / φ(N_k)`. -/
lemma eventually_lt_primorialK {c : ℝ} (hc : c < exp eulerMascheroniConstant) :
    ∀ᶠ k : ℕ in atTop, c * log (log (primorialK k)) <
      (primorialK k : ℝ) / (primorialK k).totient := by
  filter_upwards [tendsto_primorialK_div.eventually (lt_mem_nhds hc),
    tendsto_log_log_primorialK.eventually (eventually_gt_atTop 0)] with k hk1 hk2
  exact (lt_div_iff₀ hk2).mp hk1

/-- **Landau (1903), upper half**: for `c > e^γ`, eventually `n / φ(n) < c log log n`. -/
theorem eventually_div_totient_lt {c : ℝ} (hc : exp eulerMascheroniConstant < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / n.totient < c * log (log n) := by
  have hc0 : 0 < c := (exp_pos _).trans hc
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_primorialK_lt hc)
  set R := (primorialK K : ℝ) / (primorialK K).totient
  have hlarge : ∀ᶠ n : ℕ in atTop, R < c * log (log n) := by
    have h := (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact (h.const_mul_atTop hc0).eventually (eventually_gt_atTop R)
  filter_upwards [hlarge, eventually_ge_atTop 1] with n hn hn1
  have hn0 : n ≠ 0 := by omega
  set k := n.primeFactors.card
  have h1 := div_totient_le_primorialK hn0
  rcases le_or_gt K k with hKk | hkK
  · obtain ⟨hlt, hpos⟩ := hK k hKk
    have hN : (primorialK k : ℝ) ≤ n := by exact_mod_cast primorialK_le hn0
    have hlogN : 0 < log (primorialK k : ℝ) := by
      have h0 : 0 ≤ log (primorialK k : ℝ) :=
        log_nonneg (by exact_mod_cast primorialK_pos k)
      rcases h0.lt_or_eq with h | h
      · exact h
      · rw [← h, log_zero] at hpos
        exact absurd hpos (lt_irrefl 0)
    have hll : log (log (primorialK k : ℝ)) ≤ log (log n) :=
      log_le_log hlogN (log_le_log (by exact_mod_cast primorialK_pos k) hN)
    calc (n : ℝ) / n.totient ≤ _ := h1
      _ < c * log (log (primorialK k : ℝ)) := hlt
      _ ≤ c * log (log n) := mul_le_mul_of_nonneg_left hll hc0.le
  · calc (n : ℝ) / n.totient ≤ _ := h1
      _ ≤ R := primorialK_div_totient_mono hkK.le
      _ < c * log (log n) := hn

/-- **Landau (1903), lower half**: for `c < e^γ`, `c log log n < n / φ(n)` for infinitely many
`n` (at the primorials). So `e^γ` is the least constant in the upper half. -/
theorem frequently_lt_div_totient {c : ℝ} (hc : c < exp eulerMascheroniConstant) :
    ∃ᶠ n : ℕ in atTop, c * log (log n) < (n : ℝ) / n.totient := by
  rw [frequently_atTop]
  intro a
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_lt_primorialK hc)
  refine ⟨primorialK (max K a), ?_, hK _ (le_max_left _ _)⟩
  calc a ≤ max K a := le_max_right _ _
    _ ≤ 2 ^ max K a := (Nat.lt_two_pow_self).le
    _ ≤ primorialK (max K a) := two_pow_le_primorialK _

end LeanClassics.Nicolas
