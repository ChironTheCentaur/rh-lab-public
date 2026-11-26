import NicolasRH.Converse

/-!
# The Solé–Planat criterion: RH holds iff `Ψ(N_k) / (N_k log log N_k) > e^γ / ζ(2)` for every `k ≥ 3`

P. Solé, M. Planat, *Extreme values of the Dedekind Ψ function*, J. Comb. Number Theory 3 (2011),
arXiv:1011.1825v2, Theorem 2 (with Conjecture 1): writing `Ψ(n) = n ∏_{p ∣ n} (1 + 1/p)` (Dedekind's function),
`R(n) = Ψ(n) / (n log log n)` and `N_k` for the product of the first `k` primes, the Riemann hypothesis holds iff
`R(N_k) > e^γ / ζ(2)` for every `k ≥ 3`.

`RiemannHypothesis` is Mathlib's, `N_k` is `NicolasRH.primorialK k`, `ζ(2) = π²/6` (`zeta_two_eq`, from Mathlib's
`riemannZeta_two`).

* `RH ⇒`: `Ψ(N)/N = (N/φ(N)) ∏_{p ∣ N} (1 − 1/p²)` and `∏_{p ≤ x} (1 − 1/p²)⁻¹ < ζ(2)` (the finite Euler product is
  the sum of `1/m²` over the `x`-smooth `m`, which misses every prime `> x`), so Nicolas's inequality
  `N_k/φ(N_k) > e^γ log log N_k` (`riemannHypothesis_iff_nicolasStatement`) gives the claim. This is their Theorem 1.
* `¬RH ⇒`: Nicolas's function `f(x) = e^γ log θ(x) ∏_{p ≤ x} (1 − 1/p)` satisfies `log f(x) > x^{−b}/4` for
  arbitrarily large `x` (`frequently_rpow_div_four_lt_log_nicolasFunction_of_zero`, the proof of
  `Converse.frequently_one_lt_nicolasFunction_of_zero` with the margin kept), and
  `ζ(2) ∏_{p ≤ x} (1 − 1/p²) ≤ 1 + 2/x` (the smooth sum misses only `m > x`, `∑_{m > x} 1/m² ≤ 2/x`). At such `x`,
  `f(x) > 1 + 2/x`, which is `R(N_{π(x)}) ≤ e^γ/ζ(2)`. Solé–Planat argue with `log g ≥ log f − 2/x` and "lim sup
  `x^{−b} f(x)` > 0"; the inequality used here is the same comparison, made explicit.

Main result: `riemannHypothesis_iff_solePlanatStatement`.
-/

open Real Filter Finset

noncomputable section

namespace NicolasRH.SolePlanat

open NicolasRH NicolasRH.OmegaPlus NicolasRH.Converse

/-- Dedekind's function `Ψ(n) = n ∏_{p ∣ n} (1 + 1/p)` (real-valued; `Ψ(0) = 0`). -/
def dedekindPsi (n : ℕ) : ℝ := n * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))

/-- Solé–Planat's ratio `R(n) = Ψ(n) / (n log log n)`. -/
def psiRatio (n : ℕ) : ℝ := dedekindPsi n / (n * log (log n))

/-- The inequality at `N_k`: `e^γ / ζ(2) < R(N_k)`, with `ζ(2) = π²/6`. -/
def SolePlanatIneq (k : ℕ) : Prop :=
  exp eulerMascheroniConstant / (π ^ 2 / 6) < psiRatio (primorialK k)

/-- Solé–Planat's Conjecture 1: the inequality at every `N_k`, `k ≥ 3`. -/
def SolePlanatStatement : Prop := ∀ k, 3 ≤ k → SolePlanatIneq k

/-- `ζ(2) = π²/6` (Mathlib's `riemannZeta_two`), so `π ^ 2 / 6` above is `ζ(2)`. -/
theorem zeta_two_eq : riemannZeta 2 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  rw [riemannZeta_two]; push_cast; ring

/-! ## The finite Euler product of `ζ(2)` -/

/-- `n ↦ 1/n²` as a monoid homomorphism (`0 ↦ 0`). -/
def invSq : ℕ →* ℝ where
  toFun n := ((n : ℝ) ^ 2)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; rw [mul_pow, mul_inv]

lemma invSq_apply (n : ℕ) : invSq n = ((n : ℝ) ^ 2)⁻¹ := rfl

lemma invSq_nonneg (n : ℕ) : 0 ≤ invSq n := by rw [invSq_apply]; positivity

lemma summable_invSq : Summable (fun n : ℕ => invSq n) := by
  simp [invSq_apply]

lemma tsum_invSq : ∑' n : ℕ, invSq n = π ^ 2 / 6 := by
  have := hasSum_zeta_two.tsum_eq
  simpa [invSq_apply, one_div] using this

/-- The sum of `1/m²` over the `N`-smooth `m` (`m ≠ 0`, every prime factor `< N`). -/
def smoothSum (N : ℕ) : ℝ := ∑' n : ℕ, (N.smoothNumbers).indicator (fun n => invSq n) n

lemma prod_primesBelow_eq_smoothSum (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ = smoothSum N := by
  have h := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers summable_invSq N
  rw [smoothSum, ← _root_.tsum_subtype]
  simpa [invSq_apply] using h

lemma summable_indicator (N : ℕ) :
    Summable fun n : ℕ => (N.smoothNumbers).indicator (fun n => invSq n) n :=
  summable_invSq.indicator _

/-- The finite Euler product is strictly below `ζ(2)`: a prime `≥ N` is not `N`-smooth. -/
theorem smoothSum_lt (N : ℕ) : smoothSum N < π ^ 2 / 6 := by
  rw [← tsum_invSq, smoothSum]
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  refine Summable.tsum_lt_tsum (i := p) (fun n => ?_) ?_ (summable_indicator N) summable_invSq
  · exact Set.indicator_le_self' (fun _ _ => invSq_nonneg _) n
  · have hns : p ∉ N.smoothNumbers := by
      rw [Nat.mem_smoothNumbers']
      push Not
      exact ⟨p, hp, dvd_rfl, hNp⟩
    rw [Set.indicator_of_notMem hns, invSq_apply]
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity

/-- `1` is `N`-smooth, so the smooth sum is at least `1` (`N ≥ 2`). -/
theorem one_le_smoothSum {N : ℕ} (hN : 2 ≤ N) : 1 ≤ smoothSum N := by
  rw [smoothSum]
  have h1 : (1 : ℕ) ∈ N.smoothNumbers := Nat.mem_smoothNumbers_of_lt one_pos (by omega)
  have := (summable_indicator N).le_tsum 1 (fun n _ => Set.indicator_nonneg
    (fun n _ => invSq_nonneg n) n)
  rw [Set.indicator_of_mem h1, invSq_apply] at this
  simpa using this

/-- `ζ(2) − ∑_{m N-smooth} 1/m² ≤ ∑_{m ≥ N} 1/m² ≤ 2/N`: every `0 < m < N` is `N`-smooth. -/
theorem zeta_two_sub_smoothSum_le {N : ℕ} (hN : 1 ≤ N) : π ^ 2 / 6 - smoothSum N ≤ 2 / N := by
  rw [← tsum_invSq, smoothSum, ← Summable.tsum_sub summable_invSq (summable_indicator N)]
  have hterm : ∀ n : ℕ, invSq n - (N.smoothNumbers).indicator (fun n => invSq n) n ≤
      if N ≤ n then invSq n else 0 := by
    intro n
    split_ifs with h
    · have := Set.indicator_nonneg (fun n _ => invSq_nonneg n) (s := N.smoothNumbers) n
      linarith
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Set.indicator_of_notMem (fun h => (Nat.mem_smoothNumbers.mp h).1 rfl)]
        simp [invSq_apply]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hn (by omega))]; simp
  have hnn : ∀ n : ℕ, 0 ≤ invSq n - (N.smoothNumbers).indicator (fun n => invSq n) n := fun n =>
    sub_nonneg.mpr (Set.indicator_le_self' (fun _ _ => invSq_nonneg _) n)
  refine Real.tsum_le_of_sum_range_le hnn fun n => ?_
  calc ∑ i ∈ range n, (invSq i - (N.smoothNumbers).indicator (fun n => invSq n) i)
      ≤ ∑ i ∈ range n, (if N ≤ i then invSq i else 0) := sum_le_sum fun i _ => hterm i
    _ = ∑ i ∈ (range n).filter (N ≤ ·), ((i : ℝ) ^ 2)⁻¹ := by rw [sum_filter]; rfl
    _ ≤ ∑ i ∈ Ioo (N - 1) n, ((i : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [mem_filter, mem_range] at hi
          simp only [mem_Ioo]; omega
        · intro i _ _; positivity
    _ ≤ 2 / ((N - 1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le (N - 1) n
    _ = 2 / N := by rw [show ((N - 1 : ℕ) : ℝ) + 1 = N by rw [Nat.cast_sub hN]; ring]

/-! ## The ratio at `N_{π(x)}` -/

/-- `∏_{p ≤ x} (1 + 1/p)`. -/
def psiProd (x : ℝ) : ℝ := ∏ p ∈ Icc 0 ⌊x⌋₊ with p.Prime, (1 + 1 / (p : ℝ))

lemma dedekindPsi_div {n : ℕ} (hn : n ≠ 0) :
    dedekindPsi n / n = ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [dedekindPsi, mul_div_cancel_left₀ _ this]

/-- `∏_{p ≤ x} (1 + 1/p) = ∏_{p ≤ x} (1 − 1/p)⁻¹ · (∑_{m ≤x-smooth} 1/m²)⁻¹`. -/
lemma psiProd_eq (x : ℝ) : psiProd x = mertensProd x * (smoothSum (⌊x⌋₊ + 1))⁻¹ := by
  rw [← prod_primesBelow_eq_smoothSum, psiProd, mertensProd, filter_Icc_eq_primesLE, Nat.primesLE,
    ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  have h1 : (1 : ℝ) - 1 / p ≠ 0 := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [inv_inv, show (1 : ℝ) - 1 / p = (p - 1) / p by field_simp,
    show (1 : ℝ) - ((p : ℝ) ^ 2)⁻¹ = (p - 1) * (p + 1) / p ^ 2 by field_simp; ring, inv_div]
  field_simp

lemma psiProd_pos (x : ℝ) : 0 < psiProd x :=
  prod_pos fun p _ => by positivity

/-- For `m = ⌊x⌋₊`: `Ψ(N_{π(m)}) / N_{π(m)} = ∏_{p ≤ x} (1 + 1/p)`. -/
lemma dedekindPsi_primorialK_div (x : ℝ) :
    dedekindPsi (primorialK (Nat.primeCounting ⌊x⌋₊)) / primorialK (Nat.primeCounting ⌊x⌋₊) =
      psiProd x := by
  rw [← primorial_eq_primorialK, dedekindPsi_div (primorial_ne_zero _), primeFactors_primorial, psiProd,
    filter_Icc_eq_primesLE]

/-- `θ(x) > 1` for `x ≥ 3` (`θ(3) = log 6`). -/
lemma one_lt_theta {x : ℝ} (hx : 3 ≤ x) : 1 < Chebyshev.theta x := by
  have h3 : Chebyshev.theta (3 : ℕ) = log 2 + log 3 := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    rw [show Nat.primesLE 3 = {2, 3} by decide]
    simp
  have hmono := Chebyshev.theta_mono (show ((3 : ℕ) : ℝ) ≤ x by exact_mod_cast hx)
  have := Real.log_two_gt_d9
  have := Real.log_three_gt_d9
  linarith

/-- The inequality at `N_{π(x)}` is `e^γ log θ(x) < ζ(2) ∏_{p ≤ x} (1 + 1/p)` (`x ≥ 3`). -/
theorem solePlanatIneq_iff {x : ℝ} (hx : 3 ≤ x) :
    SolePlanatIneq (Nat.primeCounting ⌊x⌋₊) ↔
      exp eulerMascheroniConstant * log (Chebyshev.theta x) < π ^ 2 / 6 * psiProd x := by
  have hL : 0 < log (Chebyshev.theta x) := log_pos (one_lt_theta hx)
  have hZ : (0 : ℝ) < π ^ 2 / 6 := by positivity
  have hN : (0 : ℝ) < primorialK (Nat.primeCounting ⌊x⌋₊) := by
    rw [← primorial_eq_primorialK]; exact_mod_cast primorial_pos _
  rw [SolePlanatIneq, psiRatio, ← log_primorialK_eq_theta] at *
  rw [← div_div, dedekindPsi_primorialK_div, div_lt_div_iff₀ hZ hL, mul_comm (π ^ 2 / 6)]

/-! ## RH ⇒ the inequality for every `k ≥ 3` -/

/-- **Solé–Planat, Theorem 1**: under RH, `R(N_k) > e^γ/ζ(2)` for every `k ≥ 3`. -/
theorem solePlanatStatement_of_riemannHypothesis (hRH : RiemannHypothesis) : SolePlanatStatement := by
  have hN := (riemannHypothesis_iff_nicolasStatement.mp hRH)
  rw [nicolasStatement_iff] at hN
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set x : ℝ := ((Nat.nth Nat.Prime j : ℕ) : ℝ) with hxdef
  have h5 : 5 ≤ Nat.nth Nat.Prime j := by
    have : Nat.nth Nat.Prime 2 ≤ Nat.nth Nat.Prime j :=
      (Nat.nth_strictMono primes_infinite).monotone (by omega)
    rwa [show Nat.nth Nat.Prime 2 = 5 from Nat.nth_prime_two_eq_five] at this
  have hx : 3 ≤ x := by rw [hxdef]; exact_mod_cast (by omega : 3 ≤ Nat.nth Nat.Prime j)
  have hk : Nat.primeCounting ⌊x⌋₊ = j + 1 := by
    rw [hxdef, Nat.floor_natCast, primeCounting_nth]
  rw [← hk, solePlanatIneq_iff hx]
  -- `e^γ log θ(x) < ∏ (1 − 1/p)⁻¹ < ζ(2) ∏ (1 − 1/p)⁻¹ / S = ζ(2) ∏ (1 + 1/p)`
  have hf := hN x (by linarith)
  rw [Transfer.nicolasFunction_eq, ← div_eq_mul_inv, div_lt_one (mertensProd_pos x)] at hf
  have hS1 := one_le_smoothSum (N := ⌊x⌋₊ + 1) (by
    have : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    omega)
  have hSZ := smoothSum_lt (⌊x⌋₊ + 1)
  have hM := mertensProd_pos x
  rw [psiProd_eq]
  have hS0 : 0 < smoothSum (⌊x⌋₊ + 1) := by linarith
  have : mertensProd x < π ^ 2 / 6 * (mertensProd x * (smoothSum (⌊x⌋₊ + 1))⁻¹) := by
    rw [← mul_assoc, mul_comm (π ^ 2 / 6), mul_assoc, ← div_eq_mul_inv]
    have : 1 < π ^ 2 / 6 / smoothSum (⌊x⌋₊ + 1) := (one_lt_div hS0).mpr hSZ
    nlinarith
  linarith

/-! ## ¬RH ⇒ the inequality fails at some `N_k`, `k ≥ 3` -/

/-- **Nicolas 1983, Théorème 3(c), with the margin kept**: a zero `ρ` with `Re ρ > 1/2` gives `b < 1/2` with
`x^{−b}/4 < log f(x)` and `θ(x) > 1` for arbitrarily large `x`. The proof is
`Converse.frequently_one_lt_nicolasFunction_of_zero`'s, stopping one step earlier. -/
theorem frequently_rpow_div_four_lt_log_nicolasFunction_of_zero {rho : ℂ} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : ℝ) < rho.re) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧
      ∃ᶠ x : ℝ in atTop, x ^ (-b) / 4 < log (nicolasFunction x) ∧ 1 < Chebyshev.theta x := by
  have hOne : rho.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hZero
  set r := 1 - rho.re with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 / 2 := by linarith
  set b' := (2 * r + 1 / 2) / 3 with hb'
  set b := (r + 1) / 3 with hb
  have hb0 : 0 < b := by linarith
  have hbh : b < 1 / 2 := by linarith
  refine ⟨b, hb0, hbh, ?_⟩
  have hEv : ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 4 / x ≤ x ^ (-b) / 2 ∧ x ^ (-b) * log x ^ 2 ≤ 1 / 640 := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      eventually_rpow_neg_le (a := 1 - b) (ε := 1 / 8) (by linarith) (by norm_num),
      eventually_log_sq_mul_rpow_le hb0 (by norm_num : (0 : ℝ) < 1 / 640)] with x hx4 h1 h2
    refine ⟨hx4, ?_, h2⟩
    have hx0 : 0 < x := by linarith
    have e : 4 / x = 4 * (x ^ (-b) * x ^ (-(1 - b))) := by
      rw [← rpow_add hx0, show -b + -(1 - b) = (-1 : ℝ) by ring, rpow_neg_one]; ring
    have hp : 0 < x ^ (-b) := rpow_pos_of_pos hx0 _
    rw [e]
    nlinarith
  rw [frequently_atTop]
  intro X0
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp hEv
  obtain ⟨x, h, hx, hh0, hh1, hK, hL, hR⟩ :=
    exists_turning_point hZero hHalf (b' := b') (b := b) (by linarith) (by linarith) hbh (max X0 X2)
  obtain ⟨hx4, hsmall1, hsmall2⟩ := hX2 x ((le_max_right _ _).trans hx)
  refine ⟨x, (le_max_left _ _).trans hx, ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ log x := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hS := abs_thetaError_le_of_max hb0.le (by linarith) hx4 hh0 hh1 hL hR
  have hxb : 0 < x ^ (-b) := rpow_pos_of_pos hx0 _
  have hinv : 1 / x ≤ x ^ (-b) := by
    have : x ^ (-(1 : ℝ)) ≤ x ^ (-b) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rwa [rpow_neg_one, ← one_div] at this
  have ht : |Chebyshev.theta x / x - 1| ≤ 4 * (x ^ (-b) * log x) := by
    have e : Chebyshev.theta x / x - 1 = (Chebyshev.theta x - x) / x := by field_simp
    rw [e, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    have h2 : 2 * log x ≤ 2 * (x ^ (-b) * log x) * x := by
      have : 1 ≤ x ^ (-b) * x := by
        have := mul_le_mul_of_nonneg_right hinv hx0.le
        rwa [one_div, inv_mul_cancel₀ hx0.ne'] at this
      nlinarith
    have h3 : 4 * b * x * x ^ (-b) * log x ≤ 2 * (x ^ (-b) * log x) * x := by
      have : 0 ≤ x * x ^ (-b) * log x := by positivity
      nlinarith
    linarith
  have hP : x ^ (-b) * log x ≤ x ^ (-b) * log x ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hxb.le
    nlinarith
  have hnear : |Chebyshev.theta x / x - 1| ≤ 1 / 4 := by linarith
  have hsq : 10 * (Chebyshev.theta x / x - 1) ^ 2 ≤ x ^ (-b) / 4 := by
    have h1 : (Chebyshev.theta x / x - 1) ^ 2 ≤ (4 * (x ^ (-b) * log x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h2 : (4 * (x ^ (-b) * log x)) ^ 2 = 16 * x ^ (-b) * (x ^ (-b) * log x ^ 2) := by ring
    have h3 : 16 * x ^ (-b) * (x ^ (-b) * log x ^ 2) ≤ 16 * x ^ (-b) * (1 / 640) :=
      mul_le_mul_of_nonneg_left hsmall2 (by positivity)
    nlinarith
  have hlow := Transfer.neg_sub_le_log_nicolasFunction (by linarith) hnear
  have hD := mertensError_le (x := x) (by linarith)
  have hθ : 1 < Chebyshev.theta x := by
    have h := (abs_le.mp hnear).1
    have : (3 / 4 : ℝ) ≤ Chebyshev.theta x / x := by linarith
    rw [le_div_iff₀ hx0] at this
    linarith
  exact ⟨by linarith, hθ⟩

/-- **`¬RH` ⇒ the inequality fails at some `N_k` with `k ≥ 3`** (Solé–Planat, Theorem 2, second half). -/
theorem not_solePlanatStatement_of_not_riemannHypothesis (hNotRH : ¬ RiemannHypothesis) :
    ¬ SolePlanatStatement := by
  obtain ⟨rho, hZero, hHalf, -⟩ := Robin1984.exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis hNotRH
  obtain ⟨b, hb0, hbh, hfreq⟩ := frequently_rpow_div_four_lt_log_nicolasFunction_of_zero hZero hHalf
  have hEv : ∀ᶠ x : ℝ in atTop, 5 ≤ x ∧ 8 / x ≤ x ^ (-b) := by
    filter_upwards [eventually_ge_atTop (5 : ℝ),
      eventually_rpow_neg_le (a := 1 - b) (ε := 1 / 8) (by linarith) (by norm_num)] with x hx5 h1
    refine ⟨hx5, ?_⟩
    have hx0 : 0 < x := by linarith
    have e : 8 / x = 8 * (x ^ (-b) * x ^ (-(1 - b))) := by
      rw [← rpow_add hx0, show -b + -(1 - b) = (-1 : ℝ) by ring, rpow_neg_one]; ring
    have hp : 0 < x ^ (-b) := rpow_pos_of_pos hx0 _
    rw [e]
    nlinarith
  obtain ⟨x, ⟨hlog, hθ⟩, hx5, hsmall⟩ := (hfreq.and_eventually hEv).exists
  intro h
  have hx3 : 3 ≤ x := by linarith
  have hk : 3 ≤ Nat.primeCounting ⌊x⌋₊ := by
    have h5 : 5 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx5)
    calc 3 = Nat.primeCounting 5 := by decide
      _ ≤ Nat.primeCounting ⌊x⌋₊ := Nat.monotone_primeCounting h5
  have hI := (solePlanatIneq_iff hx3).mp (h _ hk)
  -- `f(x) > 1 + x^{−b}/4 ≥ 1 + 2/x ≥ ζ(2)/S`, i.e. `e^γ log θ(x) ≥ ζ(2) ∏ (1 + 1/p)`
  have hx0 : 0 < x := by linarith
  have hfpos : 0 < nicolasFunction x := Transfer.nicolasFunction_pos hθ
  have hf : 1 + 2 / x < nicolasFunction x := by
    have h1 : 1 + x ^ (-b) / 4 < exp (log (nicolasFunction x)) := by
      have := add_one_le_exp (x ^ (-b) / 4)
      have := exp_lt_exp.mpr hlog
      linarith
    rw [exp_log hfpos] at h1
    have : 2 / x ≤ x ^ (-b) / 4 := by
      have : 2 / x = (8 / x) / 4 := by ring
      rw [this]
      linarith
    linarith
  set N := ⌊x⌋₊ + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hxN : x < N := by rw [hNdef]; push_cast; exact Nat.lt_floor_add_one x
  have hS1 := one_le_smoothSum (N := N) (by
    have : 5 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx5)
    omega)
  have hZS := zeta_two_sub_smoothSum_le hN1
  have h2N : (2 : ℝ) / N ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx0 hxN.le
  have hM := mertensProd_pos x
  rw [psiProd_eq, ← hNdef] at hI
  rw [Transfer.nicolasFunction_eq, ← div_eq_mul_inv, lt_div_iff₀ hM] at hf
  -- `ζ(2) M / S ≤ (1 + 2/x) M < e^γ log θ`
  have hS0 : 0 < smoothSum N := by linarith
  have key : π ^ 2 / 6 * (mertensProd x * (smoothSum N)⁻¹) ≤ (1 + 2 / x) * mertensProd x := by
    rw [← mul_assoc, mul_comm (π ^ 2 / 6), mul_assoc, mul_comm (mertensProd x)]
    apply mul_le_mul_of_nonneg_right _ hM.le
    rw [← div_eq_mul_inv, div_le_iff₀ hS0]
    have : 0 ≤ 2 / x := by positivity
    nlinarith
  linarith

/-- **The Solé–Planat criterion** (Solé–Planat 2011, Theorem 2): RH holds iff `Ψ(N_k)/(N_k log log N_k) > e^γ/ζ(2)`
for every `k ≥ 3`. -/
theorem riemannHypothesis_iff_solePlanatStatement : RiemannHypothesis ↔ SolePlanatStatement :=
  ⟨solePlanatStatement_of_riemannHypothesis, fun h => by
    by_contra hNot
    exact not_solePlanatStatement_of_not_riemannHypothesis hNot h⟩

end NicolasRH.SolePlanat
