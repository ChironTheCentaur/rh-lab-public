import MillsUncond.PrimeIntervalScaled
import MillsUncond.Vendor.Construction
import MillsUncond.Vendor.Least

/-!
# Mills' theorem with no hypothesis

`Mills.exists'` and `Mills.exists_least` of google-deepmind/formal-conjectures (`Wikipedia/Mills.lean`), stated
against its `IsMills` / `IsMinMills` (copied character for character in `Vendor/Defs.lean`, via
ryankalfus/rh-mills-cubes-lean). No Riemann hypothesis: the analytic input is the unconditional prime in
`[x - C x^{2/3}, x]` (`MillsUncond.eventually_prime_interval_two_thirds`, Sidon's detector rescaled), which gives
a prime between `n^3` and `(n+1)^3` for every large `n` (Ingham 1937; Mills 1947).
-/

open Filter

namespace MillsUncond

/-- **A prime between consecutive cubes, for every large `n`**, unconditionally (not effective). -/
theorem eventually_prime_between_cubes :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p + 1 < (n + 1) ^ 3 := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (eventually_prime_interval_two_thirds (C := 1) one_pos)
  refine Filter.eventually_atTop.mpr ⟨⌈X⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h0 : (0 : ℝ) ≤ n := by positivity
  have hXn : X ≤ (n : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hcube : ((n : ℝ) + 1) ^ 3 = (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 3 * n + 1 := by ring
  have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg h0 3
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hnx : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 - 2 := by rw [hcube]; nlinarith
  obtain ⟨p, hp, hlo, hhi⟩ := hX (((n : ℝ) + 1) ^ 3 - 2) (hXn.trans hnx)
  have hx0 : 0 ≤ ((n : ℝ) + 1) ^ 3 - 2 := by linarith
  have hm0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hroot : (((n : ℝ) + 1) ^ 3) ^ ((2 : ℝ) / 3) = ((n : ℝ) + 1) ^ 2 := by
    rw [← Real.rpow_natCast ((n : ℝ) + 1) 3, ← Real.rpow_mul hm0]
    norm_num
  have hx23 : (((n : ℝ) + 1) ^ 3 - 2) ^ ((2 : ℝ) / 3) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [← hroot]
    exact Real.rpow_le_rpow hx0 (by linarith) (by norm_num)
  refine ⟨p, hp, ?_, ?_⟩
  · have hlow : (n : ℝ) ^ 3 ≤ (p : ℝ) := by
      have hsq : ((n : ℝ) + 1) ^ 2 = (n : ℝ) ^ 2 + 2 * n + 1 := by ring
      rw [hcube] at hlo hx23
      rw [hsq] at hx23
      nlinarith
    exact_mod_cast hlow
  · have hup : ((p : ℝ) + 1) < ((n : ℝ) + 1) ^ 3 := by linarith
    exact_mod_cast hup

/-- From every large start, a cube chain of primes. -/
theorem exists_isCubeChain : ∃ c : ℕ → ℕ, Mills.IsCubeChain c := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp eventually_prime_between_cubes
  classical
  let next : ℕ → ℕ := fun n => if h : N ≤ n then Classical.choose (hN n h) else 0
  have hnext : ∀ n, N ≤ n → (next n).Prime ∧ n ^ 3 ≤ next n ∧ next n + 1 < (n + 1) ^ 3 := by
    intro n h
    simp only [next, h, ↓reduceDIte]
    exact Classical.choose_spec (hN n h)
  obtain ⟨p₀, hp₀N, hp₀⟩ := Nat.exists_infinite_primes N
  let c : ℕ → ℕ := fun k => Nat.rec p₀ (fun _ q => next q) k
  have hc : ∀ k, N ≤ c k ∧ (c k).Prime := by
    intro k
    induction k with
    | zero => exact ⟨hp₀N, hp₀⟩
    | succ k ih =>
      obtain ⟨hpr, hle, -⟩ := hnext (c k) ih.1
      refine ⟨ih.1.trans ?_, hpr⟩
      calc c k ≤ c k ^ 3 := Nat.le_self_pow (by norm_num) _
        _ ≤ next (c k) := hle
  refine ⟨c, ⟨fun k => (hc k).2, fun k => (hnext (c k) (hc k).1).2.1,
    fun k => (hnext (c k) (hc k).1).2.2⟩⟩

/-- **Mills' theorem** (Mills 1947), formal-conjectures `Mills.exists'`, with no hypothesis. -/
theorem mills_exists' : ∃ A > 1, Mills.IsMills A := by
  obtain ⟨c, hc⟩ := exists_isCubeChain
  obtain ⟨A, hA1, hA, -⟩ := Mills.exists_mills_of_cubeChain hc
  exact ⟨A, hA1, hA⟩

/-- **Mills' constant exists**, formal-conjectures `Mills.exists_least`, with no hypothesis. -/
theorem mills_exists_least : ∃ A, Mills.IsMinMills A := by
  obtain ⟨A, hA1, hA⟩ := mills_exists'
  exact Mills.exists_isMinMills_of_exists ⟨A, hA1, hA⟩

end MillsUncond
