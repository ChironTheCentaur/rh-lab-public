import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Field

/-!
# Van der Corput estimates, rung V1: the Kusmin–Landau first-derivative test

`e x = exp(2πix)`.

`kusmin_landau_discrete`: let `x : ℕ → ℝ` have differences `δₙ = x(n+1) − x(n)` that are nondecreasing
and lie in `[k + λ, k + 1 − λ]` for one integer `k` and `0 < λ ≤ 1/2`, for every `n + 1 < N`. Then
`‖∑_{n<N} e(x n)‖ ≤ cot(πλ/2)`.

`kusmin_landau`: let `f` be differentiable with derivative `f'` on `[m, m + N − 1]` (`m : ℤ`), `f'` monotone
(nondecreasing or nonincreasing) there and `k + λ ≤ f' ≤ k + 1 − λ` there. Then
`‖∑_{n<N} e(f(m + n))‖ ≤ cot(πλ/2)`, and `kusmin_landau_inv` gives `≤ 1/λ`.

This is Graham–Kolesnik, *Van der Corput's method of exponential sums*, Theorem 2.1 (there `‖f'‖ ≥ λ` with
`f'` monotone; for a derivative that never reaches a near-integer value the two hypotheses are the same, since
`f'` has the intermediate value property), with Kusmin's and Landau's constant `cot(πλ/2)`. Only the integers
of the closed interval on which the hypotheses hold are summed.

Proof (Kusmin–Landau). Subtract `k n` from `x n` (it does not change `e(x n)`), so `λ ≤ δₙ ≤ 1 − λ`. With
`zₙ = e(xₙ)` and `cₙ = −1/2 − (i/2) cot(πδₙ)` one has `cₙ (e(δₙ) − 1) = 1`, so `zₙ = cₙ (zₙ₊₁ − zₙ)`.
Abel summation gives `∑_{n ≤ L+1} zₙ = (1 + c_L) z_{L+1} − c₀ z₀ + ∑_{n<L} (cₙ − cₙ₊₁) zₙ₊₁`. Here
`‖c₀‖, ‖1 + c_L‖ ≤ 1/(2 sin πλ)`, and `cₙ − cₙ₊₁ = (i/2)(cot πδₙ₊₁ − cot πδₙ)` telescopes because `cot` is
decreasing on `(0, π)`, to at most `cot πλ`. The total is `1/sin πλ + cot πλ = cot(πλ/2)`.
-/

namespace LeanClassics.VanDerCorput

open Real Finset

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_eq (x : ℝ) : e x = (Real.cos (2 * π * x) : ℂ) + (Real.sin (2 * π * x) : ℂ) * Complex.I := by
  unfold e
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem e_intCast_mul (k : ℤ) (n : ℕ) : e ((k : ℝ) * n) = 1 := by
  unfold e
  have : (((2 * π * ((k : ℝ) * n) : ℝ) : ℂ) * Complex.I) = ((k * n : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `cot` is nonincreasing on `(0, π)`: for `0 < πa ≤ πb < π`, `cot πb ≤ cot πa` (as `cos/sin`). -/
theorem cot_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Real.cos (π * b) / Real.sin (π * b) ≤ Real.cos (π * a) / Real.sin (π * a) := by
  have hsa : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsb : 0 < Real.sin (π * b) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsb hsa]
  have h := Real.sin_sub (π * b) (π * a)
  have hnn : 0 ≤ Real.sin (π * b - π * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

/-- On `[λ, 1 − λ]`, `sin(πδ) ≥ sin(πλ)`. -/
theorem sin_ge {lam δ : ℝ} (h1 : lam ≤ δ) (h2 : δ ≤ 1 - lam) (hlam : 0 < lam) :
    Real.sin (π * lam) ≤ Real.sin (π * δ) := by
  rcases le_total δ (1 / 2) with hd | hd
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · have : Real.sin (π * δ) = Real.sin (π * (1 - δ)) := by
      rw [show π * (1 - δ) = π - π * δ by ring, Real.sin_pi_sub]
    rw [this]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- The Kusmin–Landau coefficient `c(δ) = −1/2 − (i/2) cot(πδ)`. -/
noncomputable def cKL (δ : ℝ) : ℂ :=
  -1 / 2 - Complex.I / 2 * ((Real.cos (π * δ) / Real.sin (π * δ) : ℝ) : ℂ)

theorem cKL_mul (δ : ℝ) (h : Real.sin (π * δ) ≠ 0) : cKL δ * (e δ - 1) = 1 := by
  have h2 : 2 * π * δ = 2 * (π * δ) := by ring
  rw [e_eq, h2, Real.cos_two_mul, Real.sin_two_mul]
  unfold cKL
  have hpy := Real.sin_sq_add_cos_sq (π * δ)
  have hgs : Real.cos (π * δ) / Real.sin (π * δ) * Real.sin (π * δ) = Real.cos (π * δ) := by
    field_simp
  generalize Real.cos (π * δ) / Real.sin (π * δ) = g at *
  generalize hq : Real.cos (π * δ) ^ 2 = q at *
  generalize Real.sin (π * δ) = s at *
  generalize Real.cos (π * δ) = co at *
  apply Complex.ext
  · simp
    linear_combination co * hgs + hq
  · simp
    linear_combination s * hgs - g * hpy

theorem norm_cKL_aux (s co g : ℝ) (hs : 0 < s) (hpy : s ^ 2 + co ^ 2 = 1) (hg : g = co / s) :
    ‖(-1 / 2 - Complex.I / 2 * (g : ℂ) : ℂ)‖ = 1 / (2 * s) ∧
      ‖(1 + (-1 / 2 - Complex.I / 2 * (g : ℂ)) : ℂ)‖ = 1 / (2 * s) := by
  have hr : 0 ≤ 1 / (2 * s) := by positivity
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply]
    simp
    rw [hg]
    field_simp
    linear_combination hpy
  · rw [← sq_eq_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply]
    simp
    rw [hg]
    field_simp
    linear_combination hpy

theorem norm_cKL (δ : ℝ) (h : 0 < Real.sin (π * δ)) : ‖cKL δ‖ = 1 / (2 * Real.sin (π * δ)) :=
  (norm_cKL_aux _ (Real.cos (π * δ)) _ h (Real.sin_sq_add_cos_sq _) rfl).1

theorem norm_one_add_cKL (δ : ℝ) (h : 0 < Real.sin (π * δ)) :
    ‖1 + cKL δ‖ = 1 / (2 * Real.sin (π * δ)) :=
  (norm_cKL_aux _ (Real.cos (π * δ)) _ h (Real.sin_sq_add_cos_sq _) rfl).2

theorem norm_cKL_sub (a b : ℝ) :
    ‖cKL a - cKL b‖ =
      |Real.cos (π * b) / Real.sin (π * b) - Real.cos (π * a) / Real.sin (π * a)| / 2 := by
  unfold cKL
  have : (-1 / 2 - Complex.I / 2 * ((Real.cos (π * a) / Real.sin (π * a) : ℝ) : ℂ)) -
      (-1 / 2 - Complex.I / 2 * ((Real.cos (π * b) / Real.sin (π * b) : ℝ) : ℂ)) =
      ((((Real.cos (π * b) / Real.sin (π * b) - Real.cos (π * a) / Real.sin (π * a)) / 2 : ℝ) : ℂ)) *
        Complex.I := by
    push_cast
    ring
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_two]

/-- Abel summation for `zₙ = cₙ (zₙ₊₁ − zₙ)`, `n < L + 1`. -/
theorem abel (z c : ℕ → ℂ) (L : ℕ) (hz : ∀ n, n < L + 1 → z n = c n * (z (n + 1) - z n)) :
    ∑ n ∈ range (L + 2), z n =
      (1 + c L) * z (L + 1) - c 0 * z 0 + ∑ n ∈ range L, (c n - c (n + 1)) * z (n + 1) := by
  have key : ∀ m, m < L + 1 → ∑ n ∈ range (m + 1), z n =
      c m * z (m + 1) - c 0 * z 0 + ∑ n ∈ range m, (c n - c (n + 1)) * z (n + 1) := by
    intro m
    induction m with
    | zero =>
      intro h
      simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, add_zero]
      have := hz 0 h
      linear_combination this
    | succ m ih =>
      intro h
      rw [sum_range_succ, ih (by omega), sum_range_succ]
      have := hz (m + 1) h
      linear_combination this
  rw [sum_range_succ, key L (by omega)]
  ring

/-- The constant: `(1 + cos πλ)/sin πλ = cot(πλ/2)`. -/
theorem cot_half (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 2) :
    Real.cot (π * lam / 2) = (1 + Real.cos (π * lam)) / Real.sin (π * lam) := by
  have hu : π * lam = 2 * (π * lam / 2) := by ring
  have hs : 0 < Real.sin (π * lam / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc : 0 < Real.cos (π * lam / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [Real.cot_eq_cos_div_sin, hu, Real.cos_two_mul, Real.sin_two_mul]
  field_simp
  ring

/-- **Kusmin–Landau, discrete form.** Nondecreasing differences in `[k + λ, k + 1 − λ]` give
`‖∑_{n<N} e(xₙ)‖ ≤ cot(πλ/2)`. -/
theorem kusmin_landau_discrete (x : ℕ → ℝ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 2)
    (hδ : ∀ n, n + 1 < N → (k : ℝ) + lam ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ k + 1 - lam)
    (hmono : ∀ n, n + 2 < N → x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) :
    ‖∑ n ∈ range N, e (x n)‖ ≤ Real.cot (π * lam / 2) := by
  rw [cot_half lam hlam hlam']
  have hsl : 0 < Real.sin (π * lam) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcl : 0 ≤ Real.cos (π * lam) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  -- shift by `k n`
  set y : ℕ → ℝ := fun n => x n - k * n with hy
  have hey : ∀ n, e (x n) = e (y n) := by
    intro n
    have : x n = y n + k * n := by simp [hy]
    rw [this, e_add, e_intCast_mul, mul_one]
  simp_rw [hey]
  set d : ℕ → ℝ := fun n => y (n + 1) - y n with hd
  have hd' : ∀ n, d n = x (n + 1) - x n - k := by
    intro n; simp only [hd, hy]; push_cast; ring
  match N with
  | 0 => simp; positivity
  | 1 =>
    simp only [range_one, sum_singleton, norm_e]
    rw [le_div_iff₀ hsl]
    nlinarith [Real.sin_le_one (π * lam)]
  | L + 2 =>
    have hdI : ∀ n, n < L + 1 → lam ≤ d n ∧ d n ≤ 1 - lam := by
      intro n hn
      obtain ⟨h1, h2⟩ := hδ n (by omega)
      rw [hd' n]; constructor <;> linarith
    have hsin : ∀ n, n < L + 1 → Real.sin (π * lam) ≤ Real.sin (π * d n) := by
      intro n hn
      exact sin_ge (hdI n hn).1 (hdI n hn).2 hlam
    set g : ℕ → ℝ := fun n => Real.cos (π * d n) / Real.sin (π * d n) with hg
    have hgG : ∀ n, n < L + 1 → g n ≤ Real.cos (π * lam) / Real.sin (π * lam) ∧
        -(Real.cos (π * lam) / Real.sin (π * lam)) ≤ g n := by
      intro n hn
      obtain ⟨h1, h2⟩ := hdI n hn
      constructor
      · exact cot_anti hlam h1 (by linarith)
      · have := cot_anti (a := d n) (b := 1 - lam) (by linarith) h2 (by linarith)
        have e1 : Real.cos (π * (1 - lam)) = -Real.cos (π * lam) := by
          rw [show π * (1 - lam) = π - π * lam by ring, Real.cos_pi_sub]
        have e2 : Real.sin (π * (1 - lam)) = Real.sin (π * lam) := by
          rw [show π * (1 - lam) = π - π * lam by ring, Real.sin_pi_sub]
        rw [e1, e2, neg_div] at this
        exact this
    have hganti : ∀ n, n < L → g (n + 1) ≤ g n := by
      intro n hn
      have hm := hmono n (by omega)
      have h1 := hdI n (by omega)
      have h2 := hdI (n + 1) (by omega)
      have : d n ≤ d (n + 1) := by
        rw [hd' n, hd' (n + 1)]; linarith
      exact cot_anti (by linarith [h1.1]) this (by linarith [h2.2])
    set c : ℕ → ℂ := fun n => cKL (d n) with hc
    have hz : ∀ n, n < L + 1 → e (y n) = c n * (e (y (n + 1)) - e (y n)) := by
      intro n hn
      have hyn : y (n + 1) = y n + d n := by simp only [hd]; ring
      rw [hyn, e_add]
      have := cKL_mul (d n) (ne_of_gt (lt_of_lt_of_le hsl (hsin n hn)))
      simp only [hc]
      linear_combination (-(e (y n))) * this
    rw [abel (fun n => e (y n)) c L hz]
    have hc0 : ‖c 0‖ ≤ 1 / (2 * Real.sin (π * lam)) := by
      simp only [hc]
      rw [norm_cKL _ (lt_of_lt_of_le hsl (hsin 0 (by omega)))]
      gcongr
      exact hsin 0 (by omega)
    have hcL : ‖1 + c L‖ ≤ 1 / (2 * Real.sin (π * lam)) := by
      simp only [hc]
      rw [norm_one_add_cKL _ (lt_of_lt_of_le hsl (hsin L (by omega)))]
      gcongr
      exact hsin L (by omega)
    have hmid : ∑ n ∈ range L, ‖(c n - c (n + 1)) * e (y (n + 1))‖ = (g 0 - g L) / 2 := by
      have : ∀ n ∈ range L, ‖(c n - c (n + 1)) * e (y (n + 1))‖ = (g n - g (n + 1)) / 2 := by
        intro n hn
        rw [mem_range] at hn
        rw [norm_mul, norm_e, mul_one]
        simp only [hc]
        rw [norm_cKL_sub]
        have := hganti n hn
        simp only [hg] at this
        rw [abs_of_nonpos (by linarith)]
        simp only [hg]
        ring
      rw [sum_congr rfl this, ← sum_div, sum_range_sub' g L]
    have hg0 := (hgG 0 (by omega)).1
    have hgL := (hgG L (by omega)).2
    calc ‖(1 + c L) * e (y (L + 1)) - c 0 * e (y 0) +
          ∑ n ∈ range L, (c n - c (n + 1)) * e (y (n + 1))‖
        ≤ ‖(1 + c L) * e (y (L + 1))‖ + ‖c 0 * e (y 0)‖ +
          ∑ n ∈ range L, ‖(c n - c (n + 1)) * e (y (n + 1))‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖1 + c L‖ + ‖c 0‖ + (g 0 - g L) / 2 := by
          rw [hmid, norm_mul, norm_mul, norm_e, norm_e, mul_one, mul_one]
      _ ≤ 1 / (2 * Real.sin (π * lam)) + 1 / (2 * Real.sin (π * lam)) +
          Real.cos (π * lam) / Real.sin (π * lam) := by
          linarith
      _ = (1 + Real.cos (π * lam)) / Real.sin (π * lam) := by
          field_simp
          ring

/-- **Kusmin–Landau, nondecreasing `f'`.** -/
theorem kusmin_landau_mono (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (π * lam / 2) := by
  -- the mean value theorem on `[m + n, m + n + 1]`
  have mvt : ∀ n : ℕ, n + 1 < N → ∃ ξ ∈ Set.Icc ((m : ℝ) + n) (m + n + 1),
      ξ ∈ Set.Icc (m : ℝ) (m + N - 1) ∧ f (m + (n + 1 : ℕ)) - f (m + n) = f' ξ := by
    intro n hn
    have hN : ((n : ℝ) + 1 + 1) ≤ N := by exact_mod_cast hn
    have hsub : Set.Icc ((m : ℝ) + n) (m + n + 1) ⊆ Set.Icc (m : ℝ) (m + N - 1) := by
      intro t ht
      exact ⟨by linarith [ht.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by linarith [ht.2]⟩
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' (show (m : ℝ) + n < m + n + 1 by linarith)
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hsub (Set.Ioo_subset_Icc_self ht)))
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, hsub (Set.Ioo_subset_Icc_self hξ), ?_⟩
    rw [hξe]
    push_cast
    ring_nf
  apply kusmin_landau_discrete (fun n => f (m + n)) N k lam hlam hlam'
  · intro n hn
    obtain ⟨ξ, -, hξ, he⟩ := mvt n hn
    rw [he]
    exact hk ξ hξ
  · intro n hn
    obtain ⟨ξ₁, hξ₁, hξ₁', he₁⟩ := mvt n (by omega)
    obtain ⟨ξ₂, hξ₂, hξ₂', he₂⟩ := mvt (n + 1) hn
    rw [he₁, show n + 2 = (n + 1) + 1 by ring, he₂]
    apply hmono hξ₁' hξ₂'
    have := hξ₁.2
    have := hξ₂.1
    push_cast at *
    linarith

/-- **Kusmin–Landau** (Graham–Kolesnik Theorem 2.1, with the constant `cot(πλ/2)`). If `f' = f′` on
`[m, m + N − 1]`, `f'` is monotone there and `k + λ ≤ f' ≤ k + 1 − λ` there (`k ∈ ℤ`, `0 < λ ≤ 1/2`), then
`‖∑_{n<N} e(f(m + n))‖ ≤ cot(πλ/2)`. -/
theorem kusmin_landau (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨
      AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (π * lam / 2) := by
  rcases hmono with hmono | hanti
  · exact kusmin_landau_mono f f' m N k lam hlam hlam' hf hmono hk
  · have h := kusmin_landau_mono (fun t => -f t) (fun t => -f' t) m N (-k - 1) lam hlam hlam'
      (fun t ht => (hf t ht).neg) (fun a ha b hb hab => neg_le_neg (hanti ha hb hab))
      (fun t ht => by
        obtain ⟨h1, h2⟩ := hk t ht
        push_cast
        constructor <;> linarith)
    simp_rw [e_neg, ← map_sum, Complex.norm_conj] at h
    exact h

/-- **Kusmin–Landau, `≪ 1/λ` form**: under the hypotheses of `kusmin_landau`,
`‖∑_{n<N} e(f(m + n))‖ ≤ 1/λ`. -/
theorem kusmin_landau_inv (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨
      AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 1 / lam := by
  refine (kusmin_landau f f' m N k lam hlam hlam' hf hmono hk).trans ?_
  rw [cot_half lam hlam hlam']
  have hsl : 2 * lam ≤ Real.sin (π * lam) := by
    have := Real.mul_le_sin (x := π * lam) (by positivity) (by nlinarith [Real.pi_pos])
    rw [show 2 / π * (π * lam) = 2 * lam by field_simp] at this
    exact this
  have hc : Real.cos (π * lam) ≤ 1 := Real.cos_le_one _
  rw [div_le_div_iff₀ (by linarith) hlam]
  nlinarith

/-- The hypotheses of `kusmin_landau` are met, and its bound attained, by `f(t) = t/2` (`λ = 1/2`, where
`cot(π/4) = 1` and the one-term sum has norm `1`): `‖∑_{n<N} e(n/2)‖ ≤ 1`. -/
theorem sum_e_half_le (N : ℕ) : ‖∑ n ∈ range N, e ((n : ℝ) / 2)‖ ≤ 1 := by
  have h := kusmin_landau (fun t => t / 2) (fun _ => 1 / 2) 0 N 0 (1 / 2) (by norm_num) le_rfl
    (fun t _ => by simpa using (hasDerivAt_id t).div_const 2)
    (Or.inl fun _ _ _ _ _ => le_rfl) (fun _ _ => by norm_num)
  have hc : Real.cot (π * (1 / 2) / 2) = 1 := by
    rw [show π * (1 / 2) / 2 = π / 4 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, div_self (by positivity)]
  rw [hc] at h
  simpa using h

end LeanClassics.VanDerCorput
