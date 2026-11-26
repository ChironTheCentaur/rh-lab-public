import ConnesCvS.PolyPos
import ConnesCvS.SineForm
import ConnesCvS.TestFn

/-!
# Chain step L2c, part b: a kernel-checked certificate that a cosine polynomial is symmetric unimodal

`h(y) = Σ_{n ≤ N} a_n cos(c_n y)`, `c_n = 2πn/L`. With `θ = c_1 y` (a bijection `[0, L/2] → [0, π]`),
`h'(y) = −c_1 Σ a_n n sin(nθ) = −c_1 sin θ · P_a(cos θ)`, `P_a = Σ a_n n U_{n−1}` (Chebyshev `U`, coefficients built
here by the recurrence, `sin_Ucoef`). For every `a` within `e` (entrywise) of a rational centre `A/D`:

* the integer polynomial `D·P_{A/D} − M` is positive on `[-1, 1]` (`PolyPos.check`, kernel `decide`), and
  `e Σ n² ≤ M/D` absorbs the perturbation (`|sin nθ| ≤ n sin θ`), so `h' < 0` on `(0, L/2)`;
* `h(L/2) = Σ (−1)^n a_n > 0` from the centre with margin `e (N + 1)`.

Hence `cut L h` is symmetric decreasing and `h(0) > 0`: the hypotheses `hH`, `h0` of `SineForm.weighted_sum_neg`.
-/

open Real Finset Set

namespace ConnesCvS.UnimodalCert

open PolyPos SineForm TestFn Autocorr

/-- Coefficients of the Chebyshev polynomial `U_n` (lowest degree first), by the three-term recurrence. -/
def Ucoef : ℕ → List ℤ
  | 0 => [1]
  | 1 => [0, 2]
  | n + 2 => addL (0 :: (Ucoef (n + 1)).map (2 * ·)) ((Ucoef n).map (-1 * ·))

lemma sin_Ucoef (n : ℕ) (θ : ℝ) : sin ((n + 1 : ℕ) * θ) = sin θ * evalL (Ucoef n) (cos θ) := by
  suffices h : ∀ n : ℕ, sin ((n + 1 : ℕ) * θ) = sin θ * evalL (Ucoef n) (cos θ) ∧
      sin ((n + 2 : ℕ) * θ) = sin θ * evalL (Ucoef (n + 1)) (cos θ) from (h n).1
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [Ucoef, evalL], ?_⟩
    simp only [Ucoef, evalL]; push_cast
    rw [sin_two_mul]; ring
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have key : sin (((n + 1 + 2 : ℕ) : ℝ) * θ) =
        2 * cos θ * sin (((n + 2 : ℕ) : ℝ) * θ) - sin (((n + 1 : ℕ) : ℝ) * θ) := by
      have e3 : ((n + 1 + 2 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have e1 : ((n + 1 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [e3, e1, sin_add, sin_sub]; ring
    rw [key, h1, h2, show n + 1 + 1 = n + 2 from rfl]
    simp only [Ucoef, evalL_addL, evalL_map_mul, evalL]; push_cast; ring

/-- `Σ_{n < N} A_{n+1} (n+1) U_n`. -/
def psum (A : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => addL (psum A n) ((Ucoef n).map ((A (n + 1) * (n + 1 : ℕ)) * ·))

/-- The certified polynomial: `Σ_{n=1}^{N} A_n n U_{n−1} − M`. -/
def pcoef (N : ℕ) (A : ℕ → ℤ) (M : ℤ) : List ℤ := addL [-M] (psum A N)

lemma sin_mul_psum (A : ℕ → ℤ) (N : ℕ) (θ : ℝ) :
    sin θ * evalL (psum A N) (cos θ) = ∑ n ∈ range (N + 1), (A n : ℝ) * n * sin (n * θ) := by
  induction N with
  | zero => simp [psum, evalL]
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    simp only [psum, evalL_addL, evalL_map_mul]
    rw [mul_add, sin_Ucoef]; push_cast; ring

lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |sin (n * θ)| ≤ n * |sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, sin_add]
    calc |sin (n * θ) * cos θ + cos (n * θ) * sin θ| ≤ |sin (n * θ)| * |cos θ| + |cos (n * θ)| * |sin θ| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ n * |sin θ| * 1 + 1 * |sin θ| := by
          gcongr
          · exact abs_cos_le_one _
          · exact abs_cos_le_one _
      _ = (n + 1) * |sin θ| := by ring

lemma cc_eq (L : ℝ) (n : ℕ) : cc L n = n * cc L 1 := by unfold cc; push_cast; ring

/-- **Unimodality certificate.** -/
theorem unimodal_of_check {L : ℝ} (hL : 0 < L) {N k : ℕ} {A : ℕ → ℤ} {D : ℝ} (hD : 0 < D) {M : ℤ}
    {a : ℕ → ℝ} {e : ℝ}
    (hc : check k (pcoef N A M) = true)
    (ha : ∀ n ∈ range (N + 1), |a n - A n / D| ≤ e)
    (hm : e * ∑ n ∈ range (N + 1), (n : ℝ) ^ 2 ≤ M / D)
    (hend : e * (N + 1) < ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (A n / D)) :
    SymmDecreasing (cut L (cosPoly L N a)) ∧ 0 < cosPoly L N a 0 := by
  set h := cosPoly L N a
  have c1 : 0 < cc L 1 := by unfold cc; positivity
  have he0 : 0 ≤ e := (abs_nonneg _).trans (ha 0 (mem_range.mpr (Nat.succ_pos N)))
  -- (1) sinPoly > 0 on (0, L/2)
  have hsin : ∀ y ∈ Ioo 0 (L / 2), 0 < sinPoly L N a y := by
    intro y hy
    set θ := cc L 1 * y
    have hθ : θ ∈ Ioo 0 π := by
      constructor
      · exact mul_pos c1 hy.1
      · have : θ = 2 * π * y / L := by simp only [θ, cc]; push_cast; ring
        rw [this, div_lt_iff₀ hL]; nlinarith [pi_pos, hy.2]
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsp : sinPoly L N a y = cc L 1 * ∑ n ∈ range (N + 1), a n * n * sin (n * θ) := by
      unfold sinPoly; rw [mul_sum]
      exact sum_congr rfl fun n _ => by rw [cc_eq L n, show (n : ℝ) * cc L 1 * y = n * θ by ring]; ring
    rw [hsp]; apply mul_pos c1
    -- centre
    have hcen : sin θ * (M / D) < ∑ n ∈ range (N + 1), (A n / D : ℝ) * n * sin (n * θ) := by
      have hp := posOn_of_check hc (w := cos θ) ⟨neg_one_le_cos θ, cos_le_one θ⟩
      simp only [pcoef, evalL_addL, evalL] at hp
      have h2 := sin_mul_psum A N θ
      have : ∑ n ∈ range (N + 1), (A n / D : ℝ) * n * sin (n * θ) =
          (sin θ * evalL (psum A N) (cos θ)) / D := by
        rw [h2, sum_div]; exact sum_congr rfl fun n _ => by ring
      rw [this, lt_div_iff₀ hD]
      have : sin θ * (M : ℝ) < sin θ * evalL (psum A N) (cos θ) := by
        apply mul_lt_mul_of_pos_left _ hs; push_cast at hp; linarith
      have hMD : sin θ * ((M : ℝ) / D) * D = sin θ * M := by field_simp
      linarith
    -- perturbation
    have hpert : |∑ n ∈ range (N + 1), (a n - A n / D) * n * sin (n * θ)| ≤ e * ∑ n ∈ range (N + 1), (n : ℝ) ^ 2 * sin θ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have := abs_sin_nat_mul_le n θ
      rw [abs_of_pos hs] at this
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc |a n - A n / D| * n * |sin (n * θ)| ≤ e * n * (n * sin θ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (ha n hn) hn0) this (abs_nonneg _)
              (mul_nonneg he0 hn0)
        _ = e * ((n : ℝ) ^ 2 * sin θ) := by ring
    have hsplit : ∑ n ∈ range (N + 1), a n * n * sin (n * θ) =
        ∑ n ∈ range (N + 1), (A n / D : ℝ) * n * sin (n * θ) +
        ∑ n ∈ range (N + 1), (a n - A n / D) * n * sin (n * θ) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
    have hS : ∑ n ∈ range (N + 1), (n : ℝ) ^ 2 * sin θ = (∑ n ∈ range (N + 1), (n : ℝ) ^ 2) * sin θ := by
      rw [sum_mul]
    rw [hS] at hpert
    have := neg_abs_le (∑ n ∈ range (N + 1), (a n - A n / D) * n * sin (n * θ))
    rw [hsplit]
    nlinarith
  -- (2) antitone on [0, L/2]
  have hanti : AntitoneOn h (Icc 0 (L / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (L / 2)) (continuous_cosPoly L N a).continuousOn
    · exact fun y _ => (hasDerivAt_cosPoly L N a y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_cosPoly L N a y).deriv]
      linarith [hsin y hy]
  -- (3) evenness
  have heven : ∀ y, h (-y) = h y := by
    intro y; simp only [h, cosPoly]
    exact sum_congr rfl fun n _ => by rw [mul_neg, cos_neg]
  have habs : ∀ y, h y = h |y| := by
    intro y; rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, heven]
  -- (4) h(L/2) > 0
  have hhalf : 0 < h (L / 2) := by
    have := (cosPoly_half hL N a).1
    simp only [h]; rw [this]
    have hb : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (A n / D) - e * (N + 1) ≤
        ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * a n := by
      have : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * a n - ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (A n / D) =
          ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (a n - A n / D) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ => by ring
      have hlow : -(e * (N + 1)) ≤ ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (a n - A n / D) := by
        have : |∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (a n - A n / D)| ≤ e * (N + 1) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          have : ∑ n ∈ range (N + 1), |(-1 : ℝ) ^ n * (a n - A n / D)| ≤ ∑ _n ∈ range (N + 1), e :=
            sum_le_sum fun n hn => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact ha n hn
          simpa [mul_comm] using this
        linarith [neg_abs_le (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (a n - A n / D))]
      linarith
    linarith
  have hmem : ∀ z, |z| ≤ L / 2 → |z| ∈ Icc 0 (L / 2) := fun z hz => ⟨abs_nonneg z, hz⟩
  have hL2 : L / 2 ∈ Icc 0 (L / 2) := ⟨by positivity, le_rfl⟩
  have hge : ∀ z, |z| ≤ L / 2 → h (L / 2) ≤ h z := fun z hz => by
    rw [habs z]; exact hanti (hmem z hz) hL2 hz
  refine ⟨fun x y hxy => ?_, ?_⟩
  · simp only [cut, indicator, Set.mem_Icc, ← abs_le]
    by_cases hy : |y| ≤ L / 2
    · have hx : |x| ≤ L / 2 := hxy.trans hy
      simp only [hy, hx, ↓reduceIte]; rw [habs x, habs y]
      exact hanti (hmem x hx) (hmem y hy) hxy
    · simp only [hy, ↓reduceIte]
      split_ifs with hx
      · linarith [hge x hx]
      · exact le_rfl
  · linarith [hge 0 (by rw [abs_zero]; positivity)]

/-- Satisfiability witness: `2 + cos y` on `[-π, π]`, certified with `A = (2, 1)`, `D = 1`, `e = 0`, `M = 0`, depth 0. -/
theorem unimodal_of_check_example :
    SymmDecreasing (cut (2 * π) (cosPoly (2 * π) 1 (fun n => if n = 0 then 2 else 1))) ∧
      0 < cosPoly (2 * π) 1 (fun n => if n = 0 then 2 else 1) 0 :=
  unimodal_of_check (k := 0) (A := fun n => if n = 0 then 2 else if n = 1 then 1 else 0) (D := 1) (M := 0) (e := 0)
    (by positivity) one_pos (by decide)
    (fun n hn => by
      rcases (show n = 0 ∨ n = 1 by simp at hn; omega) with rfl | rfl <;> simp)
    (by simp) (by simp [sum_range_succ])

end ConnesCvS.UnimodalCert
