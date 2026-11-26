import JensenPolya.Basic

/-!
# Degree-3 Jensen polynomials: hyperbolicity is the higher-order Turán inequality

For a real sequence `α`, the cubic Jensen polynomial is
`J^{3,n}_α(X) = α(n) + 3α(n+1) X + 3α(n+2) X² + α(n+3) X³` (`JensenPolya.jensenPoly α 3 n`).

* `XiJensen3.higherTuran α n`: the higher-order Turán expression (Dimitrov 1998, Proc. AMS 126;
  the form used by Dimitrov–Lucas 2011, Proc. AMS 139)
  `4 (α₁² − α₀α₂)(α₂² − α₁α₃) − (α₁α₂ − α₀α₃)²` with `αᵢ = α(n+i)`.
* `XiJensen3.discr_jensenCubic`: the discriminant of `J^{3,n}_α` is `27 · higherTuran α n`.
* **`XiJensen3.isHyperbolic_jensenPoly_three_iff`**: for `α(n+3) ≠ 0`, `J^{3,n}_α` is hyperbolic iff
  `0 ≤ higherTuran α n`. The degree-3 analogue of `JensenPolya.isHyperbolic_jensenPoly_two_iff`.
  Proof over `ℂ`: the discriminant is `a⁴ ∏(zᵢ − zⱼ)²` (Mathlib's `Cubic.discr_eq_prod_three_roots`);
  real roots make it a real square; a non-real root `u` brings `conj u` and a real third root, and
  then the product squared is `−4 (Im u)² |u − w|⁴ < 0`.
* **`XiJensen3.higherTuran_nonneg_iff`**: for a positive sequence with strict Turán inequalities at
  `n` and `n+1`, with the normalised Turán gaps `x = 1 − α₀α₂/α₁²`, `y = 1 − α₁α₃/α₂²`,
  `0 ≤ higherTuran α n ↔ |1/√y − 1/√x| ≤ 1`.
-/

open Polynomial ComplexConjugate

namespace XiJensen3

open JensenPolya

/-- The higher-order Turán expression `4 (α₁² − α₀α₂)(α₂² − α₁α₃) − (α₁α₂ − α₀α₃)²`,
`αᵢ = α(n+i)` (Dimitrov 1998). -/
def higherTuran (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  4 * (α (n + 1) ^ 2 - α n * α (n + 2)) * (α (n + 2) ^ 2 - α (n + 1) * α (n + 3)) -
    (α (n + 1) * α (n + 2) - α n * α (n + 3)) ^ 2

/-- `J^{3,n}_α` as a Mathlib `Cubic`: `a X³ + b X² + c X + d`. -/
noncomputable def jensenCubic (α : ℕ → ℝ) (n : ℕ) : Cubic ℝ :=
  ⟨α (n + 3), 3 * α (n + 2), 3 * α (n + 1), α n⟩

theorem toPoly_jensenCubic (α : ℕ → ℝ) (n : ℕ) : (jensenCubic α n).toPoly = jensenPoly α 3 n := by
  ext j
  rw [coeff_jensenPoly]
  rcases j with _ | _ | _ | _ | j
  · rw [Cubic.coeff_eq_d]; simp [jensenCubic]
  · rw [Cubic.coeff_eq_c]; simp [jensenCubic]
  · rw [Cubic.coeff_eq_b]; simp [jensenCubic, Nat.choose]
  · rw [Cubic.coeff_eq_a]; simp [jensenCubic]
  · rw [Cubic.coeff_eq_zero (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem discr_jensenCubic (α : ℕ → ℝ) (n : ℕ) :
    (jensenCubic α n).discr = 27 * higherTuran α n := by
  simp only [Cubic.discr, jensenCubic, higherTuran]
  ring

/-- A conjugate pair `u, conj u` (`Im u ≠ 0`) with a third point `w` making the sum real:
`((u − v)(u − w)(v − w))²` is a negative real. -/
theorem re_sq_prod_neg {u v w : ℂ} (hu : u.im ≠ 0) (hv : v = conj u) (hs : (u + v + w).im = 0) :
    (((u - v) * (u - w) * (v - w)) ^ 2).re < 0 := by
  subst hv
  have hw : w.im = 0 := by simpa using hs
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := w
  simp only at hu hw
  subst hw
  have hb : 0 < b ^ 2 := by positivity
  have hR : 0 < ((a - c) ^ 2 + b ^ 2) ^ 2 := by positivity
  have h : (((⟨a, b⟩ - conj ⟨a, b⟩) * (⟨a, b⟩ - ⟨c, 0⟩) * (conj ⟨a, b⟩ - ⟨c, 0⟩) : ℂ) ^ 2).re =
      -4 * b ^ 2 * ((a - c) ^ 2 + b ^ 2) ^ 2 := by
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [h]
  nlinarith

/-- `((x − y)(x − z)(y − z))²` is invariant under permuting `x, y, z`. -/
private theorem sq_prod_perm (x y z : ℂ) :
    ((y - x) * (y - z) * (x - z)) ^ 2 = ((x - y) * (x - z) * (y - z)) ^ 2 ∧
    ((x - z) * (x - y) * (z - y)) ^ 2 = ((x - y) * (x - z) * (y - z)) ^ 2 ∧
    ((y - z) * (y - x) * (z - x)) ^ 2 = ((x - y) * (x - z) * (y - z)) ^ 2 ∧
    ((z - x) * (z - y) * (x - y)) ^ 2 = ((x - y) * (x - z) * (y - z)) ^ 2 ∧
    ((z - y) * (z - x) * (y - x)) ^ 2 = ((x - y) * (x - z) * (y - z)) ^ 2 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Degree three:** for `α(n+3) ≠ 0`, the Jensen polynomial `J^{3,n}_α` is hyperbolic iff the
higher-order Turán inequality `0 ≤ 4 (α₁² − α₀α₂)(α₂² − α₁α₃) − (α₁α₂ − α₀α₃)²` holds. -/
theorem isHyperbolic_jensenPoly_three_iff {α : ℕ → ℝ} {n : ℕ} (ha : α (n + 3) ≠ 0) :
    IsHyperbolic (jensenPoly α 3 n) ↔ 0 ≤ higherTuran α n := by
  set P := jensenCubic α n with hP
  have hPa : P.a ≠ 0 := ha
  set φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hsplit : Splits (P.toPoly.map φ) := IsAlgClosed.splits _
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three hPa).mp hsplit
  have hpoly : P.toPoly = jensenPoly α 3 n := toPoly_jensenCubic α n
  have hne : P.toPoly.map φ ≠ 0 := Polynomial.map_ne_zero (Cubic.ne_zero_of_a_ne_zero hPa)
  -- the complex zeros of `J^{3,n}_α` are exactly `x, y, z`
  have hmem : ∀ w : ℂ, aeval w (jensenPoly α 3 n) = 0 ↔ w = x ∨ w = y ∨ w = z := by
    intro w
    have : w ∈ (Cubic.map φ P).roots ↔ aeval w (jensenPoly α 3 n) = 0 := by
      rw [Cubic.map_roots, mem_roots hne, IsRoot, eval_map, ← hpoly, aeval_def]
    rw [← this, h3]
    simp
  have hdisc := Cubic.discr_eq_prod_three_roots hPa h3
  rw [show P.discr = 27 * higherTuran α n from discr_jensenCubic α n] at hdisc
  have hφ : ∀ r : ℝ, φ r = (r : ℂ) := fun _ => rfl
  rw [hφ, hφ] at hdisc
  constructor
  · intro h
    have hx := h x ((hmem x).mpr (Or.inl rfl))
    have hy := h y ((hmem y).mpr (Or.inr (Or.inl rfl)))
    have hz := h z ((hmem z).mpr (Or.inr (Or.inr rfl)))
    have ex : x = (x.re : ℂ) := Complex.ext rfl (by simp [hx])
    have ey : y = (y.re : ℂ) := Complex.ext rfl (by simp [hy])
    have ez : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    rw [ex, ey, ez] at hdisc
    have hr : 27 * higherTuran α n =
        (P.a * P.a * (x.re - y.re) * (x.re - z.re) * (y.re - z.re)) ^ 2 := by
      exact_mod_cast hdisc
    nlinarith [sq_nonneg (P.a * P.a * (x.re - y.re) * (x.re - z.re) * (y.re - z.re))]
  · intro hT w hw
    by_contra him
    -- `conj w` is a zero too, and differs from `w`
    have hcw : aeval (conj w) (jensenPoly α 3 n) = 0 := by
      have := Polynomial.aeval_algHom_apply (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) w (jensenPoly α 3 n)
      simpa [hw] using this
    have hne' : conj w ≠ w := by
      intro h
      apply him
      have := congrArg Complex.im h
      simp at this
      linarith
    -- the sum of the roots is real
    have hsum : (x + y + z).im = 0 := by
      have hb := Cubic.b_eq_three_roots hPa h3
      rw [hφ, hφ] at hb
      have := congrArg Complex.im hb
      simp only [Complex.ofReal_im, Complex.im_ofReal_mul, Complex.neg_im] at this
      have h2 : P.a * (x + y + z).im = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left hPa
    -- so two of `x, y, z` are `w, conj w` and the product squared is a negative real
    have hE : (((x - y) * (x - z) * (y - z)) ^ 2).re < 0 := by
      obtain ⟨p1, p2, p3, p4, p5⟩ := sq_prod_perm x y z
      rcases (hmem w).mp hw with hw1 | hw1 | hw1 <;>
        rcases (hmem (conj w)).mp hcw with hc1 | hc1 | hc1
      · exact absurd (hc1.trans hw1.symm) hne'
      · exact re_sq_prod_neg (by rwa [hw1] at him) (by rw [← hc1, hw1]) hsum
      · have k := re_sq_prod_neg (u := x) (v := z) (w := y) (by rwa [hw1] at him)
          (by rw [← hc1, hw1]) (by rw [show x + z + y = x + y + z by ring]; exact hsum)
        rwa [p2] at k
      · have k := re_sq_prod_neg (u := y) (v := x) (w := z) (by rwa [hw1] at him)
          (by rw [← hc1, hw1]) (by rw [show y + x + z = x + y + z by ring]; exact hsum)
        rwa [p1] at k
      · exact absurd (hc1.trans hw1.symm) hne'
      · have k := re_sq_prod_neg (u := y) (v := z) (w := x) (by rwa [hw1] at him)
          (by rw [← hc1, hw1]) (by rw [show y + z + x = x + y + z by ring]; exact hsum)
        rwa [p3] at k
      · have k := re_sq_prod_neg (u := z) (v := x) (w := y) (by rwa [hw1] at him)
          (by rw [← hc1, hw1]) (by rw [show z + x + y = x + y + z by ring]; exact hsum)
        rwa [p4] at k
      · have k := re_sq_prod_neg (u := z) (v := y) (w := x) (by rwa [hw1] at him)
          (by rw [← hc1, hw1]) (by rw [show z + y + x = x + y + z by ring]; exact hsum)
        rwa [p5] at k
      · exact absurd (hc1.trans hw1.symm) hne'
    rw [show ((P.a : ℂ) * P.a * (x - y) * (x - z) * (y - z)) ^ 2 =
        ((P.a ^ 4 : ℝ) : ℂ) * ((x - y) * (x - z) * (y - z)) ^ 2 by push_cast; ring] at hdisc
    have hre := congrArg Complex.re hdisc
    rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
    have h2 : 0 < P.a ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hPa))
    have h4 : 0 < P.a ^ 4 := by
      rw [show P.a ^ 4 = P.a ^ 2 * P.a ^ 2 by ring]
      exact mul_pos h2 h2
    nlinarith [mul_neg_of_pos_of_neg h4 hE]

/-- **The higher-order Turán inequality as a gap condition.** For a positive sequence with strict
Turán inequalities at `n` and `n+1`, write the normalised Turán gaps `x = 1 − α₀α₂/α₁²` and
`y = 1 − α₁α₃/α₂²` (`αᵢ = α(n+i)`). Then `0 ≤ higherTuran α n` iff `|1/√y − 1/√x| ≤ 1`. -/
theorem higherTuran_nonneg_iff {α : ℕ → ℝ} {n : ℕ} (h0 : 0 < α n) (h1 : 0 < α (n + 1))
    (h2 : 0 < α (n + 2)) (h3 : 0 < α (n + 3))
    (hx : 0 < 1 - α n * α (n + 2) / α (n + 1) ^ 2)
    (hy : 0 < 1 - α (n + 1) * α (n + 3) / α (n + 2) ^ 2) :
    0 ≤ higherTuran α n ↔
      |1 / √(1 - α (n + 1) * α (n + 3) / α (n + 2) ^ 2) -
        1 / √(1 - α n * α (n + 2) / α (n + 1) ^ 2)| ≤ 1 := by
  set p := α n
  set q := α (n + 1)
  set r := α (n + 2)
  set s := α (n + 3)
  set x := 1 - p * r / q ^ 2 with hxdef
  set y := 1 - q * s / r ^ 2 with hydef
  set a := √x
  set b := √y
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb : 0 < b := Real.sqrt_pos.mpr hy
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx.le
  have hb2 : b ^ 2 = y := Real.sq_sqrt hy.le
  have hx1 : x < 1 := by
    have : 0 < p * r / q ^ 2 := by positivity
    linarith
  have hy1 : y < 1 := by
    have : 0 < q * s / r ^ 2 := by positivity
    linarith
  have ha1 : a < 1 := by nlinarith
  have hb1 : b < 1 := by nlinarith
  have key : higherTuran α n =
      q ^ 2 * r ^ 2 * ((a ^ 2 * b ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - a ^ 2 * b ^ 2)) := by
    have e : (a ^ 2 * b ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - a ^ 2 * b ^ 2) =
        4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - a ^ 2 * b ^ 2) ^ 2 := by ring
    rw [e, ha2, hb2, hxdef, hydef]
    simp only [higherTuran]
    field_simp
    ring
  have hF : 0 < (a + b) ^ 2 - a ^ 2 * b ^ 2 := by
    have : 0 < a + b - a * b := by nlinarith
    nlinarith
  have hqr : 0 < q ^ 2 * r ^ 2 := by positivity
  have hdiff : 1 / b - 1 / a = (a - b) / (a * b) := by field_simp
  rw [key, hdiff, abs_div, abs_of_pos (mul_pos ha hb), div_le_one (mul_pos ha hb)]
  constructor
  · intro h
    have h' : 0 ≤ a ^ 2 * b ^ 2 - (a - b) ^ 2 := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc hF
      nlinarith [mul_neg_of_pos_of_neg hqr this]
    have hab : |a - b| ^ 2 ≤ (a * b) ^ 2 := by rw [sq_abs]; nlinarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_pos ha hb).le two_ne_zero).mp hab
  · intro h
    have : (a - b) ^ 2 ≤ (a * b) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have : 0 ≤ (a ^ 2 * b ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - a ^ 2 * b ^ 2) :=
      mul_nonneg (by nlinarith) hF.le
    positivity

end XiJensen3
