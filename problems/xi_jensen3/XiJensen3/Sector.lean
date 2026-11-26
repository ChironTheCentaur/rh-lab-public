import XiJensen3.Basic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-!
# Degree-3 Jensen polynomials of real polynomials with zeros in a sector

`sector = {z : Re z < 0, 2 (Im z)² ≤ (Re z)²}` is the closed sector of half-opening `δ` around the
negative real axis with `sin² δ = 1/3`. For a real polynomial `Q` write `jet Q j = j! · coeff_j Q`
(so `jet Q j = Q^{(j)}(0)`).

* **`XiJensen3.higherTuran_jet_nonneg`**: if every complex zero of the real polynomial `Q` lies in
  `sector`, then `0 ≤ higherTuran (jet Q) n` for every `n`, i.e. every `J^{3,n}` of the
  sequence `Q^{(j)}(0)` is real-rooted.

Proof. `J^{3,0}` of `Q` is the reverse of `Q(D) X³`. Factor `Q` over `ℝ` into `X − v` (`v < 0`) and
`X² + bX + c` with `8c ≤ 3b²` (a conjugate pair in `sector`). Each factor keeps
`higherTuran (jet ·) 0 ≥ 0` (`H4_lin`, `H4_quad`: after normalising, an explicit inequality
`core_lin`, `core_quad`). The constant polynomial has `higherTuran = 0`. For `n > 0` apply this to
`Q^{(n)}`, whose zeros stay in the convex set `sector` by Gauss–Lucas (Mathlib).
This is the `d = 3` case of the sector criterion in Griffin–Ono–Rolen–Thorner–Tripp–Wagner
(arXiv:1910.01227, Lemma 5.2) and Chasse (2013).
-/

open Polynomial Complex
open scoped Nat

namespace XiJensen3

/-- `4 (a₁² − a₀a₂)(a₂² − a₁a₃) − (a₁a₂ − a₀a₃)²`. -/
def H4 (a0 a1 a2 a3 : ℝ) : ℝ :=
  4 * (a1 ^ 2 - a0 * a2) * (a2 ^ 2 - a1 * a3) - (a1 * a2 - a0 * a3) ^ 2

theorem higherTuran_eq_H4 (α : ℕ → ℝ) (n : ℕ) :
    higherTuran α n = H4 (α n) (α (n + 1)) (α (n + 2)) (α (n + 3)) := rfl

/-! ### The two normalised inequalities -/

theorem nonneg_of_disc {p q : ℝ} (h : 0 ≤ 4 * p ^ 3 - q ^ 2) : 0 ≤ p := by
  have hp3 : 0 ≤ p ^ 3 := by nlinarith [sq_nonneg q]
  exact (Odd.pow_nonneg_iff (by decide)).mp hp3

/-- Depressed cubic `x³ − 3px + q` (real-rooted iff `4p³ ≥ q²`) under `R ↦ R' − vR`. -/
theorem core_lin (p q v : ℝ) (h : 0 ≤ 4 * p ^ 3 - q ^ 2) :
    0 ≤ v ^ 4 * (4 * p ^ 3 - q ^ 2) + 12 * p ^ 2 * v ^ 2 + 12 * p + 4 * q * v := by
  have hp := nonneg_of_disc h
  have hE : 0 ≤ 12 * p ^ 2 * v ^ 2 + 12 * p := by positivity
  have hsq : (4 * q * v) ^ 2 ≤ (12 * p ^ 2 * v ^ 2 + 12 * p) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg v) h, sq_nonneg (p ^ 2 * v ^ 2 - p),
      mul_nonneg (pow_nonneg hp 3) (sq_nonneg v)]
  have h1 := (abs_le_of_sq_le_sq' hsq hE).1
  nlinarith [mul_nonneg (pow_nonneg (sq_nonneg v) 2) h]

/-- Depressed cubic `x³ − 3px + q` under `R ↦ R'' + bR' + cR` with `c ≥ 0`, `8c ≤ 3b²`
(`M = b² − 2c`). -/
theorem core_quad (p q b c : ℝ) (h : 0 ≤ 4 * p ^ 3 - q ^ 2) (hc : 0 ≤ c) (hb : 8 * c ≤ 3 * b ^ 2) :
    0 ≤ c ^ 4 * (4 * p ^ 3 - q ^ 2) + 12 * p * (b ^ 2 - 2 * c) ^ 2 +
      12 * c ^ 2 * p ^ 2 * (b ^ 2 - 2 * c) + 4 * (3 * (b ^ 2 - 2 * c) - 2 * c) +
      4 * b * c * (c - (b ^ 2 - 2 * c)) * q := by
  have hp := nonneg_of_disc h
  set M := b ^ 2 - 2 * c with hM
  have hM0 : 2 * c ≤ 3 * M := by rw [hM]; linarith
  have hMn : 0 ≤ M := by linarith
  have hS : 0 ≤ 12 * p * M ^ 2 + 12 * c ^ 2 * p ^ 2 * M := by positivity
  have hE : 0 ≤ 12 * p * M ^ 2 + 12 * c ^ 2 * p ^ 2 * M + 4 * (3 * M - 2 * c) := by
    nlinarith
  -- `S² ≥ 576 c² p³ M³ ≥ 64 (M + 2c) (c − M)² c² p³ ≥ (4bc(c − M) q)²`
  have hcube : (M + 2 * c) * (c - M) ^ 2 ≤ 9 * M ^ 3 := by
    nlinarith [mul_nonneg hMn (sq_nonneg c), pow_nonneg hMn 3, mul_nonneg hc (sq_nonneg c),
      mul_nonneg (mul_nonneg hMn hMn) hc, mul_nonneg (sq_nonneg (3 * M - 2 * c)) hc,
      mul_nonneg (sq_nonneg (3 * M - 2 * c)) hMn]
  have hb2 : b ^ 2 = M + 2 * c := by rw [hM]; ring
  have hP : 0 ≤ c ^ 2 * p ^ 3 := by positivity
  have hsq1 : (4 * b * c * (c - M) * q) ^ 2 ≤ 64 * ((M + 2 * c) * (c - M) ^ 2) * (c ^ 2 * p ^ 3) := by
    have : (4 * b * c * (c - M) * q) ^ 2 = 16 * b ^ 2 * c ^ 2 * (c - M) ^ 2 * q ^ 2 := by ring
    rw [this, hb2]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ M + 2 * c)
      (sq_nonneg c)) (sq_nonneg (c - M))) h]
  have hsq2 : 64 * ((M + 2 * c) * (c - M) ^ 2) * (c ^ 2 * p ^ 3) ≤ 576 * M ^ 3 * (c ^ 2 * p ^ 3) := by
    nlinarith [mul_le_mul_of_nonneg_right hcube hP]
  have hsq3 : 576 * M ^ 3 * (c ^ 2 * p ^ 3) ≤ (12 * p * M ^ 2 + 12 * c ^ 2 * p ^ 2 * M) ^ 2 := by
    nlinarith [sq_nonneg (12 * p * M ^ 2 - 12 * c ^ 2 * p ^ 2 * M)]
  have hsq : (4 * b * c * (c - M) * q) ^ 2 ≤
      (12 * p * M ^ 2 + 12 * c ^ 2 * p ^ 2 * M + 4 * (3 * M - 2 * c)) ^ 2 := by
    have h4 : 0 ≤ 4 * (3 * M - 2 * c) := by linarith
    nlinarith [mul_nonneg hS h4, sq_nonneg (4 * (3 * M - 2 * c))]
  have h1 := (abs_le_of_sq_le_sq' hsq hE).1
  nlinarith [mul_nonneg (pow_nonneg hc 4) h]

/-! ### The two factor steps on `H4` -/

/-- `H4 = a₀⁴ (4p³ − q²)` for the depressed form. -/
theorem H4_eq (a0 a1 a2 a3 : ℝ) (h0 : a0 ≠ 0) :
    H4 a0 a1 a2 a3 = a0 ^ 4 * (4 * ((a1 ^ 2 - a0 * a2) / a0 ^ 2) ^ 3 -
      ((2 * a1 ^ 3 - 3 * a0 * a1 * a2 + a0 ^ 2 * a3) / a0 ^ 3) ^ 2) := by
  unfold H4; field_simp; ring

theorem disc_nonneg_of_H4 {a0 a1 a2 a3 : ℝ} (h0 : a0 ≠ 0) (h : 0 ≤ H4 a0 a1 a2 a3) :
    0 ≤ 4 * ((a1 ^ 2 - a0 * a2) / a0 ^ 2) ^ 3 -
      ((2 * a1 ^ 3 - 3 * a0 * a1 * a2 + a0 ^ 2 * a3) / a0 ^ 3) ^ 2 := by
  rw [H4_eq a0 a1 a2 a3 h0] at h
  exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h

/-- Multiplying `Q` by `X − v` keeps `H4 ≥ 0` of the jets. -/
theorem H4_lin {a0 a1 a2 a3 : ℝ} (h0 : a0 ≠ 0) (h : 0 ≤ H4 a0 a1 a2 a3) (v : ℝ) :
    0 ≤ H4 (-v * a0) (a0 - v * a1) (2 * a1 - v * a2) (3 * a2 - v * a3) := by
  have hd := disc_nonneg_of_H4 h0 h
  set p := (a1 ^ 2 - a0 * a2) / a0 ^ 2 with hp
  set q := (2 * a1 ^ 3 - 3 * a0 * a1 * a2 + a0 ^ 2 * a3) / a0 ^ 3 with hq
  have key : H4 (-v * a0) (a0 - v * a1) (2 * a1 - v * a2) (3 * a2 - v * a3) =
      a0 ^ 4 * (v ^ 4 * (4 * p ^ 3 - q ^ 2) + 12 * p ^ 2 * v ^ 2 + 12 * p + 4 * q * v) := by
    rw [hp, hq]; unfold H4; field_simp; ring
  rw [key]
  exact mul_nonneg (by positivity) (core_lin p q v hd)

/-- Multiplying `Q` by `X² + bX + c` (`c ≥ 0`, `8c ≤ 3b²`) keeps `H4 ≥ 0` of the jets. -/
theorem H4_quad {a0 a1 a2 a3 : ℝ} (h0 : a0 ≠ 0) (h : 0 ≤ H4 a0 a1 a2 a3) {b c : ℝ} (hc : 0 ≤ c)
    (hb : 8 * c ≤ 3 * b ^ 2) :
    0 ≤ H4 (c * a0) (b * a0 + c * a1) (2 * a0 + 2 * b * a1 + c * a2)
      (6 * a1 + 3 * b * a2 + c * a3) := by
  have hd := disc_nonneg_of_H4 h0 h
  set p := (a1 ^ 2 - a0 * a2) / a0 ^ 2 with hp
  set q := (2 * a1 ^ 3 - 3 * a0 * a1 * a2 + a0 ^ 2 * a3) / a0 ^ 3 with hq
  have key : H4 (c * a0) (b * a0 + c * a1) (2 * a0 + 2 * b * a1 + c * a2)
      (6 * a1 + 3 * b * a2 + c * a3) =
      a0 ^ 4 * (c ^ 4 * (4 * p ^ 3 - q ^ 2) + 12 * p * (b ^ 2 - 2 * c) ^ 2 +
        12 * c ^ 2 * p ^ 2 * (b ^ 2 - 2 * c) + 4 * (3 * (b ^ 2 - 2 * c) - 2 * c) +
        4 * b * c * (c - (b ^ 2 - 2 * c)) * q) := by
    rw [hp, hq]; unfold H4; field_simp; ring
  rw [key]
  exact mul_nonneg (by positivity) (core_quad p q b c hd hc hb)

/-! ### Jets of real polynomials -/

/-- `jet Q j = j! · coeff_j Q = Q^{(j)}(0)`. -/
noncomputable def jet (Q : ℝ[X]) (j : ℕ) : ℝ := j ! * Q.coeff j

/-- `H4` of the first four jets. -/
noncomputable def HT (Q : ℝ[X]) : ℝ := H4 (jet Q 0) (jet Q 1) (jet Q 2) (jet Q 3)

theorem HT_eq (Q : ℝ[X]) :
    HT Q = H4 (Q.coeff 0) (Q.coeff 1) (2 * Q.coeff 2) (6 * Q.coeff 3) := by
  simp [HT, jet, Nat.factorial]

theorem HT_C (c : ℝ) : HT (C c) = 0 := by
  rw [HT_eq]; simp [coeff_C, H4]

theorem HT_lin {Q : ℝ[X]} (h0 : Q.coeff 0 ≠ 0) (hH : 0 ≤ HT Q) (v : ℝ) :
    0 ≤ HT ((X - C v) * Q) := by
  have hc : ∀ k, ((X - C v) * Q).coeff (k + 1) = Q.coeff k - v * Q.coeff (k + 1) := by
    intro k; rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  have hc0 : ((X - C v) * Q).coeff 0 = -v * Q.coeff 0 := by
    rw [sub_mul, coeff_sub, coeff_C_mul, mul_comm X Q, coeff_mul_X_zero]; ring
  rw [HT_eq] at hH ⊢
  rw [hc0, hc 0, hc 1, hc 2]
  have := H4_lin h0 hH v
  convert this using 2 <;> ring

theorem HT_quad {Q : ℝ[X]} (h0 : Q.coeff 0 ≠ 0) (hH : 0 ≤ HT Q) {b c : ℝ} (hc : 0 ≤ c)
    (hb : 8 * c ≤ 3 * b ^ 2) : 0 ≤ HT ((X ^ 2 + (C b * X + C c)) * Q) := by
  have e : (X ^ 2 + (C b * X + C c)) * Q = X * (X * Q) + C b * (X * Q) + C c * Q := by ring
  have hc2 : ∀ k, ((X ^ 2 + (C b * X + C c)) * Q).coeff (k + 2) =
      Q.coeff k + b * Q.coeff (k + 1) + c * Q.coeff (k + 2) := by
    intro k; rw [e, coeff_add, coeff_add, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_C_mul,
      coeff_X_mul]
  have hc1 : ((X ^ 2 + (C b * X + C c)) * Q).coeff 1 = b * Q.coeff 0 + c * Q.coeff 1 := by
    rw [e, coeff_add, coeff_add, coeff_X_mul, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      mul_comm X Q, coeff_mul_X_zero]; ring
  have hc0 : ((X ^ 2 + (C b * X + C c)) * Q).coeff 0 = c * Q.coeff 0 := by
    rw [e, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, mul_comm X (X * Q), coeff_mul_X_zero,
      mul_comm X Q, coeff_mul_X_zero]; ring
  rw [HT_eq] at hH ⊢
  rw [hc0, hc1, hc2 0, hc2 1]
  have := H4_quad h0 hH hc hb
  convert this using 2 <;> ring

/-! ### Real polynomials with zeros in the sector -/

/-- The closed sector `|arg(−z)| ≤ δ` with `sin² δ = 1/3`. -/
def sector : Set ℂ := {z | z.re < 0 ∧ 2 * z.im ^ 2 ≤ z.re ^ 2}

theorem convex_sector : Convex ℝ sector := by
  intro z hz w hw a b ha hb hab
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hw1, hw2⟩ := hw
  simp only [sector, Set.mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  have hX : 0 ≤ -z.re := by linarith
  have hY : 0 ≤ -w.re := by linarith
  have hxy : 2 * z.im * w.im ≤ (-z.re) * (-w.re) := by
    have h1 : (2 * z.im * w.im) ^ 2 ≤ ((-z.re) * (-w.re)) ^ 2 := by
      nlinarith [mul_le_mul hz2 hw2 (by positivity) (by positivity)]
    exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hX hY)).2
  refine ⟨?_, ?_⟩
  · rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' (neg_pos.mpr hz1), mul_nonneg hb hY]
    · subst ha'; simp at hab; subst hab; simpa using hw1
  · nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hxy), mul_le_mul_of_nonneg_left hz2
      (sq_nonneg a), mul_le_mul_of_nonneg_left hw2 (sq_nonneg b)]

theorem zero_not_mem_sector : (0 : ℂ) ∉ sector := by
  simp [sector]

theorem coeff_zero_ne_zero_of_roots {Q : ℝ[X]} (h : ∀ z : ℂ, aeval z Q = 0 → z ∈ sector) :
    Q.coeff 0 ≠ 0 := by
  intro h0
  apply zero_not_mem_sector
  apply h
  rw [← coeff_zero_eq_aeval_zero', h0, map_zero]

theorem aeval_eq_zero_of_dvd {Q Q₁ L : ℝ[X]} (hQ : Q = L * Q₁) {z : ℂ} (hz : aeval z Q₁ = 0) :
    aeval z Q = 0 := by
  rw [hQ, map_mul, hz, mul_zero]

/-- **The finite lemma.** A nonzero real polynomial all of whose complex zeros lie in `sector`
has `Q(0) ≠ 0` and `0 ≤ HT Q`. -/
theorem HT_nonneg_of_roots :
    ∀ (n : ℕ) (Q : ℝ[X]), Q.natDegree = n → Q ≠ 0 → (∀ z : ℂ, aeval z Q = 0 → z ∈ sector) →
      Q.coeff 0 ≠ 0 ∧ 0 ≤ HT Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ hroots
  have h0 := coeff_zero_ne_zero_of_roots hroots
  refine ⟨h0, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · rw [eq_C_of_natDegree_eq_zero (hn.trans hn0), HT_C]
  -- a complex root
  have hdeg : 0 < (Q.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map, degree_eq_natDegree hQ]; exact_mod_cast hn ▸ hnpos
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  have hzQ : aeval z Q = 0 := by rwa [aeval_def, ← eval_map]
  have hzs := hroots z hzQ
  by_cases him : z.im = 0
  · -- a real root `r = Re z`
    set r := z.re
    have hzr : z = (r : ℂ) := Complex.ext (by simp [r]) (by simp [him])
    have hroot : IsRoot Q r := by
      rw [hzr, show (r : ℂ) = algebraMap ℝ ℂ r from rfl,
        aeval_algebraMap_apply_eq_algebraMap_eval] at hzQ
      exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).mp hzQ
    set Q₁ := Q /ₘ (X - C r)
    have hQe : Q = (X - C r) * Q₁ := (mul_divByMonic_eq_iff_isRoot.mpr hroot).symm
    have hQ₁ : Q₁ ≠ 0 := by rintro h; rw [h, mul_zero] at hQe; exact hQ hQe
    have hdeg₁ : Q₁.natDegree < n := by
      have := natDegree_mul (X_sub_C_ne_zero r) hQ₁
      rw [← hQe, natDegree_X_sub_C] at this; omega
    obtain ⟨h₁0, h₁H⟩ := ih _ hdeg₁ Q₁ rfl hQ₁ fun w hw => hroots w (aeval_eq_zero_of_dvd hQe hw)
    rw [hQe]
    exact HT_lin h₁0 h₁H r
  · -- a conjugate pair: `X² − 2 Re z · X + |z|²` divides `Q`
    set b := -2 * z.re
    set c := z.re ^ 2 + z.im ^ 2
    set q2 : ℝ[X] := X ^ 2 + (C b * X + C c)
    have hlin : (C b * X + C c).degree < ((2 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt degree_linear_le (by exact_mod_cast (by norm_num : 1 < 2))
    have hmon : q2.Monic := monic_X_pow_add hlin
    have hq2deg : q2.natDegree = 2 := by
      rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hlin), natDegree_X_pow]
    have hq2z : aeval z q2 = 0 := by
      simp only [q2, b, c, map_add, map_pow, aeval_X, map_mul, aeval_C, Complex.coe_algebraMap]
      apply Complex.ext <;> simp [sq] <;> ring
    set R := Q %ₘ q2
    set Q₁ := Q /ₘ q2
    have hQR : R + q2 * Q₁ = Q := modByMonic_add_div Q q2
    have hRdeg : R.degree ≤ 1 := by
      have h1 : R.natDegree < q2.natDegree := natDegree_modByMonic_lt Q hmon (by
        intro h; have := congrArg natDegree h; rw [hq2deg, natDegree_one] at this; omega)
      rw [hq2deg] at h1
      exact degree_le_of_natDegree_le (n := 1) (by omega)
    have hRz : aeval z R = 0 := by
      have := congrArg (aeval z) hQR
      rw [map_add, map_mul, hq2z, zero_mul, add_zero, hzQ] at this
      exact this
    have hR0 : R = 0 := by
      have hRe := eq_X_add_C_of_degree_le_one hRdeg
      rw [hRe] at hRz
      simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hRz
      have him' := congrArg Complex.im hRz
      have hre' := congrArg Complex.re hRz
      simp at him' hre'
      have h1 : R.coeff 1 = 0 := him'.resolve_right him
      rw [h1] at hre'; simp at hre'
      rw [hRe, h1, hre']; simp
    have hQe : Q = q2 * Q₁ := by rw [← hQR, hR0, zero_add]
    have hQ₁ : Q₁ ≠ 0 := by rintro h; rw [h, mul_zero] at hQe; exact hQ hQe
    have hdeg₁ : Q₁.natDegree < n := by
      have := natDegree_mul hmon.ne_zero hQ₁
      rw [← hQe, hq2deg] at this; omega
    obtain ⟨h₁0, h₁H⟩ := ih _ hdeg₁ Q₁ rfl hQ₁ fun w hw => hroots w (aeval_eq_zero_of_dvd hQe hw)
    rw [hQe]
    refine HT_quad h₁0 h₁H (by positivity) ?_
    have := hzs.2
    simp only [b, c]; nlinarith

/-- Zeros of `Q` in the sector ⇒ zeros of `Q'` in the sector (Gauss–Lucas). -/
theorem roots_derivative_mem_sector {Q : ℝ[X]}
    (h : ∀ z : ℂ, Q ≠ 0 → aeval z Q = 0 → z ∈ sector) :
    ∀ z : ℂ, derivative Q ≠ 0 → aeval z (derivative Q) = 0 → z ∈ sector := by
  intro z hd hz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hd
  set P := Q.map (algebraMap ℝ ℂ)
  have hPd : derivative P = (derivative Q).map (algebraMap ℝ ℂ) := derivative_map Q _
  have hdeg : 0 < P.degree := by
    rw [degree_map]
    by_contra hle
    push Not at hle
    exact hd (derivative_of_natDegree_zero (natDegree_eq_zero_iff_degree_le_zero.mpr hle))
  have hmem : z ∈ (derivative P).rootSet ℂ := by
    rw [mem_rootSet]
    refine ⟨?_, ?_⟩
    · rw [hPd]; exact (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hd
    · rw [hPd, aeval_map_algebraMap]; exact hz
  have := rootSet_derivative_subset_convexHull_rootSet hdeg hmem
  refine convexHull_min ?_ convex_sector this
  intro w hw
  rw [mem_rootSet] at hw
  rw [aeval_map_algebraMap] at hw
  exact h w hQ hw.2

theorem roots_iterate_derivative_mem_sector {Q : ℝ[X]}
    (h : ∀ z : ℂ, Q ≠ 0 → aeval z Q = 0 → z ∈ sector) (n : ℕ) :
    ∀ z : ℂ, derivative^[n] Q ≠ 0 → aeval z (derivative^[n] Q) = 0 → z ∈ sector := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact roots_derivative_mem_sector ih

theorem jet_iterate_derivative (Q : ℝ[X]) (n j : ℕ) :
    jet (derivative^[n] Q) j = jet Q (n + j) := by
  rw [show n + j = j + n by omega, jet, jet, coeff_iterate_derivative, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have := Nat.factorial_mul_descFactorial (show n ≤ j + n by omega)
  rw [Nat.add_sub_cancel] at this
  exact_mod_cast this

/-- **Sector lemma, degree 3.** If every complex zero of the real polynomial `Q` lies in `sector`,
then every higher-order Turán inequality holds for `Q^{(j)}(0)`. -/
theorem higherTuran_jet_nonneg {Q : ℝ[X]} (h : ∀ z : ℂ, Q ≠ 0 → aeval z Q = 0 → z ∈ sector)
    (n : ℕ) : 0 ≤ higherTuran (jet Q) n := by
  have hD := roots_iterate_derivative_mem_sector h n
  have hHT : 0 ≤ HT (derivative^[n] Q) := by
    by_cases h0 : derivative^[n] Q = 0
    · rw [h0, ← C_0, HT_C]
    · exact (HT_nonneg_of_roots _ _ rfl h0 fun z hz => hD z h0 hz).2
  rw [HT] at hHT
  simp only [jet_iterate_derivative] at hHT
  rw [higherTuran_eq_H4]
  simpa using hHT

end XiJensen3
