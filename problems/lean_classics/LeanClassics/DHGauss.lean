import LeanClassics.DavenportHeilbronn

/-!
# Exact constants of the Davenport–Heilbronn function

Closed forms for the Gauss sum `tau`, the root number `eps` and the square root `w = eps ^ (1/2)`
of `LeanClassics.DavenportHeilbronn`, and dyadic enclosures of `w.re` and `w.im` to within `2⁻⁶⁰`
(the centres `p / 2⁶⁴` come from `scripts/dh_gauss_enclosures.py`).
-/

open Complex Real

namespace LeanClassics.DavenportHeilbronn

lemma stdAddChar_five (j : ZMod 5) (k : ℕ) (hk : j.val = k) :
    (ZMod.stdAddChar (N := 5) j : ℂ) =
      (Real.cos (2 * π * k / 5) : ℂ) + (Real.sin (2 * π * k / 5) : ℂ) * I := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, hk,
    show (2 * π * I * (k : ℂ) / ((5 : ℕ) : ℂ)) = ((2 * π * k / 5 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The Gauss sum of `chi` in closed form: `τ(χ) = −2 sin(π/5) + 2 sin(2π/5) i`. -/
theorem tau_eq : tau = -2 * (Real.sin (π / 5) : ℂ) + 2 * (Real.sin (2 * π / 5) : ℂ) * I := by
  have hsum : tau = ∑ j : ZMod 5, chi j * (ZMod.stdAddChar (N := 5) j : ℂ) := rfl
  have h5 : (∑ j : ZMod 5, chi j * (ZMod.stdAddChar (N := 5) j : ℂ)) =
      chi (0 : Fin 5) * (ZMod.stdAddChar (N := 5) (0 : Fin 5) : ℂ) +
      chi (1 : Fin 5) * (ZMod.stdAddChar (N := 5) (1 : Fin 5) : ℂ) +
      chi (2 : Fin 5) * (ZMod.stdAddChar (N := 5) (2 : Fin 5) : ℂ) +
      chi (3 : Fin 5) * (ZMod.stdAddChar (N := 5) (3 : Fin 5) : ℂ) +
      chi (4 : Fin 5) * (ZMod.stdAddChar (N := 5) (4 : Fin 5) : ℂ) :=
    Fin.sum_univ_five (fun j : Fin 5 => chi j * (ZMod.stdAddChar (N := 5) j : ℂ))
  rw [hsum, h5]
  rw [stdAddChar_five (1 : Fin 5) 1 rfl, stdAddChar_five (2 : Fin 5) 2 rfl, stdAddChar_five (3 : Fin 5) 3 rfl, stdAddChar_five (4 : Fin 5) 4 rfl]
  have c0 : chi (0 : Fin 5) = 0 := rfl
  have c1 : chi (1 : Fin 5) = 1 := rfl
  have c2 : chi (2 : Fin 5) = I := rfl
  have c3 : chi (3 : Fin 5) = -I := rfl
  have c4 : chi (4 : Fin 5) = -1 := rfl
  rw [c0, c1, c2, c3, c4]
  have a3c : Real.cos (2 * π * (3 : ℕ) / 5) = Real.cos (2 * π * (2 : ℕ) / 5) := by
    rw [show 2 * π * ((3 : ℕ) : ℝ) / 5 = 2 * π - 2 * π * ((2 : ℕ) : ℝ) / 5 by push_cast; ring, Real.cos_two_pi_sub]
  have a3s : Real.sin (2 * π * (3 : ℕ) / 5) = -Real.sin (2 * π * (2 : ℕ) / 5) := by
    rw [show 2 * π * ((3 : ℕ) : ℝ) / 5 = 2 * π - 2 * π * ((2 : ℕ) : ℝ) / 5 by push_cast; ring, Real.sin_two_pi_sub]
  have a4c : Real.cos (2 * π * (4 : ℕ) / 5) = Real.cos (2 * π * (1 : ℕ) / 5) := by
    rw [show 2 * π * ((4 : ℕ) : ℝ) / 5 = 2 * π - 2 * π * ((1 : ℕ) : ℝ) / 5 by push_cast; ring, Real.cos_two_pi_sub]
  have a4s : Real.sin (2 * π * (4 : ℕ) / 5) = -Real.sin (2 * π * (1 : ℕ) / 5) := by
    rw [show 2 * π * ((4 : ℕ) : ℝ) / 5 = 2 * π - 2 * π * ((1 : ℕ) : ℝ) / 5 by push_cast; ring, Real.sin_two_pi_sub]
  have a2s : Real.sin (2 * π * (2 : ℕ) / 5) = Real.sin (π / 5) := by
    rw [show 2 * π * ((2 : ℕ) : ℝ) / 5 = π - π / 5 by push_cast; ring, Real.sin_pi_sub]
  have a1s : Real.sin (2 * π * (1 : ℕ) / 5) = Real.sin (2 * π / 5) := by push_cast; ring_nf
  rw [a3c, a3s, a4c, a4s, a2s, a1s]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The root number in closed form: `ε(χ) = (2 sin(2π/5) + 2 sin(π/5) i)/√5`. -/
theorem eps_eq : eps = (2 * (Real.sin (2 * π / 5) : ℂ) + 2 * (Real.sin (π / 5) : ℂ) * I) / (Real.sqrt 5 : ℂ) := by
  rw [eps, rootNumber_chi, five_cpow_half, tau_eq]
  have h5 : (Real.sqrt 5 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## Radicals -/

lemma sin_pi_div_five_sq : Real.sin (π / 5) ^ 2 = (10 - 2 * √5) / 16 := by
  rw [Real.sin_sq, Real.cos_pi_div_five]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  ring

lemma sin_two_pi_div_five : Real.sin (2 * π / 5) = 2 * Real.sin (π / 5) * Real.cos (π / 5) := by
  rw [← Real.sin_two_mul]; ring_nf

lemma sin_pi_div_five_pos : 0 < Real.sin (π / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma sqrt_ten_sub : √(10 - 2 * √5) = 4 * Real.sin (π / 5) := by
  rw [Real.sqrt_eq_iff_mul_self_eq
    (by nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)])
    (by linarith [sin_pi_div_five_pos])]
  nlinarith [sin_pi_div_five_sq]

private lemma eps_num :
    (2 * (Real.sin (2 * π / 5) : ℂ) + 2 * (Real.sin (π / 5) : ℂ) * I) =
      ((2 * Real.sin (2 * π / 5) : ℝ) : ℂ) + ((2 * Real.sin (π / 5) : ℝ) : ℂ) * I := by
  push_cast; ring

lemma eps_re : eps.re = 2 * Real.sin (2 * π / 5) / √5 := by
  rw [eps_eq, Complex.div_ofReal_re, eps_num, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, add_zero]

lemma eps_im : eps.im = 2 * Real.sin (π / 5) / √5 := by
  rw [eps_eq, Complex.div_ofReal_im, eps_num, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.I_im, mul_one, zero_add]

lemma eps_im_pos : 0 < eps.im := by
  rw [eps_im]; have := sin_pi_div_five_pos; positivity

/-- `eps.re = t (1 + √5) / (4 √5)` with `t = √(10 − 2√5)`. -/
lemma eps_re_radical : eps.re = √(10 - 2 * √5) * (1 + √5) / (4 * √5) := by
  rw [eps_re, sin_two_pi_div_five, sqrt_ten_sub, Real.cos_pi_div_five]
  have : (0 : ℝ) < √5 := by positivity
  field_simp
  ring

lemma eps_re_sq_add_im_sq : eps.re ^ 2 + eps.im ^ 2 = 1 := by
  have h := normSq_rootNumber_chi
  rw [Complex.normSq_apply] at h
  change eps.re * eps.re + eps.im * eps.im = 1 at h
  nlinarith [h]

/-! ## The square root `w = eps ^ (1/2)` -/

lemma w_re_nonneg : 0 ≤ w.re := by
  have h0 : eps ≠ 0 := fun h => by simpa [h] using eps_im_pos
  rw [w, Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  have him : (Complex.log eps * 2⁻¹).im = Complex.arg eps / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im, Complex.log_im, Complex.log_re]
    simp; ring
  rw [him]
  constructor <;> linarith [Complex.neg_pi_lt_arg eps, Complex.arg_le_pi eps]

lemma w_sq_re : w.re ^ 2 - w.im ^ 2 = eps.re := by
  have h := congrArg Complex.re w_sq
  rw [pow_two, Complex.mul_re] at h
  nlinarith [h]

lemma w_sq_im : 2 * w.re * w.im = eps.im := by
  have h := congrArg Complex.im w_sq
  rw [pow_two, Complex.mul_im] at h
  linarith [h]

lemma w_re_sq_add_im_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
  have h := normSq_w
  rw [Complex.normSq_apply] at h
  nlinarith [h]

lemma w_re_pos : 0 < w.re := by
  rcases w_re_nonneg.lt_or_eq with h | h
  · exact h
  · have := w_sq_im; rw [← h] at this; linarith [eps_im_pos]

lemma w_im_pos : 0 < w.im := by
  have h := w_sq_im
  by_contra hn
  have hn' : w.im ≤ 0 := not_lt.mp hn
  nlinarith [eps_im_pos, w_re_pos]

/-- The real part of the principal square root of the root number. -/
theorem w_re_eq : w.re = √((1 + eps.re) / 2) := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by nlinarith [w_sq_re, w_re_sq_add_im_sq, sq_nonneg w.re])
    w_re_nonneg]
  nlinarith [w_sq_re, w_re_sq_add_im_sq]

/-- The imaginary part of the principal square root of the root number. -/
theorem w_im_eq : w.im = √((1 - eps.re) / 2) := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by nlinarith [w_sq_re, w_re_sq_add_im_sq, sq_nonneg w.im])
    w_im_pos.le]
  nlinarith [w_sq_re, w_re_sq_add_im_sq]

/-! ## Dyadic enclosures

The constants are printed by `scripts/dh_gauss_enclosures.py`, which checks every side condition below exactly before
printing. -/

private lemma le_sqrt_of_sq_le {a x : ℝ} (h : a ^ 2 ≤ x) : a ≤ √x :=
  Real.le_sqrt_of_sq_le h

private lemma sqrt_le_of_le_sq {b x : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : √x ≤ b :=
  (Real.sqrt_le_left hb).2 h

lemma sqrt5_bounds :
    (2768118079910870473376589315 / 1237940039285380274899124224 : ℝ) ≤ √5 ∧
      √5 ≤ (692029519977717618344147329 / 309485009821345068724781056 : ℝ) :=
  ⟨le_sqrt_of_sq_le (by norm_num), sqrt_le_of_le_sq (by norm_num) (by norm_num)⟩

lemma sqrt_ten_sub_bounds :
    (1455285796628622683620873911 / 618970019642690137449562112 : ℝ) ≤ √(10 - 2 * √5) ∧
      √(10 - 2 * √5) ≤ (2910571593257245367241747823 / 1237940039285380274899124224 : ℝ) := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds
  exact ⟨le_sqrt_of_sq_le (by nlinarith), sqrt_le_of_le_sq (by norm_num) (by nlinarith)⟩

lemma eps_re_bounds :
    (526527347554732400452519983 / 618970019642690137449562112 : ℝ) ≤ eps.re ∧
      eps.re ≤ (1053054695109464800905042015 / 1237940039285380274899124224 : ℝ) := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds
  obtain ⟨h3, h4⟩ := sqrt_ten_sub_bounds
  have hs : (0 : ℝ) < √5 := by positivity
  rw [eps_re_radical]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h3 hs.le]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h4 hs.le]

/-- `|w.re − p/2⁶⁴| ≤ 2⁻⁶⁰` with `p = 17744630700724377444`. -/
theorem w_re_enclosure : |w.re - 17744630700724377444 / 2 ^ 64| ≤ 1 / 2 ^ 60 := by
  obtain ⟨h1, h2⟩ := eps_re_bounds
  rw [abs_le, w_re_eq]
  constructor
  · have := le_sqrt_of_sq_le (x := (1 + eps.re) / 2)
      (a := 17744630700724377444 / 2 ^ 64 - 1 / 2 ^ 60) (by nlinarith)
    linarith
  · have := sqrt_le_of_le_sq (x := (1 + eps.re) / 2)
      (b := 17744630700724377444 / 2 ^ 64 + 1 / 2 ^ 60) (by norm_num) (by nlinarith)
    linarith

/-- `|w.im − p/2⁶⁴| ≤ 2⁻⁶⁰` with `p = 5040877722763006380`. -/
theorem w_im_enclosure : |w.im - 5040877722763006380 / 2 ^ 64| ≤ 1 / 2 ^ 60 := by
  obtain ⟨h1, h2⟩ := eps_re_bounds
  rw [abs_le, w_im_eq]
  constructor
  · have := le_sqrt_of_sq_le (x := (1 - eps.re) / 2)
      (a := 5040877722763006380 / 2 ^ 64 - 1 / 2 ^ 60) (by nlinarith)
    linarith
  · have := sqrt_le_of_le_sq (x := (1 - eps.re) / 2)
      (b := 5040877722763006380 / 2 ^ 64 + 1 / 2 ^ 60) (by norm_num) (by nlinarith)
    linarith

end LeanClassics.DavenportHeilbronn
