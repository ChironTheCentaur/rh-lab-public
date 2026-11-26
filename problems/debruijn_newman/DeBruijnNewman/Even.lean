/-
Φ is even: Φ(−u) = Φ(u).

With θ(x) = ∑_{n ∈ ℤ} e^{−πn²x} (Mathlib's `HurwitzZeta.evenKernel 0`), put a(u) = e^u θ(e^{4u}).
The theta functional equation θ(1/x) = √x θ(x) (Mathlib's `evenKernel_functional_equation`) says
exactly that a is even, and termwise a = e^u + 2B with B = ∑ b_n, so Φ = (B'' − B)/8 = (a'' − a)/16.
An even function has an even second derivative.
-/
import DeBruijnNewman.Kernel

open Real HurwitzZeta

noncomputable section

namespace DeBruijnNewman

/-- `θ(x) = 1 + 2 ∑_{n ≥ 1} e^{−πn²x}` for `x > 0`. -/
lemma evenKernel_zero_eq {x : ℝ} (hx : 0 < x) :
    evenKernel 0 x = 1 + 2 * ∑' n : ℕ, exp (-π * ((n : ℝ) + 1) ^ 2 * x) := by
  have hZ := hasSum_int_evenKernel (0 : ℝ) hx
  simp only [add_zero] at hZ
  rw [show ((0 : ℝ) : UnitAddCircle) = 0 from QuotientAddGroup.mk_zero _] at hZ
  set f : ℤ → ℝ := fun n => exp (-π * (n : ℝ) ^ 2 * x) with hf
  -- summability of the positive tail
  have hs : Summable fun n : ℕ => exp (-π * ((n : ℝ) + 1) ^ 2 * x) := by
    have h := summable_b (log x / 4)
    have he : exp (4 * (log x / 4)) = x := by rw [show 4 * (log x / 4) = log x by ring, exp_log hx]
    have : ∀ n : ℕ, exp (-π * ((n : ℝ) + 1) ^ 2 * x) = (exp (log x / 4))⁻¹ * b n (log x / 4) := by
      intro n; unfold b Y; rw [he, ← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul]
      ring_nf
    simp_rw [this]; exact h.mul_left _
  set S := ∑' n : ℕ, exp (-π * ((n : ℝ) + 1) ^ 2 * x)
  have hpos : HasSum (fun n : ℕ => f n) (1 + S) := by
    have h1 : HasSum (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) S := by
      convert hs.hasSum using 2 with n; simp [hf]
    have := (hasSum_nat_add_iff (f := fun n : ℕ => f n) 1).mp (by simpa using h1)
    simpa [hf, add_comm] using this
  have hneg : HasSum (fun n : ℕ => f (-((n : ℤ) + 1))) S := by
    convert hs.hasSum using 2 with n; simp only [hf]; push_cast; ring_nf
  have := hpos.of_nat_of_neg_add_one hneg
  rw [hZ.unique this]; ring

/-- `a(u) = e^u θ(e^{4u})`. -/
def a (u : ℝ) : ℝ := exp u * evenKernel 0 (exp (4 * u))

lemma a_eq (u : ℝ) : a u = exp u + 2 * B u := by
  unfold a B b Y
  rw [evenKernel_zero_eq (exp_pos _), mul_add, mul_one, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left]
  congr 1; congr 1 with n; ring_nf

/-- **The theta functional equation in the form `a(−u) = a(u)`.** -/
lemma a_neg (u : ℝ) : a (-u) = a u := by
  unfold a
  rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero]
  have h1 : 1 / exp (4 * -u) = exp (4 * u) := by rw [one_div, ← exp_neg]; ring_nf
  have h2 : exp (4 * -u) ^ (1 / 2 : ℝ) = exp (-u) * exp (-u) := by
    rw [← exp_mul, ← exp_add]; ring_nf
  rw [h1, h2]
  field_simp
  have : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  linear_combination (-evenKernel 0 (exp (u * 4))) * this

lemma hasDerivAt_A (u : ℝ) : HasDerivAt (fun v => exp v + 2 * B v) (exp u + 2 * B' u) u :=
  (hasDerivAt_exp u).add ((hasDerivAt_B u).const_mul 2)

lemma hasDerivAt_A' (u : ℝ) : HasDerivAt (fun v => exp v + 2 * B' v) (exp u + 2 * B'' u) u :=
  (hasDerivAt_exp u).add ((hasDerivAt_B' u).const_mul 2)

/-- If `f` is even with derivative `f'` everywhere then `f'` is odd. -/
lemma deriv_odd_of_even {f f' : ℝ → ℝ} (he : ∀ u, f (-u) = f u)
    (hd : ∀ u, HasDerivAt f (f' u) u) (u : ℝ) : f' (-u) = -f' u := by
  have h1 : HasDerivAt (fun v => f (-v)) (f' (-u) * (-1)) u :=
    (hd (-u)).comp u (hasDerivAt_neg u)
  have h2 : (fun v => f (-v)) = f := funext he
  rw [h2] at h1
  have := (hd u).unique h1
  linarith

/-- If `f` is odd with derivative `f'` everywhere then `f'` is even. -/
lemma deriv_even_of_odd {f f' : ℝ → ℝ} (ho : ∀ u, f (-u) = -f u)
    (hd : ∀ u, HasDerivAt f (f' u) u) (u : ℝ) : f' (-u) = f' u := by
  have h1 : HasDerivAt (fun v => f (-v)) (f' (-u) * (-1)) u :=
    (hd (-u)).comp u (hasDerivAt_neg u)
  have h2 : (fun v => f (-v)) = fun v => -f v := funext ho
  rw [h2] at h1
  have := (hd u).neg.unique h1
  linarith

/-- `Φ = (a'' − a)/16`. -/
lemma Φ_eq_a (u : ℝ) : Φ u = ((exp u + 2 * B'' u) - a u) / 16 := by
  rw [Φ_eq_B, a_eq]; ring

/-- **Φ is even.** -/
theorem Φ_neg (u : ℝ) : Φ (-u) = Φ u := by
  have hA : ∀ v, (exp (-v) + 2 * B (-v)) = exp v + 2 * B v := fun v => by
    rw [← a_eq, ← a_eq, a_neg]
  have h1 := deriv_odd_of_even (f := fun v => exp v + 2 * B v) hA hasDerivAt_A
  have h2 := deriv_even_of_odd (f := fun v => exp v + 2 * B' v) h1 hasDerivAt_A' u
  rw [Φ_eq_a, Φ_eq_a, a_neg, h2]

end DeBruijnNewman
