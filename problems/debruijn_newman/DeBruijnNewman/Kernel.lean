/-
Riemann's kernel Φ(u) = ∑_{n ≥ 1} (2π²n⁴e^{9u} − 3πn²e^{5u}) exp(−πn²e^{4u}), the kernel of the
de Bruijn–Newman family H_t (Csordas–Norfolk–Varga, de Bruijn 1950, Newman 1976; the notation is
that of Rodgers–Tao, "The de Bruijn–Newman constant is non-negative", Forum Math. Pi 8 (2020) e6).

This file: the terms in the form e^u·p(Y)·e^{−Y} with Y = πn²e^{4u}, their first two derivatives
in u, and the uniform bound that makes every series here converge locally uniformly.
-/
import Mathlib

open Real

noncomputable section

namespace DeBruijnNewman

/-- `Y n u = π (n+1)² e^{4u}` (the series index is shifted so that `n : ℕ` runs over `n + 1 ≥ 1`). -/
def Y (n : ℕ) (u : ℝ) : ℝ := π * ((n : ℝ) + 1) ^ 2 * exp (4 * u)

/-- The `n`-th term of Riemann's kernel, written as in the literature (with `n + 1` for `n`). -/
def phiTerm (n : ℕ) (u : ℝ) : ℝ :=
  (2 * π ^ 2 * ((n : ℝ) + 1) ^ 4 * exp (9 * u) - 3 * π * ((n : ℝ) + 1) ^ 2 * exp (5 * u)) *
    exp (-π * ((n : ℝ) + 1) ^ 2 * exp (4 * u))

/-- **Riemann's kernel** `Φ(u) = ∑_{n=1}^∞ (2π²n⁴e^{9u} − 3πn²e^{5u}) e^{−πn²e^{4u}}`. -/
def Φ (u : ℝ) : ℝ := ∑' n : ℕ, phiTerm n u

/-- `b n u = e^u e^{−Y}`: the `n`-th term of `(e^u θ(e^{4u}) − e^u)/2`. -/
def b (n : ℕ) (u : ℝ) : ℝ := exp u * exp (-Y n u)

/-- The derivative of `b n`. -/
def b' (n : ℕ) (u : ℝ) : ℝ := exp u * (1 - 4 * Y n u) * exp (-Y n u)

/-- The second derivative of `b n`. -/
def b'' (n : ℕ) (u : ℝ) : ℝ := exp u * (1 - 24 * Y n u + 16 * Y n u ^ 2) * exp (-Y n u)

lemma Y_nonneg (n : ℕ) (u : ℝ) : 0 ≤ Y n u := by unfold Y; positivity

lemma one_le_pi_mul_sq (n : ℕ) : 1 ≤ π * ((n : ℝ) + 1) ^ 2 := by
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    nlinarith
  nlinarith [pi_gt_three]

lemma phiTerm_eq (n : ℕ) (u : ℝ) :
    phiTerm n u = exp u * (2 * Y n u ^ 2 - 3 * Y n u) * exp (-Y n u) := by
  unfold phiTerm Y
  have h9 : exp (9 * u) = exp u * exp (4 * u) ^ 2 := by
    rw [sq, ← exp_add, ← exp_add]; ring_nf
  have h5 : exp (5 * u) = exp u * exp (4 * u) := by rw [← exp_add]; ring_nf
  rw [h9, h5, neg_mul, neg_mul]; ring

/-- `8 φ_n = b_n'' − b_n`. -/
lemma phiTerm_eq_b (n : ℕ) (u : ℝ) : phiTerm n u = (b'' n u - b n u) / 8 := by
  rw [phiTerm_eq]; unfold b'' b; ring

lemma hasDerivAt_Y (n : ℕ) (u : ℝ) : HasDerivAt (Y n) (4 * Y n u) u := by
  have h : HasDerivAt (fun y : ℝ => 4 * y) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
  have := h.exp.const_mul (π * ((n : ℝ) + 1) ^ 2)
  exact this.congr_deriv (by unfold Y; ring)

lemma hasDerivAt_b (n : ℕ) (u : ℝ) : HasDerivAt (b n) (b' n u) u := by
  have := (hasDerivAt_exp u).fun_mul (hasDerivAt_Y n u).neg.exp
  exact this.congr_deriv (by unfold b'; simp only [Pi.neg_apply]; ring)

lemma hasDerivAt_b' (n : ℕ) (u : ℝ) : HasDerivAt (b' n) (b'' n u) u := by
  have := ((hasDerivAt_exp u).fun_mul (((hasDerivAt_Y n u).const_mul 4).const_sub 1)).fun_mul
    (hasDerivAt_Y n u).neg.exp
  exact this.congr_deriv (by unfold b''; simp only [Pi.neg_apply]; ring)

/-- `(1 + y)³ e^{−y} ≤ 80 e^{−y/2}` for `y ≥ 0`. -/
lemma cube_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ 3 * exp (-y) ≤ 80 * exp (-y / 2) := by
  have h := pow_div_factorial_le_exp ((1 + y) / 2) (by positivity) 3
  have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h
  have he : exp ((1 + y) / 2) = exp (1 / 2) * exp (y / 2) := by rw [← exp_add]; ring_nf
  have h12 : exp (1 / 2 : ℝ) < 5 / 3 := by
    have h1 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    have h2 := exp_one_lt_d9
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have hpow : (1 + y) ^ 3 ≤ 80 * exp (y / 2) := by
    rw [he] at h
    have : ((1 + y) / 2) ^ 3 = (1 + y) ^ 3 / 8 := by ring
    rw [this] at h
    nlinarith [exp_pos (y / 2)]
  have hsplit : exp (-y / 2) = exp (y / 2) * exp (-y) := by rw [← exp_add]; ring_nf
  rw [hsplit]
  nlinarith [exp_pos (-y)]

lemma exp_le_one_add_Y (n : ℕ) (u : ℝ) : exp u ≤ 1 + Y n u := by
  have h4 : exp (4 * u) ≤ Y n u := by
    unfold Y; have := one_le_pi_mul_sq n
    nlinarith [exp_pos (4 * u)]
  rcases le_or_gt u 0 with hu | hu
  · have := exp_le_one_iff.mpr hu
    linarith [Y_nonneg n u]
  · have : exp u ≤ exp (4 * u) := exp_le_exp.mpr (by linarith)
    linarith

/-- Master bound: `|e^u p(Y) e^{−Y}| ≤ 80 c e^{−Y/2}` whenever `|p(Y)| ≤ c (1 + Y)²`. -/
lemma term_bound (n : ℕ) (u c p : ℝ) (hp : |p| ≤ c * (1 + Y n u) ^ 2) :
    |exp u * p * exp (-Y n u)| ≤ 80 * c * exp (-Y n u / 2) := by
  have hY := Y_nonneg n u
  have hc : 0 ≤ c := by
    have : 0 ≤ c * (1 + Y n u) ^ 2 := le_trans (abs_nonneg _) hp
    by_contra h; push Not at h
    have : 0 < (1 + Y n u) ^ 2 := by positivity
    nlinarith
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
  have he := exp_le_one_add_Y n u
  calc exp u * |p| * exp (-Y n u) ≤ (1 + Y n u) * (c * (1 + Y n u) ^ 2) * exp (-Y n u) := by
        gcongr
    _ = c * ((1 + Y n u) ^ 3 * exp (-Y n u)) := by ring
    _ ≤ c * (80 * exp (-Y n u / 2)) := by exact mul_le_mul_of_nonneg_left (cube_mul_exp_neg_le hY) hc
    _ = 80 * c * exp (-Y n u / 2) := by ring

lemma abs_b_le (n : ℕ) (u : ℝ) : |b n u| ≤ 80 * exp (-Y n u / 2) := by
  have := term_bound n u 1 1 (by have := Y_nonneg n u; rw [abs_one]; nlinarith)
  simpa [b] using this

lemma abs_b'_le (n : ℕ) (u : ℝ) : |b' n u| ≤ 80 * 4 * exp (-Y n u / 2) := by
  have hY := Y_nonneg n u
  have := term_bound n u 4 (1 - 4 * Y n u) (by
    rw [abs_le]; constructor <;> nlinarith)
  simpa [b'] using this

lemma abs_b''_le (n : ℕ) (u : ℝ) : |b'' n u| ≤ 80 * 24 * exp (-Y n u / 2) := by
  have hY := Y_nonneg n u
  have := term_bound n u 24 (1 - 24 * Y n u + 16 * Y n u ^ 2) (by
    rw [abs_le]; constructor <;> nlinarith)
  simpa [b''] using this

lemma abs_phiTerm_le (n : ℕ) (u : ℝ) : |phiTerm n u| ≤ 80 * 3 * exp (-Y n u / 2) := by
  have hY := Y_nonneg n u
  rw [phiTerm_eq]
  exact term_bound n u 3 (2 * Y n u ^ 2 - 3 * Y n u) (by
    rw [abs_le]; constructor <;> nlinarith)

/-- On `u ≥ c`, `e^{−Y n u / 2} ≤ r^(n+1)` with `r = exp(−π e^{4c}/2) < 1`. -/
lemma exp_neg_Y_le {c u : ℝ} (hu : c ≤ u) (n : ℕ) :
    exp (-Y n u / 2) ≤ exp (-(π * exp (4 * c)) / 2) ^ (n + 1) := by
  rw [← exp_nat_mul, exp_le_exp]
  have h1 : exp (4 * c) ≤ exp (4 * u) := exp_le_exp.mpr (by linarith)
  have hn : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    nlinarith
  unfold Y
  push_cast
  have hp := pi_pos
  have he := exp_pos (4 * c)
  have : π * exp (4 * c) * ((n : ℝ) + 1) ≤ π * ((n : ℝ) + 1) ^ 2 * exp (4 * u) := by
    have : π * exp (4 * c) * ((n : ℝ) + 1) ≤ π * exp (4 * c) * ((n : ℝ) + 1) ^ 2 := by
      apply mul_le_mul_of_nonneg_left hn; positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ π * ((n : ℝ) + 1) ^ 2)]
  nlinarith

lemma ratio_lt_one (c : ℝ) : exp (-(π * exp (4 * c)) / 2) < 1 := by
  rw [← exp_zero, exp_lt_exp]; have := exp_pos (4 * c); have := pi_pos
  have : 0 < π * exp (4 * c) := by positivity
  linarith

lemma summable_geom_shift (c : ℝ) (K : ℝ) :
    Summable fun n : ℕ => K * exp (-(π * exp (4 * c)) / 2) ^ (n + 1) := by
  have := summable_geometric_of_lt_one (exp_pos _).le (ratio_lt_one c)
  exact (this.comp_injective (add_left_injective 1)).mul_left K

/-- A uniform summable majorant on `[c, ∞)`. -/
lemma summable_of_bound {f : ℕ → ℝ → ℝ} {K c : ℝ}
    (hf : ∀ n u, |f n u| ≤ K * exp (-Y n u / 2)) {u : ℝ} (hu : c ≤ u) :
    Summable fun n => f n u := by
  refine Summable.of_norm_bounded (summable_geom_shift c K) (fun n => ?_)
  have hK : 0 ≤ K := by
    have := le_trans (abs_nonneg _) (hf 0 u)
    by_contra h; push Not at h; nlinarith [exp_pos (-Y 0 u / 2)]
  rw [Real.norm_eq_abs]
  exact le_trans (hf n u) (by gcongr; exact exp_neg_Y_le hu n)

lemma summable_b (u : ℝ) : Summable fun n => b n u :=
  summable_of_bound (c := u) (fun n u => by simpa using abs_b_le n u) le_rfl

lemma summable_b' (u : ℝ) : Summable fun n => b' n u :=
  summable_of_bound (c := u) abs_b'_le le_rfl

lemma summable_b'' (u : ℝ) : Summable fun n => b'' n u :=
  summable_of_bound (c := u) abs_b''_le le_rfl

lemma summable_phiTerm (u : ℝ) : Summable fun n => phiTerm n u :=
  summable_of_bound (c := u) abs_phiTerm_le le_rfl

/-- `B u = ∑ b_n u`. -/
def B (u : ℝ) : ℝ := ∑' n, b n u
def B' (u : ℝ) : ℝ := ∑' n, b' n u
def B'' (u : ℝ) : ℝ := ∑' n, b'' n u

lemma hasDerivAt_tsum_of_bound {f f' : ℕ → ℝ → ℝ} {K : ℝ}
    (hd : ∀ n u, HasDerivAt (f n) (f' n u) u)
    (hb : ∀ n u, |f' n u| ≤ K * exp (-Y n u / 2))
    (hs : ∀ u, Summable fun n => f n u) (u : ℝ) :
    HasDerivAt (fun v => ∑' n, f n v) (∑' n, f' n u) u := by
  have hK : 0 ≤ K := by
    have := le_trans (abs_nonneg _) (hb 0 u)
    by_contra h; push Not at h; nlinarith [exp_pos (-Y 0 u / 2)]
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (u - 1)) (y₀ := u)
    (u := fun n => K * exp (-(π * exp (4 * (u - 1))) / 2) ^ (n + 1))
    (summable_geom_shift _ K) isOpen_Ioi isPreconnected_Ioi (fun n y _ => hd n y) ?_
    (by simp) (hs u) (by simp)
  intro n y hy
  rw [Real.norm_eq_abs]
  exact le_trans (hb n y) (by gcongr; exact exp_neg_Y_le (le_of_lt hy) n)

lemma hasDerivAt_B (u : ℝ) : HasDerivAt B (B' u) u :=
  hasDerivAt_tsum_of_bound hasDerivAt_b abs_b'_le summable_b u

lemma hasDerivAt_B' (u : ℝ) : HasDerivAt B' (B'' u) u :=
  hasDerivAt_tsum_of_bound hasDerivAt_b' abs_b''_le summable_b' u

/-- `Φ = (B'' − B)/8`. -/
lemma Φ_eq_B (u : ℝ) : Φ u = (B'' u - B u) / 8 := by
  unfold Φ B'' B
  simp_rw [phiTerm_eq_b]
  rw [tsum_div_const, Summable.tsum_sub (summable_b'' u) (summable_b u)]

end DeBruijnNewman
