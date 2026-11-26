import XiJensenLarge.KernelBounds

/-!
# The saddle point of `y ↦ (s+1)y + 9e^y − π e^{4e^y}`

`Fs s y = (s+1)y + 9e^y − πe^{4e^y}` is the log-density of `ω(e^y) e^{(s+1)y}`
(`exp_Fs`). Its critical point is `y₀ = log u₀` with `4πu₀e^{4u₀} = s + 1 + 9u₀` (`u0_eq`;
`u₀` is chosen by the intermediate value theorem, uniqueness is never used). Exactly,

  `Fs(y₀+z) − Fs(y₀) = −E·φ(a(e^z − 1)) − (s+1)·φ(z)`,   `E = πe^{4u₀}`, `a = 4u₀`, `φ(x) = e^x − 1 − x`

(`Fs_sub`), which gives, with `λ = E u₀²/2`:
* `Fs(y₀+z) − Fs(y₀) ≤ 1/4 − (√λ/10)|z|` for every `z` (`Fs_sub_le`);
* `Fs(y₀+z) − Fs(y₀) ≥ −1/2` for `|z| ≤ (320λ)^{−1/2}` (`Fs_sub_ge`),
both once `u₀ ≥ 1/4`.
-/

open Real Filter Topology

noncomputable section

namespace XiJensenLarge

/-- `Fs s y = (s+1)y + 9e^y − π e^{4e^y}`. -/
def Fs (s y : ℝ) : ℝ := (s + 1) * y + 9 * exp y - π * exp (4 * exp y)

lemma exp_Fs (s y : ℝ) : exp (Fs s y) = ω (exp y) * exp ((s + 1) * y) := by
  rw [Fs, ω, ← exp_add]; ring_nf

/-- `φ(x) = e^x − 1 − x ≥ 0`. -/
def expRem (x : ℝ) : ℝ := exp x - 1 - x

lemma expRem_nonneg (x : ℝ) : 0 ≤ expRem x := by
  unfold expRem; linarith [add_one_le_exp x]

lemma expRem_le_sq {x : ℝ} (hx : |x| ≤ 1) : expRem x ≤ x ^ 2 :=
  (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hx)

lemma exp_two_le_eight : exp 2 ≤ 8 := by
  have h := exp_one_lt_d9
  have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [this]
  nlinarith [exp_pos 1]

/-- `φ(x) ≥ min(x², |x|)/8`. -/
lemma min_le_expRem (x : ℝ) : min (x ^ 2) |x| / 8 ≤ expRem x := by
  rcases le_or_gt |x| 1 with hx | hx
  · -- third-order Taylor bound
    have h := Real.exp_bound hx (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h3 : |x| ^ 3 ≤ x ^ 2 := by
      rw [← sq_abs x, pow_succ]
      exact mul_le_of_le_one_right (by positivity) hx
    have h' := (abs_le.1 h).1
    have hm : min (x ^ 2) |x| ≤ x ^ 2 := min_le_left _ _
    unfold expRem
    nlinarith
  · have hm : min (x ^ 2) |x| ≤ |x| := min_le_right _ _
    suffices h : |x| / 8 ≤ expRem x by linarith
    rcases le_or_gt 0 x with h0 | h0
    · have := quadratic_le_exp_of_nonneg h0
      rw [abs_of_nonneg h0] at hx ⊢
      unfold expRem
      nlinarith
    · rw [abs_of_neg h0] at hx ⊢
      unfold expRem
      rcases le_or_gt x (-2) with h2 | h2
      · nlinarith [exp_pos x]
      · have he : exp (-2) ≤ exp x := exp_le_exp.2 h2.le
        have h8 : 1 / 8 ≤ exp (-2) := by
          rw [exp_neg, one_div]
          exact inv_anti₀ (exp_pos 2) exp_two_le_eight
        nlinarith

/-! ### The saddle point -/

lemma four_pi_sub_nine : 1 ≤ 4 * π - 9 := by linarith [pi_gt_three]

lemma exists_saddle (s : ℝ) :
    ∃ u, 0 < u ∧ 4 * π * u * exp (4 * u) - 9 * u = max s 0 + 1 := by
  set S := max s 0 + 1 with hS
  have hS1 : 1 ≤ S := by have := le_max_right s 0; linarith
  set g : ℝ → ℝ := fun u => 4 * π * u * exp (4 * u) - 9 * u with hg
  have hgc : ContinuousOn g (Set.Icc 0 S) := by
    have : Continuous g := by fun_prop
    exact this.continuousOn
  have hg0 : g 0 = 0 := by simp [hg]
  have hgS : S ≤ g S := by
    have he : 1 ≤ exp (4 * S) := one_le_exp (by linarith)
    have := four_pi_sub_nine
    simp only [hg]
    have hp : 0 < π := pi_pos
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 4 * π * S)]
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc (by linarith) hgc
    (show S ∈ Set.Icc (g 0) (g S) from ⟨by rw [hg0]; linarith, hgS⟩)
  refine ⟨u, ?_, hgu⟩
  rcases (Set.mem_Icc.1 hu).1.lt_or_eq with h | h
  · exact h
  · subst h; rw [hg0] at hgu; linarith

/-- The saddle point `u₀(s)` (for `s ≥ 0`: `4πu₀e^{4u₀} = s + 1 + 9u₀`). -/
def u0 (s : ℝ) : ℝ := Classical.choose (exists_saddle s)

lemma u0_pos (s : ℝ) : 0 < u0 s := (Classical.choose_spec (exists_saddle s)).1

lemma u0_eq {s : ℝ} (hs : 0 ≤ s) : 4 * π * u0 s * exp (4 * u0 s) = s + 1 + 9 * u0 s := by
  have h : 4 * π * u0 s * exp (4 * u0 s) - 9 * u0 s = max s 0 + 1 :=
    (Classical.choose_spec (exists_saddle s)).2
  have h2 : max s 0 = s := max_eq_left hs
  linarith

lemma u0_le {s : ℝ} (hs : 0 ≤ s) : u0 s ≤ s + 1 := by
  have h := u0_eq hs
  have hu := u0_pos s
  have he : 1 ≤ exp (4 * u0 s) := one_le_exp (by linarith)
  have := four_pi_sub_nine
  have hp : 0 < π := pi_pos
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 4 * π * u0 s)]

lemma tendsto_u0 : Tendsto u0 atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop (max 0 (4 * π * |M| * exp (4 * |M|)))] with s hs
  have hs0 : 0 ≤ s := (le_max_left _ _).trans hs
  have hsM : 4 * π * |M| * exp (4 * |M|) ≤ s := (le_max_right _ _).trans hs
  by_contra hlt
  push_neg at hlt
  have hu := u0_pos s
  have hle : u0 s ≤ |M| := hlt.le.trans (le_abs_self M)
  have h1 : 4 * π * u0 s * exp (4 * u0 s) ≤ 4 * π * |M| * exp (4 * |M|) := by
    have := exp_le_exp.2 (show 4 * u0 s ≤ 4 * |M| by linarith)
    have hp : 0 < π := pi_pos
    have : 4 * π * u0 s ≤ 4 * π * |M| := by nlinarith
    exact mul_le_mul this (exp_le_exp.2 (by linarith)) (exp_pos _).le (by positivity)
  have := u0_eq hs0
  linarith

/-! ### The exact identity -/

/-- `y₀ = log u₀`. -/
def y0 (s : ℝ) : ℝ := log (u0 s)

/-- `λ = π e^{4u₀} u₀²/2` (`= E a²/32`). -/
def lam (s : ℝ) : ℝ := π * exp (4 * u0 s) * u0 s ^ 2 / 2

lemma lam_pos (s : ℝ) : 0 < lam s := by
  unfold lam; have := u0_pos s; have := pi_pos; positivity

lemma Fs_sub {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    Fs s (y0 s + z) - Fs s (y0 s) = -(π * exp (4 * u0 s)) * expRem (4 * u0 s * (exp z - 1)) -
      (s + 1) * expRem z := by
  have hu := u0_pos s
  have hey : exp (y0 s) = u0 s := exp_log hu
  have h1 : exp (y0 s + z) = u0 s * exp z := by rw [exp_add, hey]
  have h2 : exp (4 * (u0 s * exp z)) = exp (4 * u0 s) * exp (4 * u0 s * (exp z - 1)) := by
    rw [← exp_add]; ring_nf
  simp only [Fs, expRem, h1, hey, h2]
  linear_combination (-(exp z - 1)) * u0_eq hs

lemma lam_le {s : ℝ} (hs : 0 ≤ s) : lam s ≤ (5 / 4) * (s + 1) ^ 2 := by
  have h := u0_eq hs
  have hu := u0_pos s
  have hle := u0_le hs
  have : lam s = u0 s * (s + 1 + 9 * u0 s) / 8 := by
    unfold lam; rw [← h]; ring
  rw [this]
  nlinarith

lemma lam_ge {s : ℝ} (hs : 0 ≤ s) : u0 s * (s + 1) / 8 ≤ lam s := by
  have h := u0_eq hs
  have hu := u0_pos s
  have : lam s = u0 s * (s + 1 + 9 * u0 s) / 8 := by
    unfold lam; rw [← h]; ring
  rw [this]
  nlinarith

lemma E_ge_eight {s : ℝ} (hu : 1 / 4 ≤ u0 s) : 8 ≤ π * exp (4 * u0 s) := by
  have h1 : exp 1 ≤ exp (4 * u0 s) := exp_le_exp.2 (by linarith)
  have h2 := exp_one_gt_d9
  have h3 := pi_gt_three
  nlinarith

/-- For `|z| ≤ 1`, `|e^z − 1| ≥ |z|/2`. -/
lemma abs_exp_sub_one_ge {z : ℝ} (hz : |z| ≤ 1) : |z| / 2 ≤ |exp z - 1| := by
  rcases le_or_gt 0 z with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [add_one_le_exp z])]
    linarith [add_one_le_exp z]
  · rw [abs_of_neg h0] at hz ⊢
    have hlt : exp z < 1 := exp_lt_one_iff.2 h0
    rw [abs_of_neg (by linarith)]
    -- `e^{z} ≤ 1/(1−z)`
    have h1 : 1 - z ≤ exp (-z) := by linarith [add_one_le_exp (-z)]
    have h2 : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
    have hez := exp_pos z
    nlinarith

/-- `min(t², t)` is monotone on `t ≥ 0`. -/
lemma min_sq_self_mono {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) : min (t ^ 2) t ≤ min (u ^ 2) u := by
  refine min_le_min ?_ htu
  nlinarith

/-- The upper bound: `Fs(y₀+z) − Fs(y₀) ≤ 1/4 − (√λ/10)|z|`. -/
lemma Fs_sub_le {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) (z : ℝ) :
    Fs s (y0 s + z) - Fs s (y0 s) ≤ 1 / 4 - Real.sqrt (lam s) / 10 * |z| := by
  rw [Fs_sub hs]
  set E := π * exp (4 * u0 s) with hE
  set a := 4 * u0 s with ha
  have hE8 : 8 ≤ E := E_ge_eight hu
  have ha1 : 1 ≤ a := by rw [ha]; linarith
  have hl := lam_pos s
  have hsl := Real.sqrt_nonneg (lam s)
  have hsq : Real.sqrt (lam s) ^ 2 = lam s := Real.sq_sqrt hl.le
  have hlamE : lam s = E * a ^ 2 / 32 := by rw [lam, hE, ha]; ring
  have hR1 := expRem_nonneg (a * (exp z - 1))
  have hR2 := expRem_nonneg z
  have hs1 : 0 ≤ s + 1 := by linarith
  -- `√λ/10 ≤ (s+1)/8`
  have hsqrt : Real.sqrt (lam s) / 10 ≤ (s + 1) / 8 := by
    have := lam_le hs
    nlinarith
  have hz0 := abs_nonneg z
  rcases le_or_gt |z| 1 with hz | hz
  · -- Gaussian/linear regime from the `E` term
    have hw := abs_exp_sub_one_ge hz
    have hmono : min ((a * |z| / 2) ^ 2) (a * |z| / 2) ≤
        min ((a * (exp z - 1)) ^ 2) |a * (exp z - 1)| := by
      rw [← sq_abs (a * (exp z - 1))]
      refine min_sq_self_mono (by positivity) ?_
      rw [abs_mul, abs_of_pos (by linarith : 0 < a)]
      nlinarith
    have hφ := min_le_expRem (a * (exp z - 1))
    -- `E φ(aw) ≥ √λ |z| − 1/4`
    have key : Real.sqrt (lam s) * |z| - 1 / 4 ≤ E * expRem (a * (exp z - 1)) := by
      rcases le_or_gt (a * |z| / 2) 1 with ht | ht
      · have ht0 : 0 ≤ a * |z| / 2 := by positivity
        have hmin : min ((a * |z| / 2) ^ 2) (a * |z| / 2) = (a * |z| / 2) ^ 2 :=
          min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left ht ht0])
        rw [hmin] at hmono
        have h1 : lam s * z ^ 2 ≤ E * expRem (a * (exp z - 1)) := by
          rw [hlamE, ← sq_abs z]; nlinarith
        have h2 : Real.sqrt (lam s) * |z| - 1 / 4 ≤ lam s * z ^ 2 := by
          have e : lam s * z ^ 2 = Real.sqrt (lam s) ^ 2 * |z| ^ 2 := by rw [hsq, sq_abs]
          rw [e]; nlinarith [sq_nonneg (Real.sqrt (lam s) * |z| - 1 / 2)]
        linarith
      · have hmin : min ((a * |z| / 2) ^ 2) (a * |z| / 2) = a * |z| / 2 :=
          min_eq_right (by nlinarith)
        rw [hmin] at hmono
        have h1 : E * (a * |z| / 16) ≤ E * expRem (a * (exp z - 1)) := by nlinarith
        -- `√λ ≤ E a/16` since `E ≥ 8`
        have h2 : Real.sqrt (lam s) ≤ E * a / 16 := by
          rw [Real.sqrt_le_left (by positivity), hlamE]
          nlinarith
        nlinarith
    nlinarith
  · -- linear regime from the `(s+1)` term
    have hφ := min_le_expRem z
    have hmin : min (z ^ 2) |z| = |z| := min_eq_right (by rw [← sq_abs z]; nlinarith)
    rw [hmin] at hφ
    have : (s + 1) * (|z| / 8) ≤ (s + 1) * expRem z := mul_le_mul_of_nonneg_left (by linarith) hs1
    have hE0 : 0 ≤ E * expRem (a * (exp z - 1)) := mul_nonneg (by linarith) hR1
    nlinarith

/-- The lower bound near the saddle: `Fs(y₀+z) − Fs(y₀) ≥ −1/2` for `|z| ≤ (320λ)^{−1/2}`. -/
lemma Fs_sub_ge {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) {z : ℝ}
    (hz : |z| ≤ 1 / Real.sqrt (320 * lam s)) :
    -(1 / 2) ≤ Fs s (y0 s + z) - Fs s (y0 s) := by
  rw [Fs_sub hs]
  set E := π * exp (4 * u0 s) with hE
  set a := 4 * u0 s with ha
  have hE8 : 8 ≤ E := E_ge_eight hu
  have ha1 : 1 ≤ a := by rw [ha]; linarith
  have hlamE : lam s = E * a ^ 2 / 32 := by rw [lam, hE, ha]; ring
  have hl := lam_pos s
  have h320 : 0 < 320 * lam s := by positivity
  have hsq : Real.sqrt (320 * lam s) ^ 2 = 320 * lam s := Real.sq_sqrt h320.le
  have hspos : 0 < Real.sqrt (320 * lam s) := Real.sqrt_pos.2 h320
  -- `z² ≤ 1/(320λ)`
  have hz2 : z ^ 2 * (320 * lam s) ≤ 1 := by
    have h0 := abs_nonneg z
    have : |z| * Real.sqrt (320 * lam s) ≤ 1 := by
      rw [le_div_iff₀ hspos] at hz; exact hz
    have hm := mul_le_mul this this (by positivity) zero_le_one
    have e : z ^ 2 * (320 * lam s) = (|z| * Real.sqrt (320 * lam s)) ^ 2 := by
      rw [mul_pow, hsq, sq_abs]
    rw [e]; nlinarith
  have hz1 : |z| ≤ 1 := by
    have hEa2 : 8 ≤ E * a ^ 2 := by nlinarith
    have hz3 : |z| ^ 2 ≤ 1 := by
      rw [sq_abs]; rw [hlamE] at hz2; nlinarith [sq_nonneg z]
    by_contra hc
    push_neg at hc
    nlinarith [abs_nonneg z]
  have hw : |exp z - 1| ≤ 2 * |z| := abs_exp_sub_one_le hz1
  have haw : |a * (exp z - 1)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < a)]
    have h1 : (a * |exp z - 1|) ^ 2 ≤ 4 * a ^ 2 * z ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (by linarith : (0:ℝ) ≤ a) (abs_nonneg (exp z - 1)))
        (mul_le_mul_of_nonneg_left hw (by linarith : (0:ℝ) ≤ a)) 2
      rw [← sq_abs z]; nlinarith
    have h2 : 4 * a ^ 2 * z ^ 2 ≤ 1 := by rw [hlamE] at hz2; nlinarith
    nlinarith [abs_nonneg (exp z - 1)]
  have hR1 : expRem (a * (exp z - 1)) ≤ 4 * a ^ 2 * z ^ 2 := by
    refine (expRem_le_sq haw).trans ?_
    rw [mul_pow, ← sq_abs (exp z - 1), ← sq_abs z]
    have := pow_le_pow_left₀ (abs_nonneg (exp z - 1)) hw 2
    nlinarith
  have hR2 : expRem z ≤ z ^ 2 := expRem_le_sq hz1
  have hEa : s + 1 ≤ E * a := by
    have := u0_eq hs
    have hu0 := u0_pos s
    rw [hE, ha]; nlinarith
  have hs1 : 0 ≤ s + 1 := by linarith
  have hR2' := expRem_nonneg z
  have : E * expRem (a * (exp z - 1)) + (s + 1) * expRem z ≤ 5 * E * a ^ 2 * z ^ 2 := by
    have h1 : E * expRem (a * (exp z - 1)) ≤ E * (4 * a ^ 2 * z ^ 2) :=
      mul_le_mul_of_nonneg_left hR1 (by linarith)
    have h2 : (s + 1) * expRem z ≤ (E * a ^ 2) * z ^ 2 := by
      have : s + 1 ≤ E * a ^ 2 := hEa.trans (by nlinarith)
      exact mul_le_mul this hR2 hR2' (by positivity)
    nlinarith
  have h5 : 5 * E * a ^ 2 * z ^ 2 ≤ 1 / 2 := by rw [hlamE] at hz2; nlinarith
  linarith

end XiJensenLarge
