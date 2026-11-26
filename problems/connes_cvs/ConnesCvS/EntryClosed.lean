import ConnesCvS.ArchSeries

/-!
# Chain step L3c, part 3a: every x = 2 entry as an explicit real number

`conv_cb_closed`: the basis autocorrelation `conv L (cb L n) (cb L m)` on `[0, L]` is `(F1 + F2)/2`, explicit sines,
cosines and `(L − x)` (product-to-sum; `c_n L/2 = nπ`). It is even, so `∫ kb e^{−b|v|} = ∫₀ᴸ (F1 + F2) e^{−bv}`, which
`integral_kb_exp` evaluates in closed form (`Ik`, rational in `b`, `c_n`, `c_m`, `L` and `E = e^{−bL}`). With the pole
term from `WeilEntries.En_pole`, `Bent_log2_closed` writes `Bent (log 2) n m` as the real number

    Bclosed n m = poleR + (−γ − log π) k(0) − Ik(1/2) + Σ_j (k(0)/(j+1) − Ik(2j + 5/2)).

No hypotheses. What is left for the entry box (part 3b-d) is numerical: the j-series converges like 1/J, so it is
resummed (digamma values at 5/4 + i c_n/2) with a certified tail, and the constants are enclosed.
-/

open Real MeasureTheory Set intervalIntegral
open Complex (I)

namespace ConnesCvS.EntryClosed

open SineForm TestFn Transform WeilBilinear

lemma integral_cos_lin {α : ℝ} (hα : α ≠ 0) (β a b : ℝ) :
    ∫ s in a..b, Real.cos (α * s + β) = (Real.sin (α * b + β) - Real.sin (α * a + β)) / α := by
  rw [intervalIntegral.integral_comp_mul_add (fun x => Real.cos x) hα, integral_cos, smul_eq_mul]
  field_simp

lemma cos_mul_cos_half (A B : ℝ) : Real.cos A * Real.cos B = (Real.cos (A + B) + Real.cos (A - B)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]; ring

lemma cc_half {L : ℝ} (hL : 0 < L) (n : ℕ) : cc L n * (L / 2) = n * π := by
  unfold cc; field_simp

/-- The first product-to-sum piece. -/
noncomputable def F1 (L : ℝ) (n m : ℕ) (x : ℝ) : ℝ :=
  if n = 0 ∧ m = 0 then L - x
  else -((-1) ^ (n + m) * (Real.sin (cc L m * x) + Real.sin (cc L n * x)) / (cc L n + cc L m))

/-- The second product-to-sum piece. -/
noncomputable def F2 (L : ℝ) (n m : ℕ) (x : ℝ) : ℝ :=
  if n = m then (L - x) * Real.cos (cc L m * x)
  else (-1) ^ (n + m) * (Real.sin (cc L m * x) - Real.sin (cc L n * x)) / (cc L n - cc L m)


lemma neg_one_zpow_sub (n m : ℕ) : (-1 : ℝ) ^ ((n : ℤ) - m) = (-1) ^ (n + m) := by
  rw [show ((n : ℤ) - m) = ((n + m : ℕ) : ℤ) + (-((2 * m : ℕ) : ℤ)) by push_cast; ring,
    zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast, pow_mul]
  norm_num

lemma cc_ne {L : ℝ} (hL : 0 < L) {n m : ℕ} (h : n ≠ m) : cc L n - cc L m ≠ 0 := by
  unfold cc
  intro h0
  have e : 2 * π * (n : ℝ) / L - 2 * π * m / L = (2 * π / L) * ((n : ℝ) - m) := by ring
  rw [e] at h0
  rcases mul_eq_zero.1 h0 with h2 | h2
  · exact absurd h2 (by positivity)
  · exact h (by exact_mod_cast sub_eq_zero.1 h2)

lemma cc_add_ne {L : ℝ} (hL : 0 < L) {n m : ℕ} (h : ¬(n = 0 ∧ m = 0)) : cc L n + cc L m ≠ 0 := by
  unfold cc
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpos : (0 : ℝ) < n + m := by
    rcases Nat.eq_zero_or_pos n with h1 | h1
    · have : 0 < m := Nat.pos_of_ne_zero (fun h2 => h ⟨h1, h2⟩)
      have : (0 : ℝ) < m := by exact_mod_cast this
      linarith
    · have : (0 : ℝ) < n := by exact_mod_cast h1
      linarith
  have : 2 * π * (n : ℝ) / L + 2 * π * m / L = 2 * π * (n + m) / L := by ring
  rw [this]; positivity

/-- **The basis autocorrelation in closed form** on `[0, L]`. -/
theorem conv_cb_closed {L : ℝ} (hL : 0 < L) (n m : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ L) :
    conv L (cb L n) (cb L m) x = (F1 L n m x + F2 L n m x) / 2 := by
  rw [conv_eq]
  have e1 : max (-(L / 2)) (x - L / 2) = x - L / 2 := max_eq_right (by linarith)
  have e2 : min (L / 2) (x + L / 2) = L / 2 := min_eq_left (by linarith)
  rw [e1, e2, max_eq_right (show x - L / 2 ≤ L / 2 by linarith)]
  have hpt : ∀ s, cb L n s * cb L m (x - s) =
      (Real.cos ((cc L n - cc L m) * s + cc L m * x) + Real.cos ((cc L n + cc L m) * s + -(cc L m * x))) / 2 := by
    intro s; simp only [cb]; rw [cos_mul_cos_half]
    rw [show cc L n * s + cc L m * (x - s) = (cc L n - cc L m) * s + cc L m * x by ring,
      show cc L n * s - cc L m * (x - s) = (cc L n + cc L m) * s + -(cc L m * x) by ring]
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hA : ∫ s in (x - L / 2)..(L / 2), Real.cos ((cc L n - cc L m) * s + cc L m * x) = F2 L n m x := by
    unfold F2
    split_ifs with h
    · subst h
      simp only [sub_self, zero_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul]; ring
    · rw [integral_cos_lin (cc_ne hL h)]
      have u1 : (cc L n - cc L m) * (L / 2) + cc L m * x = cc L m * x + ((n : ℤ) - m : ℤ) * π := by
        push_cast; linear_combination cc_half hL n - cc_half hL m
      have u2 : (cc L n - cc L m) * (x - L / 2) + cc L m * x = cc L n * x + ((m : ℤ) - n : ℤ) * π := by
        push_cast; linear_combination -cc_half hL n + cc_half hL m
      rw [u1, u2, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, neg_one_zpow_sub, neg_one_zpow_sub, add_comm m n]
      ring
  have hB : ∫ s in (x - L / 2)..(L / 2), Real.cos ((cc L n + cc L m) * s + -(cc L m * x)) = F1 L n m x := by
    unfold F1
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp [cc]; ring
    · rw [integral_cos_lin (cc_add_ne hL h)]
      have u1 : (cc L n + cc L m) * (L / 2) + -(cc L m * x) = -(cc L m * x) + ((n + m : ℕ) : ℤ) * π := by
        push_cast; linear_combination cc_half hL n + cc_half hL m
      have u2 : (cc L n + cc L m) * (x - L / 2) + -(cc L m * x) = cc L n * x + (((-((n + m : ℕ) : ℤ)) : ℤ) : ℝ) * π := by
        push_cast; linear_combination -cc_half hL n - cc_half hL m
      rw [u1, u2, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_neg, zpow_neg, zpow_natCast]
      have h2 : ((-1 : ℝ) ^ (n + m))⁻¹ = (-1) ^ (n + m) := by
        rcases neg_one_pow_eq_or ℝ (n + m) with h3 | h3 <;> rw [h3] <;> norm_num
      rw [h2]; ring
  rw [hA, hB]; ring


lemma hasDerivAt_Cc {b c : ℝ} (hD : b ^ 2 + c ^ 2 ≠ 0) (v : ℝ) :
    HasDerivAt (fun v => Real.exp (-(b * v)) * (c * Real.sin (c * v) - b * Real.cos (c * v)) / (b ^ 2 + c ^ 2))
      (Real.cos (c * v) * Real.exp (-(b * v))) v := by
  have h1 : HasDerivAt (fun v => Real.exp (-(b * v))) (Real.exp (-(b * v)) * (-(b * 1))) v :=
    ((hasDerivAt_id v).const_mul b).neg.exp
  have h2 : HasDerivAt (fun v => Real.sin (c * v)) (Real.cos (c * v) * (c * 1)) v :=
    ((hasDerivAt_id v).const_mul c).sin
  have h3 : HasDerivAt (fun v => Real.cos (c * v)) (-Real.sin (c * v) * (c * 1)) v :=
    ((hasDerivAt_id v).const_mul c).cos
  convert ((h1.mul ((h2.const_mul c).sub (h3.const_mul b))).div_const (b ^ 2 + c ^ 2)) using 1
  simp only [Pi.sub_apply]
  field_simp; ring

lemma hasDerivAt_Sc {b c : ℝ} (hD : b ^ 2 + c ^ 2 ≠ 0) (v : ℝ) :
    HasDerivAt (fun v => -(Real.exp (-(b * v)) * (b * Real.sin (c * v) + c * Real.cos (c * v))) / (b ^ 2 + c ^ 2))
      (Real.sin (c * v) * Real.exp (-(b * v))) v := by
  have h1 : HasDerivAt (fun v => Real.exp (-(b * v))) (Real.exp (-(b * v)) * (-(b * 1))) v :=
    ((hasDerivAt_id v).const_mul b).neg.exp
  have h2 : HasDerivAt (fun v => Real.sin (c * v)) (Real.cos (c * v) * (c * 1)) v :=
    ((hasDerivAt_id v).const_mul c).sin
  have h3 : HasDerivAt (fun v => Real.cos (c * v)) (-Real.sin (c * v) * (c * 1)) v :=
    ((hasDerivAt_id v).const_mul c).cos
  convert ((h1.mul ((h2.const_mul b).add (h3.const_mul c))).neg.div_const (b ^ 2 + c ^ 2)) using 1
  simp only [Pi.add_apply]
  field_simp; ring

/-- `∫₀ᴸ sin(cv) e^{−bv} dv = c(1 − e^{−bL})/(b² + c²)` when `sin(cL) = 0`, `cos(cL) = 1`. -/
theorem integral_sin_exp {b c L : ℝ} (hD : b ^ 2 + c ^ 2 ≠ 0) (hs : Real.sin (c * L) = 0) (hc : Real.cos (c * L) = 1) :
    ∫ v in (0 : ℝ)..L, Real.sin (c * v) * Real.exp (-(b * v)) =
      c * (1 - Real.exp (-(b * L))) / (b ^ 2 + c ^ 2) := by
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_Sc hD v) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [hs, hc, mul_zero, Real.sin_zero, Real.cos_zero, neg_zero, Real.exp_zero]
  field_simp; ring

/-- `∫₀ᴸ (L − v) cos(cv) e^{−bv} dv` when `sin(cL) = 0`, `cos(cL) = 1`. -/
theorem integral_lin_cos_exp {b c L : ℝ} (hD : b ^ 2 + c ^ 2 ≠ 0) (hs : Real.sin (c * L) = 0)
    (hc : Real.cos (c * L) = 1) :
    ∫ v in (0 : ℝ)..L, (L - v) * Real.cos (c * v) * Real.exp (-(b * v)) =
      ((Real.exp (-(b * L)) - 1) * (b ^ 2 - c ^ 2) + L * b * (b ^ 2 + c ^ 2)) / (b ^ 2 + c ^ 2) ^ 2 := by
  set Cc := fun v => Real.exp (-(b * v)) * (c * Real.sin (c * v) - b * Real.cos (c * v)) / (b ^ 2 + c ^ 2)
  set Sc := fun v => -(Real.exp (-(b * v)) * (b * Real.sin (c * v) + c * Real.cos (c * v))) / (b ^ 2 + c ^ 2)
  have hG : ∀ v, HasDerivAt (fun v => (L - v) * Cc v + (c * Sc v - b * Cc v) / (b ^ 2 + c ^ 2))
      ((L - v) * Real.cos (c * v) * Real.exp (-(b * v))) v := by
    intro v
    have hl : HasDerivAt (fun v : ℝ => L - v) (0 - 1) v := (hasDerivAt_const v L).sub (hasDerivAt_id v)
    convert (hl.mul (hasDerivAt_Cc hD v)).add
      ((((hasDerivAt_Sc hD v).const_mul c).sub ((hasDerivAt_Cc hD v).const_mul b)).div_const (b ^ 2 + c ^ 2)) using 1
    field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => hG v) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Cc, Sc, hs, hc, mul_zero, Real.sin_zero, Real.cos_zero, neg_zero, Real.exp_zero, sub_self, zero_mul]
  field_simp; ring


lemma cc_mul_L {L : ℝ} (hL : 0 < L) (k : ℕ) : cc L k * L = k * (2 * π) := by unfold cc; field_simp

lemma sin_cc_L {L : ℝ} (hL : 0 < L) (k : ℕ) : Real.sin (cc L k * L) = 0 := by
  rw [cc_mul_L hL, show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi]

lemma cos_cc_L {L : ℝ} (hL : 0 < L) (k : ℕ) : Real.cos (cc L k * L) = 1 := by
  rw [cc_mul_L hL, Real.cos_nat_mul_two_pi]

lemma cut_neg {L : ℝ} {p : ℝ → ℝ} (hp : ∀ y, p (-y) = p y) (s : ℝ) : cut L p (-s) = cut L p s := by
  unfold cut
  by_cases h : s ∈ Icc (-(L / 2)) (L / 2)
  · have h' : -s ∈ Icc (-(L / 2)) (L / 2) := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [indicator_of_mem h', indicator_of_mem h, hp]
  · have h' : -s ∉ Icc (-(L / 2)) (L / 2) := fun h'' => h ⟨by linarith [h''.2], by linarith [h''.1]⟩
    rw [indicator_of_notMem h', indicator_of_notMem h]

lemma conv_neg {L : ℝ} {p q : ℝ → ℝ} (hp : ∀ y, p (-y) = p y) (hq : ∀ y, q (-y) = q y) (x : ℝ) :
    conv L p q (-x) = conv L p q x := by
  unfold conv
  rw [← integral_neg_eq_self]
  congr 1; funext s
  rw [show -x - -s = -(x - s) by ring, cut_neg hp, cut_neg hq]

lemma cb_neg (L : ℝ) (n : ℕ) (y : ℝ) : cb L n (-y) = cb L n y := by simp [cb]

/-- `c(1 − E)/(b² + c²)`: the sine moment. -/
noncomputable def Sf (b c E : ℝ) : ℝ := c * (1 - E) / (b ^ 2 + c ^ 2)

/-- `((E − 1)(b² − c²) + L b (b² + c²))/(b² + c²)²`: the moment of `(L − v) cos(cv)`. -/
noncomputable def LCf (b c L E : ℝ) : ℝ := ((E - 1) * (b ^ 2 - c ^ 2) + L * b * (b ^ 2 + c ^ 2)) / (b ^ 2 + c ^ 2) ^ 2

/-- The closed form of `∫ kb L n m (v) e^{−b|v|} dv`, with `E = e^{−bL}`. -/
noncomputable def Ik (L : ℝ) (n m : ℕ) (b : ℝ) : ℝ :=
  (if n = 0 ∧ m = 0 then LCf b 0 L (Real.exp (-(b * L)))
    else -((-1) ^ (n + m) * (Sf b (cc L m) (Real.exp (-(b * L))) + Sf b (cc L n) (Real.exp (-(b * L)))) /
      (cc L n + cc L m))) +
  (if n = m then LCf b (cc L m) L (Real.exp (-(b * L)))
    else (-1) ^ (n + m) * (Sf b (cc L m) (Real.exp (-(b * L))) - Sf b (cc L n) (Real.exp (-(b * L)))) /
      (cc L n - cc L m))

lemma hD {b : ℝ} (hb : 0 < b) (c : ℝ) : b ^ 2 + c ^ 2 ≠ 0 := by positivity

lemma int_sin {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (k : ℕ) :
    ∫ v in (0 : ℝ)..L, Real.sin (cc L k * v) * Real.exp (-(b * v)) = Sf b (cc L k) (Real.exp (-(b * L))) :=
  integral_sin_exp (hD hb _) (sin_cc_L hL k) (cos_cc_L hL k)

lemma int_lin {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (k : ℕ) :
    ∫ v in (0 : ℝ)..L, (L - v) * Real.cos (cc L k * v) * Real.exp (-(b * v)) =
      LCf b (cc L k) L (Real.exp (-(b * L))) :=
  integral_lin_cos_exp (hD hb _) (sin_cc_L hL k) (cos_cc_L hL k)

lemma int_F1 {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (n m : ℕ) :
    ∫ v in (0 : ℝ)..L, F1 L n m v * Real.exp (-(b * v)) =
      if n = 0 ∧ m = 0 then LCf b 0 L (Real.exp (-(b * L)))
      else -((-1) ^ (n + m) * (Sf b (cc L m) (Real.exp (-(b * L))) + Sf b (cc L n) (Real.exp (-(b * L)))) /
        (cc L n + cc L m)) := by
  unfold F1
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have := int_lin hL hb 0
    simp only [show cc L 0 = 0 by simp [cc], zero_mul, Real.cos_zero, mul_one] at this
    exact this
  · have e : ∀ v, -((-1) ^ (n + m) * (Real.sin (cc L m * v) + Real.sin (cc L n * v)) / (cc L n + cc L m)) *
        Real.exp (-(b * v)) = -((-1) ^ (n + m) / (cc L n + cc L m)) *
          (Real.sin (cc L m * v) * Real.exp (-(b * v)) + Real.sin (cc L n * v) * Real.exp (-(b * v))) := by
      intro v; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      int_sin hL hb, int_sin hL hb]
    ring

lemma int_F2 {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (n m : ℕ) :
    ∫ v in (0 : ℝ)..L, F2 L n m v * Real.exp (-(b * v)) =
      if n = m then LCf b (cc L m) L (Real.exp (-(b * L)))
      else (-1) ^ (n + m) * (Sf b (cc L m) (Real.exp (-(b * L))) - Sf b (cc L n) (Real.exp (-(b * L)))) /
        (cc L n - cc L m) := by
  unfold F2
  split_ifs with h
  · exact int_lin hL hb m
  · have e : ∀ v, (-1) ^ (n + m) * (Real.sin (cc L m * v) - Real.sin (cc L n * v)) / (cc L n - cc L m) *
        Real.exp (-(b * v)) = ((-1) ^ (n + m) / (cc L n - cc L m)) *
          (Real.sin (cc L m * v) * Real.exp (-(b * v)) - Real.sin (cc L n * v) * Real.exp (-(b * v))) := by
      intro v; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      int_sin hL hb, int_sin hL hb]
    ring

lemma continuous_F1 (L : ℝ) (n m : ℕ) : Continuous (F1 L n m) := by
  unfold F1; split_ifs <;> fun_prop

lemma continuous_F2 (L : ℝ) (n m : ℕ) : Continuous (F2 L n m) := by
  unfold F2; split_ifs <;> fun_prop

/-- **The time-domain moment of the basis test function in closed form.** -/
theorem integral_kb_exp {L : ℝ} (hL : 0 < L) (n m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ v : ℝ, kb L n m v * (Real.exp (-(b * |v|)) : ℂ) = (Ik L n m b : ℂ) := by
  set g : ℝ → ℝ := fun v => conv L (cb L n) (cb L m) v * Real.exp (-(b * |v|)) with hg
  have hcont : Continuous g :=
    (continuous_conv (continuous_cb L n) (continuous_cb L m)).mul (by fun_prop)
  have e0 : (fun v : ℝ => kb L n m v * (Real.exp (-(b * |v|)) : ℂ)) = fun v => ((g v : ℝ) : ℂ) := by
    funext v; simp [g, kb]
  rw [e0, show (∫ v : ℝ, ((g v : ℝ) : ℂ)) = ((∫ v, g v : ℝ) : ℂ) from integral_ofReal]
  congr 1
  have hsupp : ∀ v, v ∉ Icc (-L) L → g v = 0 := fun v hv => by simp [g, conv_eq_zero _ _ hv]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  have hneg : ∫ v in (-L)..0, g v = ∫ v in (0 : ℝ)..L, g v := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg, neg_zero]
    congr 1; funext v
    simp only [g, abs_neg, conv_neg (cb_neg L n) (cb_neg L m)]
  rw [hneg]
  have hpos : ∫ v in (0 : ℝ)..L, g v = ∫ v in (0 : ℝ)..L, (F1 L n m v * Real.exp (-(b * v)) +
      F2 L n m v * Real.exp (-(b * v))) / 2 := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hL.le] at hv
    simp only [g, conv_cb_closed hL n m hv.1 hv.2, abs_of_nonneg hv.1]
    ring
  rw [hpos, intervalIntegral.integral_div, intervalIntegral.integral_add, int_F1 hL hb, int_F2 hL hb]
  · unfold Ik; ring
  · exact ((continuous_F1 L n m).mul (by fun_prop)).intervalIntegrable _ _
  · exact ((continuous_F2 L n m).mul (by fun_prop)).intervalIntegrable _ _

/-- `k(0) = ∫ cut cos_n · cut cos_m`. -/
noncomputable def k0 (L : ℝ) (n m : ℕ) : ℝ := ((if n = 0 ∧ m = 0 then L else 0) + (if n = m then L else 0)) / 2

lemma conv_zero_eq {L : ℝ} (hL : 0 < L) (n m : ℕ) : conv L (cb L n) (cb L m) 0 = k0 L n m := by
  rw [conv_cb_closed hL n m le_rfl hL.le]
  unfold F1 F2 k0
  split_ifs <;> simp

/-- The pole term `E_n(i/2)E_m(i/2) + E_n(−i/2)E_m(−i/2)`, real. -/
noncomputable def poleR (L : ℝ) (n m : ℕ) : ℝ :=
  2 * (-1) ^ (n + m) * Real.sinh (L / 4) ^ 2 / ((cc L n ^ 2 + 1 / 4) * (cc L m ^ 2 + 1 / 4))

lemma pole_eq {L : ℝ} (hL : 0 < L) (n m : ℕ) :
    En L n (I / 2) * En L m (I / 2) + En L n (-I / 2) * En L m (-I / 2) = (poleR L n m : ℂ) := by
  have p : ∀ k : ℕ, En L k (I / 2) = (-1) ^ k * (Real.sinh (L / 4) : ℂ) / ((cc L k : ℂ) ^ 2 + 1 / 4) := by
    intro k; have := WeilEntries.En_pole hL k 1 (Or.inl rfl); rwa [one_mul] at this
  have q : ∀ k : ℕ, En L k (-I / 2) = (-1) ^ k * (Real.sinh (L / 4) : ℂ) / ((cc L k : ℂ) ^ 2 + 1 / 4) := by
    intro k; have := WeilEntries.En_pole hL k (-1) (Or.inr rfl)
    rwa [show (-1 : ℂ) * I / 2 = -I / 2 by ring] at this
  have hd : ∀ k : ℕ, (cc L k : ℂ) ^ 2 + 1 / 4 ≠ 0 := by
    intro k
    have h' : ((cc L k ^ 2 + 1 / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < cc L k ^ 2 + 1 / 4).ne'
    push_cast at h'; exact h'
  rw [p, p, q, q]; unfold poleR; push_cast
  field_simp
  ring

/-- **`Bent` at `x = 2` in closed form**, as a real number: poles, constants and the series of closed-form moments. -/
noncomputable def Bclosed (n m : ℕ) : ℝ :=
  poleR (Real.log 2) n m + (-Real.eulerMascheroniConstant - Real.log π) * k0 (Real.log 2) n m
    - Ik (Real.log 2) n m (1 / 2)
    + ∑' j : ℕ, (k0 (Real.log 2) n m / ((j : ℝ) + 1) - Ik (Real.log 2) n m (2 * j + 5 / 2))

theorem Bent_log2_closed (n m : ℕ) : Bent (Real.log 2) n m = (Bclosed n m : ℂ) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [ArchSeries.Bent_log2_series, pole_eq hL]
  have hk : kb (Real.log 2) n m 0 = (k0 (Real.log 2) n m : ℂ) := by simp [kb, conv_zero_eq hL]
  have h12 := integral_kb_exp hL n m (b := 1 / 2) (by norm_num)
  have hj : ∀ j : ℕ, ∫ v : ℝ, kb (Real.log 2) n m v * (Real.exp (-((2 * j + 5 / 2) * |v|)) : ℂ) =
      (Ik (Real.log 2) n m (2 * j + 5 / 2) : ℂ) := fun j => integral_kb_exp hL n m (by positivity)
  rw [hk, h12]
  simp_rw [hj]
  have e : ∀ j : ℕ, (2 * π * (k0 (Real.log 2) n m : ℂ) / ((j : ℂ) + 1) - 2 * π * (Ik (Real.log 2) n m (2 * j + 5 / 2) : ℂ))
      = (2 * π : ℂ) * ((k0 (Real.log 2) n m / ((j : ℝ) + 1) - Ik (Real.log 2) n m (2 * j + 5 / 2) : ℝ) : ℂ) := by
    intro j; push_cast; ring
  simp_rw [e]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  unfold Bclosed
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

end ConnesCvS.EntryClosed
