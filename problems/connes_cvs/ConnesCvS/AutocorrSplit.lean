import ConnesCvS.SineForm
import ConnesCvS.TrigSums

/-!
# Lean rung K-L3: `F = -k' = s²(P + Q)` for the window autocorrelation (K2de Steps 1-2)

`problems/connes_approximants/AUTOCORR_K2DE.md` section 1, Steps 1-2, for the same `k` the chain uses
(`SineForm`/`UnimodalSine`): `k = autocorr (cut L h)` with `h = cosPoly L N a`.

Generic part (any `L > 0`, `N`, `a`; no hypotheses):
* `G` — the window seen from its end, `G(z) = h(L/2 - z) = Σ (-1)^n a_n cos(c_n z)` (`cosPoly_half_sub`);
  also `h(L/2 + v) = G(v)` and `G` is even.
* `autocorr_split` — on `[0, L]`, `k(u) = ∫_{-L/2}^{L/2} h(s) h(s+u) ds - R(u)`, `R(u) = ∫_0^u G(z) G(u-z) dz`;
  `integral_period_corr` — the full-period part is `fullCorr u = Σ wt_n a_n² cos(c_n u)` (`= L A(u)`).
* `autocorr_reflect` — `k(L - v) = R(v)` on `[0, L]` (only the two window ends overlap).
* `hasDerivAt_R` — `R'(u) = G(u) G(0) + ∫_0^u G(z) G'(u - z) dz` (`G' = -sinPoly`), via `hasDerivAt_conv_cos`.
* `hasDerivAt_autocorr`, `hasDerivAt_autocorr_reflect` — on `(0, L)`:
  `k' = fullCorr' - R'` and `k'(u) = -R'(L - u)`.

Specialisation (K2b's `ξ_j = -s w_j / j`, `ξ_0 = s(1 + β)`, written in the `cosPoly` coefficients
`a_0 = ξ_0/2`, `a_j = (-1)^j ξ_j`, hypotheses `EndCoeffs`):
* `G_eq_psi` — `G(z) = s (1/2 + ψ(2π z/L))` (Step 1).
* **`hasDerivAt_autocorr_PQ`** — `k'(u) = -s² (P(θ) + Q(θ))`, `θ = 2π u / L`, for `u ∈ (0, L)`;
  **`hasDerivAt_autocorr_Q`** — `k'(u) = -s² Q(2π (L - u) / L)` (Step 2), with
  `P(θ) = π Σ (w_j²/j) sin jθ` (the sum of `TrigSums.P_nonneg`) and
  `Q(θ) = 1/4 + ψ(θ) + ∫_0^θ ψ(τ) ψ'(θ - τ) dτ`, `ψ' = Σ w_j sin jθ` (`TrigSums.hasDerivAt_psi`).

No `sorry`, no new axiom. Index bridge to K-L1's `ℤ`-indexed `ξ` is left to K-L5 (`EndCoeffs` is stated in `ℕ`).
-/

open Real intervalIntegral MeasureTheory Set Finset

namespace ConnesCvS.AutocorrSplit

open SineForm Autocorr TrigSums

/-! ## The window seen from its end -/

/-- The end coefficients `(-1)^n a_n`. -/
noncomputable def endCoef (a : ℕ → ℝ) (n : ℕ) : ℝ := (-1) ^ n * a n

/-- `G(z) = h(L/2 - z)` as a cosine polynomial. -/
noncomputable def G (L : ℝ) (N : ℕ) (a : ℕ → ℝ) : ℝ → ℝ := cosPoly L N (endCoef a)

lemma cos_cc_half_add {L : ℝ} (hL : 0 < L) (n : ℕ) (v : ℝ) :
    cos (cc L n * (L / 2 + v)) = (-1) ^ n * cos (cc L n * v) := by
  rw [mul_add, cc_mul_half' L hL.ne' n, add_comm, cos_add_nat_mul_pi]

lemma cosPoly_half_add {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) (v : ℝ) :
    cosPoly L N a (L / 2 + v) = G L N a v := by
  unfold G cosPoly endCoef
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cos_cc_half_add hL]; ring

lemma G_neg (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (z : ℝ) : G L N a (-z) = G L N a z := by
  unfold G cosPoly
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_neg, cos_neg]

lemma cosPoly_neg (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (y : ℝ) : cosPoly L N a (-y) = cosPoly L N a y := by
  unfold cosPoly
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_neg, cos_neg]

lemma cosPoly_half_sub {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    cosPoly L N a (L / 2 - z) = G L N a z := by
  rw [sub_eq_add_neg, cosPoly_half_add hL, G_neg]

lemma continuous_G (L : ℝ) (N : ℕ) (a : ℕ → ℝ) : Continuous (G L N a) := continuous_cosPoly L N _

/-- The wrapped-around part `R(u) = ∫_0^u G(z) G(u - z) dz`. -/
noncomputable def R (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..u, G L N a z * G L N a (u - z)

/-! ## The split `k = (full period) - R` and the reflection `k(L - v) = R(v)` -/

theorem autocorr_split {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) {u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ L) :
    autocorr (cut L (cosPoly L N a)) u =
      (∫ s in (-(L / 2))..(L / 2), cosPoly L N a s * cosPoly L N a (s + u)) - R L N a u := by
  set h := cosPoly L N a
  have hc : Continuous h := continuous_cosPoly L N a
  rw [autocorr_cut_eq hu0, max_eq_right (by linarith)]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (f := fun s => h s * h (s + u)) (a := -(L / 2)) (b := L / 2 - u) (c := L / 2)
    ((hc.mul (hc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _)
    ((hc.mul (hc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _)
  have hR : ∫ s in (L / 2 - u)..(L / 2), h s * h (s + u) = R L N a u := by
    unfold R
    have := intervalIntegral.integral_comp_sub_left (fun s => h s * h (s + u)) (a := 0) (b := u) (L / 2)
    simp only [sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [h]
    rw [cosPoly_half_sub hL, show L / 2 - z + u = L / 2 + (u - z) by ring, cosPoly_half_add hL]
  rw [← hadj, hR]; ring

theorem autocorr_reflect {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hvL : v ≤ L) :
    autocorr (cut L (cosPoly L N a)) (L - v) = R L N a v := by
  set h := cosPoly L N a
  rw [autocorr_cut_eq (by linarith), max_eq_right (by linarith)]
  unfold R
  have := intervalIntegral.integral_comp_sub_right (fun s => h s * h (s + (L - v))) (a := 0) (b := v) (L / 2)
  rw [zero_sub] at this
  rw [show L / 2 - (L - v) = v - L / 2 by ring, ← this]
  refine intervalIntegral.integral_congr fun z _ => ?_
  simp only [h]
  rw [show z - L / 2 = -(L / 2 - z) by ring, cosPoly_neg, cosPoly_half_sub hL,
    show -(L / 2 - z) + (L - v) = L / 2 + (z - v) by ring, cosPoly_half_add hL,
    show z - v = -(v - z) by ring, G_neg]

/-! ## The full-period part -/

/-- `L A(u) = Σ wt_n a_n² cos(c_n u)`. -/
noncomputable def fullCorr (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ n ∈ range (N + 1), wt L n * a n ^ 2 * cos (cc L n * u)

lemma integral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (A : ℝ) : ∫ x in (-A)..A, f x = 0 := by
  have h1 := intervalIntegral.integral_comp_neg (a := -A) (b := A) f
  rw [neg_neg] at h1
  simp_rw [hf, intervalIntegral.integral_neg] at h1
  linarith

theorem integral_period_corr {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    ∫ s in (-(L / 2))..(L / 2), cosPoly L N a s * cosPoly L N a (s + u) = fullCorr L N a u := by
  have hsplit : ∀ s, cosPoly L N a (s + u) =
      cosPoly L N (fun m => a m * cos (cc L m * u)) s - ∑ m ∈ range (N + 1), a m * sin (cc L m * u) * sin (cc L m * s) := by
    intro s; unfold cosPoly
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_add, cos_add]; ring
  simp_rw [hsplit, mul_sub]
  have hf : IntervalIntegrable (fun s => cosPoly L N a s * cosPoly L N (fun m => a m * cos (cc L m * u)) s)
      volume (-(L / 2)) (L / 2) := by
    apply Continuous.intervalIntegrable; unfold cosPoly; fun_prop
  have hg : IntervalIntegrable
      (fun s => cosPoly L N a s * ∑ m ∈ range (N + 1), a m * sin (cc L m * u) * sin (cc L m * s))
      volume (-(L / 2)) (L / 2) := by
    apply Continuous.intervalIntegrable; unfold cosPoly; fun_prop
  rw [intervalIntegral.integral_sub hf hg, integral_cosPoly_mul hL]
  have hodd : ∫ s in (-(L / 2))..(L / 2),
      cosPoly L N a s * ∑ m ∈ range (N + 1), a m * sin (cc L m * u) * sin (cc L m * s) = 0 := by
    apply integral_odd_eq_zero
    intro x
    rw [cosPoly_neg, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_neg, sin_neg]; ring
  rw [hodd, sub_zero]
  unfold fullCorr
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

lemma hasDerivAt_fullCorr (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (fullCorr L N a) (-∑ n ∈ range (N + 1), wt L n * a n ^ 2 * cc L n * sin (cc L n * u)) u := by
  unfold fullCorr
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro n _
  have h := (((hasDerivAt_id' u).const_mul (cc L n)).cos).const_mul (wt L n * a n ^ 2)
  convert h using 1
  ring

/-! ## `R'` -/

/-- `d/du ∫_0^u f(z) cos(c(u - z)) dz = f(u) - c ∫_0^u f(z) sin(c(u - z)) dz`. -/
theorem hasDerivAt_conv_cos {f : ℝ → ℝ} (hf : Continuous f) (c u : ℝ) :
    HasDerivAt (fun u => ∫ z in (0 : ℝ)..u, f z * cos (c * (u - z)))
      (f u + ∫ z in (0 : ℝ)..u, f z * (-(c * sin (c * (u - z))))) u := by
  set Ic : ℝ → ℝ := fun u => ∫ z in (0 : ℝ)..u, f z * cos (c * z)
  set Is : ℝ → ℝ := fun u => ∫ z in (0 : ℝ)..u, f z * sin (c * z)
  have hcc : Continuous fun z => f z * cos (c * z) := by fun_prop
  have hcs : Continuous fun z => f z * sin (c * z) := by fun_prop
  have e1 : (fun u => ∫ z in (0 : ℝ)..u, f z * cos (c * (u - z))) =
      fun u => cos (c * u) * Ic u + sin (c * u) * Is u := by
    funext v
    have : ∀ z, f z * cos (c * (v - z)) = cos (c * v) * (f z * cos (c * z)) + sin (c * v) * (f z * sin (c * z)) := by
      intro z; rw [mul_sub, cos_sub]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_add ((hcc.intervalIntegrable _ _).const_mul _)
      ((hcs.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have e2 : ∫ z in (0 : ℝ)..u, f z * (-(c * sin (c * (u - z)))) =
      c * cos (c * u) * Is u - c * sin (c * u) * Ic u := by
    have : ∀ z, f z * (-(c * sin (c * (u - z)))) =
        c * cos (c * u) * (f z * sin (c * z)) - c * sin (c * u) * (f z * cos (c * z)) := by
      intro z; rw [mul_sub, sin_sub]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_sub ((hcs.intervalIntegrable _ _).const_mul _)
      ((hcc.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [e1, e2]
  have dIc : HasDerivAt Ic (f u * cos (c * u)) u := (hcc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have dIs : HasDerivAt Is (f u * sin (c * u)) u := (hcs.integral_hasStrictDerivAt 0 u).hasDerivAt
  have dc : HasDerivAt (fun u => cos (c * u)) (-sin (c * u) * c) u := by
    have := ((hasDerivAt_id u).const_mul c).cos
    simpa [id] using this
  have ds : HasDerivAt (fun u => sin (c * u)) (cos (c * u) * c) u := by
    have := ((hasDerivAt_id u).const_mul c).sin
    simpa [id] using this
  convert (dc.mul dIc).add (ds.mul dIs) using 1
  linear_combination (-(f u)) * (sin_sq_add_cos_sq (c * u))

/-- `R'(u)` in the form of K2de Step 2. -/
noncomputable def Rd (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  G L N a u * G L N a 0 + ∫ z in (0 : ℝ)..u, G L N a z * (-sinPoly L N (endCoef a) (u - z))

theorem hasDerivAt_R (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (u : ℝ) : HasDerivAt (R L N a) (Rd L N a u) u := by
  set b := endCoef a
  have hG := continuous_G L N a
  have e1 : R L N a = fun u => ∑ m ∈ range (N + 1),
      b m * ∫ z in (0 : ℝ)..u, G L N a z * cos (cc L m * (u - z)) := by
    funext v
    unfold R
    conv_lhs => enter [1, z]; rw [show G L N a (v - z) = cosPoly L N b (v - z) from rfl]
    unfold cosPoly
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun m _ => by apply Continuous.intervalIntegrable; fun_prop)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    ring
  have e2 : Rd L N a u = ∑ m ∈ range (N + 1),
      b m * (G L N a u + ∫ z in (0 : ℝ)..u, G L N a z * (-(cc L m * sin (cc L m * (u - z))))) := by
    unfold Rd
    have hG0 : G L N a 0 = ∑ m ∈ range (N + 1), b m := by
      unfold G cosPoly; simp only [mul_zero, cos_zero, mul_one]; rfl
    rw [hG0, Finset.mul_sum]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => by ring
    · unfold sinPoly
      simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum (fun m _ => by apply Continuous.intervalIntegrable; fun_prop)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      ring
  rw [e1, e2]
  apply HasDerivAt.fun_sum
  intro m _
  exact (hasDerivAt_conv_cos hG (cc L m) u).const_mul (b m)

/-! ## `k'` on `(0, L)` -/

theorem hasDerivAt_autocorr {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : u ∈ Ioo 0 L) :
    HasDerivAt (autocorr (cut L (cosPoly L N a)))
      (-∑ n ∈ range (N + 1), wt L n * a n ^ 2 * cc L n * sin (cc L n * u) - Rd L N a u) u := by
  have hev : (fun v => fullCorr L N a v - R L N a v) =ᶠ[nhds u] autocorr (cut L (cosPoly L N a)) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    rw [autocorr_split hL N a hv.1.le hv.2.le, integral_period_corr hL]
  exact ((hasDerivAt_fullCorr L N a u).sub (hasDerivAt_R L N a u)).congr_of_eventuallyEq hev.symm

theorem hasDerivAt_autocorr_reflect {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : u ∈ Ioo 0 L) :
    HasDerivAt (autocorr (cut L (cosPoly L N a))) (-Rd L N a (L - u)) u := by
  have hev : (fun v => R L N a (L - v)) =ᶠ[nhds u] autocorr (cut L (cosPoly L N a)) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    rw [← autocorr_reflect hL N a (v := L - v) (by linarith [hv.2]) (by linarith [hv.1]), sub_sub_cancel]
  have h := (hasDerivAt_R L N a (L - u)).comp u ((hasDerivAt_id' u).const_sub L)
  have h' : HasDerivAt (fun v => R L N a (L - v)) (-Rd L N a (L - u)) u := by
    convert h using 1
    · rfl
    · ring
  exact h'.congr_of_eventuallyEq hev.symm

/-! ## Specialisation: `ξ_j = -s w_j / j`, `ξ_0 = s (1 + β)` -/

/-- `ψ'(θ) = Σ w_j sin(j θ)`. -/
noncomputable def psiD (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 N, w j * sin (j * θ)

/-- `P(θ) = π Σ (w_j² / j) sin(j θ)`. -/
noncomputable def Pf (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ := π * ∑ j ∈ Finset.Icc 1 N, w j ^ 2 / j * sin (j * θ)

/-- `Q(θ) = 1/4 + ψ(θ) + ∫_0^θ ψ(τ) ψ'(θ - τ) dτ`. -/
noncomputable def Qf (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  1 / 4 + psi w N θ + ∫ τ in (0 : ℝ)..θ, psi w N τ * psiD w N (θ - τ)

/-- K2b's coefficients in the `cosPoly` basis: `a_0 = ξ_0/2 = s (1/2 + Σ w_j/j)`, `a_j = (-1)^j ξ_j`,
`ξ_j = -s w_j / j`. -/
structure EndCoeffs (N : ℕ) (a w : ℕ → ℝ) (s : ℝ) : Prop where
  zero : a 0 = s * (1 / 2 + ∑ j ∈ Finset.Icc 1 N, w j / j)
  pos : ∀ j ∈ Finset.Icc 1 N, a j = (-1) ^ j * (-(s * w j / j))

lemma sum_range_succ_Icc (f : ℕ → ℝ) (N : ℕ) : ∑ n ∈ range (N + 1), f n = f 0 + ∑ j ∈ Finset.Icc 1 N, f j := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, sum_Icc_succ]; ring

lemma endCoef_pos {N : ℕ} {a w : ℕ → ℝ} {s : ℝ} (hE : EndCoeffs N a w s) {j : ℕ} (hj : j ∈ Finset.Icc 1 N) :
    endCoef a j = -(s * w j / j) := by
  unfold endCoef
  rw [hE.pos j hj, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

lemma cc_mul_eq (L : ℝ) (n : ℕ) (z : ℝ) : cc L n * z = n * (2 * π * z / L) := by
  unfold cc; ring

/-- **Step 1.** `G(z) = s (1/2 + ψ(2π z / L))`. -/
theorem G_eq_psi {L : ℝ} {N : ℕ} {a w : ℕ → ℝ} {s : ℝ} (hE : EndCoeffs N a w s) (z : ℝ) :
    G L N a z = s * (1 / 2 + psi w N (2 * π * z / L)) := by
  unfold G cosPoly psi
  rw [sum_range_succ_Icc]
  have h0 : endCoef a 0 = s * (1 / 2 + ∑ j ∈ Finset.Icc 1 N, w j / j) := by unfold endCoef; rw [hE.zero]; ring
  have hj : ∀ j ∈ Finset.Icc 1 N, endCoef a j * cos (cc L j * z) = -(s * w j / j) * cos (j * (2 * π * z / L)) :=
    fun j hj => by rw [endCoef_pos hE hj, cc_mul_eq]
  rw [Finset.sum_congr rfl hj, h0, show cc L 0 * z = 0 by simp [cc], cos_zero, mul_one]
  have e : ∑ j ∈ Finset.Icc 1 N, w j / j * (1 - cos (j * (2 * π * z / L))) =
      ∑ j ∈ Finset.Icc 1 N, w j / j - ∑ j ∈ Finset.Icc 1 N, w j / j * cos (j * (2 * π * z / L)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j ∈ Finset.Icc 1 N, -(s * w j / j) * cos (j * (2 * π * z / L)) =
      -(s * ∑ j ∈ Finset.Icc 1 N, w j / j * cos (j * (2 * π * z / L))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, e2]; ring

/-- `-G'(y) = sinPoly(y) = -(2π s / L) ψ'(2π y / L)`. -/
theorem sinPoly_eq_psiD {L : ℝ} (hL : 0 < L) {N : ℕ} {a w : ℕ → ℝ} {s : ℝ} (hE : EndCoeffs N a w s) (y : ℝ) :
    sinPoly L N (endCoef a) y = -(2 * π * s / L) * psiD w N (2 * π * y / L) := by
  unfold sinPoly psiD
  rw [sum_range_succ_Icc]
  simp only [show cc L 0 = 0 by simp [cc], mul_zero, zero_mul, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [endCoef_pos hE hj]
  have hj0 : (j : ℝ) ≠ 0 := by
    have : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact_mod_cast (show j ≠ 0 by omega)
  unfold cc
  rw [show 2 * π * (j : ℝ) / L * y = j * (2 * π * y / L) by ring]
  field_simp

theorem continuous_psi (w : ℕ → ℝ) (N : ℕ) : Continuous (psi w N) := by unfold psi; fun_prop

theorem continuous_psiD (w : ℕ → ℝ) (N : ℕ) : Continuous (psiD w N) := by unfold psiD; fun_prop

/-- `R'(u) = s² Q(2π u / L)`. -/
theorem Rd_eq_Q {L : ℝ} (hL : 0 < L) {N : ℕ} {a w : ℕ → ℝ} {s : ℝ} (hE : EndCoeffs N a w s) (u : ℝ) :
    Rd L N a u = s ^ 2 * Qf w N (2 * π * u / L) := by
  set κ : ℝ := 2 * π / L with hκ
  have hκ0 : κ ≠ 0 := by rw [hκ]; positivity
  set θ := 2 * π * u / L
  have hθ : θ = κ * u := by simp only [θ, κ]; ring
  unfold Rd
  rw [G_eq_psi hE, G_eq_psi hE, show 2 * π * (0 : ℝ) / L = 0 by ring, psi_zero]
  have hint : ∀ z, s * (1 / 2 + psi w N (2 * π * z / L)) * -sinPoly L N (endCoef a) (u - z) =
      (fun τ => s * (1 / 2 + psi w N τ) * ((2 * π * s / L) * psiD w N (θ - τ))) (κ * z) := by
    intro z
    rw [sinPoly_eq_psiD hL hE]
    simp only [κ, θ]
    rw [show 2 * π / L * z = 2 * π * z / L by ring, show 2 * π * u / L - 2 * π * z / L = 2 * π * (u - z) / L by ring]
    ring
  simp_rw [G_eq_psi hE, hint]
  have hcv := intervalIntegral.integral_comp_mul_left (a := 0) (b := u)
    (fun τ => s * (1 / 2 + psi w N τ) * ((2 * π * s / L) * psiD w N (θ - τ))) hκ0
  rw [hcv, mul_zero, ← hθ, smul_eq_mul]
  have hsplit : ∫ τ in (0 : ℝ)..θ, s * (1 / 2 + psi w N τ) * ((2 * π * s / L) * psiD w N (θ - τ)) =
      (2 * π * s / L) * s * ((1 / 2) * ∫ τ in (0 : ℝ)..θ, psiD w N (θ - τ)) +
      (2 * π * s / L) * s * ∫ τ in (0 : ℝ)..θ, psi w N τ * psiD w N (θ - τ) := by
    have hc1 : Continuous fun τ => psiD w N (θ - τ) := (continuous_psiD w N).comp (continuous_const.sub continuous_id)
    have hc2 : Continuous fun τ => psi w N τ * psiD w N (θ - τ) := (continuous_psi w N).mul hc1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((hc1.intervalIntegrable _ _).const_mul _ |>.const_mul _) ((hc2.intervalIntegrable _ _).const_mul _)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    ring
  have hpsiD : ∫ τ in (0 : ℝ)..θ, psiD w N (θ - τ) = psi w N θ := by
    rw [intervalIntegral.integral_comp_sub_left (fun τ => psiD w N τ), sub_self, sub_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := psi w N) (f' := psiD w N)
        (fun x _ => (hasDerivAt_psi w N x : HasDerivAt (psi w N) (psiD w N x) x))
        ((continuous_psiD w N).intervalIntegrable _ _), psi_zero, sub_zero]
  rw [hsplit, hpsiD]
  unfold Qf
  simp only [κ]
  field_simp
  ring

/-- `-fullCorr'(u) = s² P(2π u / L)`. -/
theorem fullD_eq_P {L : ℝ} (hL : 0 < L) {N : ℕ} {a w : ℕ → ℝ} {s : ℝ} (hE : EndCoeffs N a w s) (u : ℝ) :
    ∑ n ∈ range (N + 1), wt L n * a n ^ 2 * cc L n * sin (cc L n * u) = s ^ 2 * Pf w N (2 * π * u / L) := by
  rw [sum_range_succ_Icc]
  simp only [cc, Nat.cast_zero, mul_zero, zero_div, zero_mul, sin_zero, zero_add]
  unfold Pf
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hwt : wt L j = L / 2 := by unfold wt; simp [show j ≠ 0 by omega]
  have ha2 : a j ^ 2 = (s * w j / j) ^ 2 := by
    rw [hE.pos j hj, mul_pow, neg_sq, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  rw [hwt, ha2, show 2 * π * (j : ℝ) / L * u = j * (2 * π * u / L) by ring]
  field_simp

/-- **K2de Step 2, `[0, L/2]` form.** For `u ∈ (0, L)`, `k'(u) = -s² (P(θ) + Q(θ))`, `θ = 2π u / L`. -/
theorem hasDerivAt_autocorr_PQ {L : ℝ} (hL : 0 < L) {N : ℕ} {a w : ℕ → ℝ} {s : ℝ} (hE : EndCoeffs N a w s)
    {u : ℝ} (hu : u ∈ Ioo 0 L) :
    HasDerivAt (autocorr (cut L (cosPoly L N a)))
      (-(s ^ 2 * (Pf w N (2 * π * u / L) + Qf w N (2 * π * u / L)))) u := by
  have h := hasDerivAt_autocorr hL N a hu
  rw [fullD_eq_P hL hE, Rd_eq_Q hL hE] at h
  convert h using 1; ring

/-- **K2de Step 2, `[L/2, L]` form.** For `u ∈ (0, L)`, `k'(u) = -s² Q(2π (L - u) / L)`. -/
theorem hasDerivAt_autocorr_Q {L : ℝ} (hL : 0 < L) {N : ℕ} {a w : ℕ → ℝ} {s : ℝ} (hE : EndCoeffs N a w s)
    {u : ℝ} (hu : u ∈ Ioo 0 L) :
    HasDerivAt (autocorr (cut L (cosPoly L N a))) (-(s ^ 2 * Qf w N (2 * π * (L - u) / L))) u := by
  have h := hasDerivAt_autocorr_reflect hL N a hu
  rwa [Rd_eq_Q hL hE] at h

/-- The hypotheses are satisfiable for every `N`, `w`, `s` (take `a` from the formulas). -/
theorem endCoeffs_satisfiable (N : ℕ) (w : ℕ → ℝ) (s : ℝ) :
    EndCoeffs N (fun n => if n = 0 then s * (1 / 2 + ∑ j ∈ Finset.Icc 1 N, w j / j) else (-1) ^ n * (-(s * w n / n))) w s :=
  ⟨by simp, fun j hj => by
    have : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    simp [this]⟩

end ConnesCvS.AutocorrSplit
