import ConnesCvS.AutocorrSplit

/-!
# Lean rung K-L4: Lemma Φ of K2g

`problems/connes_approximants/AUTOCORR_K2G.md` section 1, Lemma Φ: with `σ_N = ψ` at `w ≡ 1`,
`σ_N(x) = Σ_{k ≤ N} (1 - cos k x)/k`, `σ_N' = S~_N = Σ_{k ≤ N} sin k x`,

  `Φ_N(θ) = ∫_0^θ σ_N(τ) σ_N'(θ - τ) dτ ≥ 0`   on `[0, π]`, for every `N`.

`Φ_N` is written with the same `psi`/`psiD` as `AutocorrSplit.Qf`, so K-L5 can feed it into Step 5'.

The proof is K2g's (a)-(e), with the numerical constants replaced by elementary ones that Lean proves from
`3.14 < π < 3.15` and `log 2 < 0.6931471808` (no Arb, no `Cin`):
* (a) `sinSum_nonneg_arch`: `σ' ≥ 0` on `[0, 2π/(N+1)]`.
* (b) `g_le_sinSum`: `σ'(x) ≥ g(x) = -tan(x/4)/2` on `[0, π]`, with `g = Gf'`, `Gf(x) = 2 log cos(x/4) ≥ -log 2`.
* (c) `sigma_ge_half`: `σ ≥ 1/2` on `[π/(2N), π]` for `N ≥ 2` (K2g's `s0 ≈ 0.3698`; here via
  `1 - cos u ≥ u²/2 - u⁴/24` instead of the Riemann sum for `Cin`).
* (d) `integral_sin_ge`: `∫_0^θ σ(θ-τ) sin(Nτ) dτ ≥ 2 Gf(θ)/N ≥ -2 log 2 / N`.
* (e) `A(τ) = σ'(τ) - sin(Nτ)/2 = (1/2) cot(τ/2)(1 - cos Nτ) ≥ N²τ/2 - N⁴τ³/24 - τ/4` on `(0, π]`
  (`A_ge_poly`), integrated over `[0, 5π/(6N)]`.
* **`phi_nonneg`**: `0 ≤ Φ N θ` for `0 ≤ θ ≤ π`, every `N`. No hypothesis.
-/

open Real intervalIntegral MeasureTheory Set Finset

namespace ConnesCvS.LemmaPhi

open TrigSums AutocorrSplit

/-! ## Generic monotonicity helpers -/

theorem le_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hle : ∀ x ∈ Ioo a b, 0 ≤ F' x) : F a ≤ F b := by
  have hmono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    · exact fun x hx => (hF x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact (hF x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact hle x hx
  exact hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

/-- `F b - F a ≤ ∫_a^b f` when `F' ≤ f` on `(a, b)` and `f` is continuous. -/
theorem sub_le_integral {f F F' : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hle : ∀ x ∈ Ioo a b, F' x ≤ f x) :
    F b - F a ≤ ∫ x in a..b, f x := by
  have h := le_of_hasDerivAt_nonneg (F := fun t => (∫ x in a..t, f x) - F t) (F' := fun t => f t - F' t) hab
    (fun x hx => ((hf.integral_hasStrictDerivAt a x).hasDerivAt).sub (hF x hx))
    (fun x hx => sub_nonneg.2 (hle x hx))
  simp only [integral_same, zero_sub] at h
  linarith

/-! ## σ = ψ at `w ≡ 1` -/

/-- `σ_N(x) = Σ_{k ≤ N} (1 - cos k x)/k`. -/
noncomputable def sigma (N : ℕ) (x : ℝ) : ℝ := psi (fun _ => 1) N x

/-- `Φ_N(θ) = ∫_0^θ σ_N(τ) σ_N'(θ - τ) dτ`, in the `psi`/`psiD` form of `AutocorrSplit.Qf`. -/
noncomputable def Phi (N : ℕ) (θ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..θ, psi (fun _ => 1) N τ * psiD (fun _ => 1) N (θ - τ)

lemma psiD_one (N : ℕ) (x : ℝ) : psiD (fun _ => 1) N x = sinSum N x := by simp [psiD, sinSum]

lemma hasDerivAt_sigma (N : ℕ) (x : ℝ) : HasDerivAt (sigma N) (sinSum N x) x := by
  have := hasDerivAt_psi (fun _ => 1) N x
  simp only [one_mul] at this
  exact this

lemma continuous_sigma (N : ℕ) : Continuous (sigma N) := continuous_psi _ N

lemma continuous_sinSum (N : ℕ) : Continuous (sinSum N) := by unfold sinSum; fun_prop

lemma sigma_nonneg (N : ℕ) (x : ℝ) : 0 ≤ sigma N x := psi_nonneg _ N (fun _ _ => one_pos) x

lemma sigma_zero (N : ℕ) : sigma N 0 = 0 := psi_zero _ N

lemma sinSum_zero (N : ℕ) : sinSum N 0 = 0 := by simp [sinSum]

/-! ## (a) σ' ≥ 0 on the first arch -/

theorem sinSum_nonneg_arch (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 2 * π / (N + 1)) : 0 ≤ sinSum N x := by
  rcases h0.eq_or_lt with h | h
  · subst h; rw [sinSum_zero]
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hx' : (N + 1) * x ≤ 2 * π := by rwa [le_div_iff₀ hN1, mul_comm] at hx
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [sinSum]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith [pi_pos])
  have hc := sinSum_closed N x
  have hcos : cos (N * x + x / 2) ≤ cos (x / 2) := by
    by_cases hy : N * x + x / 2 ≤ π
    · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) hy (by nlinarith)
    · push Not at hy
      rw [← cos_two_pi_sub (N * x + x / 2)]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by nlinarith)
  by_contra hneg
  push Not at hneg
  have : 2 * sin (x / 2) * sinSum N x < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
  linarith

/-! ## (b) σ' ≥ g = Gf' on `[0, π]` -/

/-- `g(x) = -sin(x/4) / (2 cos(x/4)) = -tan(x/4)/2`. -/
noncomputable def g (x : ℝ) : ℝ := -(sin (x / 4) / (2 * cos (x / 4)))

/-- `Gf(x) = 2 log cos(x/4)`, an antiderivative of `g` on `(-2π, 2π)`. -/
noncomputable def Gf (x : ℝ) : ℝ := 2 * log (cos (x / 4))

lemma cos_quarter_pos {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) : 0 < cos (x / 4) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma g_nonpos {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) : g x ≤ 0 := by
  have hc := cos_quarter_pos h0 hπ
  have hs : 0 ≤ sin (x / 4) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  unfold g; rw [neg_nonpos]; positivity

theorem g_le_sinSum (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) : g x ≤ sinSum N x := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp [g, sinSum]
  have hc4 := cos_quarter_pos h0 hπ
  have hs4 : 0 < sin (x / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcl := sinSum_closed N x
  have h2 : sin (x / 2) = 2 * sin (x / 4) * cos (x / 4) := by
    rw [← sin_two_mul]; ring_nf
  have h2c : cos (x / 2) = 1 - 2 * sin (x / 4) ^ 2 := by
    rw [show x / 2 = 2 * (x / 4) by ring, cos_two_mul, cos_sq']; ring
  have hle1 := cos_le_one (N * x + x / 2)
  -- 4 s c S ≥ -2 s²
  have key : -(2 * sin (x / 4) ^ 2) ≤ 4 * sin (x / 4) * cos (x / 4) * sinSum N x := by
    rw [h2, h2c] at hcl; nlinarith
  have key2 : -(sin (x / 4)) ≤ 2 * cos (x / 4) * sinSum N x := by
    by_contra hk; push Not at hk
    have : 2 * sin (x / 4) * (2 * cos (x / 4) * sinSum N x) < 2 * sin (x / 4) * (-(sin (x / 4))) :=
      mul_lt_mul_of_pos_left hk (by linarith)
    nlinarith
  unfold g
  rw [neg_le, neg_le, ← neg_div]
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem hasDerivAt_Gf {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) : HasDerivAt Gf (g x) x := by
  have hc := cos_quarter_pos h0 hπ
  have h := (((hasDerivAt_id x).div_const 4).cos.log hc.ne').const_mul 2
  simp only [id] at h
  unfold Gf g
  convert h using 1
  field_simp
  ring

lemma Gf_le_zero {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) : Gf x ≤ 0 := by
  unfold Gf
  have := log_nonpos (cos_quarter_pos h0 hπ).le (cos_le_one _)
  linarith

lemma Gf_zero : Gf 0 = 0 := by simp [Gf]

lemma Gf_ge {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) : -log 2 ≤ Gf x := by
  have hc := cos_quarter_pos h0 hπ
  have hle : cos (π / 4) ≤ cos (x / 4) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  rw [cos_pi_div_four] at hle
  have hsq : (1 : ℝ) / 2 ≤ cos (x / 4) ^ 2 := by
    have h2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    have : 0 ≤ √2 / 2 := by positivity
    nlinarith
  have hl := log_le_log (by norm_num) hsq
  rw [log_pow, one_div, log_inv] at hl
  unfold Gf; push_cast at hl; linarith

/-! ## σ monotone on the first arch; `σ - Gf` monotone on `[0, π]` -/

theorem sigma_mono_arch (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * π / (N + 1)) :
    sigma N a ≤ sigma N b :=
  le_of_hasDerivAt_nonneg hab (fun x _ => hasDerivAt_sigma N x)
    (fun x hx => sinSum_nonneg_arch N (by linarith [hx.1]) (by linarith [hx.2]))

theorem sigma_sub_log2 (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    sigma N a - log 2 ≤ sigma N b := by
  have h := le_of_hasDerivAt_nonneg (F := fun x => sigma N x - Gf x) (F' := fun x => sinSum N x - g x) hab
    (fun x hx => (hasDerivAt_sigma N x).sub (hasDerivAt_Gf (by linarith [hx.1]) (by linarith [hx.2])))
    (fun x hx => sub_nonneg.2 (g_le_sinSum N (by linarith [hx.1]) (by linarith [hx.2])))
  have h1 := Gf_le_zero ha (by linarith)
  have h2 := Gf_ge (by linarith) hb
  linarith

/-! ## (c) σ ≥ 1/2 on `[π/(2N), π]` for `N ≥ 2` -/

/-- `cos u ≤ 1 - u²/2 + u⁴/24` for `u ≥ 0`. -/
theorem cos_le_quartic {u : ℝ} (hu : 0 ≤ u) : cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h := le_of_hasDerivAt_nonneg (F := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (F' := fun t => -t + t ^ 3 / 6 + sin t) hu
    (fun t _ => by
      have h := (((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 t).div_const 24) |>.sub (hasDerivAt_cos t)
      convert h using 1
      norm_num
      ring)
    (fun t ht => by have := sin_ge_sub_cube ht.1.le; linarith)
  simp only [cos_zero] at h
  linarith

lemma sum_poly (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * x ^ 2 / 2 - (k : ℝ) ^ 3 * x ^ 4 / 24)
      = x ^ 2 * (N * (N + 1)) / 4 - x ^ 4 * (N * (N + 1)) ^ 2 / 96 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ, ih]; push_cast; ring

/-- `σ_N(x) ≥ x² N(N+1)/4 - x⁴ (N(N+1))²/96` for `x ≥ 0`. -/
theorem sigma_ge_poly (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * (N * (N + 1)) / 4 - x ^ 4 * (N * (N + 1)) ^ 2 / 96 ≤ sigma N x := by
  have hterm : ∀ k ∈ Finset.Icc 1 N, (k : ℝ) * x ^ 2 / 2 - (k : ℝ) ^ 3 * x ^ 4 / 24
      ≤ 1 / (k : ℝ) * (1 - cos (k * x)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hc := cos_le_quartic (u := k * x) (by positivity)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [sum_poly] at hsum
  exact hsum

/-- The value of `sigma_ge_poly` at `x = c/N`, in terms of `t = 1/N`. -/
lemma poly_at (N : ℕ) (hN : 1 ≤ N) (c : ℝ) :
    (c / N) ^ 2 * (N * (N + 1)) / 4 - (c / N) ^ 4 * (N * (N + 1)) ^ 2 / 96
      = c ^ 2 * (1 + 1 / N) / 4 - c ^ 4 * (1 + 1 / N) ^ 2 / 96 := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

theorem sigma_ge_half (N : ℕ) (hN : 2 ≤ N) {x : ℝ} (hx1 : π / (2 * N) ≤ x) (hx2 : x ≤ π) :
    1 / 2 ≤ sigma N x := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  set t : ℝ := 1 / N with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_div_iff₀ hNp (by norm_num)]; linarith
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have hlog := log_two_lt_d9
  have harch : π / (2 * N) ≤ 2 * π / (N + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : 3 / (N : ℝ) ≤ 2 * π / (N + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases hcase : x ≤ 2 * π / (N + 1)
  · have hm := sigma_mono_arch N (by positivity) hx1 hcase
    have hp := sigma_ge_poly N (x := π / (2 * N)) (by positivity)
    rw [show π / (2 * N) = (π / 2) / N by ring, poly_at N (by omega)] at hp
    rw [show π / (2 * N) = (π / 2) / N by ring] at hm
    rw [← ht] at hp
    -- (π/2)²(1+t)/4 - (π/2)⁴(1+t)²/96 ≥ 1/2 for t ∈ (0, 1/2]
    have hpi2 : 9.8596 ≤ π ^ 2 := by nlinarith
    have hpi2' : π ^ 2 ≤ 9.9225 := by nlinarith
    have hpi4 : π ^ 4 ≤ 98.46 := by nlinarith
    nlinarith
  · push Not at hcase
    have h1 := sigma_sub_log2 N (a := 2 * π / (N + 1)) (b := x) (by positivity) hcase.le hx2
    have h2 := sigma_mono_arch N (a := 3 / N) (b := 2 * π / (N + 1)) (by positivity) h3 le_rfl
    have hp := sigma_ge_poly N (x := 3 / N) (by positivity)
    rw [poly_at N (by omega), ← ht] at hp
    nlinarith

/-! ## (d) the `sin(Nτ)` half: integration by parts against `g` -/

lemma hasDerivAt_sub_left {f : ℝ → ℝ} {f' θ τ : ℝ} (h : HasDerivAt f f' (θ - τ)) :
    HasDerivAt (fun x => f (θ - x)) (-f') τ := by
  have := h.comp τ ((hasDerivAt_id' τ).const_sub θ)
  rw [mul_neg_one] at this
  exact this

/-- `S~ cos ≤ S~ - 2 g` on `[0, π]` (from `g ≤ S~`, `g ≤ 0`, `|cos| ≤ 1`). -/
lemma sinSum_mul_cos_le (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) (c : ℝ) (hc1 : c ≤ 1) (hc2 : -1 ≤ c) :
    sinSum N x * c ≤ sinSum N x - 2 * g x := by
  have h1 := g_le_sinSum N h0 hπ
  have h2 := g_nonpos h0 hπ
  nlinarith

/-- **(d)** `∫_0^θ σ(θ-τ) sin(Nτ) dτ ≥ 2 Gf(θ) / N` (and `Gf(θ) ≥ -log 2`). -/
theorem integral_sin_ge (N : ℕ) (hN : 1 ≤ N) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    2 * Gf θ / N ≤ ∫ τ in (0 : ℝ)..θ, sigma N (θ - τ) * sin (N * τ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcont : Continuous fun τ => sigma N (θ - τ) * sin (N * τ) := by
    have := continuous_sigma N; fun_prop
  have h := sub_le_integral hcont h0
    (F := fun τ => sigma N (θ - τ) * (-cos (N * τ) / N) - 1 / N * (-sigma N (θ - τ) + 2 * Gf (θ - τ)))
    (F' := fun τ => sinSum N (θ - τ) * cos (N * τ) / N + sigma N (θ - τ) * sin (N * τ)
      - 1 / N * (sinSum N (θ - τ) - 2 * g (θ - τ)))
    (fun τ hτ => by
      have hs := hasDerivAt_sub_left (hasDerivAt_sigma N (θ - τ))
      have hG := hasDerivAt_sub_left (hasDerivAt_Gf (x := θ - τ) (by linarith [hτ.2]) (by linarith [hτ.1]))
      have hc := (((hasDerivAt_cos (N * τ)).comp τ ((hasDerivAt_id' τ).const_mul (N : ℝ))).neg).div_const (N : ℝ)
      have := (hs.mul hc).sub ((hs.neg.add (hG.const_mul 2)).const_mul (1 / (N : ℝ)))
      convert this using 1
      · ext x; simp [Function.comp]
      · simp only [Function.comp, Pi.neg_apply]; field_simp; ring)
    (fun τ hτ => by
      have hx0 : 0 ≤ θ - τ := by linarith [hτ.2]
      have hxπ : θ - τ ≤ π := by linarith [hτ.1]
      have hk := sinSum_mul_cos_le N hx0 hxπ (cos (N * τ)) (cos_le_one _) (neg_one_le_cos _)
      have : sinSum N (θ - τ) * cos (N * τ) / N ≤ 1 / N * (sinSum N (θ - τ) - 2 * g (θ - τ)) := by
        rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left hk (by positivity)
      linarith)
  simp only [sub_self, sub_zero, mul_zero, cos_zero, sigma_zero, Gf_zero] at h
  convert h using 1
  field_simp
  ring

/-! ## (e) the `cot` half -/

/-- `A_N(τ) = σ_N'(τ) - sin(Nτ)/2`, `= (1/2) cot(τ/2) (1 - cos Nτ)` (`Afun_identity`). -/
noncomputable def Afun (N : ℕ) (τ : ℝ) : ℝ := sinSum N τ - sin (N * τ) / 2

lemma Afun_identity (N : ℕ) (τ : ℝ) : 2 * sin (τ / 2) * Afun N τ = cos (τ / 2) * (1 - cos (N * τ)) := by
  have hc := sinSum_closed N τ
  rw [cos_add] at hc
  unfold Afun
  linear_combination hc

lemma Afun_nonneg (N : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (hπ : τ ≤ π) : 0 ≤ Afun N τ := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp [Afun, sinSum]
  have hs : 0 < sin (τ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 ≤ cos (τ / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hX : 0 ≤ 1 - cos (N * τ) := by linarith [cos_le_one (N * τ)]
  have hid := Afun_identity N τ
  by_contra hneg; push Not at hneg
  have : 2 * sin (τ / 2) * Afun N τ < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
  nlinarith

/-- **(e)** `A_N(τ) ≥ N²τ/2 - N⁴τ³/24 - τ/4` on `(0, π]` (K2g's cot chord, in the weaker form
`cot y ≥ 1/y - y/2`, which follows from `sin y ≤ y`, `cos y ≥ 1 - y²/2`). -/
theorem A_ge_poly (N : ℕ) {τ : ℝ} (h0 : 0 < τ) (hπ : τ ≤ π) :
    (N : ℝ) ^ 2 * τ / 2 - (N : ℝ) ^ 4 * τ ^ 3 / 24 - τ / 4 ≤ Afun N τ := by
  have hA := Afun_nonneg N h0.le hπ
  have hid := Afun_identity N τ
  have hsin : sin (τ / 2) ≤ τ / 2 := sin_le (by linarith)
  have hcos : 1 - (τ / 2) ^ 2 / 2 ≤ cos (τ / 2) := one_sub_sq_div_two_le_cos
  have hX0 : 0 ≤ 1 - cos (N * τ) := by linarith [cos_le_one (N * τ)]
  have hX2 : 1 - cos (N * τ) ≤ 2 := by linarith [neg_one_le_cos (N * τ)]
  have hq := cos_le_quartic (u := N * τ) (by positivity)
  -- τ A ≥ 2 sin(τ/2) A = cos(τ/2) X ≥ (1 - τ²/8) X ≥ X - τ²/4 ≥ poly τ
  have h1 : 2 * sin (τ / 2) * Afun N τ ≤ τ * Afun N τ := by nlinarith
  have h2 : (1 - τ ^ 2 / 8) * (1 - cos (N * τ)) ≤ cos (τ / 2) * (1 - cos (N * τ)) := by nlinarith
  have h3 : τ * ((N : ℝ) ^ 2 * τ / 2 - (N : ℝ) ^ 4 * τ ^ 3 / 24 - τ / 4) ≤ τ * Afun N τ := by nlinarith
  exact le_of_mul_le_mul_left h3 h0

/-- The antiderivative `P(τ) = N²τ²/4 - N⁴τ⁴/96 - τ²/8` of the polynomial in `A_ge_poly`. -/
lemma hasDerivAt_Ppoly (N : ℕ) (τ : ℝ) :
    HasDerivAt (fun x : ℝ => (N : ℝ) ^ 2 * x ^ 2 / 4 - (N : ℝ) ^ 4 * x ^ 4 / 96 - x ^ 2 / 8)
      ((N : ℝ) ^ 2 * τ / 2 - (N : ℝ) ^ 4 * τ ^ 3 / 24 - τ / 4) τ := by
  have h := ((((hasDerivAt_pow 2 τ).const_mul ((N : ℝ) ^ 2)).div_const 4).sub
    (((hasDerivAt_pow 4 τ).const_mul ((N : ℝ) ^ 4)).div_const 96)).sub ((hasDerivAt_pow 2 τ).div_const 8)
  convert h using 1
  norm_num
  ring

/-! ## Lemma Φ -/

lemma Phi_comm (N : ℕ) (θ : ℝ) : Phi N θ = ∫ τ in (0 : ℝ)..θ, sigma N (θ - τ) * sinSum N τ := by
  have h := intervalIntegral.integral_comp_sub_left (fun τ => sigma N (θ - τ) * sinSum N τ) (a := 0) (b := θ) θ
  simp only [sub_sub_cancel, sub_zero, sub_self] at h
  rw [← h]
  unfold Phi
  simp only [psiD_one]
  rfl

/-- **Lemma Φ (K2g).** `Φ_N(θ) = ∫_0^θ σ_N(τ) σ_N'(θ - τ) dτ ≥ 0` for `0 ≤ θ ≤ π` and every `N`. -/
theorem phi_nonneg (N : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 ≤ Phi N θ := by
  rw [Phi_comm]
  have hσ := continuous_sigma N
  have hS := continuous_sinSum N
  by_cases harch : θ ≤ 2 * π / (N + 1)
  · apply intervalIntegral.integral_nonneg h0
    intro τ hτ
    exact mul_nonneg (sigma_nonneg _ _) (sinSum_nonneg_arch N hτ.1 (by linarith [hτ.2]))
  push Not at harch
  have hN2 : 2 ≤ N := by
    by_contra h; push Not at h
    interval_cases N
    · norm_num at harch; linarith [pi_pos]
    · norm_num at harch; linarith
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNp : (0 : ℝ) < N := by linarith
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have hlog := log_two_lt_d9
  -- split σ' = A + sin(N·)/2
  have hcA : Continuous fun τ => sigma N (θ - τ) * Afun N τ := by unfold Afun; fun_prop
  have hcs : Continuous fun τ => sigma N (θ - τ) * sin (N * τ) := by fun_prop
  have hsplit : ∫ τ in (0 : ℝ)..θ, sigma N (θ - τ) * sinSum N τ
      = (∫ τ in (0 : ℝ)..θ, sigma N (θ - τ) * Afun N τ)
        + 1 / 2 * ∫ τ in (0 : ℝ)..θ, sigma N (θ - τ) * sin (N * τ) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hcA.intervalIntegrable _ _) ((by fun_prop :
        Continuous fun τ => 1 / 2 * (sigma N (θ - τ) * sin (N * τ))).intervalIntegrable _ _)]
    congr 1; ext τ; unfold Afun; ring
  rw [hsplit]
  -- (d)
  have hI2 := integral_sin_ge N (by omega) h0 hπ
  have hGf := Gf_ge h0 hπ
  -- (e): δ = 5π/(6N)
  set δ : ℝ := 5 * π / (6 * N) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδθ : δ ≤ θ := by
    have : δ ≤ 2 * π / (N + 1) := by
      rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hlow : π / (2 * N) + δ ≤ 2 * π / (N + 1) := by
    rw [hδ, show π / (2 * N) + 5 * π / (6 * N) = 4 * π / (3 * N) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hδπ : δ ≤ π := by
    rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hcA.intervalIntegrable (μ := volume) 0 δ)
    (hcA.intervalIntegrable (μ := volume) δ θ)
  have htail : 0 ≤ ∫ τ in δ..θ, sigma N (θ - τ) * Afun N τ :=
    intervalIntegral.integral_nonneg hδθ fun τ hτ =>
      mul_nonneg (sigma_nonneg _ _) (Afun_nonneg N (by linarith [hτ.1]) (by linarith [hτ.2]))
  have hhead := sub_le_integral hcA hδ0.le
    (F := fun x : ℝ => 1 / 2 * ((N : ℝ) ^ 2 * x ^ 2 / 4 - (N : ℝ) ^ 4 * x ^ 4 / 96 - x ^ 2 / 8))
    (F' := fun x : ℝ => 1 / 2 * ((N : ℝ) ^ 2 * x / 2 - (N : ℝ) ^ 4 * x ^ 3 / 24 - x / 4))
    (fun x _ => (hasDerivAt_Ppoly N x).const_mul _)
    (fun x hx => by
      have hs := sigma_ge_half N hN2 (x := θ - x) (by linarith [hx.2]) (by linarith [hx.1])
      have hA := A_ge_poly N hx.1 (by linarith [hx.2])
      have hA0 := Afun_nonneg N hx.1.le (by linarith [hx.2])
      nlinarith)
  rw [← hadj]
  -- numerics: with t = 1/N ∈ (0, 1/2] and c = 5π/6
  have hPδ : 1 / 2 * ((N : ℝ) ^ 2 * δ ^ 2 / 4 - (N : ℝ) ^ 4 * δ ^ 4 / 96 - δ ^ 2 / 8)
      - 1 / 2 * ((N : ℝ) ^ 2 * 0 ^ 2 / 4 - (N : ℝ) ^ 4 * 0 ^ 4 / 96 - 0 ^ 2 / 8)
      = 1 / 2 * ((5 * π / 6) ^ 2 / 4 - (5 * π / 6) ^ 4 / 96 - (5 * π / 6) ^ 2 * (1 / N) ^ 2 / 8) := by
    rw [hδ]; field_simp; ring
  rw [hPδ] at hhead
  have hGt : -(2 * log 2) * (1 / N) ≤ 2 * Gf θ / N := by
    have e : 2 * Gf θ / N = 2 * Gf θ * (1 / N) := by ring
    rw [e]
    have hk : -(2 * log 2) ≤ 2 * Gf θ := by linarith
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  set t : ℝ := 1 / N with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_div_iff₀ hNp (by norm_num)]; linarith
  have hc2lo : 6.84 ≤ (5 * π / 6) ^ 2 := by nlinarith
  have hc2hi : (5 * π / 6) ^ 2 ≤ 6.9 := by nlinarith
  have hc4hi : (5 * π / 6) ^ 4 ≤ 47.61 := by
    have : (5 * π / 6) ^ 4 = ((5 * π / 6) ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have htt : t ^ 2 ≤ t / 2 := by nlinarith
  nlinarith

end ConnesCvS.LemmaPhi
