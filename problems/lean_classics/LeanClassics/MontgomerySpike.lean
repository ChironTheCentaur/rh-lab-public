import LeanClassics.MontgomeryMean

/-!
# Pair correlation, rung 5: the spike at `α = 0`

Rungs 1-4 (`MontgomeryEF`, `MontgomeryPrime`, `MontgomeryMean`, `MontgomeryAsymp`) only use kernels
`k(u) = g(u − L) e^{−itu}` with `L > a`, i.e. `k(0) = 0`, so the density term of the explicit formula vanishes
and the `T^{−2α} log T` spike of Montgomery's `F(α)` at `α = 0` is never seen. This file drops `L > a`.

For any real `L`, `∫ ĥ = 2π k(0) = 2π g(−L)`, so the Γ-term of the explicit formula is
`g(−L) G(t) + O(‖g‖_{C²})` with `G = Zeta23.EF.gammaBracket = Re ψ(1/4 + it/2) − log π`
(`norm_gamma_term_sub_le`), and the identity keeps the mirror prime terms (`montgomery_identity_all`,
`montgomery_explicit_all`):

  `‖Z(t) + P(t) − g(−L) G(t)‖ ≤ ‖g‖_{C²} (KG + 2 e^a (e^{L/2} + e^{−L/2})/(1 + t²))`,

with `P(t) = ∑_n Λ(n) n^{−1/2} (k(log n) + k(−log n))` (`Pall`), a finite sum bounded by
`Bp = 2M(|L| + a)(e^{|L|+a} + 1)` (`norm_Pall_le`). Under RH (`Z = MontgomeryMean.Zr`):

* `spike_mean_sq_explicit`: for `T ≥ 0`, `ε > 0`,
    `|∫_0^T |Z|² − ‖g(−L)‖² ∫_0^T G²| ≤ ε ‖g(−L)‖² ∫_0^T G² + (1 + 1/ε)(Q₁ T + Q₂)`.
* `spike_mean_sq`: for `T ≥ 1`, with `ℓ = log(2 + T)`,
    `|∫_0^T |Z(t)|² dt − ‖g(−L)‖² T ℓ²| ≤ T ℓ (367 ‖g(−L)‖² + 2 Qs)`,
  `Qs = 2 Bp² + 4 ‖g‖²_{C²} KG² + 128 ‖g‖²_{C²} e^{2a} e^{|L|}`.
* `tendsto_spike`: `(1/(T log²(2 + T))) ∫_0^T |Z|² → ‖g(−L)‖²` as `T → ∞`.

This is the `α = 0` term of Montgomery's theorem for these kernels: the mean square of the zero sum is
`|k(0)|² T log² T + O(T log T)`, the smooth analogue of Montgomery's `x^{−1} log τ` term (his kernel `e^{−|u|}`
has `k(0) = e^{−L} = T^{−α}`, giving `T^{1−2α} log² T`). Together with rung 4 (`L > a`, where `g(−L) = 0` and the
mean square is `T L ∫ ‖g‖² (1 + o(1))`) every fixed `(g, L)` is covered.

NOT proved here: any uniformity in `a` or `L`. The constants grow like `e^{|L|+a}` (squared in `Bp²`), so
test functions with support of size `a ≍ log T` (what the `≥ 2/3` simple-zeros argument and
Chirre–Gonçalves–de Laat's Lemma 8 need) are out of reach of this file; that needs Montgomery's prime sum
handled by mean value theorems with constants polynomial in `e^{L+a}`, which is a further rung.
Classical (Montgomery 1973, recalled, not re-read); nothing here is new mathematics.
-/

open Complex Filter Topology MeasureTheory Set
open scoped ArithmeticFunction

noncomputable section

namespace LeanClassics.MontgomerySpike

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.MontgomeryEF LeanClassics.MontgomeryMean

local notation "C" => zetaZeroConfig.carrier

variable {g : ℝ → ℂ} {a L t : ℝ}

/-! ### The density term -/

/-- `∫ ĥ = 2π k(0) = 2π g(−L)`, for every real `L`. -/
lemma integral_paperFT_mk (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    ∫ r : ℝ, paperFT (MontgomeryEF.mk g L t) r = 2 * Real.pi * g (-L) := by
  have hmi := integrable_mk (L := L) (t := t) hg hsupp
  have hF := Zeta23.EF.integrable_fourier_of_contDiff_two (contDiff_mk (L := L) (t := t) hg)
    (hasCompactSupport_mk hsupp)
  have hinv := Zeta23.EF.paper_inversion (contDiff_mk (L := L) (t := t) hg).continuous hmi hF 0
  have hk0 : MontgomeryEF.mk g L t 0 = g (-L) := by unfold MontgomeryEF.mk; simp
  rw [hk0] at hinv
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hinv
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  rw [hinv]; field_simp

/-- The Γ-term is `g(−L) G(t)` up to `KG (‖g‖₁ + ‖g''‖₁)`, uniformly in `t` and in every real `L`. -/
theorem norm_gamma_term_sub_le (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (t : ℝ) :
    ‖(1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, paperFT (MontgomeryEF.mk g L t) r * (Zeta23.EF.gammaBracket r : ℂ))
        - g (-L) * (Zeta23.EF.gammaBracket t : ℂ)‖ ≤ Ng g * KG := by
  set φ : ℝ → ℂ := fun r => paperFT (MontgomeryEF.mk g L t) r with hφdef
  have hmi := integrable_mk (L := L) (t := t) hg hsupp
  have hφc : Continuous φ := Zeta23.Taper.continuous_paperFT_ofReal hmi
  have hφb := norm_paperFT_mk_real (L := L) (t := t) hg hsupp
  have hdom : Integrable fun r : ℝ => Ng g / (1 + (r - t) ^ 2) := by
    have := (integrable_inv_one_add_sq.comp_sub_right t).const_mul (Ng g)
    refine this.congr (Eventually.of_forall fun r => ?_)
    simp [div_eq_mul_inv]
  have hφi : Integrable φ :=
    hdom.mono' hφc.aestronglyMeasurable (Eventually.of_forall hφb)
  have hφ0 : ∫ r, φ r = 2 * Real.pi * g (-L) := integral_paperFT_mk hg hsupp
  set G := Zeta23.EF.gammaBracket
  set ψ : ℝ → ℂ := fun r => φ r * ((G r - G t : ℝ) : ℂ) with hψdef
  have hψb : ∀ r, ‖ψ r‖ ≤ Ng g * wG (r - t) := by
    intro r
    rw [hψdef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hφb r
    have h2 := abs_gammaBracket_sub_le_log r t
    have hw : Ng g / (1 + (r - t) ^ 2) * (24 + Real.log (1 + |r - t|)) = Ng g * wG (r - t) := by
      unfold wG; ring
    rw [← hw]
    exact mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (Ng_nonneg g) (by positivity))
  have hGc : Continuous G := Selberg.continuous_gammaBracket
  have hψi : Integrable ψ := by
    refine ((integrable_wG.comp_sub_right t).const_mul (Ng g)).mono' ?_ (Eventually.of_forall hψb)
    exact (hφc.mul (Complex.continuous_ofReal.comp ((hGc.sub continuous_const)))).aestronglyMeasurable
  have hsplit : (fun r => φ r * (G r : ℂ)) = fun r => ψ r + (G t : ℂ) * φ r := by
    funext r; rw [hψdef]; push_cast; ring
  have hI : ∫ r, φ r * (G r : ℂ) = (∫ r, ψ r) + (G t : ℂ) * (2 * Real.pi * g (-L)) := by
    rw [hsplit, integral_add hψi (hφi.const_mul _), integral_const_mul, hφ0]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  have hred : (1 / (2 * Real.pi) : ℂ) * (∫ r, φ r * (G r : ℂ)) - g (-L) * (G t : ℂ)
      = (1 / (2 * Real.pi) : ℂ) * ∫ r, ψ r := by
    rw [hI]; field_simp; ring
  show ‖(1 / (2 * Real.pi) : ℂ) * (∫ r, φ r * (G r : ℂ)) - g (-L) * (G t : ℂ)‖ ≤ Ng g * KG
  rw [hred, norm_mul]
  have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  have hle : ‖∫ r, ψ r‖ ≤ Ng g * ∫ v, wG v := by
    refine (norm_integral_le_of_norm_le ((integrable_wG.comp_sub_right t).const_mul (Ng g))
      (Eventually.of_forall hψb)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_sub_right_eq_self (fun v => wG v) t]
  unfold KG
  calc 1 / (2 * Real.pi) * ‖∫ r, ψ r‖ ≤ 1 / (2 * Real.pi) * (Ng g * ∫ v, wG v) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Ng g * (1 / (2 * Real.pi) * ∫ v, wG v) := by ring

/-! ### The explicit formula for every `L` -/

open ArithmeticFunction in
/-- The prime side with both terms, `P(t) = ∑_n Λ(n) n^{−1/2} (k(log n) + k(−log n))`, `k = MontgomeryEF.mk g L t`. -/
def Pall (g : ℝ → ℂ) (L t : ℝ) : ℂ :=
  ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (MontgomeryEF.mk g L t (Real.log n) + MontgomeryEF.mk g L t (-Real.log n))

open ArithmeticFunction in
/-- **The identity, any `L`.** For `g ∈ C²` supported in `[−a, a]` and real `L`, `t`:
  `∑_ρ m_ρ e^{i(γ_ρ − t)L} ĝ(γ_ρ − t) + P(t) = ĥ(i/2) + ĥ(−i/2) + (1/2π) ∫ ĥ(r) G(r) dr`. -/
theorem montgomery_identity_all (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (t : ℝ) :
    (∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + Pall g L t
      = paperFT (MontgomeryEF.mk g L t) (I / 2) + paperFT (MontgomeryEF.mk g L t) (-I / 2)
        + (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (MontgomeryEF.mk g L t) r * (Zeta23.EF.gammaBracket r : ℂ) := by
  have hEF := (Zeta23.WeilEF.EF_lit_zeta zetaSeam (MontgomeryEF.mk g L t) (contDiff_mk hg)
    (hasCompactSupport_mk hsupp)).2
  have e : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (MontgomeryEF.mk g L t) (gammaOf ρ)
      = Zeta23.EF.literatureRHS (MontgomeryEF.mk g L t) := hEF
  have hZ : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (MontgomeryEF.mk g L t) (gammaOf ρ)
      = ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)) :=
    tsum_congr fun ρ => by rw [paperFT_mk]
  rw [hZ, Zeta23.EF.literatureRHS] at e
  rw [e, Pall]; ring

open ArithmeticFunction in
/-- **Montgomery's explicit formula with the density term, any `L`.** Unconditional:
  `‖∑_ρ m_ρ e^{i(γ_ρ − t)L} ĝ(γ_ρ − t) + P(t) − g(−L) G(t)‖
     ≤ (‖g‖₁ + ‖g''‖₁)(KG + 2e^a (e^{L/2} + e^{−L/2})/(1 + t²))`. -/
theorem montgomery_explicit_all (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a)
    (t : ℝ) :
    ‖(∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + Pall g L t - g (-L) * (Zeta23.EF.gammaBracket t : ℂ)‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) := by
  rw [montgomery_identity_all hg hsupp t]
  set B := 2 * Real.exp a * Ng g / (1 + t ^ 2)
  have hp1 : ‖paperFT (MontgomeryEF.mk g L t) (I / 2)‖ ≤ Real.exp (-(L / 2)) * B := by
    have := norm_paperFT_mk_pole (L := L) (t := t) hg ha hsupp (z := I / 2) (by simp) (by simp; norm_num)
    convert this using 3; simp; ring
  have hp2 : ‖paperFT (MontgomeryEF.mk g L t) (-I / 2)‖ ≤ Real.exp (L / 2) * B := by
    have := norm_paperFT_mk_pole (L := L) (t := t) hg ha hsupp (z := -I / 2) (by simp) (by simp; norm_num)
    convert this using 3; simp; ring
  have hΓ := norm_gamma_term_sub_le (L := L) hg hsupp t
  have e1 : paperFT (MontgomeryEF.mk g L t) (I / 2) + paperFT (MontgomeryEF.mk g L t) (-I / 2)
        + (1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, paperFT (MontgomeryEF.mk g L t) r * (Zeta23.EF.gammaBracket r : ℂ))
        - g (-L) * (Zeta23.EF.gammaBracket t : ℂ)
      = paperFT (MontgomeryEF.mk g L t) (I / 2) + paperFT (MontgomeryEF.mk g L t) (-I / 2)
        + ((1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, paperFT (MontgomeryEF.mk g L t) r * (Zeta23.EF.gammaBracket r : ℂ))
          - g (-L) * (Zeta23.EF.gammaBracket t : ℂ)) := by ring
  rw [e1]
  refine (norm_add₃_le).trans ?_
  have e2 : Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2))
      = Real.exp (-(L / 2)) * B + Real.exp (L / 2) * B + Ng g * KG := by
    simp only [B]; ring
  rw [e2]
  linarith

open ArithmeticFunction in
/-- Under RH, with real ordinates: `‖Z(t) + P(t) − g(−L) G(t)‖ ≤ E(t)`, `Z = MontgomeryMean.Zr g L`. -/
theorem montgomery_explicit_all_rh (hRH : RiemannHypothesis) (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (t : ℝ) :
    ‖Zr g L t + Pall g L t - g (-L) * (Zeta23.EF.gammaBracket t : ℂ)‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) := by
  have h := montgomery_explicit_all (L := L) hg ha hsupp t
  have e : ∀ ρ : C, gammaOf (ρ : ℂ) - (t : ℂ) = (((ρ : ℂ).im - t : ℝ) : ℂ) := fun ρ => by
    rw [VonKoch.gammaOf_eq_of_rh hRH ρ]; push_cast; ring
  simp only [e] at h
  exact h

/-! ### The prime side is a bounded finite sum -/

/-- `Bp = 2M(|L| + a)(e^{|L|+a} + 1)`. -/
def Bp (M a L : ℝ) : ℝ := 2 * M * (|L| + a) * (Real.exp (|L| + a) + 1)

open ArithmeticFunction in
/-- `‖P(t)‖ ≤ 2M(|L| + a)(e^{|L|+a} + 1)` when `‖g‖ ≤ M`: only `log n ≤ |L| + a` contributes. -/
lemma norm_Pall_le {M : ℝ} (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hM : ∀ v, ‖g v‖ ≤ M) (t : ℝ) :
    ‖Pall g L t‖ ≤ Bp M a L := by
  set X := |L| + a with hX
  have hX0 : 0 ≤ X := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set N := ⌊Real.exp X⌋₊
  set f : ℕ → ℂ := fun n => ((Λ n / Real.sqrt n : ℝ) : ℂ) * (MontgomeryEF.mk g L t (Real.log n) + MontgomeryEF.mk g L t (-Real.log n))
  have hvan : ∀ n ∉ Finset.range (N + 1), f n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hlt : Real.exp X < n := by
      have := Nat.lt_floor_add_one (Real.exp X)
      exact this.trans_le (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := (Real.exp_pos X).trans hlt
    have hlog : X < Real.log n := by
      rw [Real.lt_log_iff_exp_lt hn0]; exact hlt
    have hlogn : 0 ≤ Real.log n := hX0.trans hlog.le
    have z1 : MontgomeryEF.mk g L t (Real.log n) = 0 := by
      by_contra h
      have := mk_supp hsupp _ h
      rw [abs_of_nonneg hlogn] at this; linarith
    have z2 : MontgomeryEF.mk g L t (-Real.log n) = 0 := by
      by_contra h
      have := mk_supp hsupp _ h
      rw [abs_neg, abs_of_nonneg hlogn] at this; linarith
    simp only [f, z1, z2, add_zero, mul_zero]
  have hP : Pall g L t = ∑ n ∈ Finset.range (N + 1), f n := tsum_eq_sum hvan
  have hmk : ∀ u, ‖MontgomeryEF.mk g L t u‖ ≤ M := by
    intro u; unfold MontgomeryEF.mk
    rw [norm_mul, Complex.norm_exp]
    have : (-(I * (t : ℂ) * (u : ℂ))).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one]; exact hM _
  have hterm : ∀ n ∈ Finset.range (N + 1), ‖f n‖ ≤ X * (2 * M) := by
    intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
    have hc : Λ n / Real.sqrt n ≤ X := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp; exact hX0
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      have hs : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1
      have h1 : Λ n / Real.sqrt n ≤ Λ n := div_le_self hΛ hs
      have h2 : Λ n ≤ Real.log n := vonMangoldt_le_log
      have h3 : Real.log n ≤ X := by
        have hnN : (n : ℝ) ≤ Real.exp X :=
          (by exact_mod_cast hn : (n : ℝ) ≤ N).trans (Nat.floor_le (Real.exp_pos X).le)
        have := Real.log_le_log (by linarith) hnN
        rwa [Real.log_exp] at this
      linarith
    have hc0 : 0 ≤ Λ n / Real.sqrt n := div_nonneg hΛ (Real.sqrt_nonneg _)
    simp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    have hs : ‖MontgomeryEF.mk g L t (Real.log n) + MontgomeryEF.mk g L t (-Real.log n)‖ ≤ 2 * M := by
      refine (norm_add_le _ _).trans ?_; linarith [hmk (Real.log n), hmk (-Real.log n)]
    exact mul_le_mul hc hs (norm_nonneg _) hX0
  rw [hP]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN : ((N + 1 : ℕ) : ℝ) ≤ Real.exp X + 1 := by
    push_cast; linarith [Nat.floor_le (Real.exp_pos X).le]
  unfold Bp
  rw [← hX]
  have : 0 ≤ X * (2 * M) := by positivity
  calc ((N + 1 : ℕ) : ℝ) * (X * (2 * M)) ≤ (Real.exp X + 1) * (X * (2 * M)) :=
        mul_le_mul_of_nonneg_right hN this
    _ = 2 * M * X * (Real.exp X + 1) := by ring

/-! ### The mean square -/

lemma exp_half_sym (L : ℝ) :
    Real.exp (L / 2) + Real.exp (-(L / 2)) = Real.exp (|L| / 2) + Real.exp (-(|L| / 2)) := by
  rcases le_total 0 L with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_div, neg_neg, add_comm]

/-- **The spike, explicit.** Under RH, for `g ∈ C²` supported in `[−a, a]` with `‖g‖ ≤ M`, every real `L`,
`T ≥ 0` and `ε > 0`, with `S = ∫_0^T G(t)² dt`:
  `|∫_0^T |Z(t)|² dt − ‖g(−L)‖² S| ≤ ε ‖g(−L)‖² S
       + (1 + 1/ε)(2 Bp² T + 2 (2 ‖g‖²_{C²} KG² T + 64 ‖g‖²_{C²} e^{2a} e^{|L|}))`. -/
theorem spike_mean_sq_explicit (hRH : RiemannHypothesis) {M T ε : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hM : ∀ v, ‖g v‖ ≤ M) (hT : 0 ≤ T) (hε : 0 < ε) :
    |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2)
        - ‖g (-L)‖ ^ 2 * ∫ t in (0 : ℝ)..T, Zeta23.EF.gammaBracket t ^ 2|
      ≤ ε * (‖g (-L)‖ ^ 2 * ∫ t in (0 : ℝ)..T, Zeta23.EF.gammaBracket t ^ 2)
        + (1 + 1 / ε) * (2 * Bp M a L ^ 2 * T
          + 2 * (2 * Ng g ^ 2 * KG ^ 2 * T + 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp |L|)) := by
  set G := Zeta23.EF.gammaBracket
  have hGc : Continuous G := Selberg.continuous_gammaBracket
  set E : ℝ → ℝ := fun t =>
    Ng g * (KG + 2 * Real.exp a * (Real.exp (|L| / 2) + Real.exp (-(|L| / 2))) / (1 + t ^ 2))
  set D : ℝ → ℂ := fun t => g (-L) * (G t : ℂ)
  set B := Bp M a L
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (norm_Pall_le (L := L) ha hsupp hM 0)
  have hpt : ∀ t, ‖Zr g L t + -D t‖ ≤ B + E t := by
    intro t
    have h1 := montgomery_explicit_all_rh (L := L) hRH hg ha hsupp t
    rw [exp_half_sym L] at h1
    have h2 := norm_Pall_le (L := L) ha hsupp hM t
    have e : Zr g L t + -D t = (Zr g L t + Pall g L t - g (-L) * (G t : ℂ)) - Pall g L t := by
      simp only [D]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    simp only [E]; linarith
  have hDn : ∀ t, ‖-D t‖ ^ 2 = ‖g (-L)‖ ^ 2 * G t ^ 2 := by
    intro t; simp only [D]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpt2 : ∀ t, |‖Zr g L t‖ ^ 2 - ‖g (-L)‖ ^ 2 * G t ^ 2|
      ≤ ε * (‖g (-L)‖ ^ 2 * G t ^ 2) + (1 + 1 / ε) * (B + E t) ^ 2 := by
    intro t
    have := sq_diff_le (hpt t) hε
    rwa [hDn] at this
  -- integrability
  have hZc : ContinuousOn (fun t => ‖Zr g L t‖ ^ 2) (Set.uIcc 0 T) := by
    refine ((continuousOn_Zr hRH hg hsupp T).norm.pow 2).mono ?_
    rw [Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hZi : IntervalIntegrable (fun t => ‖Zr g L t‖ ^ 2) volume 0 T := hZc.intervalIntegrable
  have hGi : IntervalIntegrable (fun t => G t ^ 2) volume 0 T := (hGc.pow 2).intervalIntegrable _ _
  have hDi : IntervalIntegrable (fun t => ‖g (-L)‖ ^ 2 * G t ^ 2) volume 0 T := hGi.const_mul _
  have hEc : Continuous E := by
    refine continuous_const.mul (continuous_const.add (continuous_const.div (by fun_prop) fun t => ?_))
    positivity
  have hBEi : IntervalIntegrable (fun t => (B + E t) ^ 2) volume 0 T :=
    ((continuous_const.add hEc).pow 2).intervalIntegrable _ _
  have hEi : IntervalIntegrable (fun t => E t ^ 2) volume 0 T := (hEc.pow 2).intervalIntegrable _ _
  have hRi : IntervalIntegrable (fun t => ε * (‖g (-L)‖ ^ 2 * G t ^ 2) + (1 + 1 / ε) * (B + E t) ^ 2)
      volume 0 T := (hDi.const_mul ε).add (hBEi.const_mul _)
  have hI1 : |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - ∫ t in (0 : ℝ)..T, ‖g (-L)‖ ^ 2 * G t ^ 2|
      ≤ ε * (∫ t in (0 : ℝ)..T, ‖g (-L)‖ ^ 2 * G t ^ 2) + (1 + 1 / ε) * ∫ t in (0 : ℝ)..T, (B + E t) ^ 2 := by
    rw [← intervalIntegral.integral_sub hZi hDi]
    refine (intervalIntegral.abs_integral_le_integral_abs hT).trans ?_
    refine (intervalIntegral.integral_mono_on hT (hZi.sub hDi).abs hRi fun t _ => hpt2 t).trans
      (le_of_eq ?_)
    rw [intervalIntegral.integral_add (hDi.const_mul ε) (hBEi.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
  -- `∫ (B + E)² ≤ 2 B² T + 2 ∫ E²`
  have hBE : (∫ t in (0 : ℝ)..T, (B + E t) ^ 2) ≤ 2 * B ^ 2 * T + 2 * ∫ t in (0 : ℝ)..T, E t ^ 2 := by
    have hR2 : IntervalIntegrable (fun t => 2 * B ^ 2 + 2 * E t ^ 2) volume 0 T :=
      intervalIntegrable_const.add (hEi.const_mul 2)
    refine (intervalIntegral.integral_mono_on hT hBEi hR2 fun t _ => ?_).trans (le_of_eq ?_)
    · nlinarith [sq_nonneg (B - E t)]
    · rw [intervalIntegral.integral_add intervalIntegrable_const (hEi.const_mul 2),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [sub_zero, smul_eq_mul]; ring
  have hEs := integral_E_sq_le (a := a) (L := |L|) (Ng_nonneg g) (abs_nonneg L) hT
  have hDint : (∫ t in (0 : ℝ)..T, ‖g (-L)‖ ^ 2 * G t ^ 2) = ‖g (-L)‖ ^ 2 * ∫ t in (0 : ℝ)..T, G t ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  rw [hDint] at hI1
  have hQ : (∫ t in (0 : ℝ)..T, (B + E t) ^ 2)
      ≤ 2 * B ^ 2 * T + 2 * (2 * Ng g ^ 2 * KG ^ 2 * T + 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp |L|) := by
    have : (∫ t in (0 : ℝ)..T, E t ^ 2)
        ≤ 2 * Ng g ^ 2 * KG ^ 2 * T + 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp |L| := hEs
    linarith
  have hc : (0 : ℝ) ≤ 1 + 1 / ε := by positivity
  have := mul_le_mul_of_nonneg_left hQ hc
  linarith

/-! ### `∫_0^T G² = T log²(2 + T) + O(T log(2 + T))` -/

/-- `∫_0^T log²(2 + t) dt = F(T) − F(0)`, `F(x) = (2 + x)(log²(2 + x) − 2 log(2 + x) + 2)`. -/
lemma integral_log_sq {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.log (2 + t) ^ 2
      = (2 + T) * (Real.log (2 + T) ^ 2 - 2 * Real.log (2 + T) + 2)
        - 2 * (Real.log 2 ^ 2 - 2 * Real.log 2 + 2) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt
      (fun x => (2 + x) * (Real.log (2 + x) ^ 2 - 2 * Real.log (2 + x) + 2)) (Real.log (2 + x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hx0 : (2 + x) ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x => 2 + x) 1 x := (hasDerivAt_id x).const_add 2
    have hl : HasDerivAt (fun x => Real.log (2 + x)) (1 / (2 + x)) x := by
      have := h1.log hx0; simpa using this
    have h3 := h1.mul (((hl.pow 2).sub (hl.const_mul 2)).add_const 2)
    refine h3.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hcont : ContinuousOn (fun x : ℝ => Real.log (2 + x) ^ 2) (Set.uIcc 0 T) := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hx0 : (2 + x) ≠ 0 := by linarith [hx.1]
    exact ((continuousAt_const.add continuousAt_id).log hx0).pow 2 |>.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp

lemma one_le_log_two_add {T : ℝ} (hT : 1 ≤ T) : 1 ≤ Real.log (2 + T) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- `|∫_0^T G² − T log²(2 + T)| ≤ 198 T log(2 + T)` for `T ≥ 1`. -/
theorem abs_integral_gammaBracket_sq_sub_le {T : ℝ} (hT : 1 ≤ T) :
    |(∫ t in (0 : ℝ)..T, Zeta23.EF.gammaBracket t ^ 2) - T * Real.log (2 + T) ^ 2|
      ≤ 198 * T * Real.log (2 + T) := by
  set G := Zeta23.EF.gammaBracket
  have hT0 : 0 ≤ T := by linarith
  set ℓ := Real.log (2 + T)
  have hℓ1 : 1 ≤ ℓ := one_le_log_two_add hT
  have hGc : Continuous G := Selberg.continuous_gammaBracket
  have hlc : ContinuousOn (fun x : ℝ => Real.log (2 + x) ^ 2) (Set.uIcc 0 T) := by
    intro x hx
    rw [Set.uIcc_of_le hT0] at hx
    have hx0 : (2 + x) ≠ 0 := by linarith [hx.1]
    exact ((continuousAt_const.add continuousAt_id).log hx0).pow 2 |>.continuousWithinAt
  have hli : IntervalIntegrable (fun x : ℝ => Real.log (2 + x) ^ 2) volume 0 T := hlc.intervalIntegrable
  have hGi : IntervalIntegrable (fun t => G t ^ 2) volume 0 T := (hGc.pow 2).intervalIntegrable _ _
  -- pointwise `|G² − log²(2 + t)| ≤ 24 ℓ + 144` on `[0, T]`
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T, |G t ^ 2 - Real.log (2 + t) ^ 2| ≤ 24 * ℓ + 144 := by
    intro t ht
    have h1 := abs_gammaBracket_sub_log_le t
    rw [abs_of_nonneg ht.1] at h1
    have hl0 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith [ht.1])
    have hlT : Real.log (2 + t) ≤ ℓ := Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have e : G t ^ 2 - Real.log (2 + t) ^ 2
        = (G t - Real.log (2 + t)) * ((G t - Real.log (2 + t)) + 2 * Real.log (2 + t)) := by ring
    rw [e, abs_mul]
    have h2 : |(G t - Real.log (2 + t)) + 2 * Real.log (2 + t)| ≤ 12 + 2 * ℓ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ 2 * Real.log (2 + t))]; linarith
    calc |G t - Real.log (2 + t)| * |(G t - Real.log (2 + t)) + 2 * Real.log (2 + t)|
        ≤ 12 * (12 + 2 * ℓ) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 24 * ℓ + 144 := by ring
  have hS1 : |(∫ t in (0 : ℝ)..T, G t ^ 2) - ∫ t in (0 : ℝ)..T, Real.log (2 + t) ^ 2|
      ≤ T * (24 * ℓ + 144) := by
    rw [← intervalIntegral.integral_sub hGi hli]
    refine (intervalIntegral.abs_integral_le_integral_abs hT0).trans ?_
    refine (intervalIntegral.integral_mono_on hT0 (hGi.sub hli).abs intervalIntegrable_const
      fun t ht => hpt t ht).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const]; simp
  rw [integral_log_sq hT0] at hS1
  -- `|F(T) − F(0) − T ℓ²| ≤ 30 T ℓ`
  have hl2a : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2b : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hℓT : ℓ ≤ 1 + T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + T by linarith); linarith
  have hF : |(2 + T) * (ℓ ^ 2 - 2 * ℓ + 2) - 2 * (Real.log 2 ^ 2 - 2 * Real.log 2 + 2) - T * ℓ ^ 2|
      ≤ 30 * T * ℓ := by
    have e : (2 + T) * (ℓ ^ 2 - 2 * ℓ + 2) - 2 * (Real.log 2 ^ 2 - 2 * Real.log 2 + 2) - T * ℓ ^ 2
        = 2 * ℓ ^ 2 - 2 * (2 + T) * ℓ + 2 * (2 + T) - 2 * (Real.log 2 ^ 2 - 2 * Real.log 2 + 2) := by ring
    rw [e, abs_le]
    have hTl : 1 ≤ T * ℓ := by nlinarith
    constructor <;> nlinarith [mul_nonneg hT0 (by linarith : (0 : ℝ) ≤ ℓ), sq_nonneg (Real.log 2 - 1)]
  have := abs_sub_le (∫ t in (0 : ℝ)..T, G t ^ 2)
    ((2 + T) * (ℓ ^ 2 - 2 * ℓ + 2) - 2 * (Real.log 2 ^ 2 - 2 * Real.log 2 + 2)) (T * ℓ ^ 2)
  have hT144 : T * (24 * ℓ + 144) ≤ 168 * T * ℓ := by nlinarith
  linarith

/-- `∫_0^T G² ≤ T (log(2 + T) + 12)²`. -/
lemma integral_gammaBracket_sq_le {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, Zeta23.EF.gammaBracket t ^ 2) ≤ T * (Real.log (2 + T) + 12) ^ 2 := by
  have hGc : Continuous Zeta23.EF.gammaBracket := Selberg.continuous_gammaBracket
  refine (intervalIntegral.integral_mono_on (f := fun t => Zeta23.EF.gammaBracket t ^ 2)
    (g := fun _ => (Real.log (2 + T) + 12) ^ 2) hT ((hGc.pow 2).intervalIntegrable _ _) intervalIntegrable_const
    fun t ht => ?_).trans (le_of_eq ?_)
  · have h1 := abs_gammaBracket_sub_log_le t
    rw [abs_of_nonneg ht.1] at h1
    have hl0 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith [ht.1])
    have hlT : Real.log (2 + t) ≤ Real.log (2 + T) := Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have hb : |Zeta23.EF.gammaBracket t| ≤ Real.log (2 + T) + 12 := by
      have := abs_sub_abs_le_abs_sub (Zeta23.EF.gammaBracket t) (Real.log (2 + t))
      rw [abs_of_nonneg hl0] at this; linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  · rw [intervalIntegral.integral_const]; simp

/-! ### The spike -/

/-- The constant of `spike_mean_sq`: `Qs = 2 Bp² + 4 ‖g‖²_{C²} KG² + 128 ‖g‖²_{C²} e^{2a} e^{|L|}`. -/
def Qs (g : ℝ → ℂ) (M a L : ℝ) : ℝ :=
  2 * Bp M a L ^ 2 + 4 * Ng g ^ 2 * KG ^ 2 + 128 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp |L|

/-- **Rung 5: the spike at `α = 0`.** Under RH, for `g ∈ C²` supported in `[−a, a]` with `‖g‖ ≤ M`, every
real `L` and `T ≥ 1`, with `Z = MontgomeryMean.Zr g L`:
  `|∫_0^T |Z(t)|² dt − ‖g(−L)‖² T log²(2 + T)| ≤ T log(2 + T) (367 ‖g(−L)‖² + 2 Qs)`. -/
theorem spike_mean_sq (hRH : RiemannHypothesis) {M T : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hM : ∀ v, ‖g v‖ ≤ M) (hT : 1 ≤ T) :
    |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - ‖g (-L)‖ ^ 2 * (T * Real.log (2 + T) ^ 2)|
      ≤ T * Real.log (2 + T) * (367 * ‖g (-L)‖ ^ 2 + 2 * Qs g M a L) := by
  have hT0 : 0 ≤ T := by linarith
  set ℓ := Real.log (2 + T) with hℓdef
  have hℓ1 : 1 ≤ ℓ := one_le_log_two_add hT
  have hℓ0 : 0 < ℓ := by linarith
  set S := ∫ t in (0 : ℝ)..T, Zeta23.EF.gammaBracket t ^ 2
  set m := ‖g (-L)‖ ^ 2
  have hm : 0 ≤ m := by positivity
  have h1 := spike_mean_sq_explicit (L := L) hRH hg ha hsupp hM hT0 (one_div_pos.mpr hℓ0)
  rw [one_div_one_div] at h1
  set A := ∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2
  -- the error term
  set q := 2 * Bp M a L ^ 2 * T
    + 2 * (2 * Ng g ^ 2 * KG ^ 2 * T + 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp |L|)
  have hq : q ≤ T * Qs g M a L := by
    have h64 : 0 ≤ 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp |L| := by positivity
    have : 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp |L| ≤ T * (64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp |L|) :=
      le_mul_of_one_le_left h64 hT
    simp only [q, Qs]; nlinarith
  have hq0 : 0 ≤ q := by simp only [q]; positivity
  have hQs0 : 0 ≤ Qs g M a L := by unfold Qs; positivity
  have he : (1 + ℓ) * q ≤ 2 * ℓ * (T * Qs g M a L) := by
    have : (1 + ℓ) * q ≤ (2 * ℓ) * q := mul_le_mul_of_nonneg_right (by linarith) hq0
    exact this.trans (mul_le_mul_of_nonneg_left hq (by linarith))
  -- `S/ℓ ≤ 169 T ℓ`
  have hS := integral_gammaBracket_sq_le hT0
  have hSl : 1 / ℓ * S ≤ 169 * T * ℓ := by
    have h12 : (ℓ + 12) ^ 2 ≤ 169 * ℓ ^ 2 := by nlinarith
    have : S ≤ T * (169 * ℓ ^ 2) := hS.trans (mul_le_mul_of_nonneg_left h12 hT0)
    rw [one_div, inv_mul_le_iff₀ hℓ0]; nlinarith
  have hS2 := abs_integral_gammaBracket_sq_sub_le hT
  have hmS : |m * S - m * (T * ℓ ^ 2)| ≤ m * (198 * T * ℓ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm]; exact mul_le_mul_of_nonneg_left hS2 hm
  have h1' : |A - m * S| ≤ m * (169 * T * ℓ) + 2 * ℓ * (T * Qs g M a L) := by
    have e1 : 1 / ℓ * (m * S) = m * (1 / ℓ * S) := by ring
    rw [e1] at h1
    have := mul_le_mul_of_nonneg_left hSl hm
    linarith
  have htri := abs_sub_le A (m * S) (m * (T * ℓ ^ 2))
  have e2 : T * ℓ * (367 * m + 2 * Qs g M a L) = m * (169 * T * ℓ) + 2 * ℓ * (T * Qs g M a L)
      + m * (198 * T * ℓ) := by ring
  rw [e2]
  linarith

/-- **The spike, asymptotically.** Under RH, for fixed `g ∈ C²` supported in `[−a, a]` and any real `L`,
  `(1/(T log²(2 + T))) ∫_0^T |Z(t)|² dt → ‖g(−L)‖²`  as `T → ∞`. -/
theorem tendsto_spike (hRH : RiemannHypothesis) (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * Real.log (2 + T) ^ 2)) atTop
      (𝓝 (‖g (-L)‖ ^ 2)) := by
  have hgc : Continuous g := hg.continuous
  have hcs : HasCompactSupport g := Zeta23.hasCompactSupport_of_support_subset_abs hsupp
  obtain ⟨M, hM⟩ := hgc.norm.bounded_above_of_compact_support hcs.norm
  set K := 367 * ‖g (-L)‖ ^ 2 + 2 * Qs g M a L
  have hlog : Tendsto (fun T : ℝ => Real.log (2 + T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)
  have hK : Tendsto (fun T : ℝ => K / Real.log (2 + T)) atTop (𝓝 0) :=
    hlog.const_div_atTop K
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hK
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 < T := by linarith
  have hℓ1 : 1 ≤ Real.log (2 + T) := one_le_log_two_add hT
  have hℓ0 : 0 < Real.log (2 + T) := by linarith
  have hD : 0 < T * Real.log (2 + T) ^ 2 := by positivity
  have h := spike_mean_sq (L := L) hRH hg ha hsupp (fun v => by simpa using hM v) hT
  rw [Real.norm_eq_abs]
  have e : (∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * Real.log (2 + T) ^ 2) - ‖g (-L)‖ ^ 2
      = ((∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - ‖g (-L)‖ ^ 2 * (T * Real.log (2 + T) ^ 2))
        / (T * Real.log (2 + T) ^ 2) := by
    field_simp
  rw [e, abs_div, abs_of_pos hD, div_le_div_iff₀ hD hℓ0]
  have e3 : K * (T * Real.log (2 + T) ^ 2) = (T * Real.log (2 + T) * K) * Real.log (2 + T) := by ring
  rw [e3]
  exact mul_le_mul_of_nonneg_right h hℓ0.le

end LeanClassics.MontgomerySpike
