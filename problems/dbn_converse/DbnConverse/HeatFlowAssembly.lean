/-
**Heat-flow rung D4c-5a: the analytic assembly of HB's Prop. two-density at one point.**

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed), Prop. two-density (main.tex:1065-1185). With
`F = H_t/B_t`, `P = P_N(s_B)`, `R = γ P_N(s_A)`, `E = F − P − R`, `T = F − ζ(s_B)`, `ε = T/ζ(s_B)` at a fixed
cutoff `N` (main.tex:1100-1105), HB write `H_t = B_t ζ(s_B)(1 + ε)` and bound `S = −Im H_t'/H_t`,
`∂_pS = −Re (H_t'/H_t)'` at `z₀ = x + ip`. This file proves that whole chain in Lean, with every NUMBER left as a
stated scalar input; D4c-5b/c discharge the inputs for `x ≥ X` and each row.

* `T = (P − ζ(s_B)) + R + E` (`Tq_eq`), so `|T⁽ʲ⁾| ≤` (D4c-4b `perturb_delta`) + (D4c-4d-2 `reflect_bounds`)
  + (D4c-4a `cauchy_eta`, from `|E| ≤ 2·10⁻⁶` on the disk `|z − z₀| ≤ 1/20`).
* `ε = T · ζ(s_B)⁻¹` is bounded by D4c-2 `eps_bounds` with `Z = Zs u`, `ψ = psiS u`, `ψ₂ = psi2S u` (the Euler
  product sums at `u ≤ Re s_B`, `1 < u`), and D4c-1 `twoDensity_core` gives HB's (new-C), (new-G).
* `twoDensity_point`: the result, for `H` = `DeBruijnNewman.H` (Polymath's `H_t`; `H_0(z) = ξ((1+iz)/2)/8`,
  `DeBruijnNewman.H_zero_eq`, the normalisation HB use) and `L t = H_t'/H_t`.
* `ApproxDisk X` — **named hypothesis (NOT proved)**: the error bounds HB derive inside the proof of
  Prop. two-density from Lemma approx (main.tex:1104-1109): for `0 ≤ t ≤ 1/5`, `x ≥ X`, `z₀ = x + ip`,
  `N₀ = ⌊√(x/(4π) + t/16)⌋`: `|E(z₀)| < 10⁻⁶` and `|E| < 2·10⁻⁶` on the closed disk of radius `1/20` about `z₀`.
  `approxDisk_at` feeds it to `twoDensity_point`. (D4d: Lemma approx itself, Riemann–Siegel.)

No hypotheses beyond the stated scalar inputs; `ApproxDisk` is a definition, not an axiom.
-/
import DbnConverse.HeatFlowLogDeriv
import DbnConverse.HeatFlowReflectSum

open Complex Filter Topology Metric LSeries DeBruijnNewman

noncomputable section

namespace DbnConverse.HeatFlow.Assembly

open DbnConverse.HeatFlow.TwoDensity DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb
  DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow.LogDeriv

/-! ### HB's fixed-cutoff pieces (main.tex:1100-1105) -/

/-- `F = H_t / B_t`. -/
def Fq (t : ℝ) (z : ℂ) : ℂ := H t z / Bt t z

/-- `E = F − P_N(s_B) − γ P_N(s_A)` (Lemma approx's error at cutoff `N`). -/
def Eerr (t : ℝ) (N : ℕ) (z : ℂ) : ℂ := Fq t z - PN t N (sB t z) - gam t z * PN t N (sA t z)

/-- `T = F − ζ(s_B)`. -/
def Tq (t : ℝ) (z : ℂ) : ℂ := Fq t z - riemannZeta (sB t z)

/-- HB's cutoff `N = ⌊√(Q + t/16)⌋`, `Q = x/(4π)` (main.tex:224). -/
def Nz (t x : ℝ) : ℕ := ⌊Real.sqrt (x / (4 * Real.pi) + t / 16)⌋₊

/-- HB's `δ_k` shape (D4c-4b/4c): finite heat part + tail. -/
def Dj (tp u u8 : ℝ) (N1 k : ℕ) : ℝ := finPart tp u N1 k + tailPart u8 N1 k

/-- The reflected sums `A_k = ∑_{n ≤ N} h_n (log n)^k n^{−σ}` of D4c-4d-2. -/
def Aj (t : ℝ) (N : ℕ) (σ : ℝ) (k : ℕ) : ℝ := ∑' n, ‖term (logMul^[k] (pf t N)) σ n‖

lemma Tq_eq (t : ℝ) (N : ℕ) :
    Tq t = fun z => (PN t N (sB t z) - riemannZeta (sB t z)) + gam t z * PN t N (sA t z) + Eerr t N z := by
  funext z; simp only [Tq, Eerr]; ring

/-! ### Holomorphy -/

lemma one_lt_re_wOf {z : ℂ} (hz : 1 < z.im) : 1 < (wOf z).re := by
  rw [re_wOf]; linarith

lemma hasDerivAt_Bt (t : ℝ) {z : ℂ} (hz : 1 < z.im) :
    HasDerivAt (Bt t) (β t (wOf z) * Mt t (wOf z) * (-I / 2)) z :=
  (hasDerivAt_Mt t (one_lt_re_wOf hz)).comp z (hasDerivAt_wOf z)

lemma Bt_ne_zero (t : ℝ) {z : ℂ} (hz : 1 < z.im) : Bt t z ≠ 0 := Mt_ne_zero t (one_lt_re_wOf hz)

lemma differentiableAt_sB (t : ℝ) {z : ℂ} (hz : 1 < z.im) : DifferentiableAt ℂ (sB t) z := by
  have h1 := (hasDerivAt_wOf z).differentiableAt
  have h2 : DifferentiableAt ℂ (fun z => α (wOf z)) z :=
    (hasDerivAt_α (one_lt_re_wOf hz)).differentiableAt.comp z h1
  exact h1.add (h2.const_mul _)

lemma differentiableAt_sA (t : ℝ) {z : ℂ} (hx : z.re ≠ 0) : DifferentiableAt ℂ (sA t) z := by
  have h1 := (hasDerivAt_vOf z).differentiableAt
  have h2 : DifferentiableAt ℂ (fun z => α (vOf z)) z :=
    (hasDerivAt_α_im (im_vOf_ne hx)).differentiableAt.comp z h1
  exact h1.add (h2.const_mul _)

lemma differentiableAt_PN (t : ℝ) (N : ℕ) (w : ℂ) : DifferentiableAt ℂ (PN t N) w := by
  have e : PN t N = LSeries (pf t N) := funext (PN_eq_LSeries t N)
  rw [e]
  exact (LSeries_eventually_diff (abscissa_pf_lt t N w.re)).self_of_nhds

lemma differentiableAt_Eerr (t : ℝ) (N : ℕ) {z : ℂ} (hz : 1 < z.im) (hx : z.re ≠ 0) :
    DifferentiableAt ℂ (Eerr t N) z := by
  have hF : DifferentiableAt ℂ (Fq t) z :=
    (differentiable_H t z).div (hasDerivAt_Bt t hz).differentiableAt (Bt_ne_zero t hz)
  have hP : DifferentiableAt ℂ (fun z => PN t N (sB t z)) z :=
    (differentiableAt_PN t N _).comp z (differentiableAt_sB t hz)
  have hR : DifferentiableAt ℂ (fun z => gam t z * PN t N (sA t z)) z :=
    (hasDerivAt_gam t hx).differentiableAt.mul ((differentiableAt_PN t N _).comp z (differentiableAt_sA t hx))
  exact (hF.sub hP).sub hR

lemma eventually_one_lt_im {z₀ : ℂ} (hz : 1 < z₀.im) : ∀ᶠ z in 𝓝 z₀, 1 < z.im :=
  continuous_im.continuousAt.eventually (lt_mem_nhds hz)

lemma eventually_one_lt_re_sB (t : ℝ) {z₀ : ℂ} (hz : 1 < z₀.im) (hs : 1 < (sB t z₀).re) :
    ∀ᶠ z in 𝓝 z₀, 1 < (sB t z).re :=
  (continuous_re.continuousAt.comp (differentiableAt_sB t hz).continuousAt).eventually (lt_mem_nhds hs)

lemma zeta_diff_of_re {w : ℂ} (hw : 1 < w.re) : DifferentiableAt ℂ riemannZeta w :=
  differentiableAt_riemannZeta (by rintro rfl; simp at hw)

lemma zeta_ne_of_re {w : ℂ} (hw : 1 < w.re) : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw

/-- First and second derivatives of a sum of three functions holomorphic near `z₀`. -/
lemma deriv_add3 {f g h : ℂ → ℂ} {z₀ : ℂ} (hf : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g z) (hh : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ h z) :
    deriv (fun z => f z + g z + h z) z₀ = deriv f z₀ + deriv g z₀ + deriv h z₀ ∧
    deriv (deriv fun z => f z + g z + h z) z₀ =
      deriv (deriv f) z₀ + deriv (deriv g) z₀ + deriv (deriv h) z₀ := by
  have e : deriv (fun z => f z + g z + h z) =ᶠ[𝓝 z₀] fun z => deriv f z + deriv g z + deriv h z := by
    filter_upwards [hf, hg, hh] with z a b c
    exact ((a.hasDerivAt.add b.hasDerivAt).add c.hasDerivAt).deriv
  refine ⟨e.self_of_nhds, ?_⟩
  rw [e.deriv_eq]
  have af := (analyticAt_of_eventually hf).deriv.differentiableAt
  have ag := (analyticAt_of_eventually hg).deriv.differentiableAt
  have ah := (analyticAt_of_eventually hh).deriv.differentiableAt
  exact ((af.hasDerivAt.add ag.hasDerivAt).add ah.hasDerivAt).deriv

/-! ### The disk lies in `Im z > 1`, `Re z > 0` -/

lemma mem_ball_im {z₀ z : ℂ} (hz : z ∈ closedBall z₀ (1 / 20)) : z₀.im - 1 / 20 ≤ z.im := by
  have h := abs_im_le_norm (z - z₀)
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [sub_im] at h
  linarith [neg_abs_le (z.im - z₀.im)]

lemma mem_ball_re {z₀ z : ℂ} (hz : z ∈ closedBall z₀ (1 / 20)) : z₀.re - 1 / 20 ≤ z.re := by
  have h := abs_re_le_norm (z - z₀)
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [sub_re] at h
  linarith [neg_abs_le (z.re - z₀.re)]

/-! ### The assembly at one point -/

/-- **HB's Prop. two-density at one point, every number a stated input** (main.tex:1065-1185).
At `z₀` with `Im z₀ > 1 + 1/20`, `Re z₀ > 1/20`, cutoff `N`, and

* approximation: `|E(z₀)| ≤ η₀`, `|E| ≤ 2·10⁻⁶` on `closedBall z₀ (1/20)` (`ApproxDisk`);
* perturbation (D4c-4b): `t ≤ t⁺`, `u, u₈ ≤ Re s_B(z₀)`, `1 < u₈`, `1 < u`, `N₁ ≤ N`, heat gain for
  `N₁ < n ≤ N`, `|s_B'| ≤ c₁`, `|s_B'|² ≤ c₂`, `|s_B''| ≤ κ_s`;
* reflected sum (D4c-4d-2): `σ_A ≤ Re s_A(z₀)`, `|s_A'| ≤ c_{A1}`, `|s_A'|² ≤ c_{A2}`, `|s_A''| ≤ κ_A`,
  `|γ⁽ʲ⁾(z₀)| ≤ G_j`;
* normalizer: `A ≤ −Im B'/B`, `|(B'/B)'| + |s_B''| ψ ≤ κ`;
* budget: `e₀ ≥ δ₀ + G₀A₀ + η₀`, `e₁ ≥ c₁δ₁ + (G₁A₀ + G₀c_{A1}A₁) + η₁`,
  `e₂ ≥ c₂δ₂ + κ_sδ₁ + (G₂A₀ + 2G₁c_{A1}A₁ + G₀(c_{A2}A₂ + κ_AA₁)) + η₂` (`η₁ = 4·10⁻⁵`, `η₂ = 16·10⁻⁴` by
  Cauchy), and `ε₀ ≥ Ze₀`, `ε₀ < 1`, `ε₁ ≥ Z(e₁ + c₁ψe₀)`, `ε₂ ≥ Z(e₂ + 2c₁ψe₁ + (κ_sψ + c₂(ψ₂+ψ²))e₀)`
  with `Z = Zs u`, `ψ = psiS u`, `ψ₂ = psi2S u`;

`S = −Im L_t(z₀) ≥ A − c₁ψ − ε₁/(1−ε₀)` and `∂_pS = −Re L_t'(z₀) ≤ c₂ψ₂ + ε₂/(1−ε₀) + (ε₁/(1−ε₀))² + κ`. -/
theorem twoDensity_point {t : ℝ} {N N1 : ℕ} {z₀ : ℂ} (ht : 0 ≤ t) (him : 1 + 1 / 20 < z₀.im)
    (hre : 1 / 20 < z₀.re)
    {tp u u8 σA c1 c2 κs cA1 cA2 κA G0 G1 G2 A κ η0 e0 e1 e2 ε0 ε1 ε2 : ℝ}
    (hE0 : ‖Eerr t N z₀‖ ≤ η0) (hEb : ∀ z ∈ closedBall z₀ (1 / 20), ‖Eerr t N z‖ ≤ 2 / 10 ^ 6)
    (htp : t ≤ tp) (hu : u ≤ (sB t z₀).re) (hu8 : u8 ≤ (sB t z₀).re) (h1 : 1 < u8) (h1u : 1 < u)
    (hN : N1 ≤ N) (hgain : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ (sB t z₀).re - u8)
    (hs1 : ‖deriv (sB t) z₀‖ ≤ c1) (hs1sq : ‖deriv (sB t) z₀‖ ^ 2 ≤ c2)
    (hs2 : ‖deriv (deriv (sB t)) z₀‖ ≤ κs)
    (hσA : σA ≤ (sA t z₀).re) (ha1 : ‖deriv (sA t) z₀‖ ≤ cA1) (ha1sq : ‖deriv (sA t) z₀‖ ^ 2 ≤ cA2)
    (ha2 : ‖deriv (deriv (sA t)) z₀‖ ≤ κA)
    (hG0 : ‖gam t z₀‖ ≤ G0) (hG1 : ‖deriv (gam t) z₀‖ ≤ G1) (hG2 : ‖deriv (deriv (gam t)) z₀‖ ≤ G2)
    (hA : A ≤ -(logDeriv (Bt t) z₀).im)
    (hκ : ‖deriv (logDeriv (Bt t)) z₀‖ + ‖deriv (deriv (sB t)) z₀‖ * psiS u ≤ κ)
    (he0 : Dj tp u u8 N1 0 + G0 * Aj t N σA 0 + η0 ≤ e0)
    (he1 : c1 * Dj tp u u8 N1 1 + (G1 * Aj t N σA 0 + G0 * (cA1 * Aj t N σA 1)) + 4 / 10 ^ 5 ≤ e1)
    (he2 : c2 * Dj tp u u8 N1 2 + κs * Dj tp u u8 N1 1 +
      (G2 * Aj t N σA 0 + 2 * (G1 * (cA1 * Aj t N σA 1)) + G0 * (cA2 * Aj t N σA 2 + κA * Aj t N σA 1))
        + 16 / 10 ^ 4 ≤ e2)
    (hε0 : Zs u * e0 ≤ ε0) (hε0' : ε0 < 1) (hε1 : Zs u * (e1 + c1 * psiS u * e0) ≤ ε1)
    (hε2 : Zs u * (e2 + 2 * (c1 * psiS u) * e1 + (κs * psiS u + c2 * (psi2S u + psiS u ^ 2)) * e0) ≤ ε2) :
    A - c1 * psiS u - ε1 / (1 - ε0) ≤ -(L t z₀).im ∧
    -(deriv (L t) z₀).re ≤ c2 * psi2S u + ε2 / (1 - ε0) + (ε1 / (1 - ε0)) ^ 2 + κ := by
  -- the region
  have him1 : 1 < z₀.im := by linarith
  have hre0 : z₀.re ≠ 0 := by intro h; rw [h] at hre; norm_num at hre
  have evim := eventually_one_lt_im him1
  have evre := re_ne_eventually hre0
  have hsB1 : 1 < (sB t z₀).re := by linarith
  have evsB := eventually_one_lt_re_sB t him1 hsB1
  -- holomorphy near z₀
  have dsB : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (sB t) z := evim.mono fun z hz => differentiableAt_sB t hz
  have dsA : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (sA t) z := evre.mono fun z hz => differentiableAt_sA t hz
  have dgam : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (gam t) z :=
    evre.mono fun z hz => (hasDerivAt_gam t hz).differentiableAt
  have dB : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (Bt t) z :=
    evim.mono fun z hz => (hasDerivAt_Bt t hz).differentiableAt
  have dζ : ∀ᶠ w in 𝓝 (sB t z₀), DifferentiableAt ℂ riemannZeta w :=
    (continuous_re.continuousAt.eventually (lt_mem_nhds hsB1)).mono fun w hw => zeta_diff_of_re hw
  have dP : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun z => PN t N (sB t z) - riemannZeta (sB t z)) z := by
    filter_upwards [evim, evsB] with z hz hs
    exact ((differentiableAt_PN t N _).comp z (differentiableAt_sB t hz)).sub
      ((zeta_diff_of_re hs).comp z (differentiableAt_sB t hz))
  have dR : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun z => gam t z * PN t N (sA t z)) z := by
    filter_upwards [evre] with z hz
    exact (hasDerivAt_gam t hz).differentiableAt.mul ((differentiableAt_PN t N _).comp z (differentiableAt_sA t hz))
  have dE : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (Eerr t N) z := by
    filter_upwards [evim, evre] with z hz hx
    exact differentiableAt_Eerr t N hz hx
  have dT : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (Tq t) z := by
    rw [Tq_eq t N]
    filter_upwards [dP, dR, dE] with z a b c
    exact (a.add b).add c
  -- bounds on the three pieces
  obtain ⟨p0, p1, p2⟩ := perturb_delta dsB ht htp hu hu8 h1 hN hgain hs1 hs1sq hs2
  obtain ⟨r0, r1, r2⟩ := reflect_bounds (N := N) dgam dsA hσA ha1 ha1sq ha2 hG0 hG1 hG2
  have hEon : DifferentiableOn ℂ (Eerr t N) (closedBall z₀ (1 / 20)) := fun z hz =>
    (differentiableAt_Eerr t N (by linarith [mem_ball_im hz]) (by
      have := mem_ball_re hz; intro h; rw [h] at this; linarith)).differentiableWithinAt
  obtain ⟨q1, q2⟩ := cauchy_eta hEon hEb
  obtain ⟨d1, d2⟩ := deriv_add3 dP dR dE
  have eT : Tq t z₀ = (PN t N (sB t z₀) - riemannZeta (sB t z₀)) + gam t z₀ * PN t N (sA t z₀)
      + Eerr t N z₀ := by rw [Tq_eq t N]
  have T0 : ‖Tq t z₀‖ ≤ e0 := by
    rw [eT]
    refine (norm_add₃_le).trans (le_trans ?_ he0)
    simp only [Dj, Aj] at *
    exact add_le_add (add_le_add p0 r0) hE0
  have T1 : ‖deriv (Tq t) z₀‖ ≤ e1 := by
    rw [Tq_eq t N, d1]
    refine (norm_add₃_le).trans (le_trans ?_ he1)
    simp only [Dj, Aj] at *
    exact add_le_add (add_le_add p1 r1) q1
  have T2 : ‖deriv (deriv (Tq t)) z₀‖ ≤ e2 := by
    rw [Tq_eq t N, d2]
    refine (norm_add₃_le).trans (le_trans ?_ he2)
    simp only [Dj, Aj] at *
    exact add_le_add (add_le_add p2 r2) q2
  -- division by ζ (D4c-2)
  have hζ0 : riemannZeta (sB t z₀) ≠ 0 := zeta_ne_of_re hsB1
  obtain ⟨ε0b, ε1b, ε2b⟩ := eps_bounds dT dsB dζ hζ0 T0 T1 T2 (norm_inv_zeta_le h1u hu) hs1 hs1sq hs2
    (norm_logDeriv_zeta_le h1u hu) (norm_deriv_logDeriv_zeta_le h1u hu)
  -- H_t = B_t ζ(s_B)(1 + ε) near z₀
  have hH : ∀ᶠ z in 𝓝 z₀, H t z = Bt t z * riemannZeta (sB t z) *
      (1 + Tq t z * (riemannZeta (sB t z))⁻¹) := by
    filter_upwards [evim, evsB] with z hz hs
    have hb := Bt_ne_zero t hz
    have hz' := zeta_ne_of_re hs
    simp only [Tq, Fq]
    field_simp
    ring
  have dε : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun z => Tq t z * (riemannZeta (sB t z))⁻¹) z := by
    filter_upwards [dT, evim, evsB] with z a hz hs
    exact a.mul (((zeta_diff_of_re hs).comp z (differentiableAt_sB t hz)).inv (zeta_ne_of_re hs))
  have core := twoDensity_core hH dB dsB dζ dε (Bt_ne_zero t him1) hζ0 hA hs1 hs1sq
    (norm_logDeriv_zeta_le h1u hu) (norm_deriv_logDeriv_zeta_le h1u hu)
    (ε0b.trans hε0) hε0' (ε1b.trans hε1) (ε2b.trans hε2) hκ
  have eL : L t = logDeriv (H t) := funext fun z => (logDeriv_apply _ _).symm
  rw [eL]
  exact core

/-! ### HB's approximation, as a named hypothesis -/

/-- **Named hypothesis (NOT proved): HB's fixed-cutoff approximation on the disk** (main.tex:1104-1109, from
Lemma approx main.tex:230-238 with the cutoff frozen at `N₀ = N(z₀)`): for `0 ≤ t ≤ 1/5`, `x ≥ X`, `z₀ = x + ip`,
`|E(z₀)| < 10⁻⁶` and `|E(z)| < 2·10⁻⁶` for `|z − z₀| ≤ 1/20`. (Stated with `≤`, weaker than HB's `<`.) -/
def ApproxDisk (X : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ x : ℝ, X ≤ x →
    ‖Eerr t (Nz t x) ⟨x, p⟩‖ ≤ 1 / 10 ^ 6 ∧
    ∀ z ∈ closedBall (⟨x, p⟩ : ℂ) (1 / 20), ‖Eerr t (Nz t x) z‖ ≤ 2 / 10 ^ 6

/-- `ApproxDisk X` gives `twoDensity_point`'s approximation inputs at `z₀ = x + ip`, `N = N(z₀)`, `η₀ = 10⁻⁶`. -/
lemma approxDisk_at {X : ℝ} (h : ApproxDisk X) {t x : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 5)) (hx : X ≤ x) :
    ‖Eerr t (Nz t x) ⟨x, p⟩‖ ≤ 1 / 10 ^ 6 ∧
    ∀ z ∈ closedBall (⟨x, p⟩ : ℂ) (1 / 20), ‖Eerr t (Nz t x) z‖ ≤ 2 / 10 ^ 6 := h t ht x hx

/-- The centre `x + ip` (`p = 61/20`) satisfies `twoDensity_point`'s region conditions once `x > 1/20`. -/
lemma centre_ok {x : ℝ} (hx : 1 / 20 < x) : 1 + 1 / 20 < (⟨x, p⟩ : ℂ).im ∧ 1 / 20 < (⟨x, p⟩ : ℂ).re := by
  refine ⟨?_, hx⟩
  show 1 + 1 / 20 < p
  norm_num [p]

end DbnConverse.HeatFlow.Assembly
