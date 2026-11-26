import DbnConverse.HeatFlowRSShift

/-!
# Heat-flow rung D4d-8b, step R4: the Riemann–Siegel formula `RSFormula`, proved

Route: `heatflow-r1-2026-11-12/d4d/SCOPE_D4d8b.md` (own). With `K(s) = ∫_0^∞ y^{s−1} e^{−πy²}/(e^{πωy} − e^{−πωy}) dy`
(`ω = e^{iπ/4}`), for `Re s > 2`:

* R2 (`Mellin.gamma_mul_IN_eq`) and `x = 2πy`: `Γ(s)(ζ(s) − I_0(s)) = ω^s (2π)^s K(s)`;
* R3 (`RSShift.IN_ray`) at `s' = 1 − s̄` (`Re s' < −1`), conjugated: `I_0*(1 − s) = (e^{−iπs/4} + e^{3iπs/4}) K(s)`;
* the reflection formula (Mathlib `Gammaℝ_div_Gammaℝ_one_sub`): `𝓜(s)(2π)^s/Γ(s) = 2cos(πs/2) 𝓜(1 − s)`, and
  `ω^s · 2cos(πs/2) = e^{−iπs/4} + e^{3iπs/4}`;

so `ξ(s)/8 = 𝓜(s)ζ(s) = R₀₀(s) + R₀₀*(1 − s)` on `Re s > 2`, `s ∉ ℤ`. Both sides are holomorphic on the connected
open set `ℂ \ ℤ` (`ξ` entire, `I_0` entire), so the identity theorem gives

* `rsFormula : RSFormula` — Titchmarsh (2.10.6) / Polymath (xio), for every `s ∉ ℤ`;
* `approxDisk_of_props_rs`, `deBruijnNewmanConstant_le_heatFlow_of_approxProps_rs` — D4c-5c's `Λ ≤ 0.13963` chain
  with `RSFormula` and `RSResidues` both discharged (left: `AriasRS`, `RemainderFromArias` and the chain's own inputs).

No hypotheses, standard axioms.
-/

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.RSForm

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Residues
  DbnConverse.HeatFlow.Mordell DbnConverse.HeatFlow.Mellin DbnConverse.HeatFlow.RSShift DbnConverse.HeatFlow

/-! ### `ω`, `ω̄` -/

lemma conj_om : conj om = omb := by
  rw [om_eq, omb_eq]; simp [Complex.conj_ofReal, map_ofNat]; ring

lemma I_mul_omb : I * omb = om := by
  rw [om_eq, omb_eq]; linear_combination (-(hh : ℂ)) * Complex.I_sq

lemma om_cpow (s : ℂ) : om ^ s = cexp (π / 4 * I * s) := by
  rw [cpow_def_of_ne_zero om_ne_zero, log_om]

/-! ### The kernel `k(y) = e^{−πy²}/(e^{πωy} − e^{−πωy})` -/

/-- `k(y) = e^{−πy²}/(e^{πωy} − e^{−πωy})`. -/
abbrev kR (y : ℝ) : ℂ := cexp (-(π * (y : ℂ) ^ 2)) / (cexp (π * om * y) - cexp (-(π * om * y)))

lemma hK_om_real (x : ℝ) :
    hK (om * x) = cexp (-(π * (x : ℂ) ^ 2)) / (cexp (π * I * (om * x)) - cexp (-(π * I * (om * x)))) := by
  unfold hK
  congr 2
  rw [mul_pow, om_sq]; ring_nf; rw [Complex.I_sq]; ring

/-- `conj h(ωx) = −k(x)`. -/
lemma conj_hK (x : ℝ) : conj (hK (om * x)) = -kR x := by
  rw [hK_om_real, map_div₀, map_sub, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_conj]
  have h1 : conj (-(π * (x : ℂ) ^ 2)) = -(π * (x : ℂ) ^ 2) := by
    simp [Complex.conj_ofReal]
  have h2 : conj ((π : ℂ) * I * (om * x)) = -(π * om * x) := by
    rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, conj_om,
      ← I_mul_omb]; ring
  have h3 : conj (-((π : ℂ) * I * (om * x))) = π * om * x := by rw [map_neg, h2, neg_neg]
  rw [h1, h2, h3, kR, ← neg_sub, div_neg]

lemma geom_aux (a : ℂ) (h : cexp a - cexp (-a) ≠ 0) :
    cexp (-a) / (1 - cexp (-a) * cexp (-a)) = 1 / (cexp a - cexp (-a)) := by
  have e : cexp (-a) * cexp a = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hden : (1 : ℂ) - cexp (-a) * cexp (-a) ≠ 0 := by
    intro h0; apply h
    have h1 : cexp (-a) * (cexp a - cexp (-a)) = 1 - cexp (-a) * cexp (-a) := by linear_combination e
    rw [h0] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (Complex.exp_ne_zero _)
    · exact h2
  rw [div_eq_div_iff hden h]
  linear_combination e

/-- the Gaussian piece of R2 at `x = 2πy` is `k(y)`. -/
lemma Bk_two_pi {y : ℝ} (hy : 0 < y) : Bk (2 * π * y) = kR y := by
  have hx : 0 < 2 * π * y := by positivity
  have hq := q_ne_one hx
  have harg : I * (-(((2 * π * y : ℝ) : ℂ) * om)) ^ 2 / (4 * π) + -(((2 * π * y : ℝ) : ℂ) * om) / 2 =
      -(π * (y : ℂ) ^ 2) + -(π * om * y) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    rw [neg_sq, mul_pow, om_sq]
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  have hq' : cexp (-(((2 * π * y : ℝ) : ℂ) * om)) = cexp (-(π * om * y)) * cexp (-(π * om * y)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hne : cexp (π * om * y) - cexp (-(π * om * y)) ≠ 0 := by
    intro h
    apply hq
    rw [hq']
    have : cexp (-(π * om * y)) = cexp (π * om * y) := (sub_eq_zero.1 h).symm
    nth_rw 2 [this]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  unfold Bk kR
  rw [harg, Complex.exp_add, hq', mul_div_assoc, geom_aux _ hne, mul_one_div]

/-- `∫_0^∞ x^{s−1} B(x) dx = (2π)^s K(s)`. -/
lemma integral_Bk (s : ℂ) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Bk x =
      (2 * (π : ℂ)) ^ s * ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * kR y := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hc := integral_comp_mul_left_Ioi (fun x : ℝ => (x : ℂ) ^ (s - 1) * Bk x) 0 h2π
  rw [mul_zero] at hc
  have hmain : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Bk x =
      (2 * π : ℝ) • ∫ y in Ioi (0 : ℝ), ((2 * π * y : ℝ) : ℂ) ^ (s - 1) * Bk (2 * π * y) := by
    rw [hc, smul_smul, mul_inv_cancel₀ h2π.ne', one_smul]
  rw [hmain, setIntegral_congr_fun measurableSet_Ioi (fun y hy => by
    rw [Bk_two_pi hy, show ((2 * π * y : ℝ) : ℂ) = ((2 * π : ℝ) : ℂ) * (y : ℂ) by push_cast; ring,
      Complex.mul_cpow_ofReal_nonneg h2π.le (le_of_lt hy), mul_assoc]),
    integral_const_mul, Complex.real_smul, ← mul_assoc]
  congr 1
  have h0 : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2π.ne'
  rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring]
  conv_rhs => rw [show s = (s - 1) + 1 by ring, Complex.cpow_add _ _ h0, Complex.cpow_one]
  ring

/-! ### The conjugated term, from R3 -/

lemma conj_cpow_real {x : ℝ} (hx : 0 < x) (n : ℂ) : conj ((x : ℂ) ^ n) = (x : ℂ) ^ (conj n) := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

/-- **R3 conjugated** (`Re s > 2`): `I_0*(1 − s) = (e^{−iπs/4} + e^{3iπs/4}) K(s)`. -/
theorem starF_IN {s : ℂ} (hs : 2 < s.re) :
    starF (IN 0) (1 - s) = (cexp (-(π / 4 * I) * s) + cexp (3 * π / 4 * I * s)) *
      ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * kR y := by
  set s' := conj (1 - s) with hs'
  have hre : s'.re < -1 := by simp [s']; linarith
  have hcs : conj s' = 1 - s := by simp [s']
  unfold starF
  rw [← hs', IN_ray hre, map_mul, map_mul, map_neg, conj_om, map_sub, ← integral_conj]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
    rw [map_mul, conj_cpow_real hx, conj_hK, map_neg, hcs]),
    ← Complex.exp_conj, ← Complex.exp_conj]
  have e1 : conj (-((π : ℂ) / 4 * I) * s') = π / 4 * I * (1 - s) := by
    simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, hcs]; ring
  have e2 : conj (3 * (π : ℂ) / 4 * I * s') = -(3 * π / 4 * I * (1 - s)) := by
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, hcs]; ring
  rw [e1, e2]
  have f1 : omb * cexp (π / 4 * I * (1 - s)) = cexp (-(π / 4 * I) * s) := by
    rw [← Complex.exp_add]; congr 1; ring
  have f2 : omb * cexp (-(3 * π / 4 * I * (1 - s))) = -cexp (3 * π / 4 * I * s) := by
    rw [← Complex.exp_add, show -((π : ℂ) / 4 * I) + -(3 * π / 4 * I * (1 - s)) =
      3 * π / 4 * I * s - π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have hneg : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-(1 - s)) * -kR x =
      -∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * kR y := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [neg_sub]; ring
  rw [hneg]
  linear_combination (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * kR y) * (f1 - f2)

/-! ### Gamma bookkeeping -/

lemma Mcal_eq (s : ℂ) : Mcal s = s * (s - 1) / 16 * Gammaℝ s := by
  rw [Mcal, Gammaℝ_def]; ring

lemma conj_Mcal (z : ℂ) : conj (Mcal (conj z)) = Mcal z := by
  have hπ : ((π : ℝ) : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm
  unfold Mcal
  have h1 : (π : ℂ) ^ (-conj z / 2) = conj ((π : ℂ) ^ (-z / 2)) := by
    rw [show -conj z / 2 = conj (-z / 2) by simp [map_div₀, map_ofNat], Complex.cpow_conj _ _ hπ, Complex.conj_ofReal]
  have h2 : Gamma (conj z / 2) = conj (Gamma (z / 2)) := by
    rw [show conj z / 2 = conj (z / 2) by simp [map_div₀, map_ofNat], Complex.Gamma_conj]
  rw [h1, h2]
  simp only [map_mul, map_div₀, map_sub, map_one, map_ofNat, Complex.conj_conj]

/-- `ω^s · 2cos(πs/2) = e^{−iπs/4} + e^{3iπs/4}`. -/
lemma om_two_cos (s : ℂ) :
    om ^ s * (2 * Complex.cos (π * s / 2)) = cexp (-(π / 4 * I) * s) + cexp (3 * π / 4 * I * s) := by
  rw [om_cpow, Complex.cos, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Complex.exp_add, ← Complex.exp_add]
  rw [add_comm]
  congr 2 <;> ring

/-- **The reflection formula in `𝓜` form**: `𝓜(s)(2π)^s = 2cos(πs/2) 𝓜(1 − s) Γ(s)` for `s ∉ ℤ`. -/
lemma Mcal_reflect {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) :
    Mcal s * (2 * (π : ℂ)) ^ s = Mcal (1 - s) * (2 * Complex.cos (π * s / 2)) * Gamma s := by
  have hodd : ∀ n : ℕ, s ≠ -(2 * n + 1) := fun n h => hs (-(2 * n + 1)) (by rw [h]; push_cast; ring)
  have h1 : Gammaℝ (1 - s) ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hs (2 * n + 1) (by push_cast; linear_combination -hn)
  have hd := Gammaℝ_div_Gammaℝ_one_sub hodd
  rw [div_eq_iff h1, Gammaℂ_def] at hd
  have h2π : (2 * (π : ℂ)) ^ s * (2 * (π : ℂ)) ^ (-s) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    exact Complex.cpow_ne_zero_iff.2 (Or.inl (by simp [Real.pi_ne_zero]))
  rw [Mcal_eq, Mcal_eq, hd]
  linear_combination (s * (s - 1) / 16 * 2 * Gamma s * Complex.cos (π * s / 2) * Gammaℝ (1 - s)) * h2π

/-! ### `Re s > 2` -/

lemma xi_div_eight {s : ℂ} (hs : 1 < s.re) : DeBruijnNewman.xi s / 8 = Mcal s * riemannZeta s := by
  rw [DbnConverse.Dobner.xi_eq_gam_mul_zeta hs, DbnConverse.Dobner.gam, Mcal_eq]; ring

theorem rsFormula_re {s : ℂ} (hs : 2 < s.re) (hz : ∀ m : ℤ, s ≠ m) :
    DeBruijnNewman.xi s / 8 = R0 0 s + starF (R0 0) (1 - s) := by
  have hs1 : 1 < s.re := by linarith
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hR2 := gamma_mul_IN_eq hs1
  rw [integral_Bk] at hR2
  set K := ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * kR y
  have hz' : Gamma s * (riemannZeta s - IN 0 s) = om ^ s * ((2 * (π : ℂ)) ^ s * K) := by
    rw [mul_sub, hR2]; ring
  have hstar : starF (R0 0) (1 - s) = Mcal (1 - s) * starF (IN 0) (1 - s) := by
    unfold starF R0
    rw [map_mul, ← conj_Mcal (1 - s)]
  rw [hstar, starF_IN hs, ← om_two_cos, xi_div_eight hs1, R0]
  have hM := Mcal_reflect hz
  -- `𝓜(s)(ζ − I_0) = 𝓜(1 − s) ω^s 2cos(πs/2) K`
  have key : Mcal s * (riemannZeta s - IN 0 s) * Gamma s =
      Mcal (1 - s) * (om ^ s * (2 * Complex.cos (π * s / 2)) * K) * Gamma s := by
    calc Mcal s * (riemannZeta s - IN 0 s) * Gamma s
        = Mcal s * (Gamma s * (riemannZeta s - IN 0 s)) := by ring
      _ = om ^ s * K * (Mcal s * (2 * (π : ℂ)) ^ s) := by rw [hz']; ring
      _ = _ := by rw [hM]; ring
  have key' := mul_right_cancel₀ hΓ key
  linear_combination key'

/-! ### Continuation to `ℂ \ ℤ` -/

/-- `ℂ \ ℤ`. -/
abbrev Unz : Set ℂ := {s : ℂ | ∀ m : ℤ, s ≠ m}

lemma Unz_eq : Unz = (range ((↑) : ℤ → ℂ))ᶜ := by
  ext s; simp [Unz, eq_comm]

lemma isOpen_Unz : IsOpen Unz := by
  rw [Unz_eq, isOpen_compl_iff]
  have hce : Topology.IsClosedEmbedding (fun m : ℤ => ((m : ℝ) : ℂ)) :=
    Complex.isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real
  have := hce.isClosed_range
  have e : (fun m : ℤ => ((m : ℝ) : ℂ)) = ((↑) : ℤ → ℂ) := by funext m; push_cast; rfl
  rwa [e] at this

lemma isPreconnected_Unz : IsPreconnected Unz := by
  rw [Unz_eq]
  exact ((countable_range _).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected

lemma differentiableAt_Mcal' {p : ℂ} (hp : ∀ m : ℤ, p ≠ m) : DifferentiableAt ℂ Mcal p := by
  have hG : DifferentiableAt ℂ (fun p : ℂ => Gamma (p / 2)) p := by
    refine (Complex.differentiableAt_Gamma _ fun m h => ?_).comp p (by fun_prop)
    exact hp (-(2 * m)) (by push_cast; linear_combination 2 * h)
  have hpi : DifferentiableAt ℂ (fun p : ℂ => (π : ℂ) ^ (-p / 2)) p :=
    (by fun_prop : DifferentiableAt ℂ (fun p : ℂ => -p / 2) p).const_cpow
      (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have hpoly : DifferentiableAt ℂ (fun p : ℂ => p * (p - 1) / 16) p := by fun_prop
  exact (hpoly.mul hpi).mul hG

lemma differentiableAt_R0 {p : ℂ} (hp : ∀ m : ℤ, p ≠ m) : DifferentiableAt ℂ (R0 0) p :=
  (differentiableAt_Mcal' hp).mul (Shift.differentiable_IN 0 p)

lemma differentiableAt_rhs {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) :
    DifferentiableAt ℂ (fun s => R0 0 s + starF (R0 0) (1 - s)) s := by
  have h1 : ∀ m : ℤ, conj (1 - s) ≠ m := fun m h => hs (1 - m) (by
    have := congrArg conj h
    rw [Complex.conj_conj, map_intCast] at this
    push_cast; linear_combination -this)
  have h2 := (differentiableAt_R0 h1).conj_conj
  rw [Complex.conj_conj] at h2
  have h3 : DifferentiableAt ℂ (fun s => starF (R0 0) (1 - s)) s :=
    h2.comp s (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 1 - s) s)
  exact (differentiableAt_R0 hs).add h3

/-- **The Riemann–Siegel formula, proved** (Titchmarsh (2.10.6), Polymath (xio)):
for every `s ∉ ℤ`, `ξ(s)/8 = R₀₀(s) + R₀₀*(1 − s)`. -/
theorem rsFormula : RSFormula := by
  intro s hs
  have hf : AnalyticOnNhd ℂ (fun s => DeBruijnNewman.xi s / 8) Unz :=
    DifferentiableOn.analyticOnNhd (fun p _ =>
      ((DeBruijnNewman.differentiable_xi p).div_const 8).differentiableWithinAt) isOpen_Unz
  have hg : AnalyticOnNhd ℂ (fun s => R0 0 s + starF (R0 0) (1 - s)) Unz :=
    DifferentiableOn.analyticOnNhd (fun p hp => (differentiableAt_rhs hp).differentiableWithinAt) isOpen_Unz
  have h0 : (5 / 2 : ℂ) ∈ Unz := fun m h => by
    have := congrArg Complex.re h
    simp at this
    have h5 : ((5 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h5
    omega
  have hev : (fun s => DeBruijnNewman.xi s / 8) =ᶠ[𝓝 (5 / 2 : ℂ)] fun s => R0 0 s + starF (R0 0) (1 - s) := by
    have hre : {s : ℂ | 2 < s.re} ∈ 𝓝 (5 / 2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hre, isOpen_Unz.mem_nhds h0] with s h1 h2
    exact rsFormula_re h1 h2
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Unz h0 hev hs

/-! ### Glue: the `Λ ≤ 0.13963` chain with `RSFormula` and `RSResidues` discharged -/

/-- `ApproxDisk X` from the two named statements left on main (`AriasRS`, `RemainderFromArias`). -/
theorem approxDisk_of_props_rs (hAr : AriasRS) (hRA : RemainderFromArias) : Assembly.ApproxDisk PointBounds.X :=
  Residues.approxDisk_of_props_res rsFormula hAr hRA

/-- D4c-5c's `Λ ≤ 0.13963` with `RSFormula` and `RSResidues` discharged. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_approxProps_rs {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma PointBounds.X)
    (hAr : AriasRS) (hRA : RemainderFromArias)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Residues.deBruijnNewmanConstant_le_heatFlow_of_approxProps_res hb1 hb2 hb hhead rsFormula hAr hRA hs hk

end DbnConverse.HeatFlow.RSForm
