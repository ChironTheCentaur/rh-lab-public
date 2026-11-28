import HardyOmegaFC
set_option autoImplicit false
/-! PLANTED CONTROL: each plant must fail to compile (errors at lines 9, 13, 18, 22, 35, 38, 42, 57, 60, 63, 75, 77, 80, 83, 95, 97, 104, 106, 109, 111, 120, 121, 124, 125, 133, 135, 137, 139, 147, 151, 154, 155, 167, 169, 171, 172, 173); the true restatements must pass. -/
open DirichletDivisorProblem DirichletDivisorProblem.HardyD1 Filter Complex MeasureTheory
open scoped Real

-- the reduction must not transfer to the exponent 1/3 (Δ = O(x^{1/3}) is known, so this would be false)
theorem plant1 (h : LowerBoundD) : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 3)) :=
  divisor_error_hardy_of_lowerBound h

-- item 1 with the wrong constant 2γ+1 in place of 2γ−1
theorem plant2 {s : ℂ} (hs : 1 < s.re) : G s = riemannZeta s ^ 2 / s - (1 / (s - 1) ^ 2 +
    (2 * (Real.eulerMascheroniConstant : ℂ) + 1) / (s - 1)) := by
  rw [mellin_divisorError_of_one_lt hs, P]

-- Plancherel with π in place of 2π
theorem plant3 (h : QuarterBigO) {σ : ℝ} (hσ : 1 / 4 < σ) :
    ∫ t : ℝ, ‖G (σ + t * I)‖ ^ 2 = π * ∫ u, ‖phi σ u‖ ^ 2 := (plancherel_G h hσ).2

-- the continuation below 1/4 (the hypothesis O(x^{1/4}) does not give it)
theorem plant4 (h : QuarterBigO) {s : ℂ} (hs : 1 / 5 < s.re) : DifferentiableAt ℂ G s :=
  differentiableAt_G h hs

theorem true1 (h : LowerBoundD) : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) :=
  divisor_error_hardy_of_lowerBound h
theorem true2 {s : ℂ} (hs : 1 < s.re) : G s = riemannZeta s ^ 2 / s - (1 / (s - 1) ^ 2 +
    (2 * (Real.eulerMascheroniConstant : ℂ) - 1) / (s - 1)) := by
  rw [mellin_divisorError_of_one_lt hs, P]
theorem true3 (h : QuarterBigO) {σ : ℝ} (hσ : 1 / 4 < σ) :
    ∫ t : ℝ, ‖G (σ + t * I)‖ ^ 2 = 2 * π * ∫ u, ‖phi σ u‖ ^ 2 := (plancherel_G h hσ).2

-- D2 plants (namespace HardyD2): exponent 1−σ for 1/2−σ; ζ(s), ζ(1−s) swapped; D4 exponent −4σ+1 for −4σ
open DirichletDivisorProblem.HardyD2 in
theorem plant5 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 - s.re) / K ≤ ‖chi s‖ := norm_chi_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem plant6 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K * ‖riemannZeta s‖ ≤ ‖riemannZeta (1 - s)‖ := norm_zeta_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem plant7 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (-4 * s.re + 1) / (2 * K ^ 4) * ‖riemannZeta (1 - s)‖ ^ 4 ≤ ‖riemannZeta s ^ 2 / s‖ ^ 2 :=
  norm_zeta_sq_div_sq_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem true5 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K ≤ ‖chi s‖ := norm_chi_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem true6 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K * ‖riemannZeta (1 - s)‖ ≤ ‖riemannZeta s‖ := norm_zeta_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem true7 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (-4 * s.re) / (2 * K ^ 4) * ‖riemannZeta (1 - s)‖ ^ 4 ≤ ‖riemannZeta s ^ 2 / s‖ ^ 2 :=
  norm_zeta_sq_div_sq_ge h0 h1 ht

-- D3 plants (namespace HardyD3): error constant 4 for 40; fourth moment T/8 for T/16; σ range down to 1/2
open DirichletDivisorProblem.HardyD3 in
theorem plant8 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : 1 ≤ T) :
    ‖(∫ t in T..2 * T, riemannZeta ((σ : ℂ) + t * I)) - T‖ ≤ 4 * T ^ ((3 : ℝ) / 4) := first_moment h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem plant9 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 8 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 4 := fourth_moment_ge h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem plant10 {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 16 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) - t * I)‖ ^ 4 := fourth_moment_ge_neg h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem true8 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : 1 ≤ T) :
    ‖(∫ t in T..2 * T, riemannZeta ((σ : ℂ) + t * I)) - T‖ ≤ 40 * T ^ ((3 : ℝ) / 4) := first_moment h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem true9 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 16 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 4 := fourth_moment_ge h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem true10 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 16 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) - t * I)‖ ^ 4 := fourth_moment_ge_neg h1 h2 hT
-- D4 plants (final statement and glue)
theorem plant11 : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 3)) :=
  divisor_error_hardy
theorem plant12 : ¬ (divisorError =O[atTop] fun x => x ^ ((1 : ℝ) / 4)) :=
  divisor_error_hardy
open DirichletDivisorProblem.HardyD4 in
theorem plant13 {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 4) (hi : Integrable (f ε)) : c ≤ ε * ∫ t, f ε t :=
  eps_mul_integral_ge h h' hi
open DirichletDivisorProblem.HardyD4 in
theorem plant14 {ε T : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 8) (hT : (80 : ℝ) ^ 3 ≤ T) :
    (2 * T) ^ (-4 * (1 / 4 + ε)) * T / (32 * HardyD2.K ^ 4) ≤ ∫ t in T..2 * T, f ε t := block_ge h h' hT
theorem true11 : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) :=
  divisor_error_hardy
theorem true12 : LowerBoundD := DirichletDivisorProblem.HardyD4.lowerBoundD
open DirichletDivisorProblem.HardyD4 in
theorem true13 {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 8) (hi : Integrable (f ε)) : c ≤ ε * ∫ t, f ε t :=
  eps_mul_integral_ge h h' hi
open DirichletDivisorProblem.HardyD4 in
theorem true14 {ε T : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 8) (hT : (80 : ℝ) ^ 4 ≤ T) :
    (2 * T) ^ (-4 * (1 / 4 + ε)) * T / (32 * HardyD2.K ^ 4) ≤ ∫ t in T..2 * T, f ε t := block_ge h h' hT
-- D0 plants (Dirichlet's O(√x))
theorem plant15 : divisorError =O[atTop] fun x => x ^ ((1 : ℝ) / 4) :=
  divisor_error_dirichlet
theorem plant16 {x : ℝ} (hx : 1 ≤ x) : |divisorError x| ≤ 13 * √x :=
  DirichletD0.abs_divisorError_le hx
theorem true15 : divisorError =O[atTop] fun x => Real.sqrt x :=
  divisor_error_dirichlet
theorem true16 {x : ℝ} (hx : 1 ≤ x) : |divisorError x| ≤ (13 + |2 * Real.eulerMascheroniConstant - 1|) * √x :=
  DirichletD0.abs_divisorError_le hx
-- C1 plants (circle reduction)
theorem plant17 (h : HardyC1.SmoothedVoronoiC) : ¬GaussCircleProblem.E =o[atTop] (fun r => √r * √r.log) :=
  HardyC1.error_not_isLittleO_of_smoothedVoronoi h
theorem plant18 (M Q : ℕ) (hQ : 0 < Q) (α : ℕ → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ M ∧ ∀ i < M, ∃ m : ℤ, |(q : ℝ) * α i - m| ≤ 1 / (2 * Q) := HardyC1.dirichlet_simul M Q hQ α
theorem plant19 {M : ℕ} (hM : 8 ≤ M) {δ : ℝ} (hδM : δ ^ 2 * M = 4) {R₂ : ℝ} {q : ℕ}
    (hq : ∀ i < M, ∃ m : ℤ, |(q : ℝ) * (R₂ * √((i : ℝ) + 1)) - m| ≤ 1 / 32) :
    ∑' k, HardyC1.w δ (q * R₂) k ≤ -(1 / 120) * ((M : ℝ) / 4) ^ (1/4 : ℝ) := HardyC1.main_sum_le hM hδM hq
theorem plant20 {M : ℕ} (hM : 8 ≤ M) {δ : ℝ} (hδM : δ ^ 2 * M = 4) :
    Real.exp (-π) * ((M:ℝ) / 2) ^ (1/4 : ℝ) ≤ ∑ k ∈ HardyC1.Aset M, HardyC1.v δ k := HardyC1.lower_sum hM hδM
theorem true17 (h : HardyC1.SmoothedVoronoiC) : ¬GaussCircleProblem.E =o[atTop] (fun r => √r * √√r.log) :=
  HardyC1.error_not_isLittleO_of_smoothedVoronoi h
theorem true18 (M Q : ℕ) (hQ : 0 < Q) (α : ℕ → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ M ∧ ∀ i < M, ∃ m : ℤ, |(q : ℝ) * α i - m| ≤ 1 / Q := HardyC1.dirichlet_simul M Q hQ α
-- C3 plants (disc Fourier transform)
open scoped FourierTransform
theorem plant21 (ρ : ℝ) (hρ : 0 < ρ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, (𝐞 (-inner ℝ x ξ) : ℂ) = ((ρ * HardyC3.I (ρ * ‖ξ‖) : ℝ) : ℂ) :=
  HardyC3.disc_ft ρ hρ ξ
theorem plant22 : HardyC3.I 0 = π / 2 := HardyC3.I_zero
theorem plant23 (ρ : ℝ) (hρ : 0 < ρ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, (𝐞 (-inner ℝ x ξ) : ℂ) = ((ρ ^ 2 * HardyC3.I ‖ξ‖ : ℝ) : ℂ) :=
  HardyC3.disc_ft ρ hρ ξ
theorem plant24 (t : ℝ) : |HardyC3.I t| ≤ π / 2 := HardyC3.abs_I_le t
theorem true19 (ρ : ℝ) (hρ : 0 < ρ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, (𝐞 (-inner ℝ x ξ) : ℂ) = ((ρ ^ 2 * HardyC3.I (ρ * ‖ξ‖) : ℝ) : ℂ) :=
  HardyC3.disc_ft ρ hρ ξ
theorem true20 : HardyC3.I 0 = π := HardyC3.I_zero
theorem true21 (t : ℝ) : |HardyC3.I t| ≤ π := HardyC3.abs_I_le t
-- C4 plants (asymptotic of I): wrong phase, wrong constant, wrong exponent, wrong branch of √(si)
theorem plant25 {t : ℝ} (ht : 1 ≤ t) :
    |HardyC3.I t - π⁻¹ * t ^ (-(3:ℝ) / 2) * Real.cos (2 * π * t - π / 4)| ≤ 40 * t ^ (-(5:ℝ) / 2) := HardyC4.abs_I_sub_main_le ht
theorem plant26 {t : ℝ} (ht : 1 ≤ t) :
    |HardyC3.I t - (2 * π)⁻¹ * t ^ (-(3:ℝ) / 2) * Real.cos (2 * π * t - 3 * π / 4)| ≤ 40 * t ^ (-(5:ℝ) / 2) := HardyC4.abs_I_sub_main_le ht
theorem plant27 {t : ℝ} (ht : 1 ≤ t) :
    |HardyC3.I t - π⁻¹ * t ^ (-(1:ℝ) / 2) * Real.cos (2 * π * t - 3 * π / 4)| ≤ 40 * t ^ (-(5:ℝ) / 2) := HardyC4.abs_I_sub_main_le ht
theorem plant28 {s : ℝ} (hs : 0 ≤ s) :
    HardyC4.csq (s * Complex.I) = ((√s : ℝ) : ℂ) * Complex.exp (-(π / 4) * Complex.I) := HardyC4.csq_mul_I hs
theorem true22 {t : ℝ} (ht : 1 ≤ t) :
    |HardyC3.I t - π⁻¹ * t ^ (-(3:ℝ) / 2) * Real.cos (2 * π * t - 3 * π / 4)| ≤ 40 * t ^ (-(5:ℝ) / 2) := HardyC4.abs_I_sub_main_le ht
theorem true23 : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    |HardyC3.I t - π⁻¹ * t ^ (-(3:ℝ) / 2) * Real.cos (2 * π * t - 3 * π / 4)| ≤ C * t ^ (-(5:ℝ) / 2) := HardyC4.I_asymp
-- C2 plants (Poisson for the smoothed count): wrong factor, wrong power of R+u, wrong lattice sum, wrong tail bound
theorem plant29 {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Summable (HardyC2.What δ R)) :
    ∫ u, HardyC1.phi δ u * (GaussCircleProblem.N (R + u) : ℝ) = 2 * ∑' k : ℤ × ℤ, HardyC2.What δ R k :=
  HardyC2.smoothed_poisson hδ hδ1 h
theorem plant30 {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Summable (HardyC2.What δ R)) :
    ∫ u, HardyC1.phi δ u * (GaussCircleProblem.N (R + u) : ℝ) = ∑' k : ℤ × ℤ,
      ∫ u, HardyC1.phi δ u * (if 0 < R + u then (R + u) * HardyC3.I ((R + u) * HardyC1.lnorm k) else 0) :=
  HardyC2.smoothed_poisson hδ hδ1 h
theorem plant31 {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ u, HardyC1.phi δ u * (GaussCircleProblem.N (R + u) : ℝ) = ∑' n : Fin 2 → ℤ, HardyC2.Wr δ (R + 1) (HardyC2.iv n) :=
  HardyC2.integral_phi_N hδ hδ1
theorem plant32 {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : HardyC2.G δ t ≤ 1 / 2 := HardyC2.G_le_one hδ t
theorem true24 {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Summable (HardyC2.What δ R)) :
    ∫ u, HardyC1.phi δ u * (GaussCircleProblem.N (R + u) : ℝ) = ∑' k : ℤ × ℤ, HardyC2.What δ R k :=
  HardyC2.smoothed_poisson hδ hδ1 h
theorem true25 {d : Type} [Fintype d] {f : C(d → ℝ, ℂ)}
    (hf : ∀ K : TopologicalSpace.Compacts (d → ℝ), Summable fun n : d → ℤ => ‖(HardyC2.tr f n).restrict K‖)
    (h_sum : Summable fun k : d → ℤ => ∫ x, HardyC2.ek k x * f x) :
    HasSum (fun k : d → ℤ => ∫ x, HardyC2.ek k x * f x) (∑' n : d → ℤ, f (HardyC2.iv n)) :=
  HardyC2.poisson_torus hf h_sum
-- C5/C6 plants: Gaussian exponent 2π for 4π, per-term constant 13 for 130, k = 0 tail 1 for 4, negated Prop,
-- FC wording with (log r)^{1/2} for (log r)^{1/4}
theorem plant33 {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∫ u, HardyC1.phi δ u * Real.cos (a * u + b) = Real.exp (-(δ ^ 2 * a ^ 2) / (2 * π)) * Real.cos b := HardyC5.integral_phi_cos hδ a b
theorem plant34 {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 2 ≤ R) {k : ℤ × ℤ} (hk : k ≠ 0) :
    |HardyC2.What δ R k - √R / π * HardyC1.w δ R k| ≤ 13 * (HardyC1.lnorm k ^ 2 * √(HardyC1.lnorm k))⁻¹ := HardyC5.abs_What_sub_le hδ hδ1 hR hk
theorem plant35 {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 2 ≤ R) :
    |HardyC2.What δ R 0 - π * ∫ u, HardyC1.phi δ u * (R + u) ^ 2| ≤ 1 := HardyC5.What_zero_sub hδ hδ1 hR
theorem plant36 : ¬ HardyC1.SmoothedVoronoiC := HardyC5.smoothedVoronoiC
theorem plant37 : ¬GaussCircleProblem.E =o[atTop] (fun r => √r * √r.log) := GaussCircleProblem.error_not_isLittleO
theorem true26 {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∫ u, HardyC1.phi δ u * Real.cos (a * u + b) = Real.exp (-(δ ^ 2 * a ^ 2) / (4 * π)) * Real.cos b := HardyC5.integral_phi_cos hδ a b
theorem true27 {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 2 ≤ R) {k : ℤ × ℤ} (hk : k ≠ 0) :
    |HardyC2.What δ R k - √R / π * HardyC1.w δ R k| ≤ 130 * (HardyC1.lnorm k ^ 2 * √(HardyC1.lnorm k))⁻¹ := HardyC5.abs_What_sub_le hδ hδ1 hR hk
theorem true28 : HardyC1.SmoothedVoronoiC := HardyC5.smoothedVoronoiC
theorem true29 : ¬GaussCircleProblem.E =o[atTop] (fun r => √r * √√r.log) := GaussCircleProblem.error_not_isLittleO
