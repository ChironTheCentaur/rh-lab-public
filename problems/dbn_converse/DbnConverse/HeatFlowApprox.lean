import DbnConverse.HeatFlowPointBounds
import DbnConverse.HeatFlowRowTable
import DbnConverse.HeatFlowHeatKernel
import DbnConverse.HeatFlowZeroMotion

/-!
# Heat-flow rung D4d-3: `ApproxDisk X` reduced to named statements in HB's and Polymath's words

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed; main.tex sha256 143b57ba…), Lemma approx (main.tex:230-238),
its proof (239-518) and the fixed cutoff (528-551, 1097-1109); Polymath15, arXiv:1904.12438v2 (e-print sha256
1be3bc38…, debruijn.tex 485-536, 684-722).

`ApproxDisk X` (D4c-5a, `HeatFlowAssembly.lean`) was a single named hypothesis. This file proves it from the
pieces HB's proof is made of, each stated as a named `Prop` in the source's own terms, so that later rungs can
attack them one at a time:

| Prop | Source | Content | Rung that discharges it |
|---|---|---|---|
| `RSFormula` | Polymath (xio) = Titchmarsh (2.10.6) | `ξ(s)/8 = R₀₀(s) + R₀₀*(1−s)`, `s ∉ ℤ` | D4d-8 |
| `RSResidues` | Polymath, after (xio) | `R₀₀ = ∑_{n≤N} r₀ₙ + R₀_N` (residues) | D4d-8 |
| `SubGaussian` | Polymath, before (htz-expand) | Gaussian averages of `r₀ₙ`, `R₀_N` converge | D4d-4 |
| `AriasRS` | Polymath Prop 6.2 (Arias de Reyna 2011), HB (RS-source)-(RS-negative) | Riemann-Siegel coefficients and remainder | D4d-9 |
| `RemainderFromArias` | HB eq (R), (eps) (main.tex:377-466) | `AriasRS →` (R) with `‖C₀‖ ≤ 1/2`, `‖ε_σ‖ ≤` (eps) | D4d-6 |
| `NormaliseR` | HB main.tex:468-492 | `e^{tπ²/64}‖M₀(iT')‖ ≤ 2Q^{−(1+y)/4}e^{−tL²/16}‖M_t(s₊)‖` | D4d-6 |
| `SummandErr` | HB main.tex:344-366 (= Polymath Prop 6.1) | summand relative errors `≤ e^{d(x)} − 1` | D4d-5 |
| `MainWeights` | HB main.tex:367-375 | `‖h_n n^{−s_B}‖ ≤ n^{−2}`, reflected ratio `≤ 1.01` | D4d-5 |
| `FrozenWeights` | HB main.tex:533-538 | the same at `n = N(z)+1` with ratio `≤ 1.02` | D4d-7 |

PROVED here (no hypotheses beyond the arguments named):

* `decomp39` — Polymath (htz-expand) = HB (decomposition) for `t > 0`, `Re z ≠ 0`, every `N`, from `RSFormula`,
  `RSResidues`, `SubGaussian` and D4d-1's heat-kernel representation `H_eq_heat_average`.
* `epsB_lt` — HB's "final inequality" in (eps): `(0.3·9^σ + 0.04·2^{−σ})/(a−1) + 10⁻⁸ < 1/25` on `−3 ≤ σ ≤ 4`.
* `dX_lt` — HB's `d(x) = (L²/400 + 0.626)/(x − 6.66) < 10⁻¹⁰` for `x ≥ 6·10¹⁰`.
* `remainder_le` — both remainder integrals over `|B_t|` are `≤ 2.16/Q` (HB: `< 4Q⁻¹ < 10⁻⁸`).
* `approx_pos` / `approx` — **HB's Lemma approx, eq (approx)**, with `2·10⁻⁸` in place of `10⁻⁶`, for
  `x ≥ 6·10¹⁰`, `3 ≤ y ≤ 5` (HB: `≤ 6`; see `Band`); `t > 0` from the decomposition, `t = 0` by continuity of
  `t ↦ E` (joint continuity of `H` from `hasFDerivAt_HC`; HB say "dominated convergence").
* `approxDisk_of_props` — **`ApproxDisk X`** from the nine Props (fixed cutoff: `N` moves by at most one on the disk,
  the extra summand is `≤ 3/60000²`, HB eq (frozen-error)).
* `deBruijnNewmanConstant_le_heatFlow_of_approxProps` — D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` replaced by the
  nine Props.

Fidelity notes. The line `N ↙ N+1` is fixed as the line through `N + 1/2` in direction `e^{5πi/4}`, with the
principal branch of `w^{−s}` (the line meets `(−∞,0]` nowhere); Polymath allow any such line. `AriasRS` follows
Polymath's reading that `C_k` depends on `σ` (Polymath debruijn.tex:720-722; not in Arias de Reyna as printed). HB's
`P₀ 2^{−u} Γ(k/2) κ₀^k` equals Polymath's (ck-bound-2). `RemainderFromArias` is stated for `t > 0` (the shifted
contour needs `t > 0`); `t = 0` is reached by continuity, not by (R).
-/

open Complex MeasureTheory Set Filter Topology Metric ComplexConjugate
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Approx

open DeBruijnNewman DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb DbnConverse.HeatFlow.Assembly
  DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow

/-! ### Riemann–Siegel objects (Polymath debruijn.tex:501-516; HB main.tex:255-263) -/

/-- `𝓜(s) = s(s−1)/16 · π^{−s/2} Γ(s/2)` (HB; Polymath's `(1/8)(s(s−1)/2)π^{−s/2}Γ(s/2)`). -/
def Mcal (s : ℂ) : ℂ := s * (s - 1) / 16 * (π : ℂ) ^ (-s / 2) * Gamma (s / 2)

/-- The Riemann–Siegel kernel `w^{−s} e^{iπw²} / (e^{πiw} − e^{−πiw})`. -/
def rsKer (s w : ℂ) : ℂ := w ^ (-s) * cexp (π * I * w ^ 2) / (cexp (π * I * w) - cexp (-(π * I * w)))

/-- `∫_{N ↙ N+1}`: the line through `N + 1/2` traversed in direction `e^{5πi/4}`, i.e.
`−e^{iπ/4} ∫_ℝ f(N + 1/2 + e^{iπ/4}τ) dτ`. -/
def IN (N : ℕ) (s : ℂ) : ℂ :=
  -cexp (π / 4 * I) * ∫ τ : ℝ, rsKer s ((N : ℂ) + 1 / 2 + cexp (π / 4 * I) * τ)

/-- `r₀ₙ(s) = 𝓜(s) n^{−s}` (Polymath (ron-def)). -/
def r0 (n : ℕ) (s : ℂ) : ℂ := Mcal s * (n : ℂ) ^ (-s)

/-- `R₀_N(s) = 𝓜(s) I_N(s)` (Polymath (RON-def)); `R₀₀ = R0 0`. -/
def R0 (N : ℕ) (s : ℂ) : ℂ := Mcal s * IN N s

/-- `g*(s) = conj (g (conj s))`. -/
def starF (g : ℂ → ℂ) (s : ℂ) : ℂ := conj (g (conj s))

/-- The forward heat evolution `g_t(s) = ∫ g(s + √t v) e^{−v²}/√π dv`. -/
def gaussAvg (t : ℝ) (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * g (s + (Real.sqrt t : ℂ) * v)

/-- `r_{t,n}`. -/
def rt (t : ℝ) (n : ℕ) : ℂ → ℂ := gaussAvg t (r0 n)

/-- `R_{t,N}`. -/
def Rt (t : ℝ) (N : ℕ) : ℂ → ℂ := gaussAvg t (R0 N)

/-- **Named hypothesis (b): the Riemann–Siegel formula** (Polymath (xio), Titchmarsh (2.10.6)): for `s` not an
integer, `ξ(s)/8 = R₀₀(s) + R₀₀*(1 − s)`. -/
def RSFormula : Prop := ∀ s : ℂ, (∀ m : ℤ, s ≠ m) → xi s / 8 = R0 0 s + starF (R0 0) (1 - s)

/-- **Named hypothesis (b'): the residue expansion** (Polymath, after (xio)): `R₀₀ = ∑_{n=1}^N r₀ₙ + R₀_N`. -/
def RSResidues : Prop :=
  ∀ (N : ℕ) (s : ℂ), (∀ m : ℤ, s ≠ m) → R0 0 s = ∑ n ∈ Finset.Icc 1 N, r0 n s + R0 N s

/-- **Named hypothesis (c): sub-Gaussian growth** (Polymath, before (htz-expand)): for `t > 0` and `Im s ≠ 0`, the
Gaussian averages defining `r_{t,n}(s)`, `R_{t,N}(s)` converge absolutely. -/
def SubGaussian : Prop :=
  ∀ t : ℝ, 0 < t → ∀ s : ℂ, s.im ≠ 0 → ∀ n N : ℕ,
    Integrable (fun v : ℝ => cexp (-(v : ℂ) ^ 2) * r0 n (s + (Real.sqrt t : ℂ) * v)) ∧
    Integrable (fun v : ℝ => cexp (-(v : ℂ) ^ 2) * R0 N (s + (Real.sqrt t : ℂ) * v))

/-! ### The decomposition (Polymath (htz-expand) = HB (decomposition)), proved -/

lemma not_int_of_im {s : ℂ} (h : s.im ≠ 0) : ∀ m : ℤ, s ≠ m := by
  intro m hm; apply h; rw [hm]; simp

lemma conj_gauss (v : ℝ) : conj (cexp (-(v : ℂ) ^ 2)) = cexp (-(v : ℂ) ^ 2) := by
  rw [← Complex.exp_conj]; simp

lemma gauss_neg (v : ℝ) : cexp (-(((-v : ℝ)) : ℂ) ^ 2) = cexp (-(v : ℂ) ^ 2) := by
  push_cast; ring_nf

lemma conj_sqrtpi_inv : conj (((Real.sqrt π : ℝ) : ℂ)⁻¹) = ((Real.sqrt π : ℝ) : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal]

/-- `g_t*(w) = π^{−1/2} ∫ e^{−v²} conj (g(conj w − √t v)) dv` (the reflected heat evolution). -/
lemma starF_gaussAvg (t : ℝ) (g : ℂ → ℂ) (w : ℂ) :
    starF (gaussAvg t g) w = ((Real.sqrt π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, conj (cexp (-(((-v : ℝ)) : ℂ) ^ 2) * g (conj w + (Real.sqrt t : ℂ) * ((-v : ℝ) : ℂ))) := by
  unfold starF gaussAvg
  rw [map_mul, conj_sqrtpi_inv, ← integral_conj]
  congr 1
  exact (integral_neg_eq_self
    (fun v : ℝ => conj (cexp (-(v : ℂ) ^ 2) * g (conj w + (Real.sqrt t : ℂ) * v))) volume).symm

lemma integrable_conj_neg {f : ℝ → ℂ} (hf : Integrable f) : Integrable fun v : ℝ => conj (f (-v)) := by
  have h := hf.comp_neg
  refine h.mono (continuous_conj.comp_aestronglyMeasurable h.1) (Eventually.of_forall fun v => ?_)
  simp

/-- **Polymath (htz-expand) = HB (decomposition)**, proved from `RSFormula`, `RSResidues`, `SubGaussian` and D4d-1:
for `t > 0`, `Re z ≠ 0`, every `N`,
`H_t(z) = ∑_{n≤N} r_{t,n}(v) + ∑_{n≤N} r_{t,n}*(w) + R_{t,N}(v) + R_{t,N}*(w)`, `v = (1+iz)/2`, `w = (1−iz)/2`. -/
theorem decomp39 (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z.re ≠ 0) (N : ℕ) :
    H t z = ∑ n ∈ Finset.Icc 1 N, rt t n (vOf z) + ∑ n ∈ Finset.Icc 1 N, starF (rt t n) (wOf z)
      + Rt t N (vOf z) + starF (Rt t N) (wOf z) := by
  set K : ℂ := ((Real.sqrt π : ℝ) : ℂ)⁻¹
  set c : ℂ := (Real.sqrt t : ℂ)
  set v0 := vOf z
  set w0 := wOf z
  have hv0 : v0.im ≠ 0 := by rw [im_vOf]; intro h; apply hz; linarith
  have hw0 : (conj w0).im ≠ 0 := by rw [conj_im, im_wOf]; intro h; apply hz; linarith
  have hreal : ∀ v : ℝ, (c * v).im = 0 := fun v => by simp [c]
  -- the pieces
  let A : ℕ → ℝ → ℂ := fun n v => cexp (-(v : ℂ) ^ 2) * r0 n (v0 + c * v)
  let B : ℝ → ℂ := fun v => cexp (-(v : ℂ) ^ 2) * R0 N (v0 + c * v)
  let F : ℕ → ℝ → ℂ := fun n v => cexp (-(v : ℂ) ^ 2) * r0 n (conj w0 + c * v)
  let G : ℝ → ℂ := fun v => cexp (-(v : ℂ) ^ 2) * R0 N (conj w0 + c * v)
  have iA : ∀ n, Integrable (A n) := fun n => (hG t ht v0 hv0 n N).1
  have iB : Integrable B := (hG t ht v0 hv0 0 N).2
  have iF : ∀ n, Integrable (F n) := fun n => (hG t ht (conj w0) hw0 n N).1
  have iG : Integrable G := (hG t ht (conj w0) hw0 0 N).2
  -- pointwise identity
  have hpt : ∀ v : ℝ, cexp (-(v : ℂ) ^ 2) * H 0 (z - 2 * I * c * v) =
      ((∑ n ∈ Finset.Icc 1 N, A n v + B v) + (∑ n ∈ Finset.Icc 1 N, conj (F n (-v)) + conj (G (-v)))) := by
    intro v
    have e1 : (1 + I * (z - 2 * I * c * v)) / 2 = v0 + c * v := by
      simp only [v0, vOf, wOf]; linear_combination (-(c * v)) * I_sq
    have hs : (v0 + c * v).im ≠ 0 := by rw [add_im, hreal, add_zero]; exact hv0
    have hs' : (conj (1 - (v0 + c * v))).im ≠ 0 := by
      rw [conj_im, sub_im, one_im, add_im, hreal, add_zero]; intro h; apply hv0; linarith
    have e2 : conj (1 - (v0 + c * v)) = conj w0 + c * ((-v : ℝ) : ℂ) := by
      have : 1 - v0 = w0 := by simp only [v0, vOf]; ring
      rw [show 1 - (v0 + c * v) = (1 - v0) - c * v by ring, this, map_sub]
      simp [c, Complex.conj_ofReal]
      ring
    rw [H_zero_eq, e1, hRS _ (not_int_of_im hs), hRes N _ (not_int_of_im hs)]
    simp only [starF]
    rw [hRes N _ (not_int_of_im hs'), e2]
    simp only [A, B, F, G, map_mul, conj_gauss, map_add, map_sum, gauss_neg]
    simp only [mul_add, Finset.mul_sum]
  rw [HeatKernel.H_eq_heat_average ht.le]
  simp_rw [show ∀ v : ℝ, z - 2 * I * ((Real.sqrt t : ℝ) : ℂ) * v = z - 2 * I * c * v from fun _ => rfl, hpt]
  have iSA : Integrable fun v => ∑ n ∈ Finset.Icc 1 N, A n v := integrable_finsetSum _ fun n _ => iA n
  have iSF : Integrable fun v => ∑ n ∈ Finset.Icc 1 N, conj (F n (-v)) :=
    integrable_finsetSum _ fun n _ => integrable_conj_neg (iF n)
  have i1 : Integrable fun v => ∑ n ∈ Finset.Icc 1 N, A n v + B v := iSA.add iB
  have i2 : Integrable fun v => ∑ n ∈ Finset.Icc 1 N, conj (F n (-v)) + conj (G (-v)) :=
    iSF.add (integrable_conj_neg iG)
  have e1 := integral_add i1 i2
  have e2 := integral_add iSA iB
  have e3 := integral_add iSF (integrable_conj_neg iG)
  have e4 := integral_finsetSum (Finset.Icc 1 N) (fun n _ => iA n)
  have e5 := integral_finsetSum (Finset.Icc 1 N) (fun n _ => integrable_conj_neg (iF n))
  beta_reduce at e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5]
  have hA : ∀ n, rt t n v0 = K * ∫ v, A n v := fun n => rfl
  have hB' : Rt t N v0 = K * ∫ v, B v := rfl
  have hF : ∀ n, starF (rt t n) w0 = K * ∫ v, conj (F n (-v)) := fun n => starF_gaussAvg t (r0 n) w0
  have hG' : starF (Rt t N) w0 = K * ∫ v, conj (G (-v)) := starF_gaussAvg t (R0 N) w0
  simp only [hA, hB', hF, hG', ← Finset.mul_sum]
  ring

/-! ### Arias de Reyna / Polymath Prop. 6.2 (HB main.tex:269-298) -/

/-- `θ(T') = (T'/2) log(T'/2π) − T'/2 − π/8`. -/
def thetaRS (T' : ℝ) : ℝ := T' / 2 * Real.log (T' / (2 * π)) - T' / 2 - π / 8

/-- `ω_N = (−1)^{N−1} exp(−iθ(T'))`. -/
def ωN (N : ℕ) (T' : ℝ) : ℂ := (-1 : ℂ) ^ ((N : ℤ) - 1) * cexp (-((thetaRS T' : ℂ) * I))

/-- `C₀(ρ) = (e^{πi(ρ²/2 + 3/8)} − i√2 cos(πρ/2)) / (2 cos πρ)` (Polymath (C0-def), HB). -/
def C0f (ρ : ℝ) : ℂ :=
  (cexp (π * I * (ρ ^ 2 / 2 + 3 / 8)) - I * (Real.sqrt 2 : ℂ) * (Real.cos (π * ρ / 2) : ℂ)) /
    (2 * (Real.cos (π * ρ) : ℂ))

/-- `P₀ = √2/(4π²)`. -/
def P0 : ℝ := Real.sqrt 2 / (4 * π ^ 2)

/-- `κ₀ = ((3 − 2 log 2)π)^{−1/2}`. -/
def κ0 : ℝ := ((3 - 2 * Real.log 2) * π) ^ (-(1 / 2 : ℝ))

/-- **Named hypothesis (e): Polymath Prop. 6.2** (Arias de Reyna, Math. Comp. 80 (2011), Thms 3.1, 4.1, 4.2, in
Polymath's reading; HB (RS-source), (C-positive), (C-negative), (RS-positive), (RS-negative)). There are
coefficients `C_k(ρ, u)` with `C₀ = C₀(ρ)` (off the removable points `cos πρ = 0`), `|C₀| ≤ 1/2`, the two `C_k`
bounds, and, for `T' > 0`, `a = √(T'/2π)`, `N = ⌊a⌋`, `ρ = 1 − 2(a − N)`, every `K ≥ 1`, the remainder `RS_K`
defined by `I_N(u + iT') = ω_N a^{−u} (∑_{k≤K} C_k/a^k + RS_K)` obeys the two `RS_K` bounds.

**False as stated** (floating-point evidence, d4d/SCOPE_D4d9.md, 2026-11-20): the `u ≤ 0` coefficient bound has an
extra `1/(2π)` relative to Arias de Reyna's constant (his arXiv:2201.00342 §3.2), and `|C₁(ρ,u)|` exceeds it up to
`2.08×`. Theorems taking `AriasRS` are vacuous; the chain now goes through `AriasNorm.AriasNorm`
(HeatFlowAriasNorm.lean). -/
def AriasRS : Prop :=
  ∃ C : ℕ → ℝ → ℝ → ℂ,
    (∀ ρ u, Real.cos (π * ρ) ≠ 0 → C 0 ρ u = C0f ρ) ∧ (∀ ρ u, ‖C 0 ρ u‖ ≤ 1 / 2) ∧
    (∀ k ρ u, 1 ≤ k → 0 < u → ‖C k ρ u‖ ≤ Real.sqrt 2 / (2 * π) * ((9 : ℝ) ^ u * Real.Gamma (k / 2) / 2 ^ k)) ∧
    (∀ k ρ u, 1 ≤ k → u ≤ 0 → ‖C k ρ u‖ ≤ P0 * (2 : ℝ) ^ (-u) * Real.Gamma (k / 2) * κ0 ^ k) ∧
    ∀ (u T' : ℝ), 0 < T' → ∀ K : ℕ, 1 ≤ K →
      let a := Real.sqrt (T' / (2 * π))
      let N := ⌊a⌋₊
      let ρ := 1 - 2 * (a - N)
      let RS := IN N (u + T' * I) / (ωN N T' * ((a ^ (-u) : ℝ) : ℂ)) -
        ∑ k ∈ Finset.range (K + 1), C k ρ u / (a : ℂ) ^ k
      (0 ≤ u → ‖RS‖ ≤ 1 / 7 * (2 : ℝ) ^ (3 * u / 2) * Real.Gamma ((K + 1) / 2) * (1.1 / a) ^ (K + 1)) ∧
      (u < 0 → 2 ≤ K + u →
        ‖RS‖ ≤ 1 / 2 * (9 / 10 : ℝ) ^ ⌈-u⌉ * Real.Gamma ((K + 1) / 2) * (1.1 / a) ^ (K + 1))

/-! ### The remainder integrals (HB main.tex:377-497) -/

/-- `T' = T + πt/8`, `T = x/2`. -/
def Tp (t x : ℝ) : ℝ := x / 2 + π * t / 8

/-- `a = √(T'/2π)`. -/
def aT (t x : ℝ) : ℝ := Real.sqrt (Tp t x / (2 * π))

/-- The right side of HB (eps): `(0.3·9^σ + 0.04·2^{−σ})/(a − 1) + 10⁻⁸`. -/
def epsB (σ a : ℝ) : ℝ := (0.3 * (9 : ℝ) ^ σ + 0.04 * (2 : ℝ) ^ (-σ)) / (a - 1) + 1 / 10 ^ 8

/-- **Named hypothesis (h): HB eq (R) with (eps)** (main.tex:381-394), for `t > 0`: with `T = x/2`, `N = ⌊a⌋`,
`R_{t,N}(σ+iT) = ω_N e^{iπσ/4} e^{tπ²/64} M₀(iT') (C₀ + ε_σ)`, `|C₀| ≤ 1/2`, `|ε_σ| ≤ (eps)`, `−3 ≤ σ ≤ 4`.

**False as stated near `a ∈ ℤ`, `σ ≈ −2`** (floating-point evidence, d4d/SCOPE_D4d9.md: `|Q_N(σ)| − 1/2 ≈ 0.189/a`
against (eps)'s `0.164/a`). The corrected form with `0.11·2^{−σ}` is `AriasNorm.RemainderR'`. -/
def RemainderR : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) (1 / 5), ∀ x : ℝ, 6 * 10 ^ 10 ≤ x → ∀ σ ∈ Icc (-3 : ℝ) 4, ∃ C₀ ε : ℂ,
    Rt t ⌊aT t x⌋₊ (σ + (x / 2 : ℝ) * I) = ωN ⌊aT t x⌋₊ (Tp t x) * cexp ((π * σ / 4 : ℝ) * I) *
      (Real.exp (t * π ^ 2 / 64) : ℂ) * M0 (Tp t x * I) * (C₀ + ε) ∧
    ‖C₀‖ ≤ 1 / 2 ∧ ‖ε‖ ≤ epsB σ (aT t x)

/-- **Named hypothesis (h'): HB derive (R) from Prop. 6.2** (main.tex:396-466: Gaussian completion, the choice of
`K`, the tails). -/
def RemainderFromArias : Prop := AriasRS → RemainderR

/-- **Named hypothesis (i): normalising by `B_t`** (HB main.tex:468-492), with `s₊ = (1+y)/2 + iT`:
`e^{tπ²/64}|M₀(iT')| ≤ 2 Q^{−(1+y)/4} e^{−tL²/16} |M_t(s₊)|`. -/
def NormaliseR : Prop :=
  ∀ t ∈ Icc (0 : ℝ) (1 / 5), ∀ x : ℝ, 6 * 10 ^ 10 ≤ x → ∀ y ∈ Icc (3 : ℝ) 6,
    Real.exp (t * π ^ 2 / 64) * ‖M0 (Tp t x * I)‖ ≤
      2 * (x / (4 * π)) ^ (-((1 + y) / 4)) * Real.exp (-(t * Lq x ^ 2 / 16)) *
        ‖Mt t (((1 + y) / 2 : ℝ) + (x / 2 : ℝ) * I)‖

/-! ### The summands (HB main.tex:344-375) -/

/-- HB's `d(x) = (L²/400 + 0.626)/(x − 6.66)`. -/
def dX (x : ℝ) : ℝ := (Lq x ^ 2 / 400 + 0.626) / (x - 6.66)

/-- The band: `x ≥ 6·10¹⁰`, `3 ≤ y ≤ 5`. HB's band is `3 ≤ y ≤ 6`; it is narrowed here (D4d-5) to the range of
the `γ`/`α` bounds (`gam_bounds`, `|Re s| ≤ 3`). `ApproxDisk X` uses only `|y − 61/20| ≤ 1/20`; HB need `y` up to 6
only for their height-5 row. -/
def Band (z : ℂ) : Prop := 6 * 10 ^ 10 ≤ z.re ∧ 3 ≤ z.im ∧ z.im ≤ 5

/-- **Named hypothesis (g): summand errors** (HB main.tex:344-366, Polymath Prop 6.1 with a vertical Stirling
estimate): for `0 < t ≤ 1/5`, `z` in the band, `1 ≤ n ≤ N(z)`, the relative errors of `r*_{t,n}(w)/B_t` against
`h_n n^{−s_B}` and of `r_{t,n}(v)/B_t` against `γ h_n n^{−s_A}` are at most `e^{d(x)} − 1`. -/
def SummandErr : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) (1 / 5), ∀ z : ℂ, Band z → ∀ n ∈ Finset.Icc 1 (Nz t z.re),
    ‖starF (rt t n) (wOf z) / Bt t z - (hw t n : ℂ) / (n : ℂ) ^ sB t z‖ ≤
      (Real.exp (dX z.re) - 1) * ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ ∧
    ‖rt t n (vOf z) / Bt t z - gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤
      (Real.exp (dX z.re) - 1) * ‖gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖

/-- **Named hypothesis (g'): main-term weights** (HB main.tex:367-375): `|h_n n^{−s_B}| ≤ n^{−2}` and the
reflected-to-first magnitude ratio is at most `1.01`, for `n ≤ N`. -/
def MainWeights : Prop :=
  ∀ t ∈ Icc (0 : ℝ) (1 / 5), ∀ z : ℂ, Band z → ∀ n ∈ Finset.Icc 1 (Nz t z.re),
    ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ ≤ 1 / (n : ℝ) ^ 2 ∧
    ‖gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 1.01 * ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖

/-- **Named hypothesis (j'): the extra index of the frozen cutoff** (HB main.tex:533-538): at `n = N(z) + 1`,
`3 ≤ y ≤ 5`, the heat weights still combine (`|h_n n^{−s_B}| ≤ n^{−2}`) and the ratio is below `1.02`. -/
def FrozenWeights : Prop :=
  ∀ t ∈ Icc (0 : ℝ) (1 / 5), ∀ z : ℂ, 6 * 10 ^ 10 ≤ z.re → 3 ≤ z.im → z.im ≤ 5 →
    ‖(hw t (Nz t z.re + 1) : ℂ) / ((Nz t z.re + 1 : ℕ) : ℂ) ^ sB t z‖ ≤ 1 / ((Nz t z.re + 1 : ℕ) : ℝ) ^ 2 ∧
    ‖gam t z * ((hw t (Nz t z.re + 1) : ℂ) / ((Nz t z.re + 1 : ℕ) : ℂ) ^ sA t z)‖ ≤
      1.02 * ‖(hw t (Nz t z.re + 1) : ℂ) / ((Nz t z.re + 1 : ℕ) : ℂ) ^ sB t z‖

/-! ### Elementary numerics -/

lemma pi_lt' : π < 3.15 := Real.pi_lt_d2

lemma Q_ge_sq {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : (60000 : ℝ) ^ 2 ≤ x / (4 * π) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [pi_lt', Real.pi_pos]

lemma Q_pos {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : 0 < x / (4 * π) := by
  have := Q_ge_sq hx; positivity

lemma Nz_ge60 {t x : ℝ} (ht : 0 ≤ t) (hx : 6 * 10 ^ 10 ≤ x) : 60000 ≤ Nz t x := by
  unfold Nz
  apply Nat.le_floor
  have h1 : (60000 : ℝ) ^ 2 ≤ x / (4 * π) + t / 16 := by linarith [Q_ge_sq hx]
  have := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by norm_num)] at this
  exact_mod_cast this

lemma Tp_div (t x : ℝ) : Tp t x / (2 * π) = x / (4 * π) + t / 16 := by
  unfold Tp; field_simp; ring

lemma Nz_eq_floor (t x : ℝ) : Nz t x = ⌊aT t x⌋₊ := by
  rw [Nz, aT, Tp_div]

lemma aT_ge {t x : ℝ} (ht : 0 ≤ t) (hx : 6 * 10 ^ 10 ≤ x) : 60000 ≤ aT t x := by
  rw [aT, Tp_div]
  have h1 : (60000 : ℝ) ^ 2 ≤ x / (4 * π) + t / 16 := by linarith [Q_ge_sq hx]
  have := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (by norm_num)] at this

/-- **HB (eps), final inequality**: `9^σ ≤ 9⁴`, `2^{−σ} ≤ 8` on `−3 ≤ σ ≤ 4`, so (eps) `< 1/25` once `a ≥ 60000`. -/
lemma epsB_lt {σ a : ℝ} (hσ : σ ∈ Icc (-3 : ℝ) 4) (ha : 60000 ≤ a) : epsB σ a < 1 / 25 := by
  have h9 : (9 : ℝ) ^ σ ≤ 9 ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ.2
  have h2 : (2 : ℝ) ^ (-σ) ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hσ.1])
  have h94 : (9 : ℝ) ^ (4 : ℝ) = 6561 := by norm_num
  have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  have p9 : 0 ≤ (9 : ℝ) ^ σ := by positivity
  have p2 : 0 ≤ (2 : ℝ) ^ (-σ) := by positivity
  unfold epsB
  have hnum : 0.3 * (9 : ℝ) ^ σ + 0.04 * (2 : ℝ) ^ (-σ) ≤ 1968.62 := by
    rw [h94] at h9; rw [h23] at h2; nlinarith
  have hden : 0 < a - 1 := by linarith
  have : (0.3 * (9 : ℝ) ^ σ + 0.04 * (2 : ℝ) ^ (-σ)) / (a - 1) ≤ 1968.62 / 59999 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    nlinarith
  have h' : (1968.62 : ℝ) / 59999 + 1 / 10 ^ 8 < 1 / 25 := by norm_num
  linarith

lemma exp_one_gt' : (2.718 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9; linarith

lemma log_le_23 : Real.log (6 * 10 ^ 10 / (4 * π)) ≤ 23 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 : (6 * 10 ^ 10 : ℝ) / (4 * π) ≤ 5 * 10 ^ 9 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have h2 : (5 * 10 ^ 9 : ℝ) ≤ 2.718 ^ 23 := by norm_num
  have h3 : (2.718 : ℝ) ^ 23 ≤ Real.exp 1 ^ 23 := by
    gcongr; exact exp_one_gt'.le
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  linarith

/-- `L = log Q ≤ 23 + 2√(x/(6·10¹⁰))` for `x ≥ 6·10¹⁰`, and `L ≥ 0`. -/
lemma Lq_bounds {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) :
    0 ≤ Lq x ∧ Lq x ≤ 23 + 2 * Real.sqrt (x / (6 * 10 ^ 10)) := by
  have hQ := Q_ge_sq hx
  refine ⟨Real.log_nonneg (by nlinarith), ?_⟩
  set r := x / (6 * 10 ^ 10) with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ (by norm_num)]; linarith
  have hsplit : Lq x = Real.log (6 * 10 ^ 10 / (4 * π)) + Real.log r := by
    rw [Lq, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; rw [hr]; field_simp
  have hlr : Real.log r ≤ 2 * (Real.sqrt r - 1) := by
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 (by linarith)
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  rw [hsplit]; linarith [log_le_23]

/-- **HB: `d(x) < 10⁻¹⁰`** for `x ≥ 6·10¹⁰` (HB main.tex:364-366). -/
lemma dX_lt {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : 0 ≤ dX x ∧ dX x < 1 / 10 ^ 10 := by
  obtain ⟨h0, h1⟩ := Lq_bounds hx
  set r := x / (6 * 10 ^ 10) with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hLL : Lq x ^ 2 ≤ (23 + 2 * Real.sqrt r) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hL2 : Lq x ^ 2 ≤ 1058 + 8 * r := by nlinarith [sq_nonneg (2 * Real.sqrt r - 23)]
  have hden : 0 < x - 6.66 := by linarith
  unfold dX
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hden]
  rw [hr] at hL2
  linarith

lemma sum_inv_sq_le (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2 ≤ π ^ 2 / 6 :=
  sum_le_hasSum _ (fun n _ => by positivity) hasSum_zeta_two

lemma pi_sq_le : π ^ 2 / 6 ≤ 1.645 := by
  have := Real.pi_lt_d4; nlinarith [Real.pi_pos]

/-! ### Lemma approx for `t > 0` -/

lemma vOf_eq (z : ℂ) : vOf z = (((1 - z.im) / 2 : ℝ) : ℂ) + ((z.re / 2 : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [re_vOf, im_vOf]

lemma conj_wOf_eq (z : ℂ) : conj (wOf z) = (((1 + z.im) / 2 : ℝ) : ℂ) + ((z.re / 2 : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [re_wOf, im_wOf]; ring

lemma norm_ωN (N : ℕ) (T' : ℝ) : ‖ωN N T'‖ = 1 := by
  unfold ωN
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    show -((thetaRS T' : ℂ) * I) = ((-thetaRS T' : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- One remainder integral, from (R) and (eps): `|R_{t,N}(σ+iT)| ≤ (1/2 + 1/25) e^{tπ²/64}|M₀(iT')|`. -/
lemma norm_Rt_le (hR : RemainderR) {t x σ : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 5)) (hx : 6 * 10 ^ 10 ≤ x)
    (hσ : σ ∈ Icc (-3 : ℝ) 4) :
    ‖Rt t (Nz t x) (σ + (x / 2 : ℝ) * I)‖ ≤ 27 / 50 * (Real.exp (t * π ^ 2 / 64) * ‖M0 (Tp t x * I)‖) := by
  obtain ⟨C₀, ε, he, hC, hε⟩ := hR t ht x hx σ hσ
  have hε' : ‖ε‖ < 1 / 25 := lt_of_le_of_lt hε (epsB_lt hσ (aT_ge ht.1.le hx))
  rw [Nz_eq_floor, he]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ωN, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖C₀ + ε‖ ≤ 27 / 50 := by
    refine (norm_add_le _ _).trans ?_; linarith
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos (t * π ^ 2 / 64)).le (norm_nonneg (M0 (Tp t x * I))))
  linarith

/-- **Both remainder integrals over `B_t`** (HB main.tex:468-495): `≤ 2.16/Q`. -/
theorem remainder_le (hR : RemainderR) (hNo : NormaliseR) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 5)) {z : ℂ}
    (hz : Band z) :
    ‖(Rt t (Nz t z.re) (vOf z) + starF (Rt t (Nz t z.re)) (wOf z)) / Bt t z‖ ≤ 2.16 / (z.re / (4 * π)) := by
  obtain ⟨hx, hy3, hy6⟩ := hz
  set x := z.re
  set y := z.im
  have hσ1 : (1 - y) / 2 ∈ Icc (-3 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have hσ2 : (1 + y) / 2 ∈ Icc (-3 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have r1 := norm_Rt_le hR ht hx hσ1
  have r2 := norm_Rt_le hR ht hx hσ2
  rw [← vOf_eq] at r1
  rw [← conj_wOf_eq] at r2
  have hn := hNo t ⟨ht.1.le, ht.2⟩ x hx y ⟨hy3, by linarith⟩
  rw [← conj_wOf_eq] at hn
  -- `|B_t| = |M_t(s₊)|`
  have hwim : (wOf z).im ≠ 0 := by rw [im_wOf]; intro h; linarith
  have hB : ‖Bt t z‖ = ‖Mt t (conj (wOf z))‖ := by
    rw [Mt_conj t hwim, Complex.norm_conj]; rfl
  have hBpos : 0 < ‖Bt t z‖ := norm_pos_iff.2 (Bt_ne_zero t (by linarith))
  have hQ := Q_pos hx
  have hQ1 : 1 ≤ x / (4 * π) := by nlinarith [Q_ge_sq hx]
  have hpow : (x / (4 * π)) ^ (-((1 + y) / 4)) ≤ (x / (4 * π))⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hexp : Real.exp (-(t * Lq x ^ 2 / 16)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := ht.1.le; have := sq_nonneg (Lq x); nlinarith
  set K := Real.exp (t * π ^ 2 / 64) * ‖M0 (Tp t x * I)‖
  have hK : K ≤ 2 * (x / (4 * π))⁻¹ * ‖Bt t z‖ := by
    rw [hB]
    refine hn.trans ?_
    have hM := norm_nonneg (Mt t (conj (wOf z)))
    have hp0 : 0 ≤ (x / (4 * π)) ^ (-((1 + y) / 4)) := by positivity
    have := mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    nlinarith
  rw [norm_div, div_le_iff₀ hBpos]
  have hsum : ‖Rt t (Nz t x) (vOf z) + starF (Rt t (Nz t x)) (wOf z)‖ ≤ 2 * (27 / 50 * K) := by
    refine (norm_add_le _ _).trans ?_
    have : ‖starF (Rt t (Nz t x)) (wOf z)‖ = ‖Rt t (Nz t x) (conj (wOf z))‖ := by
      simp [starF]
    rw [this]; linarith
  have e : 2.16 / (x / (4 * π)) * ‖Bt t z‖ = 2 * (27 / 50 * (2 * (x / (4 * π))⁻¹ * ‖Bt t z‖)) := by
    rw [div_eq_mul_inv]; ring
  rw [e]; nlinarith

/-- `Eerr` written through the decomposition. -/
lemma Eerr_decomp (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : Band z) (N : ℕ) :
    Eerr t N z = ∑ n ∈ Finset.Icc 1 N, (starF (rt t n) (wOf z) / Bt t z - (hw t n : ℂ) / (n : ℂ) ^ sB t z) +
      ∑ n ∈ Finset.Icc 1 N, (rt t n (vOf z) / Bt t z - gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)) +
      (Rt t N (vOf z) + starF (Rt t N) (wOf z)) / Bt t z := by
  have hre : z.re ≠ 0 := by have := hz.1; intro h; rw [h] at this; norm_num at this
  have hB : Bt t z ≠ 0 := Bt_ne_zero t (by linarith [hz.2.1])
  rw [Eerr, Fq, decomp39 hRS hRes hG ht hre N, PN, PN, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  field_simp
  ring

/-- **HB's Lemma approx, eq (approx), for `0 < t ≤ 1/5`** (with `2·10⁻⁸ < 10⁻⁶`). -/
theorem approx_pos (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hAr : AriasRS)
    (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 5)) {z : ℂ} (hz : Band z) :
    ‖Eerr t (Nz t z.re) z‖ ≤ 2 / 10 ^ 8 := by
  have hx := hz.1
  set N := Nz t z.re
  set e := Real.exp (dX z.re) - 1
  obtain ⟨hd0, hd1⟩ := dX_lt hx
  have he : e ≤ 2 / 10 ^ 10 := by
    have h := Real.abs_exp_sub_one_le (x := dX z.re) (by rw [abs_of_nonneg hd0]; linarith)
    rw [abs_of_nonneg hd0] at h
    have := le_abs_self (Real.exp (dX z.re) - 1); linarith
  have he0 : 0 ≤ e := by have := Real.add_one_le_exp (dX z.re); simp only [e]; linarith
  rw [Eerr_decomp hRS hRes hG ht.1 hz N]
  refine (norm_add₃_le).trans ?_
  have hb : ∀ n ∈ Finset.Icc 1 N, ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ +
      ‖gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 2.01 * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    obtain ⟨w1, w2⟩ := hW t ⟨ht.1.le, ht.2⟩ z hz n hn
    linarith
  have s1 : ‖∑ n ∈ Finset.Icc 1 N, (starF (rt t n) (wOf z) / Bt t z - (hw t n : ℂ) / (n : ℂ) ^ sB t z)‖ +
      ‖∑ n ∈ Finset.Icc 1 N, (rt t n (vOf z) / Bt t z - gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z))‖ ≤
      e * (2.01 * 1.645) := by
    refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, e * (2.01 * (1 / (n : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨a1, a2⟩ := hS t ht z hz n hn
          have := hb n hn
          nlinarith
      _ = e * (2.01 * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ e * (2.01 * 1.645) := by
          have := (sum_inv_sq_le N).trans pi_sq_le
          gcongr
  have s2 := remainder_le (hRA hAr) hNo ht hz
  have hQ : 2.16 / (z.re / (4 * π)) ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ (Q_pos hx)]
    have := Q_ge_sq hx
    nlinarith
  nlinarith

/-! ### `t = 0` by continuity (HB: "Dominated convergence gives the endpoint t = 0") -/

lemma Nz_eventually (x : ℝ) (hQ : 0 ≤ x / (4 * π)) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Nz t x = Nz 0 x := by
  set k := Nz 0 x
  have hk : Real.sqrt (x / (4 * π)) < k + 1 := by
    have := Nat.lt_floor_add_one (Real.sqrt (x / (4 * π) + 0 / 16))
    simpa [k, Nz] using this
  have hk' : x / (4 * π) < ((k : ℝ) + 1) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (x / (4 * π)) := Real.sqrt_nonneg _
    have := Real.sq_sqrt hQ
    nlinarith
  set δ := 16 * (((k : ℝ) + 1) ^ 2 - x / (4 * π))
  have hδ : 0 < δ := by simp only [δ]; linarith
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  unfold Nz
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · have h1 : (k : ℝ) ≤ Real.sqrt (x / (4 * π) + 0 / 16) := Nat.floor_le (Real.sqrt_nonneg _)
    refine h1.trans (Real.sqrt_le_sqrt ?_); linarith [ht.1]
  · rw [Real.sqrt_lt' (by positivity)]
    have := ht.2; simp only [δ] at this; linarith

lemma continuous_Eerr_t (N : ℕ) {z : ℂ} (hz : 1 < z.im) : ContinuousAt (fun t : ℝ => Eerr t N z) 0 := by
  have hH : ContinuousAt (fun t : ℝ => H t z) 0 :=
    (ZeroMotion.hasFDerivAt_HC ((0 : ℝ), z)).continuousAt.comp (f := fun t : ℝ => ((t, z) : ℝ × ℂ))
      (by fun_prop)
  have hw1 : 1 < (wOf z).re := by rw [re_wOf]; linarith
  have hBc : Continuous fun t : ℝ => Bt t z := by unfold Bt Mt; fun_prop
  have hB0 : Bt 0 z ≠ 0 := Bt_ne_zero 0 hz
  have hMv : Continuous fun t : ℝ => Mt t (vOf z) := by unfold Mt; fun_prop
  have hPN : ∀ f : ℝ → ℂ, Continuous f → Continuous fun t : ℝ => PN t N (f t) := by
    intro f hf
    unfold PN hw
    refine continuous_finsetSum _ fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0)
    exact (by fun_prop : Continuous fun t : ℝ => ((Real.exp (t * Real.log n ^ 2 / 4) : ℝ) : ℂ)).div
      (hf.const_cpow (Or.inl hn0)) fun t => by
        rw [Ne, cpow_eq_zero_iff]; tauto
  have hsB : Continuous fun t : ℝ => sB t z := by unfold sB; fun_prop
  have hsA : Continuous fun t : ℝ => sA t z := by unfold sA; fun_prop
  unfold Eerr Fq gam
  exact ((hH.div hBc.continuousAt hB0).sub (hPN _ hsB).continuousAt).sub
    ((hMv.continuousAt.div hBc.continuousAt hB0).mul (hPN _ hsA).continuousAt)

/-- **HB's Lemma approx, eq (approx), for `0 ≤ t ≤ 1/5`**, `x ≥ 6·10¹⁰`, `3 ≤ y ≤ 5`: `|E| ≤ 2·10⁻⁸`. -/
theorem approx (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hAr : AriasRS)
    (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) {z : ℂ} (hz : Band z) :
    ‖Eerr t (Nz t z.re) z‖ ≤ 2 / 10 ^ 8 := by
  rcases ht.1.lt_or_eq with h | h
  · exact approx_pos hRS hRes hG hAr hRA hNo hS hW ⟨h, ht.2⟩ hz
  subst h
  have hQ : 0 ≤ z.re / (4 * π) := (Q_pos hz.1).le
  have hc := (continuous_Eerr_t (Nz 0 z.re) (z := z) (by linarith [hz.2.1])).norm
  have hlim : Tendsto (fun t : ℝ => ‖Eerr t (Nz 0 z.re) z‖) (𝓝[>] 0) (𝓝 ‖Eerr 0 (Nz 0 z.re) z‖) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  have h5 : Ioo (0 : ℝ) (1 / 5) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [Nz_eventually z.re hQ, h5] with t hN ht5
  rw [← hN]
  exact approx_pos hRS hRes hG hAr hRA hNo hS hW ⟨ht5.1, ht5.2.le⟩ hz

/-! ### The fixed cutoff on the disk (HB main.tex:528-551, 1097-1109) -/

/-- The summand index `n` of `E`: `E_{N+1} = E_N − (h_n n^{−s_B} + γ h_n n^{−s_A})`, `n = N + 1`. -/
lemma Eerr_succ (t : ℝ) (N : ℕ) (z : ℂ) :
    Eerr t (N + 1) z = Eerr t N z - ((hw t (N + 1) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ sB t z +
      gam t z * ((hw t (N + 1) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ sA t z)) := by
  simp only [Eerr, PN]
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  ring

lemma disk_re_im {x : ℝ} {z : ℂ} (hz : z ∈ closedBall (⟨x, p⟩ : ℂ) (1 / 20)) :
    x - 1 / 20 ≤ z.re ∧ z.re ≤ x + 1 / 20 ∧ 3 ≤ z.im ∧ z.im ≤ 31 / 10 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 := abs_re_le_norm (z - ⟨x, p⟩)
  have h2 := abs_im_le_norm (z - ⟨x, p⟩)
  simp only [sub_re, sub_im] at h1 h2
  have hp : p = 61 / 20 := rfl
  rw [abs_le] at h1 h2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `⌊√a⌋ ≤ ⌊√b⌋ + 1` when `a ≤ b + 1`. -/
lemma floor_sqrt_le {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b + 1) : ⌊Real.sqrt a⌋₊ ≤ ⌊Real.sqrt b⌋₊ + 1 := by
  have h : Real.sqrt a ≤ Real.sqrt b + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt hb; have := Real.sqrt_nonneg b; nlinarith
  calc ⌊Real.sqrt a⌋₊ ≤ ⌊Real.sqrt b + 1⌋₊ := Nat.floor_le_floor h
    _ = ⌊Real.sqrt b⌋₊ + 1 := Nat.floor_add_one (Real.sqrt_nonneg b)

lemma Nz_near {t x x' : ℝ} (ht : 0 ≤ t) (hx' : 6 * 10 ^ 10 ≤ x') (h : |x - x'| ≤ 1 / 10) :
    Nz t x ≤ Nz t x' + 1 := by
  unfold Nz
  apply floor_sqrt_le (by have := Q_pos hx'; positivity)
  rw [abs_le] at h
  have : x / (4 * π) ≤ x' / (4 * π) + 1 := by
    rw [div_add_one (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [Real.pi_gt_three]
  linarith

/-- **`ApproxDisk X` from the named statements** (HB main.tex:1097-1109 with eq (frozen-error)). -/
theorem approxDisk_of_props (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hAr : AriasRS)
    (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights)
    (hF : FrozenWeights) : ApproxDisk X := by
  intro t ht x hx
  have hx6 : 6 * 10 ^ 10 ≤ x := le_trans X_ge hx
  have hX : (6 * 10 ^ 10 : ℝ) + 1 ≤ X := by norm_num [X]
  -- the centre
  have hc : Band ⟨x, p⟩ := ⟨hx6, by norm_num [p], by norm_num [p]⟩
  have key := approx hRS hRes hG hAr hRA hNo hS hW ht hc
  refine ⟨key.trans (by norm_num), fun z hz => ?_⟩
  obtain ⟨r1, r2, i1, i2⟩ := disk_re_im hz
  have hzr : 6 * 10 ^ 10 ≤ z.re := by linarith
  have hzB : Band z := ⟨hzr, i1, by linarith⟩
  have hEz := approx hRS hRes hG hAr hRA hNo hS hW ht hzB
  set N1 := Nz t z.re
  set N0 := Nz t x
  have hN0 : N0 ≤ N1 + 1 := Nz_near ht.1 hzr (by rw [abs_le]; constructor <;> linarith)
  have hN1 : N1 ≤ N0 + 1 := Nz_near ht.1 hx6 (by rw [abs_le]; constructor <;> linarith)
  have hN1g : 60000 ≤ N1 := Nz_ge60 ht.1 hzr
  -- the extra summand
  have extra : ∀ n : ℕ, 60000 ≤ n → ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ ≤ 1 / (n : ℝ) ^ 2 →
      ‖gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 1.02 * ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ →
      ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z + gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 3 / 60000 ^ 2 := by
    intro n hn h1 h2
    have hn' : (60000 : ℝ) ≤ n := by exact_mod_cast hn
    have hinv : 1 / (n : ℝ) ^ 2 ≤ 1 / 60000 ^ 2 := by gcongr
    refine (norm_add_le _ _).trans ?_
    nlinarith [norm_nonneg ((hw t n : ℂ) / (n : ℂ) ^ sB t z)]
  have hfin : (2 : ℝ) / 10 ^ 8 + 3 / 60000 ^ 2 ≤ 2 / 10 ^ 6 := by norm_num
  rcases Nat.lt_trichotomy N0 N1 with h | h | h
  · -- `N0 = N1 − 1`: `E_{N0} = E_{N1} + (summand N1)`
    have e : N1 = N0 + 1 := by omega
    have hE := Eerr_succ t N0 z
    rw [← e] at hE
    have hm := hW t ht z hzB N1 (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    have hx1 := extra N1 hN1g hm.1 (hm.2.trans (by gcongr; norm_num))
    have : Eerr t N0 z = Eerr t N1 z + ((hw t N1 : ℂ) / (N1 : ℂ) ^ sB t z +
        gam t z * ((hw t N1 : ℂ) / (N1 : ℂ) ^ sA t z)) := by rw [hE]; ring
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [h]; exact hEz.trans (by norm_num)
  · -- `N0 = N1 + 1`
    have e : N0 = N1 + 1 := by omega
    rw [e, Eerr_succ]
    obtain ⟨f1, f2⟩ := hF t ht z hzr i1 (by linarith)
    have hx1 := extra (N1 + 1) (by omega) f1 f2
    refine (norm_sub_le _ _).trans ?_
    linarith

/-! ### Feeding the heat-flow bound (D4c-5c `deBruijnNewmanConstant_le_heatFlow_of_rows`) -/

/-- **`Λ ≤ 0.13963`** from `ZetaZeroFreeRight b`, `HeadLemma X`, `RowScalarsAll`, `TopSimpleAttain` and the nine
named statements above in place of `ApproxDisk X`. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_approxProps {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma X)
    (hRS : RSFormula) (hRes : RSResidues) (hG : SubGaussian) (hAr : AriasRS) (hRA : RemainderFromArias)
    (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) (hF : FrozenWeights)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Rows.deBruijnNewmanConstant_le_heatFlow_of_rows hb1 hb2 hb hhead
    (approxDisk_of_props hRS hRes hG hAr hRA hNo hS hW hF) hs hk

end DbnConverse.HeatFlow.Approx
