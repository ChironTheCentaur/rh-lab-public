/-
**Heat-flow rung R1: the conjugate-pair kernel and the barrier** (real algebra, no zeta).

This file formalises the elementary layer of the collective comparison in
R. Hakimoglu-Brown, arXiv:2610.12803 (draft of 7 Oct 2026, not refereed), building on the
Polymath15 zero dynamics (D.H.J. Polymath, *Effective approximation of heat flow evolution of the
Riemann ξ function, and a new upper bound for the de Bruijn–Newman constant*, Res. Math. Sci. 2019).
All of the mathematics here is theirs. This is a formalisation, not a new result, and **not a bound on
Λ**: nothing below mentions `H_t` or ζ. The rungs that use it are R3 (the conditional comparison
theorem) and later; see section E.
(The scope names this file `HeatFlow/Kernel.lean`; it is `HeatFlowKernel.lean` so that the package's
`DbnConverse/*.lean` audit glob covers it.)

Contents, with the source lines of `main.tex` (arXiv source of 2610.12803):

* `pairKernel Y d v = (Y-v)/(d²+(Y-v)²) + (Y+v)/(d²+(Y+v)²)`, the kernel `K_Y(d,v)` (main.tex:197-201)
  and its closed form `pairKernel_eq`; `pairKernel_nonneg` (`v ≤ h`), `pairKernel_pos_of_one_le`
  (`|d| ≥ 1`, `|v| ≤ 1`) (main.tex:202-205).
* The complex identities that make it the kernel (Polymath Prop 3.1 velocity, main.tex:194-206, 1213):
  `im_pair_velocity` (a conjugate pair moves the top zero's imaginary part by `-2 K_h`),
  `im_own_conjugate` (its own conjugate gives `-1/h`), `neg_im_pair_logDeriv` (a pair's term in
  `S(x,p,t) = -Im H'/H(x+ip)` is `K_p`).
* `pairKernel_eq_DΔ`: `K_p = 2pw/Δ` with `D = d²`, `r = v²`, `w = D+B-r`, `Δ = w²+4Dr` (main.tex:991-993);
  `hasDerivAt_pairKernel`: `∂_p K_p = ((2w+4B)Δ − 8Bw²)/Δ²`.
* `kernel_derivative`: **Lemma kernel-derivative** (main.tex:974-1005): if the polynomial
  `Φ = 2Δ² − (D+A₂+3r)𝒩` is `≥ 0` on `D ≥ 0`, `0 ≤ r ≤ A₂`, then
  `K_h(d,v) ≥ h(λ/p · K_p(d,v) − μ ∂_pK_p(d,v))` for `0 < h² ≤ A₂`, `0 ≤ v ≤ h`, `(d,v) ≠ (0,h)`.
  `kernelPoly_one_zero` and `kernelPoly_one_zero_nonneg`: the case `λ = 1, μ = 0` when `B ≥ 5A₂`
  (main.tex:1007-1009).
* The own pair: `pairKernel_own`, `pairKernelDeriv_own` (main.tex:1222-1225) and the monotone bracket
  `ownBracket_ge_stepRate` (main.tex:1229-1230), with `stepRate` the `k_i` of eq. (new-k) (main.tex:1199-1203).
* `collective_step`: the summed form. Over any family of conjugate pairs and half-weighted real zeros,
  pairwise kernel bounds plus `S ≥ C` and `∂_pS ≤ G` give `S' K_h ≥ h·k/4`; `sq_velocity_le` then gives
  `q' = 2hh' ≤ −2 − kq` for `q = h²` (main.tex:1213-1231).
* `barrier`: `Q(t) = (q₀ + 2/k)e^{−k(t−t₀)} − 2/k`, the solution of `Q' = −2 − kQ` (main.tex:640-660);
  `barrier_le_iff_gate`: the exponential gate `e^{kd}(2 + k q₁) ≥ 2 + k q₀` is exactly `Q(t₀+d) ≤ q₁`;
  `barrier_hitTime`: `Q` reaches `b` at `t₀ + (1/k) log((2+kq₀)/(2+kb))` (main.tex:668-672).
* `le_barrier`: **the first-contact comparison**. A continuous `f` with `f(t₀) ≤ q₀` whose lower right
  Dini derivative is `≤ −2 − k f` *at every contact with the barrier* stays below the barrier. This is
  HB's strict-barrier argument with `Q_ε` and `ε ↓ 0` (main.tex:644-662), for a scalar `f`. Applying it
  to the maximal squared height `M(t)` (simple contact, Hermite splitting, compact attainment) is R3/R4.
* `one_step_rate`: the numbers of the one-step bound at `a = 9/16` (main.tex:637-639): `k = 4675/988`.
-/
import Mathlib

open Real Set Filter Topology

noncomputable section

namespace DbnConverse.HeatFlow

/-! ### The conjugate-pair kernel -/

/-- The conjugate-pair kernel `K_Y(d,v) = (Y−v)/(d²+(Y−v)²) + (Y+v)/(d²+(Y+v)²)`. -/
def pairKernel (Y d v : ℝ) : ℝ := (Y - v) / (d ^ 2 + (Y - v) ^ 2) + (Y + v) / (d ^ 2 + (Y + v) ^ 2)

lemma pairKernel_eq {Y d v : ℝ} (h1 : d ^ 2 + (Y - v) ^ 2 ≠ 0) (h2 : d ^ 2 + (Y + v) ^ 2 ≠ 0) :
    pairKernel Y d v =
      2 * Y * (d ^ 2 + Y ^ 2 - v ^ 2) / ((d ^ 2 + (Y - v) ^ 2) * (d ^ 2 + (Y + v) ^ 2)) := by
  unfold pairKernel
  field_simp
  ring

/-- Pairs no higher than `h` contribute nonnegatively to `K_h`. -/
lemma pairKernel_nonneg {h d v : ℝ} (hv0 : 0 ≤ v) (hvh : v ≤ h) : 0 ≤ pairKernel h d v := by
  unfold pairKernel
  have : 0 ≤ h + v := by linarith
  positivity

/-- A pair at horizontal distance `≥ 1` and height `≤ 1` contributes positively to `K_h`, `h > 0`. -/
lemma pairKernel_pos_of_one_le {h d v : ℝ} (hh : 0 < h) (hd : 1 ≤ |d|) (hv : |v| ≤ 1) :
    0 < pairKernel h d v := by
  have hd2 : 1 ≤ d ^ 2 := by
    have := mul_le_mul hd hd zero_le_one (abs_nonneg d)
    simpa [← sq, sq_abs] using this
  have hv2 : v ^ 2 ≤ 1 := by
    have := mul_le_mul hv hv (abs_nonneg v) zero_le_one
    simpa [← sq, sq_abs] using this
  have p1 : 0 < d ^ 2 + (h - v) ^ 2 := by positivity
  have p2 : 0 < d ^ 2 + (h + v) ^ 2 := by positivity
  rw [pairKernel_eq p1.ne' p2.ne']
  have : 0 < d ^ 2 + h ^ 2 - v ^ 2 := by nlinarith
  positivity

/-! ### Why it is the kernel: the complex identities -/

/-- A conjugate pair `ρ, ρ̄` with `ρ = (x − d) + iv` changes the imaginary part of the velocity
`2/(z−ρ) + 2/(z−ρ̄)` of the zero `z = x + ih` by `−2 K_h(d,v)`. -/
lemma im_pair_velocity (x h d v : ℝ) (h1 : d ^ 2 + (h - v) ^ 2 ≠ 0) (h2 : d ^ 2 + (h + v) ^ 2 ≠ 0) :
    (2 / ((⟨x, h⟩ : ℂ) - ⟨x - d, v⟩) + 2 / ((⟨x, h⟩ : ℂ) - ⟨x - d, -v⟩)).im =
      -2 * pairKernel h d v := by
  have e1 : (⟨x, h⟩ : ℂ) - ⟨x - d, v⟩ = ⟨d, h - v⟩ := by apply Complex.ext <;> simp
  have e2 : (⟨x, h⟩ : ℂ) - ⟨x - d, -v⟩ = ⟨d, h + v⟩ := by apply Complex.ext <;> simp
  rw [e1, e2, Complex.add_im, Complex.div_im, Complex.div_im]
  simp only [Complex.normSq_mk, Complex.re_ofNat, Complex.im_ofNat]
  unfold pairKernel
  have h1' : d * d + (h - v) * (h - v) ≠ 0 := by simpa [sq] using h1
  have h2' : d * d + (h + v) * (h + v) ≠ 0 := by simpa [sq] using h2
  field_simp
  ring

/-- The zero's own conjugate `x − ih` contributes `−1/h` to the imaginary part of its velocity. -/
lemma im_own_conjugate (x h : ℝ) (hh : h ≠ 0) :
    (2 / ((⟨x, h⟩ : ℂ) - ⟨x, -h⟩)).im = -1 / h := by
  have e : (⟨x, h⟩ : ℂ) - ⟨x, -h⟩ = ⟨0, 2 * h⟩ := by apply Complex.ext <;> simp; ring
  rw [e, Complex.div_im]
  simp only [Complex.normSq_mk, Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

/-- A conjugate pair's term in `S = −Im H'/H(x + ip)`: `−Im(1/(z−ρ) + 1/(z−ρ̄)) = K_p(d,v)` at
`z = x + ip`, `ρ = (x − d) + iv`. -/
lemma neg_im_pair_logDeriv (x p d v : ℝ) (h1 : d ^ 2 + (p - v) ^ 2 ≠ 0)
    (h2 : d ^ 2 + (p + v) ^ 2 ≠ 0) :
    -(1 / ((⟨x, p⟩ : ℂ) - ⟨x - d, v⟩) + 1 / ((⟨x, p⟩ : ℂ) - ⟨x - d, -v⟩)).im = pairKernel p d v := by
  have e1 : (⟨x, p⟩ : ℂ) - ⟨x - d, v⟩ = ⟨d, p - v⟩ := by apply Complex.ext <;> simp
  have e2 : (⟨x, p⟩ : ℂ) - ⟨x - d, -v⟩ = ⟨d, p + v⟩ := by apply Complex.ext <;> simp
  rw [e1, e2, Complex.add_im, Complex.div_im, Complex.div_im]
  simp only [Complex.normSq_mk, Complex.one_re, Complex.one_im]
  unfold pairKernel
  have h1' : d * d + (p - v) * (p - v) ≠ 0 := by simpa [sq] using h1
  have h2' : d * d + (p + v) * (p + v) ≠ 0 := by simpa [sq] using h2
  field_simp
  ring

/-! ### The `(D, r)` form and the `p`-derivative -/

/-- `w = D + B − r`. -/
def kw (B D r : ℝ) : ℝ := D + B - r

/-- `Δ = w² + 4Dr`. -/
def kΔ (B D r : ℝ) : ℝ := kw B D r ^ 2 + 4 * D * r

/-- `∂_p K_p` as an explicit function of `(p, d, v)`: `((2w + 4B)Δ − 8Bw²)/Δ²`, `B = p²`, `D = d²`,
`r = v²`. -/
def pairKernelDeriv (p d v : ℝ) : ℝ :=
  ((2 * kw (p ^ 2) (d ^ 2) (v ^ 2) + 4 * p ^ 2) * kΔ (p ^ 2) (d ^ 2) (v ^ 2) -
      8 * p ^ 2 * kw (p ^ 2) (d ^ 2) (v ^ 2) ^ 2) / kΔ (p ^ 2) (d ^ 2) (v ^ 2) ^ 2

lemma kΔ_eq (p d v : ℝ) :
    kΔ (p ^ 2) (d ^ 2) (v ^ 2) = (d ^ 2 + (p - v) ^ 2) * (d ^ 2 + (p + v) ^ 2) := by
  unfold kΔ kw; ring

lemma den_pos_of_lt {p d v : ℝ} (hvp : v < p) : 0 < d ^ 2 + (p - v) ^ 2 := by
  have : 0 < p - v := by linarith
  positivity

lemma den_pos_of_lt' {p d v : ℝ} (hv0 : 0 ≤ v) (hvp : v < p) : 0 < d ^ 2 + (p + v) ^ 2 := by
  have : 0 < p + v := by linarith
  positivity

/-- `K_p = 2pw/Δ` (main.tex:992). -/
lemma pairKernel_eq_DΔ {p d v : ℝ} (h1 : d ^ 2 + (p - v) ^ 2 ≠ 0) (h2 : d ^ 2 + (p + v) ^ 2 ≠ 0) :
    pairKernel p d v = 2 * p * kw (p ^ 2) (d ^ 2) (v ^ 2) / kΔ (p ^ 2) (d ^ 2) (v ^ 2) := by
  rw [pairKernel_eq h1 h2, kΔ_eq]; unfold kw; ring

/-- `∂_p K_p(d,v) = ((2w + 4B)Δ − 8Bw²)/Δ²` (main.tex:993), wherever both denominators are nonzero. -/
lemma hasDerivAt_pairKernel {p d v : ℝ} (h1 : d ^ 2 + (p - v) ^ 2 ≠ 0)
    (h2 : d ^ 2 + (p + v) ^ 2 ≠ 0) :
    HasDerivAt (fun Y => pairKernel Y d v) (pairKernelDeriv p d v) p := by
  have a1 : HasDerivAt (fun Y : ℝ => Y - v) 1 p := (hasDerivAt_id p).sub_const v
  have a2 : HasDerivAt (fun Y : ℝ => Y + v) 1 p := (hasDerivAt_id p).add_const v
  have b1 : HasDerivAt (fun Y : ℝ => d ^ 2 + (Y - v) ^ 2) (2 * (p - v)) p := by
    have := (a1.pow 2).const_add (d ^ 2); convert this using 1; simp
  have b2 : HasDerivAt (fun Y : ℝ => d ^ 2 + (Y + v) ^ 2) (2 * (p + v)) p := by
    have := (a2.pow 2).const_add (d ^ 2); convert this using 1; simp
  have := (a1.div b1 h1).add (a2.div b2 h2)
  unfold pairKernel
  convert this using 1
  have hΔ : kΔ (p ^ 2) (d ^ 2) (v ^ 2) ≠ 0 := by rw [kΔ_eq]; exact mul_ne_zero h1 h2
  unfold pairKernelDeriv
  rw [kΔ_eq]
  unfold kw
  field_simp
  ring

/-! ### Lemma kernel-derivative -/

/-- `𝒩 = 2λwΔ − μ(2w + 4B)Δ + 8μBw²`. -/
def kN (B lam mu D r : ℝ) : ℝ :=
  2 * lam * kw B D r * kΔ B D r - mu * (2 * kw B D r + 4 * B) * kΔ B D r + 8 * mu * B * kw B D r ^ 2

/-- The kernel polynomial `Φ(D,r) = 2Δ² − (D + A₂ + 3r)𝒩` (eq. kernel-poly, main.tex:984-986). -/
def kernelPoly (B A₂ lam mu D r : ℝ) : ℝ := 2 * kΔ B D r ^ 2 - (D + A₂ + 3 * r) * kN B lam mu D r

/-- `K_h/h ≥ 2/(D + A + 3r)` for `A = h²`, `r = v² ≤ A`, `(d,v) ≠ (0,h)` (main.tex:997-1001). -/
lemma pairKernel_div_ge {h d v : ℝ} (hh : 0 < h) (hv0 : 0 ≤ v) (hvh : v ≤ h)
    (hne : (d, v) ≠ (0, h)) :
    2 / (d ^ 2 + h ^ 2 + 3 * v ^ 2) ≤ pairKernel h d v / h := by
  have hpos1 : 0 < d ^ 2 + (h - v) ^ 2 := by
    rcases eq_or_ne d 0 with rfl | hd
    · have : v ≠ h := fun e => hne (by simp [e])
      have : 0 < h - v := by rcases lt_or_eq_of_le hvh with h' | h' <;> [linarith; exact absurd h' this]
      positivity
    · have : 0 < d ^ 2 := by positivity
      positivity
  have hpos2 : 0 < d ^ 2 + (h + v) ^ 2 := by
    have : 0 < h + v := by linarith
    positivity
  rw [pairKernel_eq hpos1.ne' hpos2.ne']
  -- v0 = D + A − r > 0
  have hv0pos : 0 < d ^ 2 + h ^ 2 - v ^ 2 := by
    rcases eq_or_ne d 0 with rfl | hd
    · have : v ≠ h := fun e => hne (by simp [e])
      have : v < h := lt_of_le_of_ne hvh this
      nlinarith
    · have : 0 < d ^ 2 := by positivity
      nlinarith
  have hden : 0 < d ^ 2 + h ^ 2 + 3 * v ^ 2 := by positivity
  rw [div_div, div_le_div_iff₀ hden (by positivity)]
  -- (product of the two denominators) = v0² + 4Dr, and v0 ≥ D
  have hprod : (d ^ 2 + (h - v) ^ 2) * (d ^ 2 + (h + v) ^ 2) =
      (d ^ 2 + h ^ 2 - v ^ 2) ^ 2 + 4 * d ^ 2 * v ^ 2 := by ring
  rw [hprod]
  have hr : v ^ 2 ≤ h ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg v) (sub_nonneg.2 hr)) hh.le, sq_nonneg d,
    mul_nonneg (sq_nonneg d) (sq_nonneg v)]

/-- **Lemma kernel-derivative** (Hakimoglu-Brown, main.tex:974-1005). -/
theorem kernel_derivative {p A₂ lam mu : ℝ} (hp : 0 < p) (hA₂ : 0 < A₂) (hA₂B : A₂ < p ^ 2)
    (hΦ : ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ A₂ → 0 ≤ kernelPoly (p ^ 2) A₂ lam mu D r)
    {h d v : ℝ} (hh : 0 < h) (hhA : h ^ 2 ≤ A₂) (hv0 : 0 ≤ v) (hvh : v ≤ h)
    (hne : (d, v) ≠ (0, h)) :
    h * (lam / p * pairKernel p d v - mu * pairKernelDeriv p d v) ≤ pairKernel h d v := by
  have hhp : h < p := by nlinarith
  have hvp : v < p := lt_of_le_of_lt hvh hhp
  have e1 := den_pos_of_lt (d := d) hvp
  have e2 := den_pos_of_lt' (d := d) hv0 hvp
  have hD0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hr0 : 0 ≤ v ^ 2 := sq_nonneg v
  have hrA : v ^ 2 ≤ A₂ := by nlinarith
  have hΔ : 0 < kΔ (p ^ 2) (d ^ 2) (v ^ 2) := by rw [kΔ_eq]; positivity
  -- the bracket is 𝒩/Δ²
  have hbr : lam / p * pairKernel p d v - mu * pairKernelDeriv p d v =
      kN (p ^ 2) lam mu (d ^ 2) (v ^ 2) / kΔ (p ^ 2) (d ^ 2) (v ^ 2) ^ 2 := by
    rw [pairKernel_eq_DΔ e1.ne' e2.ne']
    unfold pairKernelDeriv kN
    field_simp
    ring
  rw [hbr]
  -- K_h/h ≥ 2/(D + A₂ + 3r)
  have hKh := pairKernel_div_ge hh hv0 hvh hne
  have hden : 0 < d ^ 2 + h ^ 2 + 3 * v ^ 2 := by positivity
  have hden2 : 0 < d ^ 2 + A₂ + 3 * v ^ 2 := by positivity
  have step1 : 2 / (d ^ 2 + A₂ + 3 * v ^ 2) ≤ pairKernel h d v / h :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) hden (by linarith)) hKh
  have key : kN (p ^ 2) lam mu (d ^ 2) (v ^ 2) / kΔ (p ^ 2) (d ^ 2) (v ^ 2) ^ 2 ≤ pairKernel h d v / h := by
    rcases le_or_gt (kN (p ^ 2) lam mu (d ^ 2) (v ^ 2)) 0 with hN | hN
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg hN (by positivity))
        (le_trans (by positivity) step1)
    · refine le_trans ?_ step1
      have := hΦ (d ^ 2) (v ^ 2) hD0 hr0 hrA
      unfold kernelPoly at this
      rw [div_le_div_iff₀ (by positivity) hden2]
      nlinarith
  calc h * (kN (p ^ 2) lam mu (d ^ 2) (v ^ 2) / kΔ (p ^ 2) (d ^ 2) (v ^ 2) ^ 2)
      ≤ h * (pairKernel h d v / h) := mul_le_mul_of_nonneg_left key hh.le
    _ = pairKernel h d v := by field_simp

/-- For `λ = 1`, `μ = 0` the kernel polynomial is `2Δ{w(B − A₂ − 4r) + 4Dr}` (main.tex:1007-1008). -/
lemma kernelPoly_one_zero (B A₂ D r : ℝ) :
    kernelPoly B A₂ 1 0 D r = 2 * kΔ B D r * (kw B D r * (B - A₂ - 4 * r) + 4 * D * r) := by
  unfold kernelPoly kN kΔ kw; ring

/-- ... which is nonnegative when `B ≥ 5A₂` (main.tex:1008-1009): the earlier `5q` comparison. -/
lemma kernelPoly_one_zero_nonneg {B A₂ D r : ℝ} (hB : 5 * A₂ ≤ B) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hrA : r ≤ A₂) : 0 ≤ kernelPoly B A₂ 1 0 D r := by
  rw [kernelPoly_one_zero]
  have hw : 0 ≤ kw B D r := by unfold kw; linarith
  have hΔ : 0 ≤ kΔ B D r := by unfold kΔ; positivity
  have : 0 ≤ B - A₂ - 4 * r := by linarith
  positivity

/-! ### The own pair and the step rate `k_i` -/

/-- The removed own pair at height `p`: `K_p(0,h) = 2p/(B − q)` (main.tex:1224). -/
lemma pairKernel_own {p h : ℝ} (hh : 0 ≤ h) (hhp : h < p) :
    pairKernel p 0 h = 2 * p / (p ^ 2 - h ^ 2) := by
  have a : 0 < p - h := by linarith
  have b : 0 < p + h := by linarith
  have c : 0 < p ^ 2 - h ^ 2 := by nlinarith
  unfold pairKernel
  field_simp
  ring

/-- `∂_pK_p(0,h) = −2(B + q)/(B − q)²` (main.tex:1225). -/
lemma pairKernelDeriv_own {p h : ℝ} (hh : 0 ≤ h) (hhp : h < p) :
    pairKernelDeriv p 0 h = -2 * (p ^ 2 + h ^ 2) / (p ^ 2 - h ^ 2) ^ 2 := by
  have c : 0 < p ^ 2 - h ^ 2 := by nlinarith
  unfold pairKernelDeriv kΔ kw
  have : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [this]
  field_simp
  ring

/-- `k_i = 4{λC/p − μG − 2λ/(B − q_i) − 2μ(B + q_i)/(B − q_i)²}` (eq. new-k, main.tex:1199-1203). -/
def stepRate (p q lam mu C G : ℝ) : ℝ :=
  4 * (lam * C / p - mu * G - 2 * lam / (p ^ 2 - q) - 2 * mu * (p ^ 2 + q) / (p ^ 2 - q) ^ 2)

/-- The own-pair bracket at squared height `q` is at least `k_i/4` whenever `0 ≤ q ≤ q_i < B`
(main.tex:1227-1230: "the last bracket decreases with `q < B`"). -/
lemma ownBracket_ge_stepRate {p q qi lam mu C G : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hq0 : 0 ≤ q) (hq : q ≤ qi) (hqi : qi < p ^ 2) :
    stepRate p qi lam mu C G / 4 ≤
      lam / p * (C - 2 * p / (p ^ 2 - q)) - mu * (G + 2 * (p ^ 2 + q) / (p ^ 2 - q) ^ 2) := by
  have h1 : 0 < p ^ 2 - qi := by linarith
  have h2 : 0 < p ^ 2 - q := by linarith
  have m1 : 2 * lam / (p ^ 2 - q) ≤ 2 * lam / (p ^ 2 - qi) :=
    div_le_div_of_nonneg_left (by linarith) h1 (by linarith)
  have m2 : 2 * mu * (p ^ 2 + q) / (p ^ 2 - q) ^ 2 ≤ 2 * mu * (p ^ 2 + qi) / (p ^ 2 - qi) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos h2 2) (pow_pos h1 2)]
    have hsq : (p ^ 2 - qi) ^ 2 ≤ (p ^ 2 - q) ^ 2 := by nlinarith
    have : (p ^ 2 + q) * (p ^ 2 - qi) ^ 2 ≤ (p ^ 2 + qi) * (p ^ 2 - q) ^ 2 :=
      mul_le_mul (by linarith) hsq (sq_nonneg _) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * mu)]
  unfold stepRate
  have e : lam / p * (C - 2 * p / (p ^ 2 - q)) - mu * (G + 2 * (p ^ 2 + q) / (p ^ 2 - q) ^ 2) =
      lam * C / p - mu * G - 2 * lam / (p ^ 2 - q) - 2 * mu * (p ^ 2 + q) / (p ^ 2 - q) ^ 2 := by
    field_simp
    ring
  rw [e]
  linarith

/-! ### The collective step -/

/-- **The collective step** (proof of Thm derivative-step, main.tex:1209-1231), for an arbitrary family
of zeros indexed by `ι` with weights `c` (`1` for a conjugate pair, `1/2` for a real zero), each at
horizontal offset `d j` and height `v j`. The index `j₀` is the top zero's own pair, at `(0, h)`.
`S = Σ c K_p ≥ C` and `∂_pS = Σ c ∂_pK_p ≤ G` (summed over *all* zeros, own pair included), and
the kernel polynomial certificate, give `Σ_{j ≠ j₀} c_j K_h(d_j, v_j) ≥ h k_i/4`. -/
theorem collective_step {ι : Type*} [DecidableEq ι] (c d v : ι → ℝ) (j₀ : ι) {p qi lam mu C G h : ℝ}
    (hp : 0 < p) (hqi : qi < p ^ 2) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hΦ : ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ qi → 0 ≤ kernelPoly (p ^ 2) qi lam mu D r)
    (hh : 0 < h) (hhq : h ^ 2 ≤ qi)
    (hc : ∀ j, 0 ≤ c j) (hc₀ : c j₀ = 1) (hd₀ : d j₀ = 0) (hv₀ : v j₀ = h)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ h) (hne : ∀ j, j ≠ j₀ → (d j, v j) ≠ (0, h))
    (sKh : Summable fun j => c j * pairKernel h (d j) (v j))
    (sKp : Summable fun j => c j * pairKernel p (d j) (v j))
    (sdKp : Summable fun j => c j * pairKernelDeriv p (d j) (v j))
    (hS : C ≤ ∑' j, c j * pairKernel p (d j) (v j))
    (hdS : ∑' j, c j * pairKernelDeriv p (d j) (v j) ≤ G) :
    h * stepRate p qi lam mu C G / 4 ≤
      ∑' j, (if j = j₀ then 0 else c j * pairKernel h (d j) (v j)) := by
  have hA : 0 < qi := lt_of_lt_of_le (by positivity) hhq
  have hhp : h < p := by nlinarith
  -- termwise bound
  set T : ι → ℝ := fun j => if j = j₀ then 0 else c j * pairKernel h (d j) (v j)
  set U : ι → ℝ := fun j => if j = j₀ then 0 else
    c j * (h * (lam / p * pairKernel p (d j) (v j) - mu * pairKernelDeriv p (d j) (v j)))
  have hTU : ∀ j, U j ≤ T j := by
    intro j
    by_cases hj : j = j₀
    · simp [T, U, hj]
    · simp only [T, U, hj, ite_false]
      exact mul_le_mul_of_nonneg_left
        (kernel_derivative hp hA hqi hΦ hh hhq (hv j).1 (hv j).2 (hne j hj)) (hc j)
  -- summability of the punctured families
  have sT : Summable T := by
    refine (sKh.indicator {j | j ≠ j₀}).congr fun j => ?_
    by_cases hj : j = j₀ <;> simp [T, hj, Set.indicator]
  have sFull : Summable fun j => c j * (h * (lam / p * pairKernel p (d j) (v j) -
      mu * pairKernelDeriv p (d j) (v j))) := by
    have := ((sKp.mul_left (h * (lam / p))).sub (sdKp.mul_left (h * mu)))
    refine this.congr fun j => ?_
    ring
  have sU : Summable U := by
    refine (sFull.indicator {j | j ≠ j₀}).congr fun j => ?_
    by_cases hj : j = j₀ <;> simp [U, hj, Set.indicator]
  -- Σ U = (full sum) − (own term)
  have hsplit := sFull.tsum_eq_add_tsum_ite j₀
  have hUeq : ∑' j, U j = ∑' j, c j * (h * (lam / p * pairKernel p (d j) (v j) -
      mu * pairKernelDeriv p (d j) (v j))) - h * (lam / p * pairKernel p 0 h -
      mu * pairKernelDeriv p 0 h) := by
    rw [hsplit, hc₀, hd₀, hv₀, one_mul]
    have : (fun j => if j = j₀ then 0 else c j * (h * (lam / p * pairKernel p (d j) (v j) -
        mu * pairKernelDeriv p (d j) (v j)))) = U := rfl
    rw [this]; ring
  have hfull : ∑' j, c j * (h * (lam / p * pairKernel p (d j) (v j) -
      mu * pairKernelDeriv p (d j) (v j))) =
      h * (lam / p * ∑' j, c j * pairKernel p (d j) (v j) -
        mu * ∑' j, c j * pairKernelDeriv p (d j) (v j)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub (sKp.mul_left _) (sdKp.mul_left _),
      ← tsum_mul_left]
    congr 1; funext j; ring
  rw [hfull, pairKernel_own hh.le hhp, pairKernelDeriv_own hh.le hhp] at hUeq
  have hbr := ownBracket_ge_stepRate (C := C) (G := G) hp hlam hmu (sq_nonneg h) hhq hqi
  have hmono : h * stepRate p qi lam mu C G / 4 ≤ ∑' j, U j := by
    rw [hUeq]
    have i1 : lam / p * C ≤ lam / p * ∑' j, c j * pairKernel p (d j) (v j) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have i2 : mu * ∑' j, c j * pairKernelDeriv p (d j) (v j) ≤ mu * G :=
      mul_le_mul_of_nonneg_left hdS hmu
    have : stepRate p qi lam mu C G / 4 ≤
        lam / p * ∑' j, c j * pairKernel p (d j) (v j) -
          mu * ∑' j, c j * pairKernelDeriv p (d j) (v j) -
          (lam / p * (2 * p / (p ^ 2 - h ^ 2)) - mu * (-2 * (p ^ 2 + h ^ 2) / (p ^ 2 - h ^ 2) ^ 2)) := by
      have e : lam / p * (C - 2 * p / (p ^ 2 - h ^ 2)) - mu * (G + 2 * (p ^ 2 + h ^ 2) /
          (p ^ 2 - h ^ 2) ^ 2) = lam / p * C - mu * G - (lam / p * (2 * p / (p ^ 2 - h ^ 2)) -
          mu * (-2 * (p ^ 2 + h ^ 2) / (p ^ 2 - h ^ 2) ^ 2)) := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left this hh.le]
  exact le_trans hmono (Summable.tsum_le_tsum hTU sU sT)

/-- **The squared-height inequality.** If the top zero's height `h > 0` moves with
`h' = −1/h − 2S'` and `S' ≥ h k/4`, then `q = h²` satisfies `q' = 2hh' ≤ −2 − kq` (main.tex:1231). -/
lemma sq_velocity_le {h h' S' k : ℝ} (hh : 0 < h) (hvel : h' = -1 / h - 2 * S')
    (hS : h * k / 4 ≤ S') : 2 * h * h' ≤ -2 - k * h ^ 2 := by
  rw [hvel]
  have : 2 * h * (-1 / h - 2 * S') = -2 - 4 * h * S' := by field_simp; ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hS hh.le]

/-! ### The barrier and the exponential gate -/

/-- The barrier `Q(t) = (q₀ + 2/k)e^{−k(t−t₀)} − 2/k`, the solution of `Q' = −2 − kQ`, `Q(t₀) = q₀`. -/
def barrier (k t₀ q₀ t : ℝ) : ℝ := (q₀ + 2 / k) * exp (-k * (t - t₀)) - 2 / k

lemma barrier_start (k t₀ q₀ : ℝ) : barrier k t₀ q₀ t₀ = q₀ := by
  simp [barrier]

lemma hasDerivAt_barrier {k : ℝ} (hk : k ≠ 0) (t₀ q₀ t : ℝ) :
    HasDerivAt (barrier k t₀ q₀) (-2 - k * barrier k t₀ q₀ t) t := by
  have h1 : HasDerivAt (fun t => -k * (t - t₀)) (-k) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-k)
  have := ((h1.exp).const_mul (q₀ + 2 / k)).sub_const (2 / k)
  unfold barrier
  convert this using 1
  field_simp
  ring

/-- **The gate.** For `k > 0`: `e^{kd}(2 + k q₁) ≥ 2 + k q₀` iff `Q(t₀ + d) ≤ q₁` (main.tex:1206). -/
lemma barrier_le_iff_gate {k t₀ q₀ q₁ d : ℝ} (hk : 0 < k) :
    barrier k t₀ q₀ (t₀ + d) ≤ q₁ ↔ 2 + k * q₀ ≤ exp (k * d) * (2 + k * q₁) := by
  unfold barrier
  have e : -k * (t₀ + d - t₀) = -(k * d) := by ring
  rw [e, exp_neg]
  have hE : 0 < exp (k * d) := exp_pos _
  constructor
  · intro h
    have h' : (q₀ + 2 / k) * (exp (k * d))⁻¹ ≤ q₁ + 2 / k := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hE] at h'
    have := mul_le_mul_of_nonneg_left h' hk.le
    have a : k * (q₀ + 2 / k) = 2 + k * q₀ := by field_simp; ring
    have b : k * ((q₁ + 2 / k) * exp (k * d)) = exp (k * d) * (2 + k * q₁) := by field_simp; ring
    linarith
  · intro h
    have h' : (q₀ + 2 / k) ≤ (q₁ + 2 / k) * exp (k * d) := by
      have a : q₀ + 2 / k = (2 + k * q₀) / k := by field_simp; ring
      have b : (q₁ + 2 / k) * exp (k * d) = exp (k * d) * (2 + k * q₁) / k := by field_simp; ring
      rw [a, b]
      exact div_le_div_of_nonneg_right h hk.le
    rw [← div_le_iff₀ hE, div_eq_mul_inv] at h'
    linarith

/-- The barrier reaches `b` at `t₀ + (1/k) log((2 + kq₀)/(2 + kb))` (main.tex:668-671). -/
lemma barrier_hitTime {k t₀ q₀ b : ℝ} (hk : 0 < k) (hq₀ : 0 < 2 + k * q₀) (hb : 0 < 2 + k * b) :
    barrier k t₀ q₀ (t₀ + 1 / k * log ((2 + k * q₀) / (2 + k * b))) = b := by
  unfold barrier
  have e : -k * (t₀ + 1 / k * log ((2 + k * q₀) / (2 + k * b)) - t₀) =
      log ((2 + k * b) / (2 + k * q₀)) := by
    rw [log_div hb.ne' hq₀.ne', log_div hq₀.ne' hb.ne']
    field_simp
    ring
  rw [e, exp_log (div_pos hb hq₀)]
  have a : q₀ + 2 / k = (2 + k * q₀) / k := by field_simp; ring
  rw [a, div_mul_div_comm, mul_comm (2 + k * q₀), ← div_mul_div_comm, div_self hq₀.ne', mul_one]
  field_simp
  ring

/-- **First-contact comparison** (HB main.tex:644-662, scalar form). Let `f` be continuous on
`[t₀, t₁]` with `f t₀ ≤ q₀`, and suppose that at every `t ∈ [t₀, t₁)` where `f` is at or above the
barrier `Q`, the lower right Dini derivative of `f` is at most `−2 − k f t`. Then `f ≤ Q` on `[t₀, t₁]`.
The proof is HB's strict-barrier argument: `Q_ε = Q + εφ` solves `Q_ε' = −2 − kQ_ε + ε` with
`Q_ε(t₀) = q₀ + ε`, so a first contact with `Q_ε` is impossible; then `ε ↓ 0`. Mathlib's
`image_le_of_liminf_slope_right_lt_deriv_boundary'` asks for the Dini bound at every point; its proof
only uses it at contact, and that proof is re-run here. -/
theorem le_barrier {f : ℝ → ℝ} {k t₀ t₁ q₀ : ℝ} (hk : 0 < k) (hf : ContinuousOn f (Icc t₀ t₁))
    (h₀ : f t₀ ≤ q₀)
    (hdini : ∀ x ∈ Ico t₀ t₁, barrier k t₀ q₀ x ≤ f x →
      ∀ r, -2 - k * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) :
    ∀ x ∈ Icc t₀ t₁, f x ≤ barrier k t₀ q₀ x := by
  set φ : ℝ → ℝ := fun t => exp (-k * (t - t₀)) + (1 - exp (-k * (t - t₀))) / k with hφ
  have hφd : ∀ t, HasDerivAt φ (1 - k * φ t) t := by
    intro t
    have h1 : HasDerivAt (fun t => -k * (t - t₀)) (-k) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-k)
    have := (h1.exp).add (((h1.exp).const_sub 1).div_const k)
    convert this using 1
    simp only [hφ]
    field_simp
    ring
  have hφpos : ∀ x, t₀ ≤ x → 0 < φ x := by
    intro x hx
    simp only [hφ]
    have e0 : 0 < exp (-k * (x - t₀)) := exp_pos _
    have e1 : exp (-k * (x - t₀)) ≤ 1 := by
      rw [exp_le_one_iff]; nlinarith
    have : 0 ≤ (1 - exp (-k * (x - t₀))) / k := div_nonneg (by linarith) hk.le
    linarith
  have hε : ∀ ε > 0, ∀ x ∈ Icc t₀ t₁, f x ≤ barrier k t₀ q₀ x + ε * φ x := by
    intro ε hε0
    set Bε : ℝ → ℝ := fun t => barrier k t₀ q₀ t + ε * φ t
    have hBd : ∀ t, HasDerivAt Bε (-2 - k * barrier k t₀ q₀ t + ε * (1 - k * φ t)) t := fun t =>
      (hasDerivAt_barrier hk.ne' t₀ q₀ t).add ((hφd t).const_mul ε)
    have hBc : ContinuousOn Bε (Icc t₀ t₁) := fun t _ => (hBd t).continuousAt.continuousWithinAt
    change Icc t₀ t₁ ⊆ {x | f x ≤ Bε x}
    set s := {x | f x ≤ Bε x} ∩ Icc t₀ t₁
    have A : ContinuousOn (fun x => (f x, Bε x)) (Icc t₀ t₁) := hf.prodMk hBc
    have hs : IsClosed s := by
      simp only [s, inter_comm]
      exact A.preimage_isClosed_of_isClosed isClosed_Icc OrderClosedTopology.isClosed_le'
    have ha : f t₀ ≤ Bε t₀ := by
      have : Bε t₀ = q₀ + ε := by
        simp only [Bε, hφ, barrier_start, sub_self, mul_zero, exp_zero]; ring
      rw [this]; linarith
    apply hs.Icc_subset_of_forall_exists_gt ha
    rintro x ⟨hxB : f x ≤ Bε x, xab⟩ y hy
    rcases hxB.lt_or_eq with hxB | hxB
    · refine nonempty_of_mem (inter_mem ?_ (Ioc_mem_nhdsGT hy))
      have : ∀ᶠ x in 𝓝[Icc t₀ t₁] x, f x < Bε x :=
        A x (Ico_subset_Icc_self xab) (IsOpen.mem_nhds (isOpen_lt continuous_fst continuous_snd) hxB)
      have : ∀ᶠ x in 𝓝[>] x, f x < Bε x := nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem xab) this
      exact this.mono fun y => le_of_lt
    · have hφx := hφpos x xab.1
      have habove : barrier k t₀ q₀ x ≤ f x := by
        rw [hxB]; simp only [Bε]; nlinarith
      have hlt : -2 - k * f x < -2 - k * barrier k t₀ q₀ x + ε * (1 - k * φ x) := by
        rw [hxB]; simp only [Bε]; nlinarith
      rcases exists_between hlt with ⟨r, hfr, hrB⟩
      have hf' := hdini x xab habove r hfr
      have HB : ∀ᶠ z in 𝓝[>] x, r < slope Bε x z :=
        (hasDerivAt_iff_tendsto_slope_zero.1 (hBd x) |> fun _ =>
          (hasDerivWithinAt_iff_tendsto_slope' <| lt_irrefl x).1
            (hBd x).hasDerivWithinAt.Ioi_of_Ici (Ioi_mem_nhds hrB))
      obtain ⟨z, hfz, hzB, hz⟩ : ∃ z, slope f x z < r ∧ r < slope Bε x z ∧ z ∈ Ioc x y :=
        hf'.and_eventually (HB.and (Ioc_mem_nhdsGT hy)) |>.exists
      refine ⟨z, ?_, hz⟩
      have := (hfz.trans hzB).le
      rwa [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right (sub_pos.2 hz.1), hxB,
        sub_le_sub_iff_right] at this
  intro x hx
  have hφx := hφpos x hx.1
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have := hε (δ / (2 * φ x)) (by positivity) x hx
  have e : δ / (2 * φ x) * φ x = δ / 2 := by field_simp
  rw [e] at this
  linarith

/-! ### The one-step numbers at `a = 9/16` -/

/-- One-step rate `k₄(a) = 21/4 − 8/(16 − a)` at `a = 9/16` is `4675/988` (main.tex:637-639). -/
lemma one_step_rate : (21 / 4 : ℝ) - 8 / (16 - 9 / 16) = 4675 / 988 := by norm_num

/-- ... and the hitting-time ratio `(2 + ka)/(2 + kb)` at `a = 9/16`, `b = 1/25` is `73691/34608`, so
`barrier_hitTime` gives HB's `t_* = (988/4675) log(73691/34608)` (main.tex:671). -/
lemma one_step_ratio :
    (2 + 4675 / 988 * (9 / 16) : ℝ) / (2 + 4675 / 988 * (1 / 25)) = 73691 / 34608 := by norm_num

end DbnConverse.HeatFlow
