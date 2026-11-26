# dbn_converse: RH ⇔ Λ ≤ 0 and de Bruijn's Λ ≤ 1/2, in Lean

Status (2026-10-24): also **Λ ≥ 0** (`DbnConverse.Dobner.newmanConjecture`), see the section on Dobner's route.

Status (2026-10-23): `DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero :
RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0` builds with no sorry, no admit and no new axioms
(`#print axioms`: propext, Classical.choice, Quot.sound; `AxiomAudit.lean`). `RiemannHypothesis` is
Mathlib's. `deBruijnNewmanConstant` is the `EReal` infimum of {t | every zero of H_t is real}
(problems/debruijn_newman), so the statement does not claim Λ is finite.

Scripted check: lean-batch PASS at a7313866 (`verdicts/VERDICT_lean-batch_a731386.txt`): build, audit with plants, planted-sorry audit, ConversePlant 4 of 4 red, leanchecker replay, and a from-scratch replay of the whole import closure (Mathlib, PNT+, Hurwitz, DeBruijnNewman, LaguerrePolya) with an import-level kernel plant red.

This package only assembles three results proved elsewhere in rh-lab:

| piece | Lean name | where |
|---|---|---|
| RH ⇒ Λ ≤ 0 (and H_0(z) = ξ((1+iz)/2)/8) | `DeBruijnNewman.deBruijnNewmanConstant_le_zero` | problems/debruijn_newman, Constant.lean |
| the set is closed (Hurwitz) | `DeBruijnNewman.isClosed_deBruijnNewmanSet` | problems/debruijn_newman, Closed.lean; problems/hurwitz |
| the set is an up-set (Pólya) | `LaguerrePolya.mem_deBruijnNewmanSet_of_le` | problems/laguerre_polya, Flow.lean |
| Λ ≤ 0 ⇒ RH from up-set + closed | `DeBruijnNewman.riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet` | problems/debruijn_newman, Assembly.lean + Closed.lean |
| **RH ⇔ Λ ≤ 0** | `DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero` | this package, Converse.lean |

Pins: Lean v4.35.0, PrimeNumberTheoremAnd 127b50e (Mathlib 56a00585), the pins of
problems/laguerre_polya (needed for PNT+'s Hadamard factorization). problems/debruijn_newman and
problems/hurwitz are built here against that Mathlib.

## De Bruijn's bound Λ ≤ 1/2 (added 2026-10-23)

| statement | Lean name | file |
|---|---|---|
| f entire, even, real, order < 2, f(0) ≠ 0 ⇒ f(z) = lim f(0) ∏_{i∈s}(1 − z²/αᵢ) (PNT+ Hadamard) | `exists_prod_rep` | Strip.lean |
| conjugate-pair identity P(z+ia) − P(z−ia) = 8ya(y² + a² + (x−Re w)² − (Im w)²) | `pair_identity` | Strip.lean |
| **strip lemma**: non-real zeros of f in (Im)² ≤ D ⇒ non-real zeros of f(z+ia)+f(z−ia) in (Im)² ≤ D − a² | `strip_step` | Strip.lean |
| G a k z = ∫_0^∞ cosh(au)^k Φ(u) cos(zu) du; G a (k+1) z = (G a k (z+ia) + G a k (z−ia))/2 | `G`, `G_succ` | Bound.lean |
| zeros of H_0 have (Im)² ≤ 1; non-real zeros of G a k have (Im)² ≤ 1 − k a² | `H_zero_zeros`, `G_zeros` | Bound.lean |
| cosh(u/√n)^n → e^{u²/2}; G (1/√n) n → H_{1/2} pointwise | `tendsto_cosh_pow`, `tendsto_G` | Bound.lean |
| **every zero of H_{1/2} is real** | `half_mem_deBruijnNewmanSet` | Bound.lean |
| **Λ ≤ 1/2** (de Bruijn 1950), and t ∈ set for all t ≥ 1/2 | `deBruijnNewmanConstant_le_half`, `mem_deBruijnNewmanSet_of_half_le` | Bound.lean |

Scripted check: lean-batch PASS at f39fb558 (`verdicts/VERDICT_lean-batch_f39fb55.txt`), with a from-scratch replay of the whole import closure.

So Λ < ⊤ in `EReal`.

## Newman's bound Λ > −∞ (added 2026-10-24)

`DbnConverse.Newman.exists_deBruijnNewmanConstant_real`: there is a real `Λ ≤ 1/2` with
`deBruijnNewmanConstant = Λ` and, for every real `t`, **H_t has only real zeros ⇔ Λ ≤ t**
(de Bruijn 1950 + Newman 1976, C. M. Newman, "Fourier transforms with only real zeros", Proc. AMS 61
(1976) 245–251). `#print axioms`: propext, Classical.choice, Quot.sound only.

Route: not Newman's characterization of kernels (his Theorem: all-λ real-rootedness forces
`K t^{2m} e^{−αt⁴−βt²} ∏(1+t²/a_j²)e^{−t²/a_j²}`), but a shorter argument specific to Riemann's Φ:

1. With `X = πe^{4w}`, `Φ(w) = e^w f(X)`, `f(X) = ∑_{n≥1} (2n⁴X² − 3n²X)e^{−n²X}`, holomorphic on `Re X > 0`;
   so Φ continues holomorphically to the strip `|Im w| < π/8`, is even there, bounded and Lipschitz on
   closed sub-strips (NewmanSeries.lean).
2. `f` has a zero `X₀` with `Re X₀ > 0`, `Im X₀ > 4` (≈ 0.93638 + 5.15408i), certified by rational interval
   arithmetic (LeanCert `IntervalRat` membership lemmas; complex rectangles; explicit tail majorant) plus
   the minimum modulus principle on a circle of radius 2⁻¹⁴ (two Cauchy estimates give the second
   derivative bound). One `Bool`, `certOK`, checked by `decide +kernel` (NewmanCert.lean). So Φ has the
   zero `w₀ = log(X₀/π)/4 ≈ 0.12782 + 0.34777i`, **off the imaginary axis**.
3. `F ε w = ∫ e^{−t²} Φ(εt + w) dt` is holomorphic and `→ √π Φ` uniformly on closed sub-strips as ε → 0⁺;
   `H_{−1/ε²}(z) = (ε/2) e^{−ε²z²/4} F ε (iε²z/2)` (completing the square on the imaginary axis, then the
   identity theorem) (NewmanSmooth.lean).
4. Hurwitz (`Hurwitz.eventually_exists_zero`): some `F ε` has a zero `w` with `Re w > 0`, so `z = −2iw/ε²`
   is a zero of `H_{−1/ε²}` with `Im z ≠ 0` (Newman.lean).

| statement | Lean name | file |
|---|---|---|
| f holomorphic on Re X > 0 | `differentiableOn_fX` | NewmanSeries |
| Φc holomorphic on the strip, = Φ on ℝ, even, bounded, Lipschitz | `differentiableOn_Φc`, `Φc_ofReal`, `Φc_neg`, `norm_Φc_le`, `lipschitz_Φc` | NewmanSeries |
| ‖F ε w − √π Φ(w)‖ ≤ L·|ε|·√(2π); locally uniform limit; F ε holomorphic | `norm_F_sub_le`, `tendstoLocallyUniformlyOn_F`, `differentiableOn_F` | NewmanSmooth |
| H_{−1/ε²}(z) = (ε/2)e^{−ε²z²/4} F ε(iε²z/2) | `H_eq_F` | NewmanSmooth |
| lower bound on a circle from two values and a sup bound | `norm_ge_on_sphere` | NewmanCert |
| f has a zero with Re > 0, Im > 4 | `certOK_true`, `exists_zero_fX` | NewmanCert |
| Φ has a zero with Re w₀ > 0, |Im w₀| < π/8 | `exists_zero_Φc` | Newman |
| **some H_t has a non-real zero** | `exists_not_mem_deBruijnNewmanSet` | Newman |
| **Λ ≠ −∞** | `deBruijnNewmanConstant_ne_bot` | Newman |
| **Λ real, Λ ≤ 1/2, real zeros ⇔ t ≥ Λ** | `exists_deBruijnNewmanConstant_real` | Newman |

The zero of f was found by an untrusted mpmath Newton search; it is not trusted: the kernel re-decides
`certOK`. Controls: `controls/ConversePlant.lean` lines 10–14 (Λ = ⊥, strict `<`, all t real-rooted, the
zero on the axis, the certificate at a centre shifted by 1/100) must fail; it also proves
`certOKAt (cx + 1/100) cy = false` and `certOKAt 1 5 = false`, so the check discriminates.

Scripted check: lean-batch PASS at dc609c73 (`verdicts/VERDICT_lean-batch_dc609c7.txt`): 18 checks, 19 planted controls red (ConversePlant 14 of 14 FAIL lines), with a from-scratch replay of the whole import closure.

Not proved: Rodgers–Tao's Λ ≥ 0 (pieces below), Polymath 15's Λ ≤ 0.22.
The statement is an equivalence, not progress on RH itself: RH remains open.

## Checks

```
lake build DbnConverse
lake env lean AxiomAudit.lean            # 22 names on the 3 standard axioms; Plants.* must be flagged
lake env lean PlantedSorry.lean          # must be flagged (sorryAx)
lake env lean controls/ConversePlant.lean   # exactly the 14 lines marked FAIL must error
```

## Rodgers–Tao pieces toward Λ ≥ 0 (added 2026-10-24)

**Λ ≥ 0 (Rodgers–Tao 2020, Newman's conjecture) is NOT proved here.** These files land the paper's exact
algebra, the local zero dynamics of `H_t`, and the reduction its proof starts from. B. Rodgers and T. Tao,
"The de Bruijn–Newman constant is non-negative", Forum Math. Pi 8 (2020) e6, arXiv:1801.05914; labels are those of
the TeX source in `problems/next/expand_A_raw/rt_1801.05914/`.

| statement | Lean name | file |
|---|---|---|
| Newman's conjecture as a `Prop`; Λ ≥ 0 ⇔ every H_t with t < 0 has a non-real zero | `NewmanConjecture`, `zero_le_iff` | RTReduction |
| Λ < 0 ⇒ RH; under Λ < 0 every H_t with Λ ≤ t has only real zeros; given Newman, RH ⇔ Λ = 0 | `riemannHypothesis_of_lt_zero`, `mem_of_lt_zero`, `riemannHypothesis_iff_eq_zero_of_newman` | RTReduction |
| symmetrisation identities over distinct triples/quadruples (∑1/((x''−x)(x''−x')) = 0, ∑(x−x')²/(…) = −n(n−1)(n−2), the Vandermonde step, the energy step) | `sum_triple_inv`, `sum_triple_sq`, `sum_quad_inv`, `sum_triple_energy`, `sum_sq_expand` | RTIdentities |
| Lemma 3.2 (i) gap law, (iii) energy, (iv) virial (4n²(n−1)), (v) Hamiltonian, for a subsystem K under `∂_t x_k = 2∑_{j∈K∖k} 1/(x_k−x_j) + e_k` | `gap_law`, `energy_law`, `virial_law`, `hamiltonian_law` (`ParticleLaw`) | RTIdentities |
| closed system (e = 0): ∂H = −4E and ∂E ≤ 0; the cross term as the paper's series | `closed_hamiltonian_energy`, `hasSum_cross` | RTIdentities |
| P = ∏(X − a_j): P''(a_k) = 2P'(a_k)∑_{j≠k} 1/(a_k − a_j), P'(a_k) ≠ 0 | `prod_root_deriv` | RTIdentities |
| H_t(x) is C¹ in (t, x) ∈ ℝ², with partials −H_t'' and H_t' | `contDiff_Hr`, `hasFDerivAt_Hr`, `H_ofReal`, `deriv_H_ofReal`, `deriv_deriv_H_ofReal` | RTDynamics |
| a differentiable path of simple real zeros moves with ξ' = H_t''/H_t'; a simple real zero lies on a C¹ such path (implicit function theorem), which holds every nearby real zero | `zero_velocity`, `exists_zero_path` | RTDynamics |

Not proved: simplicity of the zeros for t > Λ (Csordas–Smith–Varga), the series form ẋ_k = 2∑' 1/(x_k − x_j)
(Hadamard product of H_t), the §2 asymptotics and §3 Riemann–von Mangoldt formula for H_t, the gap and energy
bounds of §4–§7, and the pair-correlation contradiction of §8.

Controls: `controls/RodgersTaoPlant.lean`, the 10 lines marked FAIL (a wrong constant, sign or factor in each
identity, the inverted velocity, t ≤ 0 for t < 0, RH ⇔ Λ = 0 without Newman, and Newman claimed outright) must
error and nothing else may; it also checks `sum_triple_sq` on x = (0, 1, 3).

Scripted check for the Rodgers–Tao pieces: lean-batch PASS at 2974046d (`verdicts/VERDICT_lean-batch_2974046.txt`): 20 checks, 29 planted controls red (RodgersTaoPlant 10 of 10, ConversePlant 14 of 14), with a from-scratch replay of the whole import closure.

## Λ ≥ 0 (Newman's conjecture), proved along Dobner's route (2026-10-24)

`DbnConverse.Dobner.newmanConjecture : DbnConverse.RodgersTao.NewmanConjecture`, i.e.
`0 ≤ deBruijnNewmanConstant`, builds with no sorry and `#print axioms` = propext, Classical.choice, Quot.sound.
It goes through `exists_nonreal_zero_H : t < 0 → ∃ z, H t z = 0 ∧ z.im ≠ 0` and `RodgersTao.zero_le_iff`.
Statement-level dependencies: `deBruijnNewmanConstant` and `H` are rh-lab's (problems/debruijn_newman), the same
objects as in RH ⇔ Λ ≤ 0 above. Plan and route: `DOBNER_PLAN.md`. The proof follows Dobner (arXiv:2005.05142), with
Stirling replaced by digamma asymptotics and a ratio lemma, and the contour shift of ξ replaced by an exact
Dirichlet-series expansion on Re w ≥ 2 plus line shifts of the gamma factor alone.

| step | statement | Lean name | file |
|---|---|---|---|
| digamma | ψ(ζ) − Log ζ = O(1/Im ζ) uniformly on Re ζ ≥ a, Im ζ ≥ Y | `exists_norm_digamma_sub_log_le` | DobnerDigamma |
| ratio lemma (Lemma `gapproxlemma`) | γ(z) = γ(s) exp(½(Log s − log 2π)(z−s) + (z−s)²/(4s) + Λ), ‖Λ‖ ≤ ‖z−s‖³/‖s‖² + ‖z−s‖ sup‖ρ‖, ρ = O(1/Im) | `gam_ratio`, `exists_norm_rhoG_le` | DobnerGamma |
| size of γ | ‖γ(z)‖ ≤ ‖z‖² Γ(Re z/2) (Re z ≥ 2); ‖γ(2+iy)‖ ≥ e^{−πy/4}; ‖γ(s)‖ ≥ e^{−A(1+Im s)} on strips | `norm_gam_le`, `norm_gam_two_add_I_ge`, `exists_norm_gam_ge` | DobnerGamma, DobnerSaddle |
| §3 Gaussian convolution | H_t(z) = (4πc)^{−1/2} ∫ e^{−x²/4c} H_0(z+x) dx; ξ_t(s) = (πc)^{−1/2} ∫ e^{−v²/c} ξ(s+iv) dv (c = −t, ξ_t(s) = 8H_t(i(1−2s))) | `H_eq_gaussian_average`, `xiT_eq_gaussian_average` | DobnerConv |
| line shift | ∫ e^{(z−W)²/c} γ(z) along Re z = σ is the same for all σ ≥ 4 | `integral_gK_shift'` | DobnerSeries |
| Dirichlet series | Re w ≥ 2: ξ_t(w) = (πc)^{−1/2} ∑ e^{−Lw − cL²/4} ∫ e^{(w+iv−w−cL/2)²/c} γ(w+iv) dv, L = log(n+1) | `xiT_eq_tsum` | DobnerSeries |
| saddle point (Lemma `mainlemma`) | the normalised integrand is ≤ C e^{κh} Γ((h+K)/2) e^{−v²/2c}; for fixed h its integral → √(πc) as Im s → ∞ in a strip | `exists_norm_Rat_le`, `tendsto_integral_Rat` | DobnerSaddle |
| Thm `mainthm` (F = ζ) | ξ_t(J(s))/γ_t(s) − ζ_t(s) → 0 uniformly on a ≤ Re s ≤ b as Im s → ∞ | `xiT_div_gamT_sub_zetaT` | DobnerMain |
| off-line zeros | for t < 0, H_t has a non-real zero | `exists_nonreal_zero_H` | DobnerMain |
| **Newman's conjecture** | **Λ ≥ 0** | `newmanConjecture` | DobnerMain |

Controls: `controls/DobnerMainPlant.lean`, the 12 lines marked FAIL (t > 0 in the convolution, wrong normalisation,
Re w ≥ 1 in the series, line shift from Re z = 0, limit 1 instead of √(πc), negative h, c = 0, a non-real zero for
t > 0, Λ > 0 strictly, Γ bounded, no height condition in two lemmas) must error and nothing else may; the
positive controls (Λ ≥ 0, a non-real zero of H_{−1}, ξ_0 = ξ, the ξ-form of the convolution, the saddle limit) are accepted.

Scripted check for Λ ≥ 0: lean-batch PASS at 7ea8022f (`verdicts/VERDICT_lean-batch_7ea8022.txt`): 24 checks, 50 planted controls red (DobnerMainPlant 12 of 12, DobnerPlant 9 of 9, RodgersTaoPlant 10 of 10, ConversePlant 14 of 14), 126 names audited to the three standard axioms, with a from-scratch replay of the whole import closure.

## Dobner's pieces landed earlier the same day

The rest of this section is the earlier write-up (before Λ ≥ 0 was assembled). A. Dobner, "A new proof of Newman's conjecture and a generalization"
(arXiv:2005.05142), avoids Rodgers–Tao's heat-flow dynamics: ξ_t(J_t(s)) ≈ γ_t(s)·ζ_t(s) high in vertical strips
(Thm `mainthm`, not proved here), ζ_t(s) = ∑ exp((t/4) log² n) n^{−s} has a zero, and Bohr almost periodicity plus
Rouché carry zeros of ζ_t to zeros of ξ_t off the critical line.

| statement | Lean name | file |
|---|---|---|
| simultaneous shifts: for N, δ > 0, T there is τ ≥ T with ‖n^{−iτ} − 1‖ < δ for 1 ≤ n ≤ N | `exists_shift` | DobnerShift |
| Bohr almost periodicity of an L-series absolutely convergent at α, uniformly on Re s ≥ α | `LSeries_almostPeriodic` | DobnerShift |
| shift argument (Hurwitz for Rouché): G entire, ≢ 0, with a zero, almost periodic on a strip, h ≈ G uniformly high in it ⇒ h has zeros above every height | `exists_zero_high` | DobnerShift |
| ζ_t (t < 0) is summable everywhere, entire, bounded by e^{(Re s)²/(2c)}·∑e^{−(c/2)log²n} (c = −t/4), of order ≤ 2, almost periodic, → 1 at +∞ | `zetaT_summable`, `differentiable_zetaT`, `norm_zetaT_le`, `entireOfOrderAtMost_two`, `zetaT_almostPeriodic`, `tendsto_zetaT_atTop` | DobnerZeta |
| Lemma `Ftzerolemma` (F = ζ): ζ_t has a zero for every t < 0 | `exists_zero_zetaT` | DobnerZeta |
| the deduction step with Thm `mainthm` as hypothesis: any h holomorphic on Im s > 0 approximating ζ_t uniformly high in the strip has zeros above every height | `exists_zero_high_of_approx` | DobnerZeta |

Not proved: the Gaussian convolution formula for H_t, Thm `mainthm` (Stirling saddle point), and the J_t step that
turns the zeros into non-real zeros of H_t.

Controls: `controls/DobnerPlant.lean`, the 9 lines marked FAIL (t > 0 or t = 0 in the zero lemma, ζ_t zero-free,
ζ_1 entire, limit 0, almost periodicity on all of ℂ, tolerance 0, G ≢ 0 dropped, the approximation dropped) must
error and nothing else may.

Scripted check for the Dobner pieces: lean-batch PASS at 8fc940d9 (`verdicts/VERDICT_lean-batch_8fc940d.txt`): 22 checks, 38 planted controls red (DobnerPlant 9 of 9, RodgersTaoPlant 10 of 10, ConversePlant 14 of 14), with a from-scratch replay of the whole import closure.
