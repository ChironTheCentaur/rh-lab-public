# xi_jensen3: degree-3 Jensen polynomials of Riemann's Ξ, in Lean

Status (2026-10-24): **DONE for degree 3.** Proved, no sorry, three standard axioms:

* **`XiJensen3.isHyperbolic_jensenPoly_three_xiGamma`**: for **every** `n`, the degree-3 Jensen polynomial
  `J^{3,n}_γ` of Riemann's `Ξ` is hyperbolic. Unconditional (no RH).
* **`XiJensen3.higherTuran_xiGamma_nonneg`**: equivalently, `γ` satisfies every higher-order Turán
  inequality (Dimitrov–Lucas 2011, Corollary 1, whose published proof does not hold up, see below).
* **`XiJensen3.higherTuran_jet_nonneg`** (sector lemma, `d = 3`): a real polynomial whose complex zeros
  all lie in `sector = {Re z < 0, 2 (Im z)² ≤ (Re z)²}` (half-opening `δ`, `sin² δ = 1/3`) satisfies every
  higher-order Turán inequality for its Taylor jets `Q^{(j)}(0)`.
* **`XiJensen3.riemannZeta_ne_zero_of_small`**: `ζ(s) ≠ 0` for `1/2 ≤ Re s < 1`, `|Im s| ≤ 8/5`
  (Euler–Maclaurin with `N = 1` from PNT+, explicit mean-value bound).
* `XiJensen3.isHyperbolic_jensenPoly_three_iff`: for any real sequence with `α(n+3) ≠ 0`,
  `J^{3,n}_α` is hyperbolic **iff** the higher-order Turán inequality
  `0 ≤ 4(α₁² − α₀α₂)(α₂² − α₁α₃) − (α₁α₂ − α₀α₃)²` holds (`αᵢ = α(n+i)`); `_xi_` version for `γ`.
* `XiJensen3.higherTuran_nonneg_iff` (and `_xi_`): gap form `|1/√y − 1/√x| ≤ 1`.

**Not new mathematics.** The statement follows from Chasse (2013) and Griffin–Ono–Rolen–Thorner–Tripp–Wagner
(arXiv:1910.01227, Theorem 1.2 / Corollary 1.3: `J^{d,n}_γ` hyperbolic for all `n` when `d ≤ 9.36·10^20`).
What is here is a Lean formalization, by an elementary route for `d = 3` (below). **Dimitrov–Lucas 2011's
proof does not hold up** (2026-10-24, full text read): their Theorem 1 is false (certified counterexample
kernel) and the key inequality of their proof is false for Riemann's Φ itself (certified). See
`dl_counterexample/VERIFY.md`. Their Corollary 1 is nonetheless TRUE, by Chasse/GORTTW and by the Lean proof
here. The Arb certificate for n = 0..999 (`dl_counterexample/check_range.py`) is now a numerical cross-check.

### Proof of the all-`n` theorem (`Sector.lean`, `ZetaSmall.lean`, `XiSector.lean`)

1. Zeros. `F(x) = ∑ γ(j) x^j/j!` has `F(w²) = 8 ξ(1/2 + w)`. For a zero `a = w²` take `Re w ≥ 0`; then
   `ρ = 1/2 + w` is a zero of `ζ` with `1/2 ≤ Re ρ < 1`, so `|Im w| > 8/5` (`riemannZeta_ne_zero_of_small`),
   which with `0 ≤ Re w < 1/2` puts `a` in `sector` (`egfXi_zero_mem_sector`). Needs only "no zero below
   height 1.58", far below the first zero at 14.13.
2. Sector lemma. `J^{3,0}` of `Q` is the reverse of `Q(D) X³`. Factor the real `Q` into `X − v` (`v < 0`)
   and `X² + bX + c` with `8c ≤ 3b²` (a conjugate pair in `sector`). Each factor keeps `H4 ≥ 0` of the
   jets: after normalising to the depressed cubic `x³ − 3px + q` (`4p³ ≥ q²`) the new discriminant is
   `D + E + Lq` with `D ≥ 0`, `E ≥ 0` and `E² ≥ (Lq)²` by AM–GM (`core_lin`, `core_quad`; `8c ≤ 3b²` is used
   exactly in `9M³ ≥ (M + 2c)(c − M)²`, `M = b² − 2c`). For `n > 0`, `Q^{(n)}` keeps its zeros in the
   convex `sector` (Gauss–Lucas, Mathlib).
3. Limit. Hadamard (PNT+, via `JensenPolya.XiConverse`): `F = F(0) ∏ (1 − x/a)`. The partial product over
   zeros with `|a| ≤ N` (with multiplicity) has real coefficients because `F(x̄) = conj F(x)` gives equal
   orders at `a` and `ā` (`analyticOrderAt_conj`, adapted from anthropics/zeta-23-lean, Apache-2.0); its
   jets converge to `γ(j)`, and `higherTuran` is continuous.

`γ` is `JensenPolya.xiGamma` (GORZ arXiv:1902.07321v2 eq. (1), fidelity-reviewed in
`problems/jensen_polya`), `jensenPoly`/`IsHyperbolic` are `JensenPolya`'s, all reused. Lake package on
the same pins as `problems/xi_taylor` / `xi_turan` (PNT+ `127b50e`, Lean `v4.35.0`, Mathlib
`56a00585`); requires `../xi_taylor` by path.

## Theorems (namespace `XiJensen3`)

| statement | Lean name | file |
|---|---|---|
| `J^{3,n}_α` as a Mathlib `Cubic`, `toPoly = jensenPoly α 3 n` | `jensenCubic`, `toPoly_jensenCubic` | Basic |
| discriminant of `J^{3,n}_α` is `27 · higherTuran α n` | `discr_jensenCubic` | Basic |
| `u, conj u, w` with `Im u ≠ 0`, real sum ⇒ `((u−v)(u−w)(v−w))²` negative real | `re_sq_prod_neg` | Basic |
| **`α(n+3) ≠ 0` ⇒ (`J^{3,n}_α` hyperbolic ↔ `0 ≤ higherTuran α n`)** | `isHyperbolic_jensenPoly_three_iff` | Basic |
| positive, strict Turán at `n, n+1` ⇒ (`0 ≤ higherTuran` ↔ `|1/√y − 1/√x| ≤ 1`) | `higherTuran_nonneg_iff` | Basic |
| **`J^{3,n}_γ` hyperbolic ↔ `0 ≤ higherTuran γ n`, every `n`** | `isHyperbolic_jensenPoly_three_xi_iff` | Xi |
| the gap form for `γ` | `higherTuran_xi_nonneg_iff` | Xi |
| normalised inequalities for `R' − vR` and `R'' + bR' + cR` (`8c ≤ 3b²`) | `core_lin`, `core_quad` | Sector |
| zeros of real `Q` in `sector` ⇒ `0 ≤ higherTuran (jet Q) n`, every `n` | `higherTuran_jet_nonneg` | Sector |
| `ζ(s) ≠ 0` for `1/2 ≤ Re s < 1`, `|Im s| ≤ 8/5` | `riemannZeta_ne_zero_of_small` | ZetaSmall |
| zeros of `F` lie in `sector` | `egfXi_zero_mem_sector` | XiSector |
| **`0 ≤ higherTuran γ n` and `J^{3,n}_γ` hyperbolic, every `n`** | `higherTuran_xiGamma_nonneg`, `isHyperbolic_jensenPoly_three_xiGamma` | XiSector |

Proof of the iff, over `ℂ`: `J^{3,n}_α` splits with roots `x, y, z`, and Mathlib's
`Cubic.discr_eq_prod_three_roots` gives `27·higherTuran = a⁴((x−y)(x−z)(y−z))²`. Real roots make the
right side a real square. A non-real root `u` gives the root `conj u ≠ u` (real coefficients), the
third root is real (`b = −a(x+y+z)` is real), and the product squared is `−4(Im u)²|u−w|⁴ < 0`.

## Incumbents (prior art for these statements)

| where | what it has | formal? |
|---|---|---|
| Dimitrov, Proc. AMS 126 (1998) | higher-order Turán inequalities; with the Turán inequalities they give degree-3 Jensen hyperbolicity (not re-read here) | paper |
| Dimitrov–Lucas, Proc. AMS 139 (2011) 1013–1022 | claims the higher-order Turán inequalities for Ξ, every n (Corollary 1), from Theorem 1 (log-concave `K(√t)` ⇒ `H_k ≥ 0`). Full text read 2026-10-24: **Theorem 1 is false and the proof's step `J_k > 0` fails for Φ** (`dl_counterexample/VERIFY.md`, Arb certificates) | paper, proof broken |
| Griffin–Ono–Rolen–Zagier, PNAS 2019 | `J^{d,n}_γ` hyperbolic for each fixed `d` and `n` large | paper |
| Chasse, Complex Var. Elliptic Equ. 58 (2013) 875–885 | sector criterion (Laguerre multiplier sequences); `J^{d,n}_γ` hyperbolic for all `n`, `d ≤ 2·10^17` | paper |
| Griffin–Ono–Rolen–Thorner–Tripp–Wagner, arXiv:1910.01227 | Thm 1.2 (RH_m(T), `d ≤ ⌊T⌋²` ⇒ hyperbolic for `n ≥ m`), Cor 1.3: all `n`, `d ≤ 9.36·10^20`; **covers `d = 3`** | paper |
| Mathlib `56a00585` | `Cubic.discr`, `discr_eq_prod_three_roots`; nothing on Jensen polynomials | — |
| rh-lab | `jensen_polya`: degree-2 iff and Pólya's criterion; `xi_turan`: Turán for γ and `J^{2,n}_γ`; nothing for degree 3 | Lean |
| **this package** | **degree-3 iff (general and for γ), gap form; `J^{3,n}_γ` hyperbolic for every `n` (unconditional)** | Lean |

| TristenHarr/thegoldenalgebra `GoldenAlgebra/ScratchTuranHierarchy.lean` @ `7569f122` (GitHub code search, 2026-10-23) | degree-2 iff for a real quadratic; for degree 3 the link "real roots ⇒ cubic discriminant ≥ 0" is taken as a **hypothesis** (`hdisc`), Dimitrov–Lucas as a named input; no degree-3 iff | Lean, scratch |

The general iff is classical (the cubic discriminant) and the all-`n` theorem is Chasse/GORTTW's; the
formalizations appear to be the first ones found (GitHub code search 2026-10-23 and again 2026-10-24, Lean,
"higher order Turán": 0 hits; "jensenPoly hyperbolic xi": only the scratch file above, which takes
Dimitrov–Lucas as a hypothesis).

## Checks

* Axiom audit (`AxiomAudit.lean`, generated by `controls/gen_audit.py`, 52 names in `names.txt`):
  every name uses exactly `propext, Classical.choice, Quot.sound`. Planted `Plants.plant_sorry` and
  `Plants.plant_axiom` (the γ inequality as an axiom) go red.
* `PlantedSorry.lean`: `J^{3,n}_γ` hyperbolic proved by `sorry` must FAIL the audit.
* Statement plant (`controls/statement_plant.sh`): eight wrong statements reuse the real proofs
  (direction reversed, `X³+1` hyperbolic, discriminant `9·` instead of `27·`, leading-coefficient
  hypothesis dropped, gap bound `1/2`, gap without square roots, degree 4, index shift). All eight go
  red, compared as a set of names. The self-plant (`StatementPlantTrue.lean`) is green: the criterion
  proves `(1+X)³` hyperbolic and `X³+1` not, so it discriminates both ways.
  2026-10-24: five more plants (13 in all): `ζ` zero-free up to height 15, the γ inequality reversed,
  degree 4 for all `n`, the quadratic step with `2c ≤ b²` (left half-plane only), the sector lemma with only
  `Re z < 0`. All 13 go red. The self-plant adds `X² + 2X + 2` (zeros `−1 ± i`, outside the sector) with
  negative `higherTuran` of its jets, so the sector hypothesis is needed, and `ζ(1/2 + i) ≠ 0` from the lemma.
* labkit lean-batch at 893c18c0 (all-`n` theorem): **PASS** (`verdicts/VERDICT_lean-batch_893c18c0.txt`: 13 checks, 4 planted controls red, 20 self-plants caught; 52 audited names, 13 statement plants, `leanchecker` replay of all five modules plus the kernel plant; imported packages not re-replayed).
* labkit lean-batch at 1cd8bb0f (degree-3 iff only): **PASS** (`verdicts/VERDICT_lean-batch_1cd8bb0f.txt`: 13 checks, 4 planted controls red, 20 self-plants caught; build, audit, plant audit, statement plant, `leanchecker` replay of both modules plus the kernel plant). The replay is not `--fresh`: imported packages are not re-replayed. Judged with the checkout at 1cd8bb0f; the next commit adds only this verdict and README text.

## Notes (NOT certificates; floats/mpmath)

* `notes/kernel_counterexamples.py` → `.out`: the degree-2 route (Csordas–Dimitrov: log-concavity of
  `Φ(√t)` ⇒ Turán) does **not** extend to degree 3. For `γ_k ∝ M(k−½)/Γ(k+½)` with `M` the moments of
  `f(s) = Φ(√s)`, the analogous statement "f log-concave ⇒ higher-order Turán for
  `M(a+j)/Γ(a+j+1)`" fails for log-concave `f`: a truncated exponential `e^{−s}·1[s<6]` fails at
  `a = −½` (Ξ's `n = 0` index), a kinked exponential fails, and so does
  `φ = −log f` with `φ'` convex (`φ' = 1 + K(s−6)₊`). So a degree-3 proof needs quantitative
  information about Φ, not a convexity property alone.
* `notes/xi_gap_numerics.py` → `.out`: for `γ`, `E_n = 1/√(1 − γ(n−1)γ(n+1)/γ(n)²)` increases from 3.79
  (n=1) with steps `E_{n+1} − E_n` falling from 0.326 to 0.065 (n=80). The gap form needs
  `|step| ≤ 1`, so the margin is large (step ≤ 0.33 for every n ≤ 80 computed); `E_n² − 2n` falls
  from 12.4 (n=1) to 0.6 (n=80).

## What is left

Degree 3 is closed. Degree 4 and higher for all `n`: the same route works with `sin² δ ≤ 1/d` (Chasse), but
the finite step for general `d` needs the Borcea–Brändén / Obreschkoff operator argument, not the cubic
discriminant. Not attempted.
