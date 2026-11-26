# xi_turan: the Turán inequalities for the Taylor coefficients of Riemann's Ξ, in Lean

Status (2026-10-23): **`XiTuran.xiGamma_turan : γ(m) γ(m+2) ≤ γ(m+1)²` for every `m`, unconditionally**, and
its corollary **`XiTuran.isHyperbolic_jensenPoly_two : J^{2,n}_γ` is hyperbolic for every `n`**.
No sorry, no new axioms. Scripted check: labkit lean-batch **PASS** at 9deb4d44 (`verdicts/VERDICT_lean-batch_9deb4d44.txt`: 13 checks, 4 planted controls red, 20 self-plants caught; 18 modules plus the kernel plant replayed).

`γ` is `JensenPolya.xiGamma`, GORZ's γ(n) (arXiv:1902.07321v2 eq. (1)), fidelity-reviewed in
`problems/jensen_polya`. `Φ` is `DeBruijnNewman.Φ` (Riemann's kernel's branch). The moment formula
`γ(n) = 64·4ⁿ·n!/(2n)!·∫_0^∞ Φ u^{2n}` and `γ > 0` are `XiTaylor.xiGamma_eq_moment` / `xiGamma_pos`.
All are reused, not redefined.

Lake package on PNT+ `127b50e33f6033e2147921167a117af96d9ba4ea` (Lean `v4.35.0`, Mathlib `56a00585`), same pins
as `problems/xi_taylor`. It requires `../xi_taylor` by path; `lake-manifest.json` is hand-built from
xi_taylor's (DeBruijnNewman, JensenPolya, Hurwitz resolve as inherited). Interval arithmetic is LeanCert's
`IntervalRat` (alerad/leancert `d3e7f686`, already a PNT+ dependency); only its `mem_*` soundness lemmas are used.

## Route (Csordas–Dimitrov 2000, Thm 2.4(a), proved here from scratch)

1. **Chebyshev step** (`Chebyshev.lean`). If `ψ(t) = −Φ'(t)/(tΦ(t))` is nondecreasing on `(0,∞)`, then
   `(2m+1) μ_{2m} μ_{2m+4} ≤ (2m+3) μ_{2m+2}²` for `μ_k = ∫_0^∞ Φ tᵏ`. Proof: integration by parts
   `(k+1)∫Φtᵏ = −∫Φ't^{k+1}` and a one-integral Chebyshev argument with pivot `t₀² = ∫t²w/∫w`.
   With the moment formula this is exactly `γ(m)γ(m+2) ≤ γ(m+1)²`.
2. **Reduction** (`Family.lean`, `Reduction.lean`). Every derivative of Φ is a theta-type series:
   `Φ^{(k)}(u) = G(q_k)(u) = Σ_n e^u q_k(Y_n) e^{−Y_n}`, `Y_n = π(n+1)²e^{4u}`, `q_0 = 2Y² − 3Y`,
   `q_{k+1} = q_k + 4Y(q_k' − q_k)` (integer coefficient lists, all lemmas proved for the whole family).
   With `N3 = Φ'''Φ² − 3Φ''Φ'Φ + 2Φ'³ = Φ³ (log Φ)'''`: if `N3 < 0` on `(0,∞)` then `(log Φ)''` decreases,
   `(log Φ)'` is concave with `(log Φ)'(0) = 0` (Φ even), hence ψ is monotone.
3. **`N3 < 0` on `(0, ∞)`**, in three pieces:
   * `(0, 1/32]`: `N3(0) = 0` and `dN3 = N3' < 0` on `[0, 1/32]` (8 cells, `CertA.lean`);
   * `[1/32, 3/10]`: `N3 < 0` directly (88 cells, `CertB1..8.lean`, 11 cells each);
   * `[3/10, ∞)` (`Tail.lean`, pure analysis, no intervals): with `x = πe^{4u} ≥ 10` the `n = 0` term
     dominates; its contribution to `N3` is `e^{3u} e^{−3x} P(x)`, `P = −64x⁴(8x³ − 36x² + 42x − 45)`,
     `−P ≥ 64x⁷`, and the other terms perturb each `Φ^{(k)}` by a relative `ε ≤ 2048 e^{−3x}`.
   Each cell is checked by `decide +kernel` on a mean-value enclosure
   `F([a,b]) ⊆ F({m}) + F'([a,b])·[a−m, b−m]` with `F, F'` enclosed by `GI` (5 series terms, an explicit
   geometric tail bound, `exp` via Taylor + squaring, 80-bit rounding outward). `cellOK_sound` and
   `listOK_sound'` turn a list of `true` cells into `F < 0` on the whole interval.

The cell cut points were found by an untrusted compiled search (`controls/Search.lean`,
output `controls/search.out` sha256 `5c987d12…`); `controls/gen_cert.py` writes the Cert files from it. The search
is not trusted: every cell is re-decided by the kernel.

## Theorems (namespace `XiTuran`)

| statement | Lean name | file |
|---|---|---|
| Chebyshev/IBP step: ψ monotone ⇒ `(2m+1)∫φt^{2m}·∫φt^{2m+4} ≤ (2m+3)(∫φt^{2m+2})²` | `turan_of_monotoneOn` | Chebyshev |
| `Φ^{(k)} = G(q_k)` with derivatives, `Φ^{(0)} = Φ`, parity | `hasDerivAt_phiD`, `phiD_zero`, `phiD_neg`, `phiD_odd_zero` | Family |
| `N3 < 0` on `(0,∞)` ⇒ ψ monotone ⇒ moment Turán ⇒ γ Turán | `monotoneOn_psi_of_N3_neg`, `moment_turan_of_N3_neg`, `xiGamma_turan_of_N3_neg` | Reduction |
| `N3' < 0` on `[0, 1/32]` | `dN3_neg_small` | CertGlue |
| `N3 < 0` on `[1/32, 3/10]` | `N3_neg_mid` | CertGlue |
| `N3 < 0` on `[3/10, ∞)` | `N3_neg_of_ge` | Tail |
| **`N3 < 0` on `(0,∞)`** | `N3_neg` | Main |
| **ψ nondecreasing on `(0,∞)`** | `monotoneOn_psi` | Main |
| **`(2m+1) μ_{2m} μ_{2m+4} ≤ (2m+3) μ_{2m+2}²`** | `moment_turan` | Main |
| **`γ(m)·γ(m+2) ≤ γ(m+1)²`** | `xiGamma_turan` | Main |
| **`J^{2,n}_γ` hyperbolic** (via `JensenPolya.isHyperbolic_jensenPoly_two_iff` and `xiGamma_pos`) | `isHyperbolic_jensenPoly_two` | Main |

## Incumbents (prior art for these statements)

| where | what it has | formal? |
|---|---|---|
| Csordas–Norfolk–Varga, Trans. AMS 296 (1986) | Turán inequalities for Ξ's Taylor coefficients (original proof; PDF not reachable here, not re-read) | paper |
| Csordas–Dimitrov, Methods Appl. Anal. 7 (2000), Thm 2.4(a) | the log-concavity-of-Φ(√t) route used here | paper |
| Mathlib `56a00585` | nothing on Ξ's Taylor coefficients or Turán inequalities | — |
| PNT+ `127b50e` | `riemannXi`, Hadamard factorisation; no Turán | — |
| GitHub code search (Lean, "Turan" + "xi"/"Riemann", 2026-10-23) | no hits on this statement | — |
| rh-lab | `xi_taylor` has γ > 0 and the moment formula, and lists Turán as NOT proved; `jensen_polya` has `isHyperbolic_jensenPoly_two_iff` but no γ instance | Lean |
| **this package** | **Turán for γ and `J^{2,n}_γ` hyperbolic, all n, unconditional** | Lean |

So the formalization appears to be the first one found; the mathematics is 1986.

## Checks

* Axiom audit (`AxiomAudit.lean`, generated by `controls/gen_audit.py`, 188 names in `names.txt`): every
  name uses a subset of `propext, Classical.choice, Quot.sound`. Planted `Plants.plant_sorry` and
  `Plants.plant_axiom` go red.
* `PlantedSorry.lean`: the headline statement proved by `sorry` must FAIL the audit (`plant_names.txt`).
* Statement plant (`controls/statement_plant.sh`): ten wrong statements reuse the real proofs (Turán
  reversed, constants swapped, `N3 > 0`, ψ antitone, tail from `1/10`, two false cells `0..1/32` for N3 and
  `1/16..1/8` for N3', degree-3 hyperbolicity, `dN3 < 0` on `[0,1/16]`, index-shifted Turán). All ten go red,
  compared as a set of names; the true-statement self-plant is green. `controls/PlantEval.lean` evaluates
  the two false cells to `false` and two real cells to `true`, so the red is the certificate failing, not
  a decide timeout.
* labkit lean-batch at 9deb4d44: **PASS** (build, audit, plant audit, statement plant, and `leanchecker` replay of
  all 18 modules plus the kernel plant). The replay is not `--fresh`: imported packages (Mathlib, PNT+, LeanCert,
  xi_taylor and below) are not re-replayed here. The verdict was judged with the checkout at 9deb4d44; the next
  commit adds only this README.

## Not proved here

* Higher-order (degree ≥ 3) Jensen hyperbolicity for γ, the Laguerre inequalities, and the double Turán /
  "higher Turán" inequalities of Dimitrov 1998.
