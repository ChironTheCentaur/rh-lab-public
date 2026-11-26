# xi_jensen_large: GORZ Theorems 1 and 3 (Jensen polynomials → Hermite polynomials), in Lean

Status (2026-10-24): **GORZ Theorem 3, the expansion (15) for `γ`, and GORZ Theorem 1 for Ξ DONE**
(`xiGamma_hasGORZExpansion`, `xiGamma_eventually_isHyperbolic`: for every `d`, `J^{d,n}_γ` is hyperbolic for
all large `n`, unconditionally). No sorry, three standard axioms, planted controls. The expansion (15) is
proved by a concentration argument, not by GORZ's explicit saddle-point series (their Theorem 7); see
"Theorem 7 route" below and `THEOREM7_PLAN.md`.

Source: Griffin–Ono–Rolen–Zagier, *Jensen polynomials for the Riemann zeta function and other
sequences*, PNAS 2019, arXiv:1902.07321v2. Their Theorem 1 (`J^{d,n}_γ` hyperbolic for all large `n`,
each `d`) is proved in two halves: (a) the expansion (15) of `log(γ(n+j)/γ(n))`, from the saddle-point
asymptotics of their Theorem 7; (b) Theorem 3 (renormalised Jensen polynomials tend to Hermite
polynomials) plus "Hermite polynomials have simple real zeros". **(b) is formalised here, in the
generality (15) needs; (a) is not.** For Ξ this gives `xiGamma_eventually_isHyperbolic_of_expansion`:
Theorem 1 in degree `d` follows from (15) for `γ` in degree `d` (stated as `HasGORZExpansion xiGamma d`).
For `d ≤ 3`, `J^{d,n}_γ` is already known hyperbolic for every `n` (problems/xi_turan, problems/xi_jensen3).

The Ξ input, `HasGORZExpansion xiGamma d` for every `d`, is now proved too (2026-10-24, Theorem 7 route below),
so Theorem 1 holds unconditionally: `xiGamma_eventually_isHyperbolic`.

## Theorems (namespace `XiJensenLarge`)

| statement | Lean name | file |
|---|---|---|
| GORZ's `H_d` (`exp(−t²+Xt) = ∑ H_d t^d/d!`) by recurrence; `coeff H_d i = (d choose i)·H_{d−i}(0)` | `herm`, `coeff_herm`, `hc` | Hermite |
| monic, degree `d`, parity | `monic_herm`, `natDegree_herm`, `eval_herm_neg` | Hermite |
| sign changes on `N` intervals + degree `≤ N` ⇒ `c ∏ (X − ρ_i)`, all zeros real | `exists_roots_of_sign_changes`, `isHyperbolic_of_sign_changes` | Hermite |
| `H_d` alternates at `d+1` increasing points (interlacing induction) | `herm_sign_points`, `herm_hyperbolic` | Hermite |
| `Δ^m` of `x^D`: `0` for `D < m`, `(−1)^m m!` for `D = m` (signed) | `fdX_eq_zero_of_lt`, `fdX_self` | FiniteDiff |
| `∑_j (d choose j) r_j (u−1)^j = ∑_i (d choose i) u^i fdv (d−i) r i` | `binomial_swap` | FiniteDiff |
| `fdv m r i = H_m(0) δ^m + o(δ^m)` for `r(j) = exp(−δ²j² + G(j) + o(δ^d))`, `G` negligible | `fdv_sub_hc_isLittleO`, `tendsto_fdv_div` | Asymptotic |
| `Ĵ^{d,n}_α` in finite-difference form | `renormJensen`, `renormJensen_eq` | Main |
| **GORZ Theorem 3** (hypothesis (4)) | `gorz_theorem3` | Main |
| general form, `g_i(n) = o(δ^i)` for `1 ≤ i ≤ d` | `tendsto_coeff_renormJensen` | Main |
| coefficients → `H_d` ⇒ eventually hyperbolic; `Ĵ` hyperbolic ⇒ `J` hyperbolic | `eventually_isHyperbolic_of_tendsto`, `isHyperbolic_jensenPoly_of_renorm` | Main |
| **GORZ §5.1**: expansion (15) ⇒ `J^{d,n}_α` hyperbolic for large `n` | `gorz_eventually_isHyperbolic`, `HasGORZExpansion.eventually_isHyperbolic` | Main |
| **Ξ: (15) for `γ` in degree `d` ⇒ `J^{d,n}_γ` hyperbolic for large `n`** | `xiGamma_eventually_isHyperbolic_of_expansion` | Xi |
| `c·ω ≤ Φ ≤ C·ω` on `[0,∞)`, `ω(u) = e^{9u−πe^{4u}}`; `μ(k) = ∫_ℝ Φ(e^y)e^{(k+1)y}dy` | `cω_mul_ω_le_Φ`, `Φ_le_Cω_mul_ω`, `moment_eq_integral` | KernelBounds |
| saddle point `4πu₀e^{4u₀} = s+1+9u₀`, `u₀ → ∞`; exact identity `Fs(y₀+z)−Fs(y₀) = −Eφ(a(e^z−1)) − (s+1)φ(z)` | `u0_eq`, `tendsto_u0`, `Fs_sub` | Saddle |
| `Fs(y₀+z)−Fs(y₀) ≤ 1/4 − (√λ/10)|z|`; `≥ −1/2` for `|z| ≤ (320λ)^{−1/2}` | `Fs_sub_le`, `Fs_sub_ge` | Saddle |
| **concentration**: `∫|z|^k e^{T|z|} wΦ ≤ Kc k · λ^{−k/2} ∫ wΦ` | `concentration` | Concentration |
| `c(n+j)/c(n) = ∏_{i<j}(n+i+1/2)⁻¹`; `log` of it `= −j log n − δ²j² + Gc_n(j) + o(δ^d)`, `Gc` negligible | `combFactor_add`, `log_comb_expansion`, `isN_Gc` | CombExpansion |
| `ε = λ(2n)^{−1/2} = o(δ)`; `E_j(n) = 1 + W_n(j) + O(ε^{d+1})`, `W` negligible | `εN_isLittleO`, `Ej_expansion`, `isN_W` | MomentExpansion |
| `log(γ(n+j)/γ(n)) = A j − δ²j² + G_n(j) + o(δ^d)`, `G` negligible | `log_xiGamma_expansion` | XiExpansion |
| negligible polynomial ⇒ general GORZ hypothesis ⇒ paper form (15) | `hexp_of_poly`, `hasGORZExpansion_of_Icc_one` | XiExpansion |
| **(15) for `γ`, every `d`** | `xiGamma_hasGORZExpansion` | XiExpansion |
| **GORZ Theorem 1: `J^{d,n}_γ` hyperbolic for all large `n`, every `d`** | `xiGamma_eventually_isHyperbolic` (also `'`, via (15)) | XiExpansion |

Hypotheses are slightly weaker than the paper's: `A(n)` any real, `δ(n) ≠ 0` (paper: both positive).
Convergence is coefficientwise (equivalent to the paper's uniform-on-compacta for bounded degree).
`γ` is `JensenPolya.xiGamma`, `jensenPoly`/`IsHyperbolic` are `JensenPolya`'s (problems/jensen_polya).

## Proof route

Coefficient `i` of `Ĵ^{d,n}` is `(d choose i) δ^{i−d} fdv_{d−i}(r_n)(i)` with
`r_n(j) = α(n+j)/(α(n) e^{A j})` (`binomial_swap`). Write `log r_n(j) = V_n(j) + e_n(j)`,
`V_n = −δ²X² + G_n`. Coefficients of `X^D` are tracked as `O(δ^D)` (`IsB`) or `o(δ^D)` (`IsN`), a class
closed under products; `exp` is truncated at order `d` (`Real.exp_bound`), the truncation of
`(−δ²X² + G)^k` differs from `(−δ²X²)^k` by an `IsN` polynomial, `Δ^m` kills degrees `< m`, and the pure
Gaussian part gives exactly `H_m(0) δ^m` plus `o(δ^m)`. Hyperbolicity: `H_d` changes sign at `d+1` points
(interlacing via `H_{d+2}(r) = −2(d+1)H_d(r)` at zeros `r` of `H_{d+1}`), coefficient convergence keeps the
signs, and `d` sign changes with degree `≤ d` force `d` real zeros.

## Theorem 7 route (the expansion (15) for `γ`)

`γ(n+j)/γ(n) = ∏_{i<j}(n+i+1/2)⁻¹ · μ(2n+2j)/μ(2n)`. The product contributes `−j log n − j²/(2n)` plus a
polynomial whose `j^p` coefficients are `O(n^{−l})` with `p ≤ l+1 < 2l` (Faulhaber), hence `o(δ^p)`,
`δ² = 1/(2n)`. With `y = log u`, `μ(2n+2j)/μ(2n) = e^{2jy₀} E[e^{2jZ}]` for `Z = y − y₀` under the density
`∝ Φ(e^y)e^{(2n+1)y}`; `Φ` is within constant factors of `e^{9u−πe^{4u}}`, and for that profile an exact identity
at the saddle gives `|Z|`-tails `e^{1/4 − (√λ/10)|z|}` and a lower bound on the mass near `y₀`, so
`E[|Z|^k e^{T|Z|}] ≤ K λ^{−k/2}` with `λ ≍ n·u₀`, `u₀ ≍ (log n)/4`. Then `ε = λ^{−1/2} = o(δ)`, all moments
of `Z` are negligible at every order, and so is `log E[e^{2jZ}]`. GORZ instead derive explicit asymptotics
(their Theorem 7); only the `o(δ^i)` bounds are needed for (15).

## Checks

* `lake build`; `AxiomAudit.lean` (generated by `controls/gen_audit.py`: every theorem, plus `Plants.plant_sorry`
  and `Plants.plant_axiom`, which must be flagged); `PlantedSorry.lean` (must fail);
  `controls/statement_plant.sh` (12 wrong statements reusing real proofs must each fail; self-plant
  `StatementPlantTrue.lean` checks `H_2, H_3, H_4` against eq. (3) and must pass);
  `controls/theorem7_plant.sh` (12 wrong statements for the Theorem 7 route reusing real proofs must each fail;
  self-plant `Theorem7True.lean` checks `c(2)/c(1) = 2/3` two ways, `δ(2)² = 1/4`, `∑_{i<3}(i+1/2) = 9/2`).
* labkit lean-batch at e55e4731: **PASS** (`verdicts/VERDICT_lean-batch_e55e4731.txt`: 13 checks, 4 planted
  controls red, 20 self-plants caught; 70 audited names plus 2 plants, 12 statement plants, `leanchecker` replay of
  all five modules plus the kernel plant; imported packages not re-replayed). The next commit adds only this
  verdict and README text.
* labkit lean-batch at f0c85053 (Theorem 7 route): **PASS** (`verdicts/VERDICT_lean-batch_f0c85053.txt`: 14 checks,
  4 planted controls red, 21 self-plants caught; 171 audited names plus 2 plants, 12 statement plants, 12 Theorem 7
  plants, `leanchecker` replay of all eleven modules plus the kernel plant). The next commit adds only this verdict
  and README text.
