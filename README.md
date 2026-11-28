# rh-lab

Machine-checked results around the Riemann hypothesis, in Lean 4 with Mathlib. Author: Sky
([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Snapshot of 2026-11-27.

> **AI disclosure.** The Lean proofs, scripts and this summary were written with AI assistance (Claude, by
> Anthropic), under the author's direction. A theorem in sections 1 and 2 is listed only because the Lean kernel
> checked it in this repository and `#print axioms` shows nothing beyond Lean's three standard axioms
> (`propext`, `Classical.choice`, `Quot.sound`). The author takes responsibility for the statements and for this
> summary. Work by others listed in sections 2 to 4 was read, not built, by us.

**What this is, and what it is not.** Almost everything below is a formal proof of a theorem that is already in
the literature, and each row names its source. These are first formal proofs as far as we could find, not new
mathematics. Rows that are not taken from a paper say so.

## Status labels

Every result carries exactly one of three labels.

| label | meaning |
|---|---|
| **unconditional** | proved here with standard axioms only, from Mathlib, our own packages and the pinned libraries we build on (section 5); no hypothesis and nothing from grh-lean |
| **RESTS_ON_GRH** | proved here with standard axioms, but the proof uses the external Lean proof of RH and Dirichlet GRH in [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (pinned at `72fead102f663d5c7a407964a13dc0cf9d977207`). True if that proof is right. No person here has read its mathematics. Never described as unconditional. Definition: `rh/RESTS_ON_GRH.md`; the theorems are in `problems/rests_on_grh` |
| **conditional** | RH (Mathlib's `RiemannHypothesis`) or another hypothesis is an explicit argument of the theorem |

## 1. Unconditional results for which we found no other Lean proof

"Elsewhere" was searched on 2026-11-26 (GitHub code search on default branches, by statement keywords and
declaration names; limits in section 6). "None found" is a search result with those limits, not a proof that
nothing exists.

| result (source) | Lean name | elsewhere in Lean, 2026-11-26 |
|---|---|---|
| **de Bruijn–Newman: RH ⟺ Λ ≤ 0** (de Bruijn 1950, Newman 1976) | `DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero` | none found |
| **Λ is a real number, Λ ≤ 1/2, and H_t has only real zeros exactly when t ≥ Λ** (de Bruijn 1950, Newman 1976) | `DbnConverse.Newman.exists_deBruijnNewmanConstant_real`, `DbnConverse.deBruijnNewmanConstant_le_half` | none found |
| **Newman's conjecture Λ ≥ 0** (Rodgers–Tao 2020; the proof here follows Dobner 2020) | `DbnConverse.Dobner.newmanConjecture` | none found. facebookresearch/atlas-lean lists it as wanted, not proved; competemath/tengoku @`4278ae62` formalises pieces of the Polymath 15 upper-bound argument, a different result |
| **RH ⟺ Λ = 0** (from the two above) | `DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero` | none found |
| **Littlewood 1914, with his rate.** π(n) − Li(n) exceeds c₀√n·ℓ(n)/log n infinitely often, and falls below −c₀√n·ℓ(n)/log n infinitely often, where ℓ(n) = log log log n and c₀ = 1/(1024π²) | `LeanClassics.PiLiRateLower.primeCounting_sub_Li_rate_omega_pm` | `sorry` statements only (sign changes, no rate): google-deepmind/formal-conjectures `littlewood_pi_minus_li_infinite_sign_changes`; bjbraams/lean-DLMF @`1585f72` `primePi_sub_li_sign_changes`. No proof found |
| **Littlewood 1914 in formal-conjectures' exact wording**: π(n) > li(n) for infinitely many n, and π(n) < li(n) for infinitely many n. The statement is google-deepmind/formal-conjectures' `littlewood_pi_minus_li_infinite_sign_changes` token for token (commit `9097e2f9`, there with proof `sorry`), with their two definitions of li copied verbatim; derived from the rate theorem above | `LittlewoodFC.littlewood_pi_minus_li_infinite_sign_changes` | `sorry` statements only (listed in the row above). No proof found |
| **Littlewood 1914 for θ.** θ(t) − t exceeds (κ(t)/10)√t and falls below −(κ(t)/10)√t for arbitrarily large t, where κ(t) = c₀ log log log t | `LeanClassics.PiLiPsiRate.theta_sub_rate_omega_pm` | none found |
| **Littlewood 1914 for primes mod 4, in formal-conjectures' exact wording**: π(n;4,3) > π(n;4,1) for infinitely many n, and π(n;4,3) < π(n;4,1) for infinitely many n. The statement is google-deepmind/formal-conjectures' `littlewood_mod_four_sign_changes` (ChebyshevBias.lean, commit `9097e2f9`, there with proof `sorry`). Proved with a rate: for every K, π(n;4,1) − π(n;4,3) exceeds K√n/log n infinitely often and falls below −K√n/log n infinitely often | `LeanClassics.ChebyshevMod4.littlewood_mod_four_sign_changes`, `LeanClassics.ChebyshevMod4.frequently_race_gt`, `LeanClassics.ChebyshevMod4.frequently_race_lt` | `sorry` statement only: google-deepmind/formal-conjectures. senamakel/conjectures-lean lists it as a target (`docs/rh-lemmas/targets-analytic.md`), not proved. No proof found |
| **Mills' theorem** (Mills 1947): some A > 1 makes ⌊A^{3^n}⌋ prime for every n ≥ 1, and a least such A exists | `MillsUncond.mills_exists'`, `MillsUncond.mills_exists_least` | formal-conjectures states both (`sorry`); ryankalfus/rh-mills-cubes-lean proves them under RH. No proof without RH found. Ours is assembled from others' parts: TomasOrtega/Sidon's unconditional primes in [x − 128x^{2/3}, x] and ryankalfus's Mills construction (both Apache-2.0, credited in the package). The whole closure, Sidon included, passed a full Lean kernel replay and two independent kernels (nanoda, con-leche) |
| **Connes–van Suijlekom, Theorem 5.6(ii)** (arXiv:2511.23257): for a positive semidefinite matrix of their form whose kernel is spanned by ξ ≠ 0, every zero of ξ̂ is real | `ConnesCvS.cvsTheorem56` | none found |
| **This project, not from a paper.** Connes' x = 2 ground state for every N ≥ 1: an even least eigenvector of the truncated Weil matrix exists, and I(t) < 0 at every zero of F_N off the lattice | `ConnesCvS.GroundFull.I_neg_ground_state` | none found |
| **This project, not from a paper.** At x = 3, for every N, O_N − 4/5 has at most four eigenvalues ≤ 0 | `ConnesCvS.CountX3Cert.count_x3` | none found |

How the Littlewood rows avoid RH: the proof splits on whether RH holds (Littlewood's argument when it does,
Landau's oscillation theorem when it does not), so neither a hypothesis nor grh-lean is used. The mod-4 row splits the same way on GRH for L(s, χ₄): Ingham's argument when it holds, and Landau's theorem for L(s, χ₄) (which has no zero on the real segment (0, 1], proved here) when it does not.

### 1b. Criteria equivalent to RH, proved in both directions with no hypothesis

Each theorem is `RiemannHypothesis ↔ X` with no other argument (except where noted). Where someone else has one
direction in Lean, the last column says so.

| criterion (source) | Lean name | elsewhere in Lean, 2026-11-26 |
|---|---|---|
| Nyman (1950): 1 is an L²(0,1) limit of combinations of {θ_k/x} | `LeanClassics.Nyman.Converse.riemannHypothesis_iff_nyman` | one direction only: Qamarbajwa/RiemannBlueprint @`36be1f7` (RH ⇒ a Mellin-space approximation, and a Mellin ↔ under a named Titchmarsh hypothesis) |
| Báez-Duarte (2003): 1_{(0,1]} lies in the closed span of {1/(kx)} in L²(0,∞) | `LeanClassics.BaezDuarteSpan.riemannHypothesis_iff_mem_closure_span` | one direction only: Qamarbajwa/RiemannBlueprint `RiemannHypothesis.of_baezDuarte_approx` |
| Volchkov (1995): his integral equals π(3 − γ)/32 | `LeanClassics.Volchkov.Converse.riemannHypothesis_iff_volchkovIntegral` | none found |
| Weil (1952): Re W(f ⋆ f̃) ≥ 0 for every smooth compactly supported f | `LeanClassics.Weil.riemannHypothesis_iff_weil_nonneg_smooth` | `sorry` statement of a Weil criterion in formal-conjectures (a different formulation); no proof found |
| Speiser (1934; converse via Levinson–Montgomery 1974): ζ′(s) ≠ 0 for 0 < Re s < 1/2 | `SpeiserIff.riemannHypothesis_iff_deriv_riemannZeta_ne_zero` | RH ⇒ direction only: senamakel/speiser-rh |
| Nicolas (1983): e^γ log log N_k < N_k/φ(N_k) for every primorial N_k | `NicolasRH.riemannHypothesis_iff_nicolasStatement` | RH ⇒ direction only: senamakel/nicolas-rh |
| Solé–Planat (2011, Theorem 2): Ψ(N_k)/(N_k log log N_k) > e^γ/ζ(2) for every k ≥ 3 | `NicolasRH.SolePlanat.riemannHypothesis_iff_solePlanatStatement` | none found |
| Franel (1924): Farey discrepancy Σ(r_ν − ν/Φ)² = O(N^{−1+ε}) | `LeanClassics.Franel.riemannHypothesis_iff_franel_bound` | facebookresearch/atlas-lean lists a Franel–Landau statement as wanted (different Farey definition); no proof found |
| Landau (1924): Σ\|r_ν − ν/Φ\| = O(N^{1/2+ε}) | `LeanClassics.Franel.riemannHypothesis_iff_landau_bound` | as above |
| Riesz (1916): Σ (−1)^{k+1} x^k/((k−1)! ζ(2k)) = O(x^{1/4+ε}) | `LeanClassics.Riesz.riemannHypothesis_iff_riesz_bound` | none found |
| Sekatskii's generalised Li criterion: for each real a ≠ 1/2, k_{n,a} > 0 for every n ≥ 1 | `LeanClassics.LiGeneral.riemannHypothesis_iff_liCoeffGen_pos` (hypothesis a ≠ 1/2) | none found. The basic Li criterion ↔ is in Vilin97/lean-pool (`li_criterion`) |
| Salem (1953): an integral equation has only the zero bounded solution, for every 1/2 < σ < 1 | `LeanClassics.SalemConverse.riemannHypothesis_iff_salem` | none found |
| Bagchi (2006, Theorem 2): 1/s lies in a closed span in the Hardy space H² of Re s > 1/2 | `LeanClassics.Bagchi.riemannHypothesis_iff_bagchi` | none found |
| Zagier (1981): every admissible ψ has horocycle rate y^{3/4−ε} | `LeanClassics.HorocycleZagier.riemannHypothesis_iff_horoRateY` | none found |
| Amoroso (1996): height of ∏_{n≤N} Φ_n is O(N^{1/2+ε}) | `LeanClassics.Amoroso.riemannHypothesis_iff_amoroso` | none found |
| Sondow–Dumitrescu (2010): σ ↦ \|ξ(σ + it)\| is strictly decreasing on (−∞, 1/2) for every t | `LeanClassics.SondowDumitrescu.riemannHypothesis_iff_strictAntiOn_norm_xi` | none found |
| Differenced ξ (Lagarias 2005 gives RH ⇒; the converses are elementary and this project's): every E_h is Hermite–Biehler; the zeros of ξ(s + h) − cξ(s − h) lie on Re s = 1/2 | `LeanClassics.XiDifference.riemannHypothesis_iff_hermiteBiehler`, `LeanClassics.XiDifference.riemannHypothesis_iff_differenced_zeros` | none found |
| Pólya (1927): every Jensen polynomial of Ξ's Taylor coefficients is hyperbolic | `JensenPolya.riemannHypothesis_iff_jensen` | sciencenerd-des/reinmann-palomar states this ↔ under a named Pólya–Jensen hypothesis; no hypothesis-free proof found |
| **This project's compilation, not from one paper.** For every real b, thirty conditions are equivalent, among them "ζ has no zero with Re s > b" | `LeanClassics.UnifyMaster.master_tfae_full` | none found |

### 1c. Other unconditional results

| result (source) | Lean name | elsewhere in Lean, 2026-11-26 |
|---|---|---|
| Consecutive zeros of ζ are at most A/log log log γ apart (Littlewood 1924), and at most (π/2 + ε)/log log log γ (Hall–Hayman 2000) | `LeanClassics.ZeroGapsRate.riemannZeta_zero_gap_rate`, `LeanClassics.HallHayman.riemannZeta_zero_gap_hallHayman` | none found |
| \|ζ(1 + it)\| ≥ (e^γ − ε) log log t, and 1/\|ζ(1 + it)\| ≥ (6e^γ/π² − ε) log log t, for arbitrarily large t (Littlewood 1926; Titchmarsh Theorem 8.9) | `LeanClassics.LittlewoodOmega.zeta_one_line_omega`, `LeanClassics.LittlewoodOmega.inv_zeta_one_line_omega` | none found |
| de la Vallée Poussin's zero-free region with explicit constants: ζ(s) ≠ 0 for \|Im s\| ≥ 1, Re s ≥ 1 − 1/(150 log(\|Im s\| + 2)), and for \|Im s\| ≥ e¹⁶, Re s ≥ 1 − 1/(40 log \|Im s\|). Much weaker constants than the literature's best | `LeanClassics.DVPExplicit.riemannZeta_ne_zero_of_explicit_region`, `LeanClassics.DVPExplicit.riemannZeta_ne_zero_of_explicit_region_large` | other Lean zero-free regions exist (e.g. in PrimeNumberTheoremAnd); this explicit form not found |
| Turán inequalities γ(m)γ(m+2) ≤ γ(m+1)² for the Taylor coefficients of Ξ (Csordas–Norfolk–Varga 1986) | `XiTuran.xiGamma_turan` | none found (reinmann-palomar derives them from a named Toeplitz hypothesis) |
| Every degree-3 Jensen polynomial of Ξ is hyperbolic, for every n (Chasse 2013; Griffin–Ono–Rolen–Thorner–Tripp–Wagner 2019) | `XiJensen3.isHyperbolic_jensenPoly_three_xiGamma` | none found |
| For every degree d, the Jensen polynomials of Ξ are hyperbolic for all large n (Griffin–Ono–Rolen–Zagier 2019, Theorem 1) | `XiJensenLarge.xiGamma_eventually_isHyperbolic` | none found |
| The cubic cage of girth 7 has 24 vertices: n(3,7) = 24, attained by the McGee graph (McGee 1960; lower bound on paper via Hoffman–Singleton 1960). Proved in Lean with no SAT step, including that no cubic graph on 22 vertices has girth ≥ 7 | `GraphClassics.CubicCages.cage_seven`, `GraphClassics.CubicCages.not_mem_cubicGirth_seven_22` | none found; Mathlib has `SimpleGraph.girth` but no cage values |
| Havil's conjecture is false (Sondow) | `LeanClassics.Havil.not_havilConjecture` | none found |
| Ihara's theorem: for a (q+1)-regular graph, the Ihara zeta function satisfies its Riemann hypothesis iff the graph is Ramanujan | `LeanClassics.IharaRamanujan.ihara_rh_iff_ramanujan` (hypotheses: q ≥ 1, regular graph) | none found |

## 2. Conditional results (hypothesis RH) for which we found no other Lean proof

Each theorem takes `RiemannHypothesis` as an argument, except where the row names another hypothesis. The package `problems/rests_on_grh` applies them to grh-lean's RH, giving
RESTS_ON_GRH versions; the third column names them.

| result (source) | Lean name | RESTS_ON_GRH form | elsewhere in Lean, 2026-11-26 |
|---|---|---|---|
| \|S(T)\| = O(log T / log log T), S(T) the argument of ζ on the critical line (Littlewood 1924) | `LeanClassics.SBound.riemannHypothesis_S_bound` | `RestsOnGRH.riemannHypothesis_S_bound_onGRH` | none found. AIOvernight/rh-implies-lindelof @`c83edd7` proves the related bound log\|ζ(1/2+it)\| ≤ C log t / log log t, not S(T) |
| gaps between consecutive zeros of ζ are O(1/log log T) (Littlewood 1924) | `LeanClassics.SBound.zero_gap` | `RestsOnGRH.zero_gap_onGRH` | none found |
| #{n ≤ N squarefree} = 6N/π² + O(N^{2/5+ε}) (Axer 1911). Montgomery–Vaughan's 1/3 (1981) is sharper; ours is not the best known | `LeanClassics.SquarefreeRH.card_squarefree_sub_le_of_RH` | `RestsOnGRH.card_squarefree_sub_le_onGRH` | senamakel/conjectures-lean `erdos-969` proves this exponent 2/5 (Axer 1911) and the sharper 1/3 (Montgomery–Vaughan 1981) under RH (GitHub, 2026-11-26). Ours is not the first and not the best |
| A prime between n^2.9 and (n+1)^2.9 for every n ≥ 1 (the RH argument is Cramér's 1920 method; below n = 9,000,000 one Pocklington certificate per n, checked by the Lean kernel without `native_decide`) | `RhKPowers.exists_prime_between_rpow_of_RH` | not yet built | for k = 3, ryankalfus/rh-mills-cubes-lean (Lean, under RH; on paper Caldwell–Cheng 2005). On paper Visser (arXiv:2610.27830, Theorem 3) proves k = 2.29 under RH, below our 2.9. We claim only a formal proof for a k below 3 |
| Lindelöf hypothesis ⇒ density hypothesis N(σ, T) = O(T^{2(1−σ)+ε}) (Ingham 1940). Hypothesis: Lindelöf, not RH | `LeanClassics.DensityHyp.densityHypothesis_of_lindelof` | not applicable | none found |
| Oppermann's and Legendre's conjectures fail for at most O(log³ N) of the n ≤ N (formal-conjectures' `Oppermann.oppermann_conjecture` and `LegendreConjecture.legendre_conjecture` intervals; the proof is Selberg's 1943 almost-all short-interval theorem) | `LeanClassics.OppermannRH.card_not_oppermann_le`, `LeanClassics.OppermannRH.card_not_legendre_le` | not yet built | senamakel/conjectures-lean `legendre-exceptions-rh` proves the same bound (and for Andrica and Brocard). Ours is not the first |
| Partial Li criterion: if every zero with \|Im ρ\| ≤ 3000175332800 is on the critical line, then λₙ > 0 for 1 ≤ n ≤ 9.5269·10²⁶. The hypothesis is a computation (Platt–Trudgian) not proved in Lean; the half-plane input is GTimG/QuasiRiemannTracker's. Superseded under full RH by Li for all n | `LeanClassics.QuasiRHTrkUncond.liCoeff_pos_of_RH_H_trkW` (checked in the private repository; its package is not in this release) | not applicable | none found |
| Connes' finite-window Weil matrix QW_λ^N is positive semidefinite for every window and every N, and its least Rayleigh quotient ε(L, N) converges as N → ∞ (Connes and coauthors' finite-window form of Weil positivity) | `LeanClassics.ConnesQW.QW_posSemidef_of_RH'`, `LeanClassics.ConnesQW.tendsto_eps_of_RH` | `RestsOnGRH.QW_posSemidef_onGRH'`, `RestsOnGRH.tendsto_eps_onGRH` | none found |
| Connes–van Suijlekom: their convergence statement (open) implies RH. Here the hypothesis is the convergence statement, not RH | `ConnesCvS.riemannHypothesis_of_cvsConvergence` | not applicable | none found |
| **Not from a paper.** The weighted Nyman–Beurling distance on the line Re s = σ (1/2 < σ < 1) lies between κM^{−(2σ−1)−η} and CM^{−(2σ−1)+η}, for every η > 0 | `LeanClassics.NymanLower.nymanWeighted_exponent_of_RH` | `RestsOnGRH.nymanWeighted_exponent_onGRH` | none found |

The Volchkov, Weil, Nyman and Báez-Duarte criteria are proved in both directions; see section 1b.

### 2b. A numerical certificate (interval arithmetic, not Lean)

Carneiro–Milinovich–Soundararajan (CMS, arXiv:1708.04122) bound the prime-gap lim sup under RH by 1/C⁺(B), where
C⁺(A) is an extremal constant over test functions and B ≤ 36/11 (Iwaniec). A better test function gives a better
constant. Our test functions are certified with exact rationals and Arb interval arithmetic (`problems/rh_shortint`,
`rung1/cert.py`), with planted controls, and an independent red-team read confirmed them. The C⁺ bounds hold with no
hypothesis. The gap constant is CMS's theorem, so it is **conditional on RH**.

| source | C⁺(36/11) ≥ | lim sup (p_{n+1} − p_n)/(√p_n log p_n) under RH ≤ | C⁺(4) ≥ |
|---|---|---|---|
| CMS 2019 | 25/21 | 21/25 | 1.1405 |
| Chirre–Pereira–de Laat 2021 (arXiv:2005.02393), the latest per the 2024 survey arXiv:2411.05095 | 1.1965 | 0.8358 | 1.17233 |
| **this work** | **1.1987** | **0.8343** | **1.1745** |
| where the method stops (our certified upper bounds on C⁺, so no test function can do better) | ≤ 1.2246 | ≥ 0.8166 | ≤ 1.2005 |

This is a better test function in a published method, a small gain over Chirre–Pereira–de Laat, not a new method. The upper bounds in the last row are certified by `problems/rh_shortint/rung3/tight` (the third snapshot tightens them; method and table in its `RESULT.md`).
Lean has the related explicit form for every x ≥ 4 (CMS's 22/25: senamakel/cramer-rh); it does not address C⁺.

## 3. Machine checks we ran on the Lean proof of RH and Dirichlet GRH

On 2026-11-20 Levent Alpöge announced a Lean proof of RH and of GRH for Dirichlet L-functions
([remark](https://alpo.ge/remark.pdf)). We ran these checks on the compact edition
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead102f663d5c7a407964a13dc0cf9d977207`. They test the Lean, not the
mathematics, and they are not an endorsement.

| check | result |
|---|---|
| statement fidelity | `riemannHypothesis : RiemannHypothesis`, Mathlib's definition; the statements file imports only Mathlib |
| static scan | no `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `extern` or `unsafe` in code |
| builds | two machines, bit-identical `Main.olean`, sha256 `d760206c26b86d657b8012d5aa742a829217c19861933338db27d8ff23761b2e` |
| `#print axioms` | `[propext, Classical.choice, Quot.sound]` for all five main theorems; planted `sorry` and planted axiom both caught |
| independent kernel 1 | nanoda 0.4.19: `Checked 209639 declarations with no errors` on the export (sha256 `e4e38359ab72d85b9ac058c768ca98c20b0538c9c99e23998e8748fa64b8297a`); planted exports rejected |
| independent kernel 2 | con-leche `--verified`: `accepted 204579 declarations` on the same export; planted exports rejected |
| kernel binaries | nanoda and con-leche are the binaries shipped with the Lean v4.35.0 toolchain; we did not rebuild them from source |
| human reading of the mathematics | **not done by us** |

So the machine checks pass, and no person here has read the mathematics. That is why results that use it are
labelled RESTS_ON_GRH and never "unconditional". The audit record is in `rh/RESTS_ON_GRH.md`.

## 4. Related results proved elsewhere

Someone else has a public Lean proof of each item below. Repositories were read, not built, by us; "proved" is the
authors' claim. Where we also have a proof, the last column says so, and we do not claim it as ours alone.

| conclusion | Lean proofs elsewhere | also in rh-lab? |
|---|---|---|
| ψ, θ, π − Li square-root error terms under RH | AIOvernight/rh-prime-error, hhh2210/rh-grh-consequences, senamakel/schoenfeld-rh (ChatAndBuild), google-deepmind/cryptids, teorth/IEANTN (Schoenfeld node) | yes, conditional |
| prime in (x, x + C√x log x] under RH | senamakel/cramer-rh (explicit constants, stronger than ours), hhh2210/rh-grh-consequences, juaansanchiis/verified-next-prime | yes, conditional |
| Selberg's mean square, primes in almost all short intervals | sthubbar/goldbach-lean, senamakel/erdos-233, lixiang90/jsp-375-selberg-semiprimes | yes, conditional |
| Lindelöf under RH | AIOvernight/rh-implies-lindelof, finndoolan-m/rh-lindelof, senamakel/lindelof-rh, anaxia-research/lindelof-rh; Riemann15/lindelof-from-rh (uncompiled per its README) | yes, conditional |
| density hypothesis, Mertens M(x) = O(x^{1/2+ε}) under RH | senamakel/density-rh, senamakel/mertens-rh, Qamarbajwa/RiemannBlueprint (M(x)) | yes, conditional; also Lindelöf ⇒ density (section 2) |
| Li's criterion: λₙ > 0 for all n under RH; the basic Li ↔ | senamakel/li-criterion-rh (RH ⇒); Vilin97/lean-pool `li_criterion` (↔) | RH ⇒ direction: yes; generalised Li ↔: yes (section 1b) |
| Robin, Nicolas, Lagarias | senamakel/robin-rh, senamakel/nicolas-rh (RH ⇒ direction); kimihiro64/Robin1984 with Sutherland's ArithSolution (we use the same Robin1984 package) | yes; Nicolas and Solé–Planat as ↔ (section 1b) |
| Speiser, RH ⇒ ζ′ ≠ 0 | senamakel/speiser-rh | yes, and the ↔ (section 1b) |
| primes between consecutive cubes, Mills' constant under RH | ryankalfus/rh-mills-cubes-lean; okcd00/primes-between-cubes (its README says the chain to RH is not closed) | Mills without RH: yes (section 1) |
| ternary Goldbach | elliotglazer/ternary-goldbach (via Alpöge's proof); gersh/ternary-goldbach-lean | no |
| Bach, Miller, least non-residue, Montgomery's Ω result | amrehan/grh-miller, amrehan/paley-nonresidue, mizar/PseudoPrimeLean, anaxia-research/least-nonresidue-grh | no |
| Artin's conjecture | cadamcat/artin-primitive-roots-lean4 (unconditional) | no |

## 5. Libraries we build on

Our proofs import, at pinned commits: [Mathlib](https://github.com/leanprover-community/mathlib4);
Anthropic's zeta-23-lean (explicit formula, Riemann–von Mangoldt, Stirling; used by the S(T), zero-gap, Weil and
Connes rows); [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd); LeanCert;
TomasOrtega/Sidon (Mills row); and code copied from ryankalfus/rh-mills-cubes-lean and formal-conjectures under
Apache-2.0, credited in the packages that use it. "Unconditional" in this README means unconditional given these
libraries, which the same Lean kernel checks.

## 6. In progress, and how to check

In progress, not results yet: Euler's idoneal list complete with no hypothesis (long check still running; not
unique: LW56e2/Idoneal-Completeness proved the formal-conjectures statement on 2026-11-16); the mod-4 prime race
(its first rung, the definitions and the passage to L(s, χ₄), has landed). Nothing in this list is claimed until it passes its scripted check and lands.

Each package is a Lake project with pinned Lean and Mathlib. For `problems/lean_classics`:

```
cd problems/lean_classics
lake build
bash audit.sh            # must print AUDIT PASS: every audited theorem uses only the three standard axioms
bash audit.sh --plant    # control: a planted sorry, must print AUDIT FAIL
```

The other packages (`problems/dbn_converse`, `problems/connes_cvs`, `problems/mills_uncond`, `problems/speiser_iff`, `problems/nicolas_rh`, `problems/jensen_polya`, `problems/xi_turan`, `problems/xi_jensen3`, `problems/xi_jensen_large`, `problems/rests_on_grh`, `problems/littlewood_fc`, `problems/rh_kpowers`, `problems/hardy_omega_fc`, `problems/zeta_moments_fc`, `problems/ca_infinite_fc`, `problems/erdos890_omega_fc`, `problems/evelyn_linfoot_fc`, `problems/partitions_jensen`, `problems/washington_yang`, `problems/fc_robin_lagarias`, `problems/erdos50_fc`, `problems/ball_rivoal_fc`, `problems/powerful_fc`, `problems/ca_ratios_fc`, `problems/refactorable_fc`, `problems/sumner_fc`, `problems/fishburn_shepp`, `problems/rests_on_grh_pkgs`, `problems/rests_on_grh_robin`; `problems/graph_classics` keeps its audit in `audit/`) each have an `AxiomAudit.lean` and planted
controls. The run records of the scripted checks that merged them are kept privately. Audits read the `#print axioms` output, not
Lean's exit code, because Lean exits 0 on a theorem that depends on `sorry`. To check every package in one run, use `python3 verify.py` at the repository root: it builds each package, runs
its `AxiomAudit.lean` and its planted control, and writes `VERIFY_RESULT.json`.

Search limits for "none found": GitHub code search, default branches only, keyword-dependent; private
repositories, other branches, GitLab, the Lean Zulip, X and papers not on arXiv were not searched. Outside
repositories were read, not built.

## 7. Added in the second snapshot

Packages and results added after the first public snapshot, with the same three labels as above.

Everything in this section is a formal proof of a result already on paper, a certificate that confirms a known value,
or a restatement; each row says which. None of it is new mathematics.

All rows are unconditional.

| result | Lean name | package | elsewhere (formal) |
|---|---|---|---|
| Small cubic cages: n(3,g) for g = 5, 6, 7, 8 and uniqueness of each cage, by SAT with LRAT and DRAT proofs checked independently; lower bounds for g = 9, 10 | (SAT certificates; the cages themselves and the Moore-type bounds are in Lean in `problems/graph_classics`) | `problems/cubic_cages` | values known on paper; this is a certificate. Table and method in `problems/cubic_cages/RESULT.md` |
| R(3,3) = 6, R(3,4) = 9, R(3,5) = 14, R(4,4) = 18 in formal-conjectures' exact wording | `GraphClassics.FCRamsey.*` | `problems/graph_classics` | R(3,3), R(3,4), R(4,4): b-mehta/exponential-ramsey (Lean 3). R(3,5): none found |
| Hook length formula in atlas-lean's `theorem_wanted` wording | `GraphClassics.AtlasHookLength.sytCount_mul_prod_hookLength` | `problems/graph_classics` | TauCeti (Lean 4) proves it first |
| The package's full list of classical graph theorems (count in `audit/audit.out`) (Euler, Ore, Dirac, König, Ramsey bounds, Kővári–Sós–Turán, Lovász's perfect graph theorems, Havel–Hakimi, ...) | see the package README | `problems/graph_classics` | many are in Mathlib or elsewhere; per-row incumbents NOT CHECKED for most rows |
| Six cubic graphs on 78 vertices with no 4-, 8- or 16-cycle, and a Hamiltonian one on 82 vertices (H82), checked by the kernel | `Six78.*`, `Six78.h82_main` | `problems/f4_six78` | the graphs are Exoo's and earlier work; this is a certificate of their stated properties, not a new graph |
| Robin's inequality σ(n) < e^γ n log log n, unconditionally, for 5040 < n with log n < 10^6 | `RobinFinite.robin_of_log_lt` | `problems/robin_finite` | table in the package |
| Littlewood's lemma for a rectangle (log form, Titchmarsh §9.9) | `Littlewood.littlewood` | `problems/littlewood` | none in Mathlib or PNT+ at the pin (table in the package) |
| OpenAI's Hecke `LFunction` (openai/math `fd4aeeb2`) equals the Hecke L-series of ℚ(√−3): identifies their definition, no hypothesis | `HeckeBridge.*` | `problems/hecke_bridge` | none found |
| RH is a Π⁰₁ statement: restatements of google-deepmind/cryptids' halting equivalences with Mathlib's `RiemannHypothesis` | `Pi01RH.*` | `problems/pi01_machines` | the mathematics is cryptids'; ours is a short restatement |
| Mod-4 prime race: formal-conjectures' definitions (`chebyshevModFourLeadSet`, their `χ₄`) and the reduction of π(n;4,1) − π(n;4,3) to the χ₄-weighted prime power sum, with error O(√n / log n). A step towards the race theorem, not the theorem | `LeanClassics.ChebyshevMod4Basic.*` | `problems/lean_classics` | none found |

Also added: the records behind the Mills row in section 1, so they can be cited. They are the lean-batch verdicts in
`problems/mills_uncond/verdicts/` and the second-kernel replay (nanoda and con-leche, with planted exports rejected) in
`problems/mills_uncond/second_kernel/VERDICT.md`. Local paths in these records are replaced by placeholders.

## 8. Added in the fourth snapshot

Packages and results added after the third snapshot, with the same three labels. Each row is a formal proof of a result already on paper, one direction or a step of one, or a restatement in another library's exact wording; each row says which. None of it is new mathematics. "None found" has the limits of section 6; each package README has its own incumbent table.

| result | Lean name | package | label | elsewhere (formal) |
|---|---|---|---|---|
| Gauss circle problem in formal-conjectures' exact wording: the lattice-point error is not o(√r (log r)^{1/4}) (Hardy 1915 type Ω result; FC's `GaussCircleProblem.error_not_isLittleO`, there with proof `sorry`) | `GaussCircleProblem.error_not_isLittleO` | `problems/hardy_omega_fc` | unconditional | `sorry` statement only; none found |
| Dirichlet divisor problem in formal-conjectures' exact wording (`DirichletDivisorProblem`, there with proof `sorry`): Hardy's Ω(x^{1/4}) (Hardy 1916; the error term is not o(x^{1/4})) and Dirichlet's O(√x). The route to Hardy's theorem goes through a mean value of ζ(s)²/s, not Voronoi's formula | `DirichletDivisorProblem.divisor_error_hardy`, `DirichletDivisorProblem.divisor_error_dirichlet` | `problems/hardy_omega_fc` | unconditional | `sorry` statements only; none found |
| Hardy–Littlewood 1918, the mean square of ζ on the critical line is asymptotic to log T, in formal-conjectures' exact wording (`RiemannZetaMoments.moment_isEquiv₁`, there with proof `sorry`) | `RiemannZetaMoments.moment_isEquiv₁` | `problems/zeta_moments_fc` | unconditional | `sorry` statement only; none found |
| Infinitely many colossally abundant numbers (Alaoglu–Erdős 1944), in formal-conjectures' wording | `CAInfiniteFC.infinite_colossallyAbundant` | `problems/ca_infinite_fc` | unconditional | `sorry` statement only; none found |
| limsup ω(n) log log n / log n = 1 (Hardy–Ramanujan 1917), formal-conjectures' Erdős problem 890 variant `omega_limsup` | `Erdos890OmegaFC.erdos_890.variants.omega_limsup` | `problems/erdos890_omega_fc` | unconditional | `sorry` statement only; none found |
| Evelyn–Linfoot 1931: the squarefree counting error is not o(x^{1/4}), formal-conjectures' Erdős problem 969 variant `evelyn_linfoot` | `Erdos969.erdos_969.variants.evelyn_linfoot` | `problems/evelyn_linfoot_fc` | unconditional | `sorry` statement only; none found |
| Jensen polynomials of the r-colored partition numbers are hyperbolic for all large n (Bal–Haraldson–Males–Thompson, INTEGERS 25 (2025) A36), in facebookresearch/atlas-lean's exact wording | `PartitionsJensen.eventually_jensen_hyperbolic_coloredPartitions` | `problems/partitions_jensen` | unconditional | atlas-lean lists it as `theorem_wanted`, not proved; none found |
| The same for partitions into parts ≡ a (mod p) (Bal–Haraldson–Males–Thompson), in atlas-lean's exact wording | `PartitionsJensen.eventually_jensen_hyperbolic_partitions_parts_mod` | `problems/partitions_jensen` | unconditional | atlas-lean lists it as `theorem_wanted`, not proved; none found |
| Washington–Yang (arXiv:2008.04787, Theorem 1.2): RH holds if and only if σ(n) < (e^γ/2) n log log n for every odd n ≥ c₀ (their constant, as a product of prime powers). An equivalence with RH: neither side is proved. The direction "inequality ⇒ RH" is unconditional; "RH ⇒ inequality" uses RH only above an explicit log n and is unconditional below it (ranges in the package README) | `WashingtonYang.riemannHypothesis_iff_statement`, `WashingtonYang.riemannHypothesis_iff_statementWeak` | `problems/washington_yang` | unconditional (an equivalence with RH) | none found |
| The Beurling–Nyman and Weil criteria in formal-conjectures' exact wording (their `beurling_nyman_criterion` and `weil_positivity_criterion`, there with proof `sorry`); our own forms are in section 1b | `LeanClassics.FCRH.RiemannHypothesis.beurling_nyman_criterion`, `LeanClassics.FCRH.RiemannHypothesis.weil_positivity_criterion` | `problems/lean_classics` | unconditional | `sorry` statements only; none found |
| Li's criterion in formal-conjectures' exact wording (`li_criterion`, there with proof `sorry`; FC's `lambda` sums over the zeros with Im ρ > 0, each once, weight 2), both directions | `LeanClassics.FCRH.RiemannHypothesis.li_criterion` | `problems/lean_classics` | unconditional (an equivalence) | senamakel/li-criterion-rh proves RH ⇒ positivity for FC's text; Vilin97/lean-pool proves a Li ↔ for its own λₙ. For the converse with FC's `lambda`: none found |
| Robin's and Lagarias' criteria in formal-conjectures' exact wording (`robin_criterion`, `lagarias_criterion`, there with proof `sorry`; FC's Lagarias form is strict for n > 1) | `LeanClassics.FCRH.RiemannHypothesis.robin_criterion`, `LeanClassics.FCRH.RiemannHypothesis.lagarias_criterion` | `problems/fc_robin_lagarias` | unconditional (equivalences) | kimihiro64/Robin1984 proves Robin's criterion and Lagarias' ≤ form, both directions; ours is a bridge to FC's text, plus the strict forward direction of Lagarias |
| Franel–Landau (RH ⇔ an O(N^{−1+ε}) bound on the Farey discrepancy sum), in atlas-lean's exact wording (`franel_landau`, with atlas' Farey definitions copied verbatim) | `LeanClassics.AtlasFranel.franel_landau` | `problems/lean_classics` | unconditional (an equivalence) | atlas-lean: statement only; none found |
| The classical zero-free region of ζ, in atlas-lean's exact wording | `LeanClassics.AtlasZeroFree.riemannZeta_ne_zero_of_classical_zero_free_region` | `problems/lean_classics` | unconditional | proved before us: math-inc/strongpnt `ZetaZeroFree_p`, mizar/PseudoPrimeLean `exists_zeroFree_all_heights`. Ours is an adapter to atlas' wording, not a first |
| Ramanujan's inequality π(x)² < (e x / log x) π(x/e) for all x beyond an explicit threshold (in the theorem statement), from a 7/8-type bound on θ(x) − x alone | `LeanClassics.RamanujanSharp.ramanujan_of_theta78`, `LeanClassics.RamanujanSharp.ramanujan_oai` | `problems/lean_classics` | conditional (the θ bound, or openai/math's quasi-RH half-plane and a no-low-zeros hypothesis, are arguments) | NOT CHECKED for this drop |
| Erdős problem 50's solved variant in formal-conjectures' exact wording: `erdos_50_singular` (there research solved, proof `sorry`) | `Erdos50.Sing.erdos_50_singular` | `problems/erdos50_fc` | unconditional | `sorry` statement only; none found |
| **A step, not the problem.** Erdős problem 50 (formal-conjectures' wording, open) asks that the distribution function f of φ(n)/n have no finite positive derivative anywhere in [0, 1]. Proved here only at the points x = φ(m)/m. Erdős problem 50 itself is NOT solved | `Erdos50.AtE.erdos_50_on_E`, `Erdos50.AtE.no_deriv_at_totient_ratio` | `problems/erdos50_fc` | unconditional | none found |
| Rivoal 2000 / Ball–Rivoal: infinitely many ζ(2n+1) are irrational, formal-conjectures' exact wording (`RiemannZetaValues.infinite_irrational_at_odd`, there research solved, proof `sorry`), by Sprang's route | `RiemannZetaValues.infinite_irrational_at_odd` | `problems/ball_rivoal_fc` | unconditional | none found (rjwalters/lean-genius states it as an `axiom`, not a proof) |
| Erdős–Szekeres 1935: the count of powerful numbers up to x is (ζ(3/2)/ζ(3)) x^{1/2} + O(x^{1/3}), formal-conjectures' exact wording | `PowerfulNumbersDensity.asymptotic_erdos_szekeres` | `problems/powerful_fc` | unconditional | `sorry` statement only; none found |
| Bateman–Grosswald 1958: the same count with the x^{1/3} term and error O(x^{1/6}), formal-conjectures' exact wording | `PowerfulNumbersDensity.asymptotic_bateman_grosswald` | `problems/powerful_fc` | unconditional | `sorry` statement only; none found |
| formal-conjectures' `error_term_improvement` for powerful numbers, proved under RH (RH is an argument) | `PowerfulNumbersDensity.error_term_improvement_of_RH` | `problems/powerful_fc` | conditional | `sorry` statement only; none found |
| Alaoglu–Erdős 1944 on colossally abundant numbers, formal-conjectures' exact wording: consecutive ratios are a prime or a product of two primes, and at most four numbers maximise σ(n)/n^{1+ε} for a given ε (both use the six exponentials theorem, vendored from carlok/six-exponentials-lean) | `CARatiosFC.alaoglu_erdos_prime_or_semiprime_ratio`, `CARatiosFC.encard_colossallyAbundant_maximizers_le_four` | `problems/ca_ratios_fc` | unconditional | `sorry` statements only; none found |
| Refactorable numbers, three formal-conjectures statements in their exact wording: Zelinsky's Conjecture 32 (every refactorable n₀ has larger refactorable numbers in each residue class mod m; FC lists it as open), density zero (Kennedy–Cooper 1990), and no three consecutive (Zelinsky 2002, via Ljunggren's theorem, also proved here) | `RefactorableFC.zelinsky_refactorable_progression_conjecture`, `RefactorableFC.refactorable_hasDensity_zero`, `RefactorableFC.no_three_consecutive_refactorable` | `problems/refactorable_fc` | unconditional | Conjecture 32: GuillaumeBAUD-coder/open-math-agents has an earlier proof in an open pull request (number 483), so ours is second. The other two: none found |
| El Sahili 2004: every tournament on 3n − 3 vertices contains every oriented tree on n ≥ 2 vertices (formal-conjectures' `sumner_conjecture.variants.el_sahili`; Sumner's conjecture itself, 2n − 2, is NOT proved here) | `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.el_sahili` | `problems/sumner_fc` | unconditional | `sorry` statement only; open-math-agents proves a different (`sharp`) variant |
| The Fishburn–Shepp (XYZ) inequality for linear extensions of a finite poset (Shepp 1982; the TODO in Mathlib's FourFunctions.lean) | `FishburnShepp.fishburn_shepp` | `problems/fishburn_shepp` | unconditional | none found |
| The conditional theorems of `problems/debruijn_newman`, `problems/dbn_converse`, `problems/speiser` and `problems/rh_kpowers` applied to grh-lean's RH (de Bruijn–Newman Λ = 0, ζ' ≠ 0 left of the line, primes between consecutive powers, ...) | `RestsOnGRH.deBruijnNewmanConstant_eq_zero_onGRH` and the rest in the package table | `problems/rests_on_grh_pkgs` | RESTS_ON_GRH | see section 2 for each source theorem |
| Washington–Yang, Robin, Lagarias, Nicolas and Solé–Planat statements applied to grh-lean's RH | `RestsOnGRHRobin.washingtonYang_onGRH`, `RestsOnGRHRobin.robinStatement_onGRH` and the rest in the package | `problems/rests_on_grh_robin` | RESTS_ON_GRH | see the package README |

## License

The original work here is licensed under the [Apache License 2.0](LICENSE). Third-party files keep their own
licenses, listed in [`NOTICE`](NOTICE).

## How to cite

Use GitHub's "Cite this repository" button (from [`CITATION.cff`](CITATION.cff)), or:

```
@software{rhlab2026,
  author  = {Niedzielski, Skyler},
  title   = {rh-lab: machine-checked results around the Riemann hypothesis},
  year    = {2026},
  version = {0.4.0},
  url     = {https://github.com/ChironTheCentaur/rh-lab-public}
}
```

When a Zenodo DOI exists for a release, cite the DOI. When you cite a single theorem, give its Lean name and the
commit hash.
