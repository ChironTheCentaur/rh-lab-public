# erdos50_fc: Erdős #50 (Schoenberg's distribution of φ(n)/n), in formal-conjectures' wording

Target: `Erdos50.erdos_50` from google-deepmind/formal-conjectures `FormalConjectures/ErdosProblems/50.lean`
(commit `ea8e3e19`, `category research open`, $250): for the distribution function f of φ(n)/n, there is no x in
[0,1] where f has a finite positive derivative. FC's definitions (`Set.partialDensity`, `Set.HasDensity`,
`IsDistributionOfPhiRatio`, `IsPurelySingularOn`) are copied verbatim in `Erdos50FC/Statement.lean` (Apache-2.0,
The Formal Conjectures Authors) and checked by `controls/erdos50_fc_fidelity.py`.

**The open problem is NOT solved here.** Status: rungs R1, R3, R4a, R4b and R5a (below) are proved; with R4b, FC's `erdos_50_singular` (research solved, `sorry` in FC) is proved in FC's exact wording. Rung R1 of the ladder in is proved:

```lean
theorem Erdos50.AtE.no_deriv_at_totient_ratio (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / m)

theorem Erdos50.AtE.erdos_50_on_E : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ¬∃ x ∈ Set.Icc (0 : ℝ) 1, (∃ m : ℕ, 0 < m ∧ x = (φ m : ℝ) / m) ∧
      ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x
```

i.e. FC's `erdos_50` restricted to x ∈ E = {φ(m)/m : m ≥ 1} (in fact no derivative of any value there), standard
axioms, no hypotheses beyond FC's own `IsDistributionOfPhiRatio f`. Known mathematics: Erdős 1946 Thm 3 (t = 1),
Toulmonde, Acta Arith. 121 (2006) (all of E, with the exact asymptotic). Mertens' third theorem comes from
`LeanClassics.MertensThird.tendsto_prod_div_log`.

Proof (`Erdos50FC/AtE.lean`, `Erdos50FC/Main.lean`): the integers m·k with k coprime to ∏_{p≤Y} p, k ≥ 2 and
φ(k) ≥ (1−ε)k lie in {t(1−ε)n ≤ φ(n) < tn}; coprimality has density ρ_Y = ∏_{p≤Y}(1−1/p) and Markov's inequality on
1 − φ(k)/k ≤ ∑_{p|k} 1/p removes at most 2/(εY). So f(t) − f(t(1−ε)) ≥ (ρ_Y − 2/(εY))/m (`spike`). With Y = ⌊ε⁻²⌋ and
Mertens, the left difference quotient is ≫ 1/(ε log(1/ε)) → ∞.

## Rung R3: Erdős #50 on a residual (comeagre) set

```lean
theorem Erdos50.Residual.residual_dini (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᶠ x in residual ℝ, x ∈ Icc (0 : ℝ) 1 → ∀ M : ℕ, ∃ t ∈ Icc (0 : ℝ) 1,
      x < t ∧ t < x + 1 / ((M : ℝ) + 1) ∧ (M : ℝ) < (f t - f x) / (t - x)

theorem Erdos50.Residual.residual_no_deriv (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᶠ x in residual ℝ, x ∈ Icc (0 : ℝ) 1 → ¬ ∃ y : ℝ, HasDerivWithinAt f y (Icc 0 1) x

theorem Erdos50.Residual.erdos_50_residual : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ∀ᶠ x in residual ℝ, ¬ (x ∈ Icc (0 : ℝ) 1 ∧ ∃ y > 0, HasDerivWithinAt f y (Icc 0 1) x)
```

`residual ℝ` is Mathlib's filter of comeagre sets (it contains every dense `G_δ`). So: the set of x in [0,1] at which
the upper right Dini derivative of f is +∞ contains G ∩ [0,1] for a dense G_δ set G ⊆ ℝ (hence is comeagre in [0,1]),
and FC's open `erdos_50` holds at all those points (no derivative of any value). Corollaries:
`totient_ratio_dense` (E = {φ(m)/m} is dense in [0,1]) and `exists_no_deriv_in` (every subinterval of [0,1] has a
point with no derivative). File `Erdos50FC/Residual.lean`; standard axioms.

**What it does not say.** Its trace on [0,1] is Lebesgue-null (f is monotone, so it has a finite derivative a.e.; in fact f′ = 0 a.e., Erdős 1939), and the open problem is the
complement: a meagre set of full measure. Like R1, the statements are about every `f` with
`IsDistributionOfPhiRatio f`; they are non-vacuous only once such an f exists (FC `erdos_50_schoenberg`, known since
1928; a Lean proof appeared in GuillaumeBAUD-coder/open-math-agents on 2026-11-27, not checked by us, no license).

Proof: (1) `eventually_left_gt`: the R1 spike beats every line K·ε as ε → 0⁺; (2) `exists_left_interval`: a left
interval of each t ∈ E is good at level M; (3) `totient_ratio_dense`: walk the partial products of (1 − 1/p) over
primes p ≥ P₀ (steps ≤ 1/P₀, unbounded below because ∑ 1/p = ∞, Mathlib `not_summable_one_div_on_primes`);
(4) U_M = interior(good_M) ∪ [0,1]ᶜ is open dense; countable intersection in `residual ℝ`.

### R3 incumbents (where "no finite positive derivative" is known)

| source | set of x shown | kind |
|---|---|---|
| Erdős 1946 Thm 3 | {1} | paper |
| Toulmonde 2006 (Acta Arith. 121) | E = {φ(n)/n} (countable, dense) | paper |
| Erdős 1974 (Pacific J. Math. 52) | "a dense set", remark without proof | paper |
| erdosproblemaday.com/report/50 (2026-07-27) | a dense continuum-sized set S, upper right Dini = +∞ | AI web report, PARTIAL, unrefereed |
| R1 (this package, #713) | E, in Lean | Lean |
| **R3 (this package)** | **a comeagre subset of [0,1] (contains a dense G_δ ∩ [0,1])**, upper right Dini = +∞, in Lean | Lean |

A literature search for "residual"/"typical"/"generic" non-differentiability of this distribution found nothing
stronger, but a residual-set statement is routine for any monotone function with a dense set of one-sided infinite
spikes, so treat R3 as folklore-level made explicit, not as new mathematics.

R3 checks: the same build and `AxiomAudit.lean` (28 names: 15 R1 + 13 R3, plus 2 plants);
`bash controls/plant_erdos50_r3.sh` must print `RED AS PLANTED` (errors at exactly lines 7 9 11 13 15 17 19 20 21 23
of `controls/Erdos50R3Plant.lean`; the four true restatements after them accepted).

## Rung R4a: f is continuous on [0,1] (first half of FC `erdos_50_singular`)

```lean
theorem Erdos50.Cont.continuousOn (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ContinuousOn f (Set.Icc 0 1)

theorem Erdos50.Cont.singular_iff_ae (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    IsPurelySingularOn f (Set.Icc 0 1) ↔
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0
```

So FC's `erdos_50_singular` is reduced, in Lean, to its a.e. part (R4b: f′ = 0 a.e., Erdős 1939, proved below).
File `Erdos50FC/Continuous.lean`, standard axioms, from `hf` alone (no existence theorem assumed; like R1/R3 the
statement is about every `f` with `IsDistributionOfPhiRatio f`, so it is non-vacuous only once such an f exists:
FC `erdos_50_schoenberg`, not proved here). "f′ = 0 a.e." paraphrases FC's `derivWithin f (Icc 0 1) = 0` a.e.; the two agree
for monotone f, which is not proved in Lean here.

Proof (Lévy-type no-atom argument). Fix `N ≥ 2`, `T(n) = {p ≤ N : p ∣ n}`, `Z_T(c) = {n : T(n) = T, φ(n) < cn}`.
(1) `Z_selfsim`/`hd_selfsim`: for `p ∈ T`, `n ∈ Z_T(c) ⟺ p ∣ n ∧ n/p ∈ Z_T(c) ∪ Z_{T∖p}(c/(1−1/p))`, and a
contraction lemma turns this into `d Z_T(c) = d Z_{T∖p}(c/(1−1/p))/(p−1)`. (2) `level_exists`, `hd_Z_closed`: induction
on `j` with `c(1+1/N)^j > 1` gives every density, with `d Z_T(c) = G(c/h_T)/∏_{p∈T}(p−1)`, `h_T = ∏_{p∈T}(1−1/p)`,
`G = d Z_∅`; `Z_∅(c)` is `S(c) = {φ(n) < cn}` minus the others, and `S(c)` has density `f(c)` by `hf`.
(3) `h_inj`: distinct `T` give distinct `h_T` (`a ∣ φ(a)` forces `a = 1`). (4) `band_le`: for `c > 0` and small `ε`
the windows `[(c−ε)/h_T, (c+ε)/h_T)` are disjoint, so `f(c+ε) − f(c−ε) ≤ d{T(n) = ∅} = ∏_{p≤N}(1−1/p)`, which
tends to 0 (`∑ 1/p = ∞`, R3's `exists_sprod_lt`). (5) `hd_S_small`: Markov on `∑_{p∣n, p>Y} 1/p` gives
`d{φ(n) < εn} ≤ 4/Y` for `ε ≤ ρ_Y/2`, which is continuity at 0.

### R4a incumbents (continuity of the distribution of φ(n)/n)

| source | statement | kind |
|---|---|---|
| Schoenberg 1928 (Math. Z. 28) | the distribution exists and is continuous | paper |
| Erdős–Wintner 1939 (Amer. J. Math. 61); Erdős 1939 | continuity criterion for additive functions; pure singularity | paper |
| formal-conjectures `ea8e3e19` | `erdos_50_singular` (both conjuncts), `sorry` | statement only |
| GitHub code search 2026-11-27 (`erdos_50_singular`, `IsPurelySingularOn`); open-math-agents `proofs/` | statement copies, benchmark tasks; `erdos_50_schoenberg` proved there (existence, not continuity) | no Lean continuity proof found (a miss is not proof of absence) |
| **R4a (this package)** | `ContinuousOn f (Icc 0 1)` for every `f` with `hf`, in Lean | Lean |

R4a checks: the same build; `AxiomAudit.lean` now 67 names (28 R1+R3, 39 R4a) plus 2 plants;
`bash controls/plant_erdos50_r4a.sh` must print `RED AS PLANTED` (errors at exactly lines 6–17 of
`controls/Erdos50R4aPlant.lean`: continuity on [0,2], on ℝ, full `IsPurelySingularOn` claimed, FC's open `erdos_50`
claimed, the self-similar density as u/p or with p = 1; lines 13–15 pin hypotheses/constants of true-looking variants
(the 4/Y bound at ε ≤ ρ_Y or as 2/Y, the band bound at c = 0); then
`h_inj` without primality, the base density at the wrong N; the six true restatements after them accepted).

## Rung R4b: f′ = 0 a.e. (Erdős 1939), hence FC `erdos_50_singular`

```lean
theorem Erdos50.Sing.ae_derivWithin_eq_zero (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0

theorem Erdos50.Sing.erdos_50_singular (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    IsPurelySingularOn f (Set.Icc 0 1)
```

The second is FC's `erdos_50_singular` verbatim (FC `ea8e3e19`), from R4a's `singular_iff_ae`. Files
`Erdos50FC/SingularAnalysis.lean` (real analysis, no number theory) and `Erdos50FC/Singular.lean`; standard axioms;
`hf` alone. Like R1/R3/R4a the statement is about every `f` with `hf`, so it is non-vacuous only once such an f exists
(FC `erdos_50_schoenberg`, not proved here). Mertens' first (`LeanClassics.RobinMertensExplicit.sum_log_div_prime_le`)
and third (`LeanClassics.MertensThird.tendsto_prod_div_log`) theorems come from lean_classics, unedited.

Proof (no Stieltjes measure, no Jessen–Wintner purity, no 0-1 law). R4a gives, for every N, `f(x) = ∑_{T ⊆ P_N}
G(x/h_T)/w_T` on [0,1] with `G = G_N` monotone and constant on (1,∞). (A) `cover_ineq`: a.e. `f′ = ∑_T G′(x/h_T)/(w_T h_T)`
(nonnegative terms), so with `B = ∫₀¹ G′` one has `∫₀¹ f′ = B ∑_T 1/w_T = B/ρ_N`, and every copy puts at least
`(B − G(1−η_T))/w_T` of derivative mass on `J_T = (h_T(1−η_T), h_T)`: each copy carries the SAME share of the
absolutely continuous mass. (B) `G_tail`: `G(1−η) ≤ 2/(Nη)` (Markov on `∑_{p∣n} 1/p`, all p > N).
(C) `good_mass`: for `N = y⁸`, the subsets `T ⊆ P_y` with `∑_{p∈T} log p ≤ 4 log y` carry `∑ 1/w_T ≥ (1/64)/ρ_N`
(Markov on `∑ log p` with Mertens 1, then `ρ_N/ρ_y ≥ 1/32` by Mertens 3). (D) With `η_T = e^{−L_T}/y²`, the union U of
the good `J_T` has length `≤ 16 e^γ/y` and `∫_U f′ ≥ (1/64)∫₀¹ f′ − 32 e^γ/y`. (E) `ae_zero_of_covers`: f′ ∈ L¹, so
`∫_U f′ → 0` as `|U| → 0`; hence `∫₀¹ f′ = 0` and `f′ = 0` a.e. Plan and route choice:.

### R4b incumbents (pure singularity of the distribution of φ(n)/n)

| source | statement | kind |
|---|---|---|
| Erdős 1939 (Amer. J. Math. 61) | distribution of φ(n)/n is purely singular | paper |
| formal-conjectures `ea8e3e19` | `erdos_50_singular`, `sorry` (research solved) | statement only |
| GitHub code search 2026-11-27 ~05:20Z (`erdos_50_singular`, `IsPurelySingularOn`) | FC statement, benchmark task copies (AllenGrahamHart/FormalConjectures-Bench, mathdb-lean), WikiLean link lists, our repo | no Lean proof found (a miss is not proof of absence) |
| GuillaumeBAUD-coder/open-math-agents `proofs/` @ `ccd6c1b` (2026-11-27 05:19Z) | only `Erdos50.erdos_50_schoenberg.lean` for #50 | no singular proof |
| **R4b (this package)** | FC `erdos_50_singular` for every `f` with `hf`, in Lean, standard axioms | Lean |

R4b checks: `AxiomAudit.lean` now 106 names (67 R1+R3+R4a, 39 R4b) plus 2 plants; `bash controls/plant_erdos50_r4b.sh`
must print `RED AS PLANTED` (errors at exactly lines 6–15 of `controls/Erdos50R4bPlant.lean`: singular on [0,2], without
`hf`, derivative 0 everywhere, FC's open `erdos_50` claimed, a.e. derivative 1, `ae_zero_of_covers` with c = 0, the
tail bound as 1/(Nη), good mass 3/4, `sum_inv_w` without primality, monotone on [0,2]; the true restatements
after them accepted, including `ae_zero_of_covers` at c = 1/2, `integral_F` and `cover_ineq`). Lines 8, 12 and 13 are
over-claim controls (statements stronger than what is proved: derivative 0 at every point, tail 1/(Nη), good mass 3/4);
line 11 passes the cover hypothesis, so only `0 < c` fails there.

## Rung R5a: points well approximable by φ(m)/m have no derivative

```lean
theorem Erdos50.Approx.no_deriv_of_approx (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {x C : ℝ}
    (happrox : ∃ᶠ m : ℕ in atTop, |x - (φ m : ℝ) / m| ≤ C / (m * Real.log m)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Icc 0 1) x

theorem Erdos50.Approx.ae_not_approx (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∀ C : ℝ, ∀ᶠ m : ℕ in atTop,
      C / (m * Real.log m) < |x - (φ m : ℝ) / m|
```

plus `erdos_50_approx` (FC's `erdos_50` shape on the approximable points) and `spike_uniform` (R1's spike, uniform in
m: `f(t_m) − f(t_m(1 − ε)) ≥ 1/(4 C_M m log ε⁻¹)` whenever `m + 2 ≤ ε⁻²`). File `Erdos50FC/Approx.lean`; standard axioms.

So FC's open `erdos_50` (indeed: no finite derivative of any value) holds at every x that is approximable at rate
C/(m log m) by E = {φ(m)/m}. It covers R1 on E ∖ {1} (x = 1 is not approximable at this rate, so Erdős 1946's case
stays R1's); its set of x is a dense G_δ (every tail of E is dense; prose argument, not in Lean), so it gives R3's
comeagre set an explicit Diophantine description. The metric corollary is the other
side: since a monotone f is differentiable a.e., Lebesgue-almost every x is NOT so approximable, for any C. The naive
Khintchine count predicts the opposite (∑ 1/(m log m) = ∞), so the points φ(m)/m must cluster. Like R1, these hold for
every f with `IsDistributionOfPhiRatio f`; the metric statement does not mention f, so it holds outright once
Schoenberg's f exists (FC `erdos_50_schoenberg`).

**What it does not say.** The open problem now lives on the x that are NOT approximable at rate C/(m log m) for any C:
a meagre set (prose argument above, not in Lean) of full measure (`ae_not_approx`, in Lean, non-vacuous once
Schoenberg's f exists, which is not proved here). Nothing here decides whether some such x has 0 < f'(x) < ∞. Plan and numerical probe:.

| who | what | status |
|---|---|---|
| Erdős 1974 remark; erdosproblemaday report (2026-07-27) | dense set / dense continuum of non-existence | paper remark; AI web report |
| this package R1, R3 | x ∈ E; a comeagre set | Lean |
| literature search 2026-11-27 (erdosproblems, conjectures.io, arXiv, GitHub) | an explicit Diophantine class, or the metric statement | none found (a miss is not proof of absence) |
| **R5a (this package)** | every x approximable at rate C/(m log m); a.e. x is not | Lean |

R5a checks: `AxiomAudit.lean` now 115 names (106 + 9 R5a) plus 2 plants; `bash controls/plant_erdos50_r5a.sh` must print
`RED AS PLANTED` (errors at exactly lines 6–12 of `controls/Erdos50R5aPlant.lean`: rate C/m instead of C/(m log m),
without `hf`, one m instead of infinitely many, ∀ m instead of eventually, all x instead of x ∈ [0,1], FC's full
`erdos_50` claimed, the uniform spike without the factor 4; the five true restatements after them accepted). Line 10
(all real x) is in fact a true statement, so it pins the exact form of `ae_not_approx` rather than showing that the
hypothesis x ∈ [0,1] is needed. The
fidelity control now also compares the statement of `erdos_50_singular` with FC (9 items).

## Incumbents (R1)

| who | what | status |
|---|---|---|
| Erdős 1939; 1946 Thm 3 | f purely singular; 1 − f(1−ε) ~ e^{−γ}/log(1/ε) | paper |
| Toulmonde 2006 (Acta Arith. 121) | f(t) − f(t−εt) ~ K(t)(1 − f(1−ε)) at every t ∈ E | paper, stronger than R1 |
| erdosproblemaday.com/report/50 (2026-07-27) | dense continuum with upper right Dini = +∞ | AI web report, unrefereed |
| formal-conjectures `ea8e3e19` | `erdos_50_schoenberg`, `erdos_50_singular` (solved), `erdos_50` (open) | all `sorry` |
| GitHub code search 2026-11-26 | a Lean proof of any of the three, or of R1 | none found (a miss is not proof of absence) |
| this package | R1 | proved, standard axioms |

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` (FC's full open `erdos_50`, left as `sorry`) |
| planted wrong statements | `bash controls/plant_erdos50_fc.sh` | `RED AS PLANTED` (errors at exactly lines 7 9 12 15 18 20 23 24; true restatements, incl. t = 1 and t = 1/2, accepted) |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/erdos50_fc_fidelity.py FC --self-test` | `PASS` (9 items EQUAL) and the self-test's caught set = planted set |

Note on fidelity: FC's density file elaborates `partialDensity`/`HasDensity` under `open Filter` + `open scoped
Topology`; here they elaborate under `open Filter Set MeasureTheory Topology` + `open scoped Nat Topology` (a superset;
every identifier in the two bodies resolves to the same constant).

lean-batch PASS at `87099514` (R1+R3 after review fixes, `verdicts/VERDICT_lean-batch_87099514.txt`; earlier `6a456b01`: 15 checks, 4 plants red, 22 self-plants caught; 28 audited names; replay of 4 modules + kernel plant). Earlier: lean-batch PASS at `842ca40b` (`verdicts/VERDICT_lean-batch_842ca40b.txt`: 15 checks, 4 plants red, 22 self-plants caught; 15 audited names; leanchecker replay of 3 modules + kernel plant).

lean-batch PASS at `7e32d840` (R1+R3+R4a after the fresh review, `verdicts/VERDICT_lean-batch_7e32d840.txt`: 15 checks,
4 plants red, 22 self-plants caught; 67 audited names; replay of 5 modules + kernel plant; review `verdicts/REVIEW_R4a.md`).
