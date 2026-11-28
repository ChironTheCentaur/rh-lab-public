# powerful_fc: Erdős–Szekeres, `Q(x) = (ζ(3/2)/ζ(3)) x^{1/2} + O(x^{1/3})`, in formal-conjectures' wording

Status: built on Lean v4.35.0 / Mathlib 56a00585 (lean_classics' pins). lean-batch **PASS** at `cfbb7284`
(`verdicts/VERDICT_lean-batch_cfbb7284.txt`: build, 17 audited names on the standard axioms, planted sorry/axiom and
kernel plant red, replay 5 of 5 + kernel plant); fidelity (7 of 7 items equal, 7 of 7 self-plants caught) and plant-control
outputs at the same commit in `verdicts/`. The next commit adds only these verdict files and README text.
**Erdős–Szekeres and Bateman–Grosswald are unconditional**: no RH, no GRH, no grh-lean (the rung R3 result `error_term_improvement_of_RH` below is **RESTS_ON_GRH**). Uses Mathlib and `LeanClassics.SquarefreeLSeries.LSeries_moebius_sq`
(`∑ μ(n)² n^{-s} = ζ(s)/ζ(2s)`, `Re s > 1`).

```lean
open Filter Asymptotics Real

theorem PowerfulNumbersDensity.asymptotic_erdos_szekeres :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 3)
```

`Q`, `A`, `B`, the statement, the `open` line, and `Nat.Full` / `Nat.Powerful` are token for token those of
google-deepmind/formal-conjectures at `ea8e3e19` (`FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`,
`FormalConjecturesForMathlib/Data/Nat/Full.lean`; category research solved, proof `sorry`). formal-conjectures is on
another toolchain and cannot be imported, so the statement is checked by text (`controls/powerful_fc_fidelity.py`).

## Proof (about 400 lines)

1. `Decomp`: every powerful `n ≥ 1` is `a² b³` with `b` squarefree (from Mathlib's `n = m² s`: each prime of `s`
   divides `m`, else `p² ∣ s`), and the pair is unique (`s` is read off the parities of `n`'s exponents).
2. `Count`: `#{n ∈ [1, N] powerful} = ∑_{b ≤ K, b squarefree} ⌊√(N / b³)⌋` for any `K` with `b³ ≤ N ⇒ b ≤ K`.
3. `Analytic`: `⌊√(⌊x⌋/b³)⌋ ≤ √x / b^{3/2} ≤ ⌊√(⌊x⌋/b³)⌋ + 1`, and `∑_{b > K} b^{-3/2} ≤ 2/√K` by telescoping
   `(m+1)^{-3/2} ≤ 2(m^{-1/2} − (m+1)^{-1/2})`.
4. `Main`: `A = ∑ μ²(b) b^{-3/2}` (`LSeries_moebius_sq` at `s = 3/2`, and `ζ(3)` real). With `K = ⌊x^{1/3}⌋`:
   `|Q(x) − A √x| ≤ (K + 1) + √x · 2/√K ≤ 2x^{1/3} + 3x^{1/3}` for `x ≥ 1` (`abs_Q_sub_le`), so the `IsBigO` holds with
   constant 5 from `x ≥ 1`.

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements | `bash controls/plant_powerful_fc.sh` | `RED AS PLANTED` (line 8: exponent 1/4; line 12: `B` for `A`; line 23: 2 for 3 in BG0; line 30: BG0 without ψ; line 47: BG1 sign flip on the a-sum; line 57: BG1 at `z = w = y^{1/4}`; line 63: Möbius over `d⁴`; lines 87/98/104: BG2 `λ^{1/2}`, `√(λΔ)`, `π` for `π²`; the true restatements compile) |
| BG2 numeric spot check | `python3 -I controls/bg2_spot.py` (needs mpmath) | `PASS`, all 5 plants `CAUGHT` |
| BG1 numeric spot check | `python3 -I controls/bg1_spot.py` (needs mpmath) | `PASS`, exact-identity residual ≤ 1e-20 on 48 `(y, z, w)` cases, Möbius identity on 9 `N`, all 5 plants `CAUGHT` |
| BG0 numeric spot check | `python3 -I controls/zeta_partial_spot.py` (needs mpmath) | `PASS`, true ratio ≤ 1, all 6 plants `CAUGHT` |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/powerful_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 7 planted edits |

## Incumbents

Searched 2026-11-26 (full table: project file `powerful-numbers-2026-11-26/OPEN_CHECK.md`).

| who | object | status |
|---|---|---|
| Erdős–Szekeres 1935 | the theorem, on paper | proved |
| formal-conjectures `ea8e3e19` | the statement | `sorry`, no `formal_proof` link; PRs #3715/#4422 only add statements |
| senamakel/conjectures-lean `7f9be7f` | scoping note for the error-term statement | "Scoped, not started"; nothing on Erdős–Szekeres |
| LeanPool/lean-pool `4d9a1461` | `powerful_eq_square_mul_cube`, `powerful_bases_injective`, summability | decomposition lemmas, no counting asymptotic |
| atlas-lean, openai/math, plby/lean-proofs, teal-sea/zeta-lab, PNT+, Mathlib | powerful-number definitions and lemmas | no counting asymptotic |
| GitHub code search (default branches) | a Lean proof | none found (a miss is not proof of absence) |
| this package | Lean proof of FC's exact statement | standard axioms only |

The mathematics is classical; the formal proof is ours.

## Rung BG0: `ζ(2/3)` identification (`PowerfulFC/ZetaPartial.lean`)

lean-batch **PASS** at `b43f6696` (`verdicts/VERDICT_lean-batch_b43f6696.txt`: build, 28 audited names on the standard
axioms, planted sorry/axiom and kernel plant red, replay 7 of 7). Lean plants: `controls/PowerfulFCPlant.lean` lines 23
(coefficient 2 for 3) and 30 (ψ term dropped) fail, the true restatement compiles (`verdicts/plants_b43f6696.txt`).
Numeric spot check (mpmath, 40 digits, not a proof): `verdicts/zeta_partial_spot_b43f6696.txt`, true ratio 0.125 of the
bound, all six planted wrong constants caught. **Unconditional.**

For `Re s > 0`, `s ≠ 1`, real `z ≥ 1` (`norm_sum_sub_le`; real form `abs_sum_sub_le` with bound `(2σ/3) z^{−σ−1}`):

```
‖∑_{1≤n≤z} n^{−s} − (ζ(s) + z^{1−s}/(1−s) − ({z} − 1/2) z^{−s})‖ ≤ (7‖s‖/12 + ‖s(s+1)‖/(12(Re s+1))) z^{−Re s−1}
```

with Mathlib's `riemannZeta` (analytic continuation). Corollaries: `sum_two_thirds`
(`∑_{a≤z} a^{−2/3} = 3z^{1/3} + ζ(2/3) − ψ(z) z^{−2/3} + O(z^{−5/3})`, constant 4/9), `sum_three_halves`
(`∑_{b≤z} b^{−3/2} = ζ(3/2) − 2z^{−1/2} − ψ(z) z^{−3/2} + O(z^{−5/2})`, constant 1), `riemannZeta_ofReal_im` (ζ real on
the reals), `zeta_two_thirds_bounds` (`−19/6 ≤ ζ(2/3) ≤ −11/6`, so FC's `B < 0`).
Inputs: `LeanClassics.DHEMZetaComplex.em_cpow_partial`, `em_zeta_strip` and `DHEMZetaTail.em_tail2_step` (no PNT+ port was
needed). The `ψ(z) z^{−s}` term is the point: a first-order `O(z^{−σ})` leaves an `O(y^{1/5})` error per hyperbola count.

| who | object | order of the remainder |
|---|---|---|
| PNT+ `Zeta0EqZeta` (in lean_classics via zeta23) | `ζ = ∑_{n≤N} n^{−s} − N^{1−s}/(1−s) − N^{−s}/2 + s∫_N^∞…`, integer `N` | integral left as is; `ZetaBnd_aux1b` bounds it by `N^{−σ}/σ` |
| lean_classics `em_zeta_strip3` | same at integer `N`, order 3 | `O(N^{−σ−2})`, integer `N` only |
| this rung | real `z`, explicit `ψ(z)` term | `O(z^{−σ−1})`, explicit constant |

FC target status re-checked 2026-11-26: `asymptotic_bateman_grosswald` still `sorry` at formal-conjectures main, and listed in
FC's `Subsets/FC100SolvedSet2.lean` ("solved research problems ... and no existing formal proof"). GitHub code search for the
name: FC, senamakel's scoping note, a WikiLean catalog line only.

## Next rungs

`asymptotic_bateman_grosswald` (`O(x^{1/6})` with the `B x^{1/3}` term) and `error_term_improvement`: see in the project folder `powerful-numbers-2026-11-26/` (BG1 next: there).

## Rung BG1: hyperbola count and Möbius over sixth powers (`PowerfulFC/Hyperbola.lean`)

lean-batch **PASS** at `2af56979` (`verdicts/VERDICT_lean-batch_2af56979.txt`: build, 49 audited names on the standard
axioms, planted sorry/axiom and kernel plant red, replay 8 of 8). Lean plants: `controls/PowerfulFCPlant.lean` lines 47, 57,
63 fail and the true restatements compile (`verdicts/plants_2af56979.txt`; dropping the line-63 plant turns the control
`CONTROL BROKEN`, checked once by hand). Numeric spot check (mpmath, not a proof): `verdicts/bg1_spot_2af56979.txt`.
**Unconditional.**

`S N = #{(a, b) ≥ 1 : a² b³ ≤ N}`, `ψ(t) = {t} − 1/2`.

* `S_hyperbola_nat`: real `z, w ≥ 1`, `y = z³ w²`:
  `S⌊y⌋ + ⌊z⌋⌊w⌋ = ∑_{b ≤ z} ⌊√(y/b³)⌋ + ∑_{a ≤ w} ⌊(y/a²)^{1/3}⌋`.
* `S_eq_main_sub_psi` (exact): `S⌊y⌋ − (ζ(3/2)√y + ζ(2/3)y^{1/3} − ∑_{b≤z} ψ(√(y/b³)) − ∑_{a≤w} ψ((y/a²)^{1/3}))`
  `= 1/4 − ψ(z)ψ(w) + √y R₁ + y^{1/3} R₂`, with `R₁`, `R₂` the BG0 remainders of `∑ b^{−3/2}`, `∑ a^{−2/3}`. The `zw`,
  `ψ(z)w`, `ψ(w)z`, `z/2`, `w/2` terms cancel exactly (one `linear_combination`).
* `abs_S_sub_main_le`: the same difference is at most `1/2 + w/z + (4/9) z/w` in absolute value;
  `abs_S_sub_main_le_two`: at `z = w = y^{1/5}`, `y ≥ 1`, at most `2`.
* `card_powerful_eq_sum_moebius`: `#{n ∈ [1, N] powerful} = ∑_{d ≤ N} μ(d) S(N / d⁶)` (from `card_powerful_eq_sum`,
  `μ²(b) = ∑_{d² ∣ b} μ(d)` = `LeanClassics.SquarefreeCount.sum_moebius_sq_dvd`, and `b = d² c`);
  `Q_eq_sum_moebius_S`: FC's `Q x = ∑_{d ≤ x} μ(d) S⌊x / d⁶⌋` for real `x ≥ 0`.

Incumbents re-checked 2026-11-26 23:50Z: FC `ea8e3e1` still `sorry` on `asymptotic_bateman_grosswald`; FC PRs matching
"powerful" add statements only (#3715, #8328); senamakel/conjectures-lean `7f9be7f` scoping note only; Deicyde/WikiLean
`f13712b` lists the FC name in a catalog (no proof); GitHub code search finds no Lean proof.

## Rung BG2: the ψ-sum second-derivative bound (`PowerfulFC/PsiSum.lean`)

lean-batch **PASS** at `bc7a9f65` (on main ea4e2713; `verdicts/VERDICT_lean-batch_bc7a9f65.txt`: build, 75 audited names on
the standard axioms, planted sorry/axiom and kernel plant red, replay 9 of 9). Lean plants (`verdicts/plants_bc7a9f65.txt`): `controls/PowerfulFCPlant.lean` lines 87 (`λ^{1/2}`
for `λ^{1/3}`), 98 (`√(λΔ)` for `√(λ/Δ)`), 104 (`π` for `π²` in the `B₂` series) fail; `true_restated_bg2` compiles (restoring `π²` on line 104 turns the control `CONTROL BROKEN`, checked once by hand).
Numeric spot check (mpmath, not a proof): `python3 -I controls/bg2_spot.py` (`verdicts/bg2_spot_bc7a9f65.txt`: B₂ series,
sandwich on 2000 cases, the bound on 92 dyadic blocks of Ψ₁/Ψ₂ with max ratio 0.034, BG3 exponents in exact rationals,
5 plants caught). **Unconditional.**

* `abs_sum_psi_le`: if `f' = f′`, `f'' = f′′` on `[m, m + N − 1]` and `λ ≤ f'' ≤ αλ` there (`λ > 0`), then
  `|∑_{n<N} ψ(f(m + n))| ≤ (1/2 + 4α) N λ^{1/3} + 7/√λ`.
* `abs_sum_psi_le_delta`: the same with a free cut-off `0 < Δ ≤ 1/2`: `≤ NΔ/2 + 4αN√(λ/Δ) + 7/√λ`.
* `abs_sum_psi_le_W`: for any real sequence, `|∑_{n<N} ψ(uₙ)| ≤ NΔ/2 + W/(2π²Δ)`,
  `W = ∑_h h⁻² min(2, 2πhΔ) ‖∑_{n<N} e(h uₙ)‖` (`0 < Δ ≤ 1`).

Route: no truncated Fourier series of `ψ`. `P(x) = {x}² − {x} + 1/6` has `π² P(x) = ∑_{h≥1} cos(2πhx)/h²` (Mathlib
`hasSum_one_div_nat_pow_mul_cos`, `k = 1`), and `(P(x+Δ) − P(x))/(2Δ) − Δ/2 ≤ ψ(x) ≤ (P(x) − P(x−Δ))/(2Δ) + Δ/2` is exact
algebra on `{x}`. Each frequency is bounded by `LeanClassics.VanDerCorput.van_der_corput_second` applied to `h f`, the
`h`-series is split at `H = ⌊1/Δ⌋` (telescoping `∑ h^{-1/2} ≤ 2√H`, `∑_{h>H} h^{-3/2} ≤ 2/√H`), and `Δ = λ^{1/3}`.

## Rung BG3: dyadic bounds for the two ψ-sums (`PowerfulFC/Dyadic.lean`)

**Unconditional.** For `y ≥ 1`, with BG1's exact sums (`Z = ⌊y^{1/5}⌋`):

* `abs_Psi1_le`: `∃ C, |∑_{b ∈ [1, Z]} ψ(√(y/b³))| ≤ C y^{1/7}`.
* `abs_Psi2_le`: `∃ C, |∑_{a ∈ [1, Z]} ψ((y/a²)^{1/3})| ≤ C y^{2/15}`.

Route: both summands are `ψ(A t^{-γ})` (`A = √y, γ = 3/2`; `A = y^{1/3}, γ = 2/3`). `block_bound`: on `[M, M+N)` with
`N ≤ M`, BG2's `abs_sum_psi_le` with `λ = f''(2M)`, `α = 2^{γ+2}` gives `≤ C₁ A^{1/3} M^{(1-γ)/3} + C₂ A^{-1/2} M^{(γ+2)/2}`.
`sum_Ico_bound`: `[L, Z]` splits into the `⌊log₂(Z/L)⌋ + 1` blocks `[L2^k, min(L2^{k+1}, Z+1))` (`sum_blocks`,
`log_facts`), summed by `geom_neg` / `geom_pos`. Ψ₁: exponents `-1/6` and `7/4`, blocks from `L = ⌊y^{1/7}⌋ + 1`
(first `⌊y^{1/7}⌋` terms trivially `≤ 1/2` each), giving `y^{1/6} L^{-1/6} ≤ y^{1/7}` and `y^{-1/4} Z^{7/4} ≤ y^{1/10}`.
Ψ₂: exponents `1/9` and `4/3`, `L = 1`, giving `y^{1/9} Z^{1/9} ≤ y^{2/15}` and `y^{-1/6} Z^{4/3} ≤ y^{1/10}`.

lean-batch **PASS** at `4ee05189` (merge of main f2c9f38a; `verdicts/VERDICT_lean-batch_4ee05189.txt`, inheriting 6556e749).
Checks: `controls/PowerfulFCPlant.lean` lines 119 (Ψ₁ with `y^{1/8}`), 126 (Ψ₂ with `y^{1/8}`), 134 (block lemma with
`M^{(1-γ)/2}`) fail; `true_restated_bg3` compiles. Numeric sanity (not a proof): `python3 -I controls/bg3_spot.py`
(max `|Ψ₁|/y^{1/7}` and `|Ψ₂|/y^{2/15}` on `y = 10^{k/4}`, `k ≤ 60`; planted biased sum separated).

## Rung BG4: Bateman–Grosswald in FC's exact wording (`PowerfulFC/BatemanGrosswald.lean`)

**Unconditional.** formal-conjectures' `asymptotic_bateman_grosswald` (`ea8e3e19`, statement token for token, checked by
`controls/powerful_fc_fidelity.py`, items `bateman_grosswald` and `bg_open_namespaces`):

```lean
open Filter Asymptotics Real

theorem PowerfulNumbersDensity.asymptotic_bateman_grosswald :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 6)
```

Route: `abs_E_le` (BG1 + BG3: `|S⌊y⌋ − ζ(3/2)√y − ζ(2/3)y^{1/3}| ≤ C y^{1/7}`, `y ≥ 1`); `Q x = ∑_{d ≤ D} μ(d) S⌊x/d⁶⌋`
with `D = ⌊x^{1/6}⌋` (terms past `D` vanish); error sum `≤ C x^{1/7} ∑_{d ≤ D} d^{-6/7} ≤ 7C x^{1/7} D^{1/7} ≤ 7C x^{1/6}`
(`sum_rpow_le`, Bernoulli telescoping); `1/ζ(k) = ∑ μ(n) n^{-k}` (`inv_zeta_eq`, `k = 2, 3`, from
`LeanClassics.SquarefreeLSeries.LSeries_moebius`) with tails `≤ 1/D`, `≤ 1/(2D²)` (`tail_two`, `tail_three`). Bound:
`|Q − A x^{1/2} − B x^{1/3}| ≤ (7C + 2|ζ(3/2)| + 2|ζ(2/3)|) x^{1/6}` for `x ≥ 1` (`abs_Q_sub_le`).

lean-batch **PASS** at `3e40bea6` (on main d609404c), re-run **PASS** at `34424845` after merging main e15d9e9d (`verdicts/VERDICT_lean-batch_34424845.txt`; 18 new audited names on
the standard axioms). Fidelity 9 of 9 equal, 9 of 9 self-plants caught (`verdicts/fidelity_3e40bea6.txt`). Plants: lines
148 (error `x^{1/7}`) and 153 (`A`, `B` swapped) fail, `true_restated_bg4` compiles (`verdicts/plants_3e40bea6.txt`).
Numeric sanity (not a proof): `python3 -I controls/bg4_spot.py` (exact `Q(x)` to `7·10^14`, max `|err|/x^{1/6}` = 0.38;
`B` dropped, `A`/`B` swapped, `B`×1.02 caught; the exponent is BLIND to sampling and covered by the Lean plant).
Incumbent re-check 2026-11-27 00:40Z: FC `ea8e3e19` still `sorry`; GitHub code search finds no Lean proof (FC file,
FC100SolvedSet2, senamakel scoping doc, WikiLean catalog only); no FC PR proves it (#3715 adds the statement).

## Error-term improvement, rung R1: the large-`d` part (`PowerfulFC/LargeD.lean`)

Toward FC's `error_term_improvement` (`∃ δ > 0`, error `O(x^{1/6−δ})`), which this package will prove only as
`RiemannHypothesis → <FC statement>` (label **RESTS_ON_GRH**, never "unconditional"). Plan and rung prices:
project file `powerful-numbers-2026-11-26/PLAN_ETI.md`.

lean-batch **PASS** at `81155fb9`, re-run **PASS** at `83b1229e` after merging main 82b1847b (`verdicts/VERDICT_lean-batch_83b1229e.txt`); first run `verdicts/VERDICT_lean-batch_81155fb9.txt`: 15 checks, 4 planted controls red,
22 self-plants caught; 18 new names on the standard axioms). **R1 itself is unconditional**: the Mertens bound is a
hypothesis.

* `sum_split` (`E ≤ N`, in ℤ): `∑_{d ≤ N} μ(d) S(N/d⁶) = ∑_{d ≤ E} μ(d) S(N/d⁶) + ∑_{(a,b) ∈ [1,N]²} ∑_{E < d ≤ r} μ(d)`,
  `r = r N (a²b³)` = largest `d ≤ N` with `d⁶ a²b³ ≤ N` (`Nat.findGreatest`).
* `sum_wt_rpow_le` (`0 ≤ θ < 1/2`): `∑_{(a,b) ∈ [1,N]², a²b³ ≤ K} (a²b³)^{−θ} ≤ 3 K^{1/2−θ} / (1 − 2θ)`.
* `abs_sum_sub_small_le`: if `|M(n)| ≤ C n^a` for all `n` (`M = SquarefreeRH.mert`, `0 ≤ a < 3`), then
  `|∑_{d ≤ N} μ(d) S(N/d⁶) − ∑_{d ≤ E} μ(d) S(N/d⁶)| ≤ 6C/(1 − a/3) · N^{1/2} (E + 1)^{a−3}`.

Checks: Lean plants lines 166 (`(E+1)^{a−4}`) and 173 (split without the large-`d` pairs) red, true restatements compile
(`verdicts/plants_81155fb9.txt`); exact-integer spot check `python3 -I controls/eti_r1_spot.py`
(`verdicts/eti_r1_spot_81155fb9.txt`): identity on 24 `(N, E)` cases and `Q` from the definition on 4 `N`, loose-cut
control passes, 3 plants (small part to `E−1`, `−M(E)` dropped, fifth root for `r`) caught.

## Error-term improvement, rung R2: Möbius tails under a Mertens bound (`PowerfulFC/MoebiusTail.lean`)

lean-batch **PASS** at `2bc31cf2` (`verdicts/VERDICT_lean-batch_2bc31cf2.txt`: 15 checks, 4 planted controls red, 22 self-plants caught; 10 new names on the standard axioms). **R2 itself is unconditional**: the Mertens bound is a hypothesis.

* `abel` (Abel summation, any `g`): `∑_{D<n≤D+m} μ(n) g(n) = ∑_{D<n≤D+m} M(n)(g(n) − g(n+1)) + M(D+m) g(D+m+1) − M(D) g(D+1)`.
* `abs_tail_le` (`k ≥ 2`, `a ≤ k − 1`, `|M(n)| ≤ C n^a` for all `n`, `D ≥ 1`):
  `|∑' μ(n)/n^k − ∑_{n ≤ D} μ(n)/n^k| ≤ C (k/(k−a) + 2) D^{a−k}` (BG4's `f k`; the bound holds for every partial sum
  of the tail, hence for the tsum).
* `abs_inv_zeta_sub_le`: the same with `1/ζ(k).re` (`BG4.inv_zeta_eq`); `abs_tail_two_le` (`a ≤ 1`) and
  `abs_tail_three_le` (`a ≤ 2`) are the cases R3 uses (`T₂`, `T₃`). Under RH, `a = 1/2 + ε`.

Checks: Lean plants at lines 196 (`D^{a−k−1}`) and 204 of `controls/PowerfulFCPlant.lean` (`ζ(2)` for the `k = 3` tail) red, true restatements compile;
exact-rational spot check `python3 -I controls/eti_r2_spot.py` with the true `M` (`C = max |M(n)|/n^a`, `a ∈ {0, 1}`):
Abel identity and the partial-sum bound on 32 `(k, a, D)` cells for every `m ≤ 3000 − D`; plants (exponent `a−k−1`,
Abel without `−M(D)g(D+1)`) caught.

## Error-term improvement, rung R3: FC `error_term_improvement` under RH (`PowerfulFC/ErrorTerm.lean`)

**RESTS_ON_GRH.** Proved as `RiemannHypothesis → <FC statement>`; in this lab `RiemannHypothesis` is supplied only by
grh-lean (Alpöge), so this is **never "unconditional"**. lean-batch **PASS** at `87e7ab0a` (`verdicts/VERDICT_lean-batch_87e7ab0a.txt`: 15 checks, 4 planted controls red, 22 self-plants caught; 137 names on the standard axioms). Fidelity 11 of 11 equal, self-test 11 of 11 (`verdicts/fidelity_87e7ab0a.txt`); plants `verdicts/plants_87e7ab0a.txt`.

```lean
open Filter Asymptotics Real

theorem PowerfulNumbersDensity.error_term_improvement_of_RH (hRH : RiemannHypothesis) :
    ∃ δ > (0 : ℝ),
      (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
        fun x => x ^ ((1 : ℝ) / 6 - δ)
```

Everything after `(hRH : RiemannHypothesis) :` is FC `ea8e3e19`'s `error_term_improvement` token for token (fidelity
item `error_term_improvement` in `controls/powerful_fc_fidelity.py`, with a self-plant `− δ` → `+ δ`). δ = 1/294.

* `abs_Q_sub_le_of_mert` (unconditional; `|M(n)| ≤ C n^a` for all `n`, `0 ≤ a ≤ 9/14`): `∃ K, ∀ x ≥ 1,
  |Q(x) − A x^{1/2} − B x^{1/3}| ≤ K x^{8/49}`. With `s = x^{1/7}`, `E = ⌊s⌋₊`, `N = ⌊x⌋₊`: R1 cuts the Möbius sum to
  `d ≤ E` (`≪ x^{1/2+(a−3)/7}`); BG4's `|E(y)| ≤ C' y^{1/7}` summed over `d ≤ E` gives `7C' x^{1/7} s^{1/7} = 7C' x^{8/49}`;
  R2's tails with `E ≥ s/2` give `≪ x^{1/2+(a−3)/7}` and `≪ x^{1/3+(a−2)/7}`; `a ≤ 9/14` puts both exponents `≤ 8/49`.
* Under RH, `SquarefreeRH.exists_mert_le` at `ε = 1/10` gives `a = 3/5` (exponents `11/70`, `2/15`, both `< 8/49`).

Exponent bookkeeping (exact rationals, `fractions.Fraction`): `1/6 − 1/294 = 8/49 = 1/7 + 1/49`;
`1/2 + (3/5 − 3)/7 = 11/70`; `1/3 + (3/5 − 2)/7 = 2/15`; `1/2 + (9/14 − 3)/7 = 8/49`.

Comparison (the exponent `θ` in `O(x^{θ})`; smaller is better):

| source | θ | hypothesis | in Lean |
|---|---|---|---|
| Bateman–Grosswald 1958 (FC `asymptotic_bateman_grosswald`) | 1/6 ≈ 0.1667 | none | yes (this package, BG4) |
| this work | 8/49 ≈ 0.1633 | RH | yes |
| Liu, cited in FC's docstring as [SA26, §1] | 121/860 + ε ≈ 0.1407 | RH | no (to our knowledge) |

So ours is weaker than the best published RH exponent; it is a Lean proof of FC's `∃ δ > 0` question, not a sharper
exponent. Other published RH exponents between these are BLIND here (not looked up).

Checks: Lean plants at lines 224 (`δ := 1/6`, exponent 0) and 231 (the assembly with `x^{1/7}` for `x^{8/49}`) of
`controls/PowerfulFCPlant.lean` red, true restatements compile; new names `ETI.rpow_le_849`, `ETI.floor_rpow_le`,
`ETI.abs_Q_sub_le_of_mert`, `error_term_improvement_of_RH` on the standard axioms (`AxiomAudit.lean`).
