# ball_rivoal_fc: formal-conjectures' `infinite_irrational_at_odd` (Rivoal / Ball–Rivoal), by Sprang's route

Status: **PROVED, all 8 rungs** (R7 = R7a + R7b + R7c) (see `PLAN.md`). Lean v4.35.0 / Mathlib `56a00585` (lean_classics' pins). Mathlib only
except `BallRivoalFC/DnGrowth.lean`, which imports `LeanClassics.PNT` (ψ ~ x) from `../lean_classics` (R5).
**Unconditional** (R8, `BallRivoalFC/Assembly.lean`): `RiemannZetaValues.infinite_irrational_at_odd`, FC's statement token for
token, with no hypothesis, on `propext, Classical.choice, Quot.sound` (lean-batch **PASS** `1ec00f3c`, below).
No RH, no GRH. lean-batch **PASS** at `b3fccc28` (`verdicts/VERDICT_lean-batch_b3fccc28.txt`: build, 19 audited names on the
standard axioms, planted sorry/axiom and kernel plant red, replay 1 of 1); fidelity (2/2 self-test) and plant-control
outputs at the same commit in `verdicts/`. Later commits on this branch add only Markdown and verdict files.

| FC name (`FormalConjectures/Wikipedia/RiemannZetaValues.lean`, `ea8e3e19`) | FC category | here |
|---|---|---|
| `RiemannZetaValues.infinite_irrational_at_odd` (Rivoal 2000) | research solved, no `formal_proof` | **`RiemannZetaValues.infinite_irrational_at_odd`**: same name, same statement, no hypothesis (R8); R1's `infinite_irrational_at_odd_of_sprangForms` + `sprangForms` |

```lean
-- BallRivoalFC.SprangForms m : Prop   (proved for every m: BallRivoalFC.sprangForms, R8)
--   ∃ s q a b ρ, (∀ n, 0 < q n) ∧ (∀ n i, q n * a n i ∈ ℤ) ∧ (∀ n β, q n * b n β ∈ ℤ) ∧
--     (∀ β < m + 1, q n * form_β(n) → 0) ∧ (∀ β < m + 1, form_β(n) / ρ n → 2^(β+1) − 1)
--   form_β(n) = ∑_{i odd, 3 ≤ i ≤ s} a n i * ((2^i)^(β+1) − 1) * ζ(i) + b n β
theorem RiemannZetaValues.infinite_irrational_at_odd_of_sprangForms (h : ∀ m, SprangForms m) :
    { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite
```

`ζ(i)` inside `SprangForms` is `zetaR i = ∑' n, 1/(n:ℝ)^i` (Mathlib's indexing), tied to `riemannZeta` by
`riemannZeta_natCast_eq` (`k ≥ 2`). The coefficients `a n i` are shared by all `β`: that is what makes elimination
possible, and it is how Sprang's `a_i^{(D)}` behave (they do not depend on the divisor `d`).

## The proof (`BallRivoalFC/Endgame.lean`, about 250 lines)

Suppose only finitely many `ζ(2k+1)` are irrational, all with `k ≤ M`. Take `SprangForms M` and the weights
`w_β = Q_{β+1}`, the coefficients of `Q(x) = (x − 1) ∏_{k=1}^{M} (x − 2^{2k+1}) ∈ ℤ[x]` (degree `≤ M+1`, `Q(1) = 0`).
Then `∑_β w_β (y^{β+1} − 1) = Q(y)`, so `L_n = ∑_β w_β form_β(n)` has coefficient `a_i Q(2^i)` at `ζ(i)`: zero for
`i ≤ 2M+1`, and every other `ζ(i)` is rational. A common denominator makes `Den · q_n · L_n` an integer tending to 0,
so `L_n = 0` eventually; but `L_n / ρ_n → Q(2) = ∏ (2 − 2^{2k+1}) ≠ 0`. This replaces Sprang's matrix inversion and
sign computation (§3) by one polynomial, and needs only non-vanishing of the limit.

## Rung R2: partial fractions (`BallRivoalFC/PartialFrac.lean`, about 450 lines, no hypotheses)

lean-batch **PASS** at `a4fc207e` on main `d609404c` (`verdicts/VERDICT_lean-batch_a4fc207e.txt`: 58 audited names on
the standard axioms, replay 2 of 2 modules + kernel plant red); plants `verdicts/plants_a4fc207e.txt`, fidelity
`verdicts/fidelity_a4fc207e.txt`.

An expansion of level `a` over poles `{0..n}` is a table `c i k` read as `pfEval n a c t = ∑_{i=1}^{a} ∑_{k=0}^{n}
c i k/(t+k)^i` at good `t` (`t + k ≠ 0`); it is integral (`PFIntegral`) when `d_n^{a−i} c i k ∈ ℤ`, `d_n = lcm(1..n)`.

| name | statement |
|---|---|
| `isPF_mul` | integral expansions of levels `a`, `b` multiply to one of level `a + b` (Sprang's closure in Lemma 1.3) |
| `isPF_scale`, `isPF_add`, `isPF_sum`, `isPF_mono`, `isPF_div` | closure under `γ·` (costs `r` levels if `d_n^r γ ∈ ℤ`), `+`, `∑`, monomials, `/(t+l)` |
| `pfEval_coeff_unique` | the expansion is unique on its box |
| `PFIntegral_of_isPF` | hence *every* expansion of a function with an integral one is integral |
| `zudilin_lemma1` | **Zudilin 2018 Lemma 1 = Sprang Lemma 1.1**: every expansion of `∏_j (t+k_j)^{−s_j}` (`k_j ≤ n`, `s_j ≥ 1`) has `d_n^{s−i} b_{i,k} ∈ ℤ` (distinctness of the `k_j` not needed) |
| `exB_lemma1`, `exB_wrong_exponent` | worked example `1/(t²(t+2))`, `n = 2`: `d_2² b_{1,0} = −1`, but `d_2^{1} b_{1,0} = −1/2 ∉ ℤ` (exponent sharp) |

No derivatives: dividing by `t + l` raises the level by one via `1/((t+k)^{i+1}(t+l)) = (1/δ)(1/(t+k)^{i+1} −
1/((t+k)^i(t+l)))`, `δ = l − k ∣ d_n`. Uniqueness: multiply by `(t+k₀)^{a+1}`, continuity at `−k₀`, downward induction.

## Rung R3: Sprang's `R_n^{(D)}` (`BallRivoalFC/SprangR.lean`, about 650 lines, no hypotheses)

lean-batch **PASS** at `07b91b81` on main `a1a56ef4` (`verdicts/VERDICT_lean-batch_07b91b81.txt`: 102 audited names on the standard axioms, replay 3 of 3 modules + kernel plant red); plants `verdicts/plants_07b91b81.txt`, examples `verdicts/sprangR_examples_07b91b81.txt`, fidelity `verdicts/fidelity_07b91b81.txt`. Sprang Lemmas 1.2 and 1.3; Lemma 1.4 is R4.

`sprangR D n s t = D^{6(D−1)n} (n!)^{s−(3D−1)} ∏_{j=0}^{3Dn} (t − n + j/D) / ∏_{j=0}^{n} (t+j)^{s+1}` (Sprang p. 3).

| name | statement |
|---|---|
| `factorial_dvd_pow_mul_prod` | `n! ∣ Dⁿ ∏_{m<n}(a + mD)`, `D ∈ ℕ`, `a ∈ ℤ` (the form the twisted factors use) |
| `sprang_lemma12` | **Lemma 1.2**: `n!/gcd(Dⁿ,n!) ∣ ∏_{j=k}^{n+k−1}(Dj + i)`, all `k, i ∈ ℤ` (also `D = 0`) |
| `lagrange_div`, `isPF_linprod` | `∏_{m<n}(αt+β_m)/∏_{j=0}^{n}(t+j)` is integral of level 1 when `n! ∣ ∏_m(−αk+β_m)` at each pole `k` |
| `isPF_facA` … `isPF_facT` | Sprang's six level-1 factors (p. 4) |
| `numer_split`, `sprangR_eq_prod` | the numerator split by residues mod `D`; `R` = product of `s` level-1 factors at good `t` |
| `isPF_sprangR`, `sprang_lemma13_integral` | **Lemma 1.3**: level `s` (not `s+1`), so `d_n^{s−i} a_{i,k} ∈ ℤ` for every expansion |
| `sprangR_reflect` | `R(−n−t) = (−1)^{3Dn+1+(n+1)(s+1)} R(t)`, every real `t` (Sprang prints `R(−n−t) = (−1)^{nD} R(−t)`) |
| `sprang_lemma13_symm` | **Lemma 1.3**: `a_{i,k} = (−1)^{3Dn+1+(n+1)(s+1)} (−1)^i a_{i,n−k}`, any `s` |
| `sprang_lemma13_symm_odd` | Sprang's printed `a_{i,k} = (−1)^{i−1}(−1)^{nD} a_{i,n−k}`, for odd `s` (his Lemma 2.1 takes `s` odd) |
| `exR_*`, `exR2_*` | examples `D=1,n=2,s=3` and `D=2,n=1,s=6`: `d_2^{1}a_{2,0} = −65` but `d_2^{0}a_{2,0} = −65/2`; opposite sign false |

Errata found (exact arithmetic, `controls/sprangR_examples.py`, output `verdicts/sprangR_examples_out.txt`):
* the printed symmetry sign fails for even `s` with `(n+1)(s+1)` odd, e.g. `(D,n,s) = (2,2,6)`, `(3,2,10)`;
  harmless, since Sprang uses only odd `s`;
* Lemma 1.4 as printed (all `k, l ≤ n`) is false at `k = 0, l = n` (`t₀ = n + j/D` is past the last zero `n` of `R`);
  every `l ≤ k`, the range Lemma 1.5 uses, passes in all ten tested cases.

## Rung R4: Sprang Lemmas 1.4 (corrected) and 1.5 (`BallRivoalFC/SprangL14.lean`, `SprangL15.lean`, about 590 lines, no hypotheses)

lean-batch **PASS** at `02504365` on main `05e0ea5a`, re-run **PASS** at `46c4eb2f` on main `45f3d159` after #742 landed (`verdicts/VERDICT_lean-batch_46c4eb2f.txt`) (`verdicts/VERDICT_lean-batch_02504365.txt`: 142 audited names on
the standard axioms, replay 5 of 5 modules + kernel plant red); plants `verdicts/plants_02504365.txt`, examples
`verdicts/sprangL15_examples_02504365.txt`, fidelity `verdicts/fidelity_02504365.txt`. Stacked on R3 (#742).

| name | statement |
|---|---|
| `isZ_of_padicNorm_le_one` | a rational with `|q|_p ≤ 1` at every prime is an integer |
| `sprang_lemma14` | **Lemma 1.4, corrected**: `n ≥ 1`, `k ≤ n`, **`l ≤ k`**, `1 ≤ j ≤ D`: `d_n^s ∑_{i=1}^{s} a_{i,k}/(l + j/D)^i ∈ ℤ` for every expansion of `R_n^{(D)}` |
| `exR_lemma14`, `exR_lemma14_printed_false` | on `exR`: `k = l = 2` gives `284`; the printed range at `k = 0, l = n = 2` gives `2036/9 ∉ ℤ` |
| `coefSum_one_eq_zero` | `a_1 = ∑_k a_{1,k} = 0` (from `t R(t) → 0`, `t·∑ a_{i,k}/(t+k)^i → a_1`) |
| `coefSum_even_eq_zero` | `a_i = 0` for even `i` (`s` odd, `nD` even) |
| `isZ_coefSum`, `isZ_sprangA0` | `d_n^{s−i} a_i ∈ ℤ`; `d_n^s a_0^{(D,j)} ∈ ℤ`, `a_0^{(D,j)} = −∑_{i,k} ∑_{l=0}^{k} a_{i,k}/(l+j/D)^i` |
| `sprang_lemma15` | **Lemma 1.5** (`s` odd, `nD` even, `j ≥ 1`): `HasSum (m ↦ R(m + 1 + j/D)) (∑_{i odd, 3≤i≤s} a_i ζ(i, j/D) + a_0^{(D,j)})`, `ζ(i,α) = hurwitzR i α = ∑' m, 1/(m+α)^i` |
| `sprang_lemma15_integral` | the four side facts bundled |
| `exR_lemma15`, `exR_lemma15_wrong_a0` | on `exR` (`D = 1, n = 2, s = 3`): `∑_{m≥1} R(m+1) = −60 ζ(3,1) + 1731/24`; the opposite `a_0` sign is false |

Proof of 1.4: prime by prime in `padicNorm`, `N = |d_n|_p`, `x = l + j/D`. If `|x| ≥ N` every term is `≤ N^{−s}`;
otherwise `x − k` is a good zero of `R` (index `m = D(n+k−l) − j`, in range exactly when `l ≤ k`, `n ≥ 1`), and the
other rows have `|x + k' − k| ≥ |k' − k| ≥ N`. Proof of 1.5: no Lerch/Abel limit; the `i = 1` part, rewritten with
`a_1 = 0`, is a nonnegative telescoping series, each `i ≥ 2` part a Hurwitz tail (`hasSum_nat_add_iff'`).

Errata (`controls/sprangL15_examples.py`, exact + 60 digits, ten `(D,n,s,j)`): Sprang states 1.5 for `nD` even only;
the even-`i` cancellation also needs `s` odd (his Lemma 2.1 assumes it; without it the even `a_i` survive, plant
line 119). Lemma 1.4 needs `n ≥ 1` (at `n = 0`, `D = 3`, `j = 2` the value is `(3/2)^s`). His proof of 1.4 indexes
the other rows as `k ∈ {0..n−1}`; the argument needs `k' ≠ k`.

## Rung R5: `d_n` growth and the Hurwitz sum (`BallRivoalFC/DnGrowth.lean`, `HurwitzSum.lean`, about 190 lines, no hypotheses)

lean-batch **PASS** at `3fcb3658` on main `c862404a` (`verdicts/VERDICT_lean-batch_3fcb3658.txt`: 158 audited names on the
standard axioms, replay 7 of 7 package modules + `LeanClassics.PNT` + kernel plant red); plants `verdicts/plants_3fcb3658.txt`.

| name | statement |
|---|---|
| `log_dn`, `dn_eq_exp_psi` | `log d_n = ψ(n)`, `d_n = e^{ψ(n)}` (`d_n` is Mathlib's `Nat.lcmUpto`, `Chebyshev.psi_eq_log_lcmUpto`) |
| `tendsto_psi_div` | `ψ(n)/n → 1` (from `LeanClassics.PNT.psi_isEquivalent`) |
| `eventually_dn_le_exp` | `ε > 0` ⇒ eventually `d_n ≤ e^{(1+ε)n}` |
| `eventually_dn_le_pow` | `e < C` ⇒ eventually `d_n ≤ C^n` (the form R6 uses; Sprang §3 needs some `C < 4`) |
| `tendsto_dn_root` | `d_n^{1/n} → e` (Sprang's printed statement) |
| `hurwitzR_one` | `ζ(i, 1) = ζ(i)` (`1 ≤ i`) |
| `sum_hurwitzR_Icc` | `2 ≤ i`, `1 ≤ u`: `∑_{j=1}^{u} ζ(i, j/u) = u^i ζ(i)` (reindex by `Nat.divModEquiv u`) |
| `sum_hurwitzR_Ico` | `∑_{j=1}^{u−1} ζ(i, j/u) = (u^i − 1) ζ(i)` |
| `sum_hurwitzR_divisor` | `d ∣ D`, `1 ≤ D`: `∑_{j=1}^{D/d−1} ζ(i, dj/D) = ((D/d)^i − 1) ζ(i)` (Sprang §3 p. 9) |
| `sum_hurwitzR_sprang` | `D = 2^{m+1}`, `d = 2^{m−β}`, `β ≤ m`: weight `((2^i)^{β+1} − 1)`, exactly `Endgame.form`'s |

Why PNT and not Mathlib's Chebyshev bound: Sprang's `g_D(x_0(s), s) ≤ K_D · ((1+x_0)/(2+x_0)^2)^{s+1}` with
`(1+x)/(2+x)^2 < 1/4` but `→ 1/4` as `x_0 → 0`, so `d_n^s r̂_n → 0` needs `d_n ≤ C^n` with `C < 4` strictly.
Mathlib's `Chebyshev.psi_le` is `ψ x ≤ log 4 · x + 2√x log x`, i.e. `C = 4`, which fails by the factor `K_D > 1`.
The added dependency builds in a few minutes (only `LeanClassics.PNT` and its zeta23 `MediumPNT` chain).

## Rung R6: the upper bound (`BallRivoalFC/UpperBound.lean`, about 290 lines, no hypotheses beyond an explicit rate on `s`)

lean-batch **PASS** at `bee63a9e` on main `48222f04` (`verdicts/VERDICT_lean-batch_bee63a9e.txt`: 174 audited names on the standard axioms, replay 8 package modules + `LeanClassics.PNT` + kernel plant red); plants `verdicts/plants_bee63a9e.txt`. Crude bounds only (no Stirling, no saddle point).
`r_n^{(D,j)} = sprangRn D n s j = ∑_{m≥0} R_n^{(D)}(m + 1 + j/D)`, the series of `sprang_lemma15`; `k = s − (3D+1)`.

| name | statement |
|---|---|
| `sprangR_eq_zero_lattice` | `1 ≤ D`, `j ≤ D`, `m + 2 ≤ n` ⇒ `R(m + 1 + j/D) = 0` (numerator index `D(n−m−1) − j`) |
| `factorial_div_piN_le` | `n ≥ 1`: `n!/∏_{j=0}^{n}(n+j) ≤ 3/4ⁿ` (via `∏(n+j) = n·binom(2n,n)·n!` and `4ⁿ ≤ (2n+1) binom(2n,n)`) |
| `sprangR_nonneg`, `sprangR_le` | `t ≥ n ≥ 1`, `s ≥ 3D+1`: `0 ≤ R(t) ≤ D^{6(D−1)n} (3/4ⁿ)^k · 3^{3Dn+1}/t^{3D+1}` |
| `sprangRn_le` | `0 ≤ r_n^{(D,j)} ≤ D^{6(D−1)n} (3/4ⁿ)^k 3^{3Dn+1} · ∑_{m≥0} 1/(m+1)²` |
| `UpperRate D s` | `3^s · D^{6(D−1)} · 27^D < 4^{s−(3D+1)}` (at `D = 1` it first holds at `s = 31`) |
| `tendsto_dn_pow_mul_sprangRn` | `UpperRate D s` ⇒ `d_n^s · r_n^{(D,j)} → 0` (`d_n ≤ 3ⁿ` eventually, R5) |
| `eventually_upperRate`, `eventually_tendsto_dn_pow_mul_sprangRn` | for `D ≥ 1`: for all large `s`, every `j ≤ D` has `d_n^s r_n^{(D,j)} → 0` |

The rate: with `k = s − (3D+1)` the only `s`-dependent factor is `(n!/∏_{j=0}^{n}(t+j))^k ≤ (3/4ⁿ)^k`; against
`d_n^s ≤ 3^{ns}` this leaves `3^{k+1}(K_D (3/4)^k)ⁿ` with `K_D = 3^{3D+1} D^{6(D−1)} 27^D` independent of `s`.
This replaces the upper half of Sprang's Lemma 2.1 (`lim r_n^{1/n} = g_D`, after Zudilin's Lemma 4 for `D = 2`).
Our `s` is far larger than Sprang's (he optimises `g_D`); R8 only needs some odd `s ≥ 3D` per `m`.
Exact-arithmetic control `controls/sprangR6_bound.py` (5060 points: vanishing, the termwise bound, the `3/4ⁿ` lemma;
plants: vanishing at `m + 1 = n`, rate `5ⁿ`, each caught).

## Rung R7a: the unimodal sandwich (`BallRivoalFC/Sandwich.lean`, about 230 lines; unimodality is a hypothesis)

lean-batch **PASS** at `df87be5e` on main `8871b6d2` (`verdicts/VERDICT_lean-batch_df87be5e.txt`: 186 audited names on the standard axioms, replay 9 package modules + `LeanClassics.PNT` + kernel plant red); plants `verdicts/plants_df87be5e.txt`; fresh review (one blocking plant fixed, nits fixed). Replaces de Bruijn's saddle-point analysis in Sprang's Lemma 2.1 (ratio part) by a
sandwich; plan and numerics in.

| name | statement |
|---|---|
| `sum_shift_le_add`, `tsum_shift_le_add` | `g` monotone on `(−∞,p]`, antitone on `[p,∞)`, `g ≤ M`, `α ≤ β ≤ α+1` ⇒ `∑' g(k+α) ≤ ∑' g(k+β) + M` |
| `abs_tsum_shift_sub_le` | also `g ≥ 0` ⇒ `\|∑' g(k+α) − ∑' g(k+β)\| ≤ M` |
| `abs_sprangRn_sub_le` | `R` monotone on `[n,p]`, antitone on `[p,∞)` (`n ≤ p`), `j ≤ D` ⇒ `\|r_n^{(D,j)} − r_n^{(D,D)}\| ≤ R(p)` |
| `sprangRn_pos` | `n ≥ 1`, `s ≥ 3D+1` ⇒ `0 < r_n^{(D,D)}` (term `R(n+1)`) |
| `tendsto_sprangRn_ratio_of_peak` | eventual unimodality with peak `p n` and `R(p n)/r_n^{(D,D)} → 0` ⇒ `r_n^{(D,j)}/r_n^{(D,D)} → 1` |

Unimodality is R7b (below); `R(p n) = o(r_n^{(D,D)})` is R7c (below). Route checks (not certificates):
`controls/r7_unimodal_grid.py`, `controls/r7_poly_signchange.py`, `controls/r7_route_check.py` (+ `.out`).

## Rung R7b: unimodality of `R_n^{(D)}` (`BallRivoalFC/Unimodal.lean`, about 640 lines, no hypotheses)

lean-batch **PASS** at `e88a1313` on main `179cce82` (`verdicts/VERDICT_lean-batch_e88a1313.txt`: 221 audited names on the
standard axioms, replay 10 package modules + `LeanClassics.PNT` + kernel plant red); plants `verdicts/plants_e88a1313.txt`;
fresh review. Discharges R7a's hypothesis `huni`. The plan's
sign-change step (pairing proof of `N/M` monotone, or Descartes) is replaced by a closed form: in `u = y^{1/D} = e^{−2μ}`,
`M/N = [sinh(Dμ)/sinh μ]·[sinh((3Dn+1)μ)/sinh(D(n+1)μ)]`, and `sinh(pμ)/sinh(qμ)` is increasing for `p ≥ q > 0`
(`x coth x` is increasing because `sinh 2x ≥ 2x`). (We could not close PLAN_R7's pairing sketch as written: its
reflected leftover terms carry a factor `(u₁u₂)^{K−e−f}`, which is `< 1` when `e + f < K`.)

| name | statement |
|---|---|
| `sh_mul_le` | `0 < q ≤ p`, `0 < μ₁ ≤ μ₂` ⇒ `sh p μ₁ · sh q μ₂ ≤ sh p μ₂ · sh q μ₁` (`sh a μ = 2 sinh(aμ)`) |
| `sumM_mul_sh`, `sumN_mul_sh` | `Σ_{i≤3Dn} e^{−2iμ}`, `Σ_{j≤n} e^{−2D(n+j)μ}` in closed form (`e^{−3Dnμ}` times a sinh ratio) |
| `sumN_mul_sumM_le` | `M̃/Ñ` increasing in `μ` (`D, n ≥ 1`) |
| `sprangQ_nonneg_of_le` | `Q(y) = Σ_i y^{i/D} − (s+1) Σ_j y^{n+j}`: `{y ∈ (0,1) : Q ≥ 0}` is a down-set |
| `sprangPhi_eq_integral`, `sprangF_eq` | `φ(t) = Σ_i 1/(t−n+i/D) − (s+1)Σ_j 1/(t+j) = ∫_0^1 y^{t−n−1} Q(y) dy` (`t > n`) |
| `sprangPhi_nonpos_mono` | `n < t₁ ≤ t₂`, `φ(t₁) ≤ 0` ⇒ `φ(t₂) ≤ 0` (`y₀^{−(t−n)} φ(t)` antitone, `y₀ = sup{Q ≥ 0}`) |
| `sprangPhi_pos_near`, `sprangPhi_nonpos_far` | `φ > 0` at `t = n + n/(2(s+1)(n+1))`; `φ ≤ 0` at `t = n(3Dn+1+(s+1)(n+1))` (`s ≥ 3D+1`) |
| `hasDerivAt_sprangL`, `sprangR_eq_exp` | `R = C · e^{L}` on `(n,∞)` with `L' = φ` |
| **`sprangR_unimodal`** | `1 ≤ D`, `1 ≤ n`, `3D+1 ≤ s` ⇒ `∃ p > n`: `φ > 0` on `(n,p)`, `φ ≤ 0` on `(p,∞)`, `φ(p) = 0`, `R` monotone on `[n,p]`, antitone on `[p,∞)` |
| `sprangPeak`, `sprangPeak_spec` | a chosen peak with those properties |
| `tendsto_sprangRn_ratio_of_peak_small` | `R(p_n)/r_n^{(D,D)} → 0` (R7c) ⇒ `r_n^{(D,j)}/r_n^{(D,D)} → 1` |

`R(p_n) = o(r_n^{(D,D)})` is R7c (below).

## Rung R7c: the peak is `o(r_n^{(D,D)})` (`BallRivoalFC/PeakWidth.lean`, about 330 lines, no hypotheses)

lean-batch **PASS** at `1c704e2e` on main `fa6f19d8` (`verdicts/VERDICT_lean-batch_1c704e2e.txt`; first cut 0f657b2e also PASS, re-run after the review replaced three plants: 237 audited names on the
standard axioms, replay 11 package modules + `LeanClassics.PNT` + kernel plant red); plants `verdicts/plants_1c704e2e.txt`;
fresh review. Discharges R7b's `hsmall`, so **R7 is closed**.
PLAN_R7 §R7c with one simplification: no upper bound on the peak is needed, only `p ≥ n + c n`, because the `φ'` bound
uses `t − n ≥ c n/2` and `t ≥ n` alone.

| name | statement |
|---|---|
| `peakC`, `sum_inv_ge_log` | `c = 3e^{−(2(s+1)/D+1)}`; `Σ_{i<N} 1/(x+i/D) ≥ D(log(x+N/D) − log x)` (telescoping `log(1+h) ≤ h`) |
| `sprangPhi_pos_lin`, `sprangPeak_ge` | `φ(n + c n) > 0` (`1 ≤ D`, `1 ≤ n`); hence the chosen peak is `≥ n + c n` |
| `sprangDPhi`, `hasDerivAt_sprangPhi` | `φ' = −Σ_i 1/(t−n+i/D)² + (s+1)Σ_j 1/(t+j)²` on `(n,∞)` |
| `peakK`, `abs_sprangDPhi_le` | `t ≥ n + c n/2` ⇒ `\|φ'(t)\| ≤ K/n`, `K = 16D/c² + 2(s+1)` |
| `sprangR_ge_peak` | `M² ≤ n`, `M ≤ c n/2`, `p − M ≤ k ≤ p` ⇒ `e^{−K} R(p) ≤ R(k)` (mean value inequality twice, `φ(p) = 0`) |
| `sprangPeak_mul_le`, `sprangPeak_div_le` | `M = ⌊√n⌋ ≥ 2`, `M ≤ c n/2` ⇒ `M e^{−K} R(p) ≤ r_n^{(D,D)}`, so `R(p)/r_n^{(D,D)} ≤ e^K/M` |
| **`tendsto_sprangPeak_div`** | `1 ≤ D`, `3D+1 ≤ s` ⇒ `R(p_n)/r_n^{(D,D)} → 0` (R7c goal) |
| **`tendsto_sprangRn_ratio`** | `1 ≤ D`, `j ≤ D`, `3D+1 ≤ s` ⇒ `r_n^{(D,j)}/r_n^{(D,D)} → 1` (R7 goal, unconditional) |

R8 assembles `SprangForms m` (below).

## Rung R8: `SprangForms m` for every `m`; FC's theorem unconditional (`BallRivoalFC/Assembly.lean`, about 170 lines)

lean-batch **PASS** at `1ec00f3c` on main `7d824127` (`verdicts/VERDICT_lean-batch_1ec00f3c.txt`; first cut `64f14d44` also PASS, re-run after the review's nits: build, 244 audited names
on the standard axioms, planted sorry/axiom red, replay 12 package modules + `LeanClassics.PNT` + kernel plant red);
plants `verdicts/plants_1ec00f3c.txt`; fidelity `verdicts/fidelity_64f14d44.txt` (4/4 self-test) and expression-level
`verdicts/exprfidelity_1ec00f3c.txt`; fresh review (PASS-WITH-NITS, nits fixed). Sprang §3, Theorem 3.1, with `D = 2^{m+1}`.

| name | statement |
|---|---|
| `exists_odd_good_s` | an odd `s ≥ 3D+1` with `d_n^s r_n^{(D,j)} → 0` for every `j ≤ D` (R6) |
| `sprangCoef`, `sprangCoef_spec` | a chosen integral partial-fraction expansion of `R_n^{(D)}` (R2, `Classical.choose`) |
| `two_pow_mul_mem` | `1 ≤ l < 2^{β+1}`, `β ≤ m` ⇒ `1 ≤ 2^{m−β} l ≤ 2^{m+1}` |
| `sum_sprangRn_eq_form` | `Σ_{1≤l<2^{β+1}} r_n^{(D, 2^{m−β} l)} = form_β(n)` (Lemma 1.5 + Hurwitz sum, R4) |
| **`sprangForms`** | `∀ m, SprangForms m`: `q = d_n^s`, `a = Σ_k c_{i,k}` on `oddIdx s`, `b = Σ_l a_0^{(D,2^{m−β}l)}` (`0` at `n = 0`), `ρ = r_n^{(D,D)}` |
| **`RiemannZetaValues.infinite_irrational_at_odd`** | `{ n : ℕ \| ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite` |


## Checks

* `lake build`; `AxiomAudit.lean` (every declaration, plus planted `sorry` and axiom); `PlantedSorry.lean`.
* `controls/plant_ball_rivoal_fc.sh`: `controls/BallRivoalFCPlant.lean` must fail at exactly lines {8, 12, 15, 18, 22, 28}
  (negated conclusion, dropped hypothesis, a false root claim, the zeta bridge at `k = 1`; R2: exponent `s − i − 1` on
  the worked example and in general) and accept the true restatements (incl. `true5`, the proved negation of line 22).
  Attacked 2026-11-27: with line 22's exponent restored to `s − i` the script reports CONTROL BROKEN.
  R3 adds lines {48, 54, 58, 62, 68, 72, 77}: exponent `s − i − 1` on `exR` and in general, the opposite symmetry sign
  on `exR` and on the twisted `exR2`, Sprang's printed sign without `s` odd, level `s − 1`, and Lemma 1.2 with `n!`
  for `n!/gcd`; true restatements `true6`–`true10`. Attacked 2026-11-27: un-planting line 48 (exponent `s − i`) and
  line 58 (sign) each makes the script report CONTROL BROKEN.
  R4 adds lines {93, 100, 107, 112, 119}: Lemma 1.4 at the printed `k = 0, l = n` on `exR` and with `l ≤ n` in
  general, without `n ≥ 1`, Lemma 1.5 with the `a_0` sign flipped on `exR`, and without `s` odd; true restatements
  `true11`–`true15`. Attacked 2026-11-27: un-planting line 93 (`k = l = 2`) and line 112 (`+ a_0`) each makes the
  script report CONTROL BROKEN.
  R5 adds lines {140, 144, 148, 152}: `d_n ≤ 2^n` eventually (needs `e < 2`), `d_n ≤ e^{(1+0)n}` (needs `0 < 0`),
  the Hurwitz sum with `u^i` for `u^i − 1` at `u = 2, i = 3`, and the sum at `i = 1`; true restatements
  `true16`–`true18` (`true18` proves the negation of line 148 from `ζ(3) > 0`). Attacked 2026-11-27: un-planting
  line 148 (to `2^3 − 1`) and line 140 (to `3^n`) each makes the script report CONTROL BROKEN.
  R6 adds lines {168, 172, 176, 180}: `UpperRate 1 30` (s too small), the limit at `s = 4` (rate hypothesis not
  dischargeable), `n!/∏(n+j) ≤ 3/5ⁿ` at `n = 7` (wrong rate constant; `true21` proves its negation), vanishing at
  `m + 1 = n`; true restatements `true20`–`true23`. Attacked 2026-11-27: un-planting line 168 (to `s = 31`) and line
  176 (to `4^7`) each removes exactly that line from the error set, so the script reports CONTROL BROKEN.
  R7a adds lines {199, 205, 212, 219} (at `D = 2, j = 1`, since `j = 0` duplicates `j = D`): the ratio limit with value 2, the sandwich without the antitone half (false at `n = 1, s = 7, p = 1`: `R(1) = 0` while `r^(2,1) − r^(2,2) ≈ 0.0545`), the
  abstract sandwich with gap `β ≤ α + 2`, and without the `+ M`; true restatements `true24`, `true25`. Attacked
  2026-11-27: un-planting line 199 (to `nhds 1`) and line 219 (adding `+ M`) each makes the script report CONTROL BROKEN.
  R7b adds lines {231, 236, 241, 247, 252, 256}: the sinh ratio with `q > p`, the sign change run backwards, unimodality
  at `s = 0`, `φ = 1` at the chosen peak, the `M/N` comparison reversed, monotone past the peak; true restatements
  `true26`–`true29`. Attacked 2026-11-27: un-planting line 231 (to `sh 2 · sh 1`) and line 247 (to `= 0`) each removes
  exactly that line, so the script reports CONTROL BROKEN.
  R7c adds lines {260, 264, 268, 272, 277, 283}: the ratio limit with value 2, peak-smallness with limit 1, `φ(n+cn) < 0`,
  the peak at `≥ n + 1` (it is ≈ 1.154 at n = 1), the `φ'` bound at `t = n + 10⁻⁵`, the near-peak bound with `e^{+K}`; true restatements
  `true30`–`true33` (fresh review caught three true plants in the first cut; replaced). Attacked 2026-11-27: un-planting line 263 (to `nhds 0`) and line 276 (to `t = n + c n/2`) each removes exactly
  that line (264, 277), so the script reports CONTROL BROKEN.
  R8 adds lines {287, 291, 294}: FC's conclusion as `.Finite` from the unconditional theorem, the shift bound
  `2^{m−β} l ≤ 2^m` (false at `m = β = 1, l = 3`), the ratio count `u` for `u − 1` (false at `β = 0`); true
  restatements `true34`–`true37` (`true34` is FC's statement at top level, `true35` is `SprangForms 3`). Attacked
  2026-11-27: un-planting lines 291 and 294 removes exactly those two, so the script reports CONTROL BROKEN.
* `controls/sprangL15_examples.py [--self-test]`: for six `(D,n,s)` with `s` odd, `nD` even and every `j`: Lemma 1.4
  for all `l ≤ k`, `a_1 = 0`, even `a_i = 0`, both integralities, and the series `∑_{m≥1} R(m+j/D)` (100000 terms,
  60 digits, explicit tail bound) against `∑ a_i ζ(i,j/D) + a_0` (Euler–Maclaurin); and the Lean example values.
  Self-test: a flipped `a_0` sign, the `l`-sum run to `n`, and a corrupted Lean `a_0` are each reported.
* `controls/sprangR_examples.py [--self-test]`: stdlib-`Fraction` partial fractions of `R_n^{(D)}` for ten `(D,n,s)`:
  level, integrality, both symmetry signs, Lemma 1.4's failure set, and that `exR`/`exR2` in the Lean file equal the
  computed tables (keyed on `(i,k)`, key sets first). Self-test: a changed coefficient in each table and a flipped sign
  are each reported.
* `controls/BallRivoalFCExprFidelity.lean` (R8 review): `lake env lean` it; elaborates FC's statement text in FC's
  context (namespace `RiemannZetaValues`, no `open`) and requires our constant's type to be the identical `Expr`
  (catches shadowing, opens, coercions); planted `2 * n + 3` must differ; either failure is a `throwError` (exit 1).
  Attacked 2026-11-27: with the FC text changed to `2 * n + 5` it fails. Against this package's Mathlib `56a00585`
  (Lean v4.35.0); FC `ea8e3e1` itself builds on Lean v4.33.1, so FC's own elaboration is not what is compared.
* `controls/ball_rivoal_fc_fidelity.py FC_CHECKOUT --self-test`: both our theorems (R1 conditional, R8 unconditional) have FC's conclusion at `ea8e3e19` after
  whitespace normalisation, in FC's namespace; the self-test mutates each item and requires it to be caught.

## Incumbents (2026-11-27)

See `PLAN.md` § "Is it still open in Lean?": no Lean proof found anywhere (FC, FC PRs, Mathlib, lean-pool,
open-math-agents incl. PR heads, GitHub code search). rjwalters/lean-genius states Rivoal's theorem as an `axiom`
and proves only the trivial one-form criterion; our rung-1 content beyond that is the multi-form elimination.
