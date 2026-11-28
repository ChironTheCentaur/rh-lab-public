# rests_on_grh_robin: Robin1984-based RH ⇒ X theorems applied to grh-lean's RH

**Label: RESTS_ON_GRH** (defined in [`rh/RESTS_ON_GRH.md`](../../rh/RESTS_ON_GRH.md)). Every theorem here is proved with
the standard axioms only, but its proof term applies `riemannHypothesis` from the external, unreviewed proof in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) @ `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact`,
module `Main`). None of them is "unconditional": each is true if grh-lean's proof is right. The conditional source
theorems are unchanged. Names end in `_onGRH`.

## Why a separate package from `problems/rests_on_grh`

`rests_on_grh` requires LeanClassics, whose Zeta23 dependency vendors PNT+ files (`Zeta23/FromPNTPlus`) that share
about 484 declaration names with robin1984_v435's PrimeNumberTheoremAnd fork, so one environment cannot hold both.
Here the requires are only `WashingtonYang` (path `../washington_yang`, which brings Robin1984V435, its pnt fork and
RobinFinite), `NicolasRH` (path `../nicolas_rh`, G3b; it brings nicolas_rh's own `LeanClassics` copy, which is why
problems/lean_classics is not required) and `GRH` (git, pinned rev, copied from rests_on_grh's lakefile). grh-lean and the fork also clashed on a
root-level `nabla`; renamed the fork's (`wienerNabla`, robin1984_v435/fix_v435.py `RE_RULES`). With that, the
package builds: cloud `lake build` 2026-11-27, 10246 jobs, `Build completed successfully`.
G3b (2026-11-27) added `NicolasRH` and the Robin / Nicolas / Lagarias / Solé–Planat / Robin1984 items below.

## Layout

| File | Contents |
|---|---|
| `lakefile.toml` | requires `WashingtonYang` by path and `GRH` by git (rev 72fead10, `subDir = "grh-compact"`); Mathlib 56a00585 throughout |
| `RestsOnGRHRobin/WashingtonYang.lean` | Washington–Yang (arXiv:2008.04787, Thm 1.2) odd inequality on grh-lean |
| `RestsOnGRHRobin/Nicolas.lean` | Robin, Lagarias, Nicolas, Caveney–Nicolas–Sondow, Solé–Planat (problems/nicolas_rh; Robin and Lagarias equivalences' analytic content from kimihiro64/Robin1984) on grh-lean |
| `RestsOnGRHRobin/Robin1984.lean` | three RH ⇒ X theorems of kimihiro64/Robin1984 (problems/robin1984_v435) on grh-lean |
| `AxiomAudit.lean` | `#print axioms` for every theorem here, grh-lean's `riemannHypothesis`, and every source theorem used (30 names) |
| `PlantedSorry.lean` | planted control: `planted : WashingtonYang.Statement := by sorry`, which MUST fail the audit |
| `audit.sh` | `problems/rests_on_grh/audit.sh` with the module names changed |

## Corollaries and their axioms

| File | Corollary | Source theorem | `#print axioms` | Label |
|---|---|---|---|---|
| WashingtonYang | `RestsOnGRHRobin.washingtonYang_onGRH` : σ(n) < (e^γ/2) n log log n for every odd n ≥ c₀ | `WashingtonYang.statement_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| WashingtonYang | `RestsOnGRHRobin.washingtonYangWeak_onGRH` : the same with ≤ | `WashingtonYang.riemannHypothesis_iff_statementWeak` (→) | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.robinStatement_onGRH` : σ(n) < e^γ n log log n for every n > 5040 (`NicolasRH.Criteria.RobinStatement`) | `NicolasRH.Criteria.riemannHypothesis_iff_robinStatement` (→) | see audit_output.txt | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.robinStatement_leanClassics_onGRH` : the same, as `LeanClassics.Robin.RobinStatement` | `NicolasRH.Extraordinary.riemannHypothesis_iff_robinStatement` (→) | see audit_output.txt | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.lagariasStatement_onGRH` : σ(n) ≤ H_n + exp(H_n) log H_n for every n ≥ 1 | `NicolasRH.Criteria.riemannHypothesis_iff_lagariasStatement` (→) | see audit_output.txt | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.lagariasStatement_hub_onGRH` : the same, as `NicolasRH.Hub.LagariasStatement` | `NicolasRH.Hub.zeroFreeRight_half_iff_lagariasStatement` (→) | see audit_output.txt | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.nicolasStatement_onGRH` : e^γ log log N_k < N_k/φ(N_k) for every k ≥ 1 | `NicolasRH.nicolasStatement_of_riemannHypothesis` | see audit_output.txt | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.nicolasLogMertensOscillation_neg_onGRH` : log f(x) < 0 for x ≥ e⁷ | `NicolasRH.nicolasLogMertensOscillation_neg` | see audit_output.txt | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.forall_isExtraordinary_iff_onGRH` : 4 is the only extraordinary number | `NicolasRH.Extraordinary.riemannHypothesis_iff_forall_isExtraordinary_iff` (→) | see audit_output.txt | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.solePlanatStatement_onGRH` : e^γ/ζ(2) < ψ(N_k)/(N_k log log N_k) for every k ≥ 3 | `NicolasRH.SolePlanat.solePlanatStatement_of_riemannHypothesis` | see audit_output.txt | RESTS_ON_GRH |
| Nicolas | `RestsOnGRHRobin.robin_failure_set_onGRH` : for n ≥ 3, Robin fails at n iff n is one of the 26 exceptions | `NicolasRH.Hub.zeroFreeRight_half_iff_robin_failure_set` (→) | see audit_output.txt | RESTS_ON_GRH |
| Robin1984 | `RestsOnGRHRobin.lagariasElementaryCriterion_of_5040_lt_onGRH` : Lagarias's inequality for n > 5040 | `Robin1984.lagariasElementaryCriterion_of_riemannHypothesis_of_5040_lt` | see audit_output.txt | RESTS_ON_GRH |
| Robin1984 | `RestsOnGRHRobin.robinXiZeroConstant_eq_onGRH` : ∑_ρ \|ρ\|⁻² = γ + 2 − log 4π | `Robin1984.robinXiZeroConstant_eq_of_riemannHypothesis` | see audit_output.txt | RESTS_ON_GRH |
| Robin1984 | `RestsOnGRHRobin.riemannXiDivisorZeroValue_re_eq_half_onGRH` : every ξ zero has Re = 1/2 | `Robin1984.riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis` | see audit_output.txt | RESTS_ON_GRH |

c₀ = 3^4 · 5^3 · 7^2 · 11 · 13 ⋯ 67 = 18565284664427130919514350125 (`WashingtonYang.c0_eq`). The axioms column is from
`bash audit.sh` (saved as `audit_output.txt`); lean-batch **PASS `8737d43c`** (WashingtonYang) and **PASS `6c8ab10a`** (G3b; the whole 30-name audit, 25 of them added by G3b) (`verdicts/`).
