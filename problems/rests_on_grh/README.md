# rests_on_grh: our RH ⇒ X theorems applied to grh-lean's RH and GRH

**Label: RESTS_ON_GRH** (defined in [`rh/RESTS_ON_GRH.md`](../../rh/RESTS_ON_GRH.md)). Every theorem here is proved with
the standard axioms only, but its proof term applies a theorem of the external, unreviewed proof in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) @ `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact`).
None of them is "unconditional" in this project's sense: each is true if grh-lean's proof is right. The conditional
source theorems in `problems/lean_classics` are unchanged.

Each theorem is a LeanClassics theorem of the form `RiemannHypothesis → X` (or `GRH-side hypothesis → X`) applied to
grh-lean's `riemannHypothesis` or `LFunction_ne_zero_of_half_lt_re`. Names end in `_onGRH`.

Machine checks on the pinned grh-lean (2026-11-25/26; details in `rh/RESTS_ON_GRH.md`): two builds (two machines)
give bit-identical `Main.olean` sha256 `d760206c26b86d657b8012d5aa742a829217c19861933338db27d8ff23761b2e`;
`#print axioms` on its five theorems gives `[propext, Classical.choice, Quot.sound]`; the export of the five theorems
with Mathlib (sha256 `e4e38359ab72d85b9ac058c768ca98c20b0538c9c99e23998e8748fa64b8297a`) is accepted by nanoda 0.4.19
(209,639 declarations) and by `con-leche --verified` (204,579 declarations), and both reject planted `sorryAx` and
custom-axiom exports. No human here has reviewed the mathematics.

## Layout

| File | Contents |
|---|---|
| `lakefile.toml` | requires `LeanClassics` by path (`../lean_classics`, Mathlib `56a00585`) and `GRH` by git (pinned rev, `subDir = "grh-compact"`, same Mathlib) |
| `RestsOnGRH/Basic.lean` | pilot: von Koch sharp ψ bound, Li λₙ > 0, Lindelöf, density hypothesis, Mertens M(n) = O(n^{1/2+ε}) |
| `RestsOnGRH/SectionA.lean` | analytic RH ⇒ X (PiSharp, Cramér, Selberg, S(T), Mertens 1st/2nd/3rd, Liouville, Möbius/n, ζ bounds, log-derivative, arg, 1-line, N(σ,T)=0, squarefree, π vs Li (Ingham, √, rate, rate-lower), Littlewood ELI2/ELI3/sharp, Nyman lower) |
| `RestsOnGRH/SectionB.lean` | RH ⇒ criterion direction (Nyman, Volchkov, ξ′ zeros, Connes QW / ε) and 18 (generalized Li) |
| `RestsOnGRH/GRHSide.lean` | 26: grh-lean's `LFunction_ne_zero_of_half_lt_re` supplies `DirichletZeroFree (1/2)`, `LZeroFreeRight χ (1/2)`, openai/math's 7/8 statement; then ψ(x; q, a) with x^{1/2} error, effective Siegel at 7/8 |
| `AxiomAudit.lean` | `#print axioms` for every theorem in `RestsOnGRH/*.lean` plus the three grh-lean theorems used |
| `PlantedSorry.lean` | planted control: `planted : RiemannHypothesis := by sorry`, which MUST fail the audit |
| `audit.sh` | `problems/lean_classics/audit.sh` with the module names changed; verdict from the `#print axioms` text |

Hypotheses other than RH are kept as hypotheses (Littlewood's `ELI2` / `ELI2At A`, Connes' `TrigWindowEF L`,
`a ≠ 1/2` for the generalized Li coefficients). Each statement is copied from the conditional theorem with `hRH`
removed, so a transcription error fails to elaborate.

Not wired:
* `SiegelWalfiszAP.psiAP_le_of_liu`, `SiegelEffective.lZeroFreeRight_of_liu`,
  `SiegelEffective.exists_siegel_constant_of_liu`: `LiuDirichletHalfPlane` also asserts the numerics of Liu's cubic
  root, which GRH does not supply. The b = 1/2 and 7/8 forms in `GRHSide.lean` take their place.
* Items in other packages (speiser, nicolas_rh, robin1984_v435, debruijn_newman): not yet attempted.

## Corollaries and their axioms

Generated from `RestsOnGRH/*.lean`, the saved output of `bash audit.sh` (`audit_output.txt`), and, for the source
column, the pre-rename table at commit 5cb09c95 (the generator checks each declaration equal to its pre-rename
text under the rename, comments dropped). The `zero_gap_onGRH` row was added afterwards (2026-11-26) from its declaration and the
same audit output. Every row carries the label **RESTS_ON_GRH**, because each proof term
applies a theorem of the unreviewed grh-lean proof. The audit also covers grh-lean's `riemannHypothesis`,
`LFunction_ne_zero_of_half_lt_re` and
`LFunction_eq_zero_re_of_isPrimitive` (54 declarations; 51 corollaries).

| File | Corollary | Source theorem | `#print axioms` | Label |
|---|---|---|---|---|
| Basic | `RestsOnGRH.psi_sub_isBigO_onGRH` | `LeanClassics.VonKochSharp.psi_sub_isBigO_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| Basic | `RestsOnGRH.liCoeff_pos_onGRH` | `LeanClassics.Li.liCoeff_pos_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| Basic | `RestsOnGRH.lindelof_onGRH` | `LeanClassics.RHLindelof.lindelof_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| Basic | `RestsOnGRH.densityHypothesis_onGRH` | `LeanClassics.Density.densityHypothesis_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| Basic | `RestsOnGRH.mertens_bound_onGRH` | `LeanClassics.MertensRH.mertens_bound_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.theta_sharp_global_onGRH` | `LeanClassics.PiSharp.theta_sharp_global` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.exists_prime_between_onGRH` | `LeanClassics.Cramer.exists_prime_between_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.selberg_mean_square_onGRH` | `LeanClassics.Selberg.selberg_mean_square` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.S_bound_onGRH` | `LeanClassics.SBound.S_bound` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.riemannHypothesis_S_bound_onGRH` | `LeanClassics.SBound.riemannHypothesis_S_bound` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.S_isBigO_onGRH` | `LeanClassics.SBound.S_isBigO` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.zero_gap_onGRH` | `LeanClassics.SBound.zero_gap` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.sum_log_prime_div_onGRH` | `LeanClassics.MertensFirstRH.sum_log_prime_div_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.sum_inv_prime_onGRH` | `LeanClassics.MertensSecondRH.sum_inv_prime_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.log_prod_onGRH` | `LeanClassics.MertensThirdRH.riemannHypothesis_iff_log_prod.1` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.prod_onGRH` | `LeanClassics.MertensThirdRH.riemannHypothesis_iff_prod.1` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.liouville_bound_onGRH` | `LeanClassics.LiouvilleRH.riemannHypothesis_iff_liouville_bound.1` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.sum_moebius_div_isBigO_onGRH` | `LeanClassics.MoebiusDivN.sum_moebius_div_isBigO_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.zeta_and_inv_bound_onGRH` | `LeanClassics.RHZetaBounds.zeta_and_inv_bound_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.logDeriv_bound_onGRH` | `LeanClassics.RHLogDeriv.logDeriv_bound_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.log_variation_onGRH` | `LeanClassics.RHArgBound.log_variation_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.zeta_one_line_onGRH` | `LeanClassics.LittlewoodOne.zeta_one_line_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.Nsigma_eq_zero_onGRH` | `LeanClassics.Density.Nsigma_eq_zero_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.card_squarefree_sub_le_onGRH` | `LeanClassics.SquarefreeRH.card_squarefree_sub_le_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.frequently_Li_add_lt_primeCounting_onGRH` | `LeanClassics.PiLiIngham.frequently_Li_add_lt_primeCounting_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.frequently_Li_lt_primeCounting_onGRH` | `LeanClassics.PiLiIngham.frequently_Li_lt_primeCounting_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.frequently_Li_add_sqrt_lt_primeCounting_onGRH` | `LeanClassics.PiLiSqrt.frequently_Li_add_sqrt_lt_primeCounting_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.frequently_primeCounting_lt_Li_sub_sqrt_onGRH` | `LeanClassics.PiLiSqrt.frequently_primeCounting_lt_Li_sub_sqrt_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.frequently_rate_onGRH` | `LeanClassics.PiLiRate.frequently_rate_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.frequently_rate_lower_onGRH` | `LeanClassics.PiLiRateLower.frequently_rate_lower_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.exists_theta_gt_rate_sq_onGRH` | `LeanClassics.LittlewoodELI2.exists_theta_gt_rate_sq_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.exists_theta_lt_rate_sq_onGRH` | `LeanClassics.LittlewoodELI3.exists_theta_lt_rate_sq_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.theta_gt_rate_sq_sharp_onGRH` | `LeanClassics.SharpLittlewood.theta_gt_rate_sq_sharp_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionA | `RestsOnGRH.nymanWeighted_exponent_onGRH` | `LeanClassics.NymanLower.nymanWeighted_exponent_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionB | `RestsOnGRH.nyman_onGRH` | `LeanClassics.Nyman.Converse.nyman_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionB | `RestsOnGRH.volchkovIntegral_onGRH` | `LeanClassics.Volchkov.volchkovIntegral_of_riemannHypothesis` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionB | `RestsOnGRH.re_eq_half_of_deriv_ξ_eq_zero_onGRH` | `LeanClassics.Lagarias.re_eq_half_of_deriv_ξ_eq_zero` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionB | `RestsOnGRH.QW_posSemidef_onGRH` | `LeanClassics.ConnesQW.QW_posSemidef_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionB | `RestsOnGRH.QW_posSemidef_onGRH'` | `LeanClassics.ConnesQW.QW_posSemidef_of_RH'` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionB | `RestsOnGRH.eps_nonneg_onGRH` | `LeanClassics.ConnesQW.eps_nonneg_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionB | `RestsOnGRH.tendsto_eps_onGRH` | `LeanClassics.ConnesQW.tendsto_eps_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| SectionB | `RestsOnGRH.liCoeffGen_pos_onGRH` | `LeanClassics.LiGeneral.liCoeffGen_pos_of_RH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.grhDirichlet_onGRH` | `LFunction_eq_zero_re_of_isPrimitive` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.dirichletZeroFree_half_onGRH` | `LFunction_ne_zero_of_half_lt_re` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.oaiDirichletSevenEighths_onGRH` | `RestsOnGRH.dirichletZeroFree_half_onGRH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.lZeroFreeRight_half_onGRH` | `RestsOnGRH.dirichletZeroFree_half_onGRH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.psiAP_le_half_onGRH` | `LeanClassics.SiegelWalfiszAP.psiAP_le` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.psiAP_le_of_oai_onGRH` | `LeanClassics.SiegelWalfiszAP.psiAP_le_of_oai` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.lZeroFreeRight_of_oai_onGRH` | `LeanClassics.SiegelEffective.lZeroFreeRight_of_oai` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.norm_LFunction_one_ge_rpow_of_oai_onGRH` | `LeanClassics.SiegelEffective.norm_LFunction_one_ge_rpow_of_oai` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |
| GRHSide | `RestsOnGRH.exists_siegel_constant_onGRH` | `RestsOnGRH.norm_LFunction_one_ge_rpow_of_oai_onGRH` | propext, Classical.choice, Quot.sound | RESTS_ON_GRH |

## Verify

Built 2026-11-26 with Lean v4.35.0.

```
lake build RestsOnGRH                # 10896 jobs, RestsOnGRH.* built
bash audit.sh                      # AUDIT PASS: 54 declarations, axioms a subset of [propext, Classical.choice, Quot.sound]
bash audit.sh --plant              # AUDIT FAIL: 'planted' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

The GRH build is large: 9843 jobs, 1 h 17 min wall on 16 threads, 7.2 GB of `.lake/build`.
