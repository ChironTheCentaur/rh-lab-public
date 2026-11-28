# zeta_moments_fc: Hardy–Littlewood 1918 in formal-conjectures' exact wording

Status: built on Lean v4.35.0 / Mathlib 56a00585 (lean_classics' pins). lean-batch **PASS** at `e338d516`
(`verdicts/VERDICT_lean-batch_e338d516.txt`: build, 3 audited names on the standard axioms, planted sorry/axiom and
kernel plant red, replay 1 of 1). **Unconditional**: no RH,
no grh-lean.

```lean
theorem RiemannZetaMoments.moment_isEquiv₁ : moment 1 ~[atTop] fun T ↦ T.log
-- moment k T = 1/T * ∫ t in (0 : ℝ)..(T), ‖riemannZeta (1/2 + I * t)‖ ^ (2 * k)
```

This is, token for token, the statement of `RiemannZetaMoments.moment_isEquiv₁` in google-deepmind/formal-conjectures
(`FormalConjectures/Paper/RiemannZetaMoments.lean`, commit `ea8e3e19`, category research solved, proof `sorry`), with
their definition `moment` copied verbatim (Apache-2.0, The Formal Conjectures Authors). formal-conjectures is on
another Lean toolchain and cannot be imported, so the definition is copied and the copy is checked by
`controls/zeta_moments_fc_fidelity.py`.

## Proof

From `LeanClassics.ZetaSecondMoment.integral_norm_sq_zeta_half_isEquivalent` (lean_classics, merged in main since
#487-era work; unconditional): `∫_0^T |ζ(1/2 + it)|² dt ∼ T log T`. That theorem itself comes from
`integral_zero_norm_sq_zeta_half_sub_le`, `|∫_0^X |ζ(1/2+it)|² dt − X log X| ≤ C X √(log X)` for `X ≥ 3`, via the
Euler–Maclaurin split of ζ on `Re s = 1/2` and the Montgomery–Vaughan mean value theorem with both signs.

The adapter only multiplies by `1/T` (`IsEquivalent.mul` with `1/T ∼ 1/T`), uses `(1/T)(T log T) = log T` for `T > 0`,
and identifies the integrands (`I * t = t * I`, `2 * 1 = 2`).

## Incumbents (comparative claim, per the contract)

| who | what | status |
|---|---|---|
| Hardy–Littlewood 1918 | `∫_0^T |ζ(1/2+it)|² ∼ T log T` | the mathematics (on paper) |
| Ingham 1926; Titchmarsh §7.4 | `T log(T/2π) + (2γ−1)T + O(T^{1/2} log T)` | sharper, on paper; NOT proved here (our error term is `O(T √log T)`) |
| formal-conjectures `moment_isEquiv₁` (ea8e3e19) | the statement | `sorry` |
| GitHub code search 2026-11-26 (FC_TARGETS.md scan) | Lean proof of the FC statement | none found (a miss is not proof of absence) |
| this package | the FC statement, proved | build + audit below |

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements | `bash controls/plant_zeta_moments_fc.sh` | `RED AS PLANTED` (errors at exactly lines 7, 10, 13) |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/zeta_moments_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 4 planted edits |
