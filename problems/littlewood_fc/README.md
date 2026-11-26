# littlewood_fc: Littlewood 1914 in formal-conjectures' exact wording

Status: built on Lean v4.35.0 / Mathlib 56a00585 (lean_classics' pins). lean-batch **PASS** at `52ba5a93`
(`verdicts/VERDICT_lean-batch_52ba5a93.txt`: build, 9 audited names on the standard axioms, planted sorry/axiom and
kernel plant red, replay 1 of 1). **Unconditional**: no RH, no grh-lean.

```lean
theorem LittlewoodFC.littlewood_pi_minus_li_infinite_sign_changes :
    {m : ℕ | 2 ≤ m ∧ logIntegral (m : ℝ) < (Nat.primeCounting m : ℝ)}.Infinite ∧
      {n : ℕ | 2 ≤ n ∧ (Nat.primeCounting n : ℝ) < logIntegral (n : ℝ)}.Infinite
```

This is, token for token, the statement of `SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes` in
google-deepmind/formal-conjectures (`FormalConjectures/Wikipedia/SkewesNumber.lean`, commit `9097e2f9`, category
research solved, proof `sorry`), with their `Real.logIntegral` read as `LittlewoodFC.logIntegral`. formal-conjectures
is on another Lean toolchain (4.33.1) and cannot be imported, so `LittlewoodFC/Main.lean` copies their two definitions
(`logIntegralTwo`, the principal value li(2) as an integral over (0,1), and `logIntegral x = li(2) + ∫₂ˣ dt/log t`)
and two of their integrand lemmas verbatim (Apache-2.0, The Formal Conjectures Authors).

## Proof

From `LeanClassics.PiLiRateLower.primeCounting_sub_Li_rate_omega_pm` (lean_classics, unconditional: Littlewood's
theorem with the rate `κc(n) √n / log n`, both signs, for `Li x = ∫₂ˣ dt/log t`):

* `logIntegral x = logIntegralTwo + Li x` holds by definition;
* `0 ≤ logIntegralTwo ≤ 2`, since the integrand is positive and at most 2 on (0,1) (their lemmas);
* `κc(n) √n / log n` eventually exceeds 2 (`κc` is monotone and positive at 100; `log x = o(√x)` from Mathlib);
* `∃ᶠ n in atTop` over `ℕ` is `Set.Infinite` (`Nat.frequently_atTop_iff_infinite`).

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements | `bash controls/plant_littlewood_fc.sh` | `RED AS PLANTED` |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53 && python3 -I controls/littlewood_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 5 planted edits |

## Elsewhere (formal)

Searched 2026-11-26 (GitHub code search; formal-conjectures and lean-DLMF state it with `sorry`). No Lean proof of
Littlewood 1914 found. The mathematics is Littlewood's (1914); the formal proof is ours (lean_classics' PiLi chain).
