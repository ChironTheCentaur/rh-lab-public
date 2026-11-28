# ca_infinite_fc: infinitely many colossally abundant numbers (Alaoglu–Erdős 1944), in formal-conjectures' wording

Status: built on Lean v4.35.0 / Mathlib 56a00585 (lean_classics' pins). lean-batch **PASS** at `3d76d62a`
(`verdicts/VERDICT_lean-batch_3d76d62a.txt`: build, 10 audited names on the standard axioms, planted sorry/axiom and
kernel plant red, replay 1 of 1); fidelity and plant-control outputs at the same commit in `verdicts/`. The next commit
adds only these verdict files and README text.
**Unconditional**: no RH, no GRH, no grh-lean. Uses only Mathlib and `LeanClassics.AbundancyUnbounded`.

```lean
def CAInfiniteFC.IsColossallyAbundant (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

theorem CAInfiniteFC.infinite_colossallyAbundant :
    {n : ℕ | IsColossallyAbundant n}.Infinite
```

Token for token, the definition `ColossallyAbundantNumber.IsColossallyAbundant` and the statement of
`ColossallyAbundantNumber.infinite_colossallyAbundant` in google-deepmind/formal-conjectures
(`FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean`, commit `ea8e3e19`, category research solved, proof
`sorry`). formal-conjectures is on another Lean toolchain and cannot be imported, so the definition is copied
verbatim (Apache-2.0, The Formal Conjectures Authors), under the same `open scoped ArithmeticFunction.sigma`.

## Proof (`CAInfiniteFC/Main.lean`, about 120 lines)

With `f ε k = σ(k) / k^(1+ε)`:

1. `σ(k)/k ≤ 1 + log k` (`σ(k)/k = ∑_{d∣k} 1/d ≤ H(k)`, Mathlib's `harmonic_le_one_add_log`).
2. `f ε k ≤ (1 + 2/ε) / k^(ε/2)` (from `log x ≤ x^(ε/2)/(ε/2)`), so `f ε k` is eventually below `f ε 2 > 0`.
3. Hence `f ε` attains its maximum over `k > 1` (`exists_maximizer`).
4. Given `N`, `A = 1 + log max(N,1)` bounds `σ(k)/k` for `1 ≤ k ≤ N`; `σ(m)/m = rA` with `r > 1` for some `m`
   (`exists_sigma_one_gt`); at `ε = log r / (2 log m)`, `m^ε = √r < r`, so `f ε m > A ≥ f ε k` for all `1 < k ≤ N`
   (`exists_eps_beat`). A maximizer at that `ε` exceeds `N` and is colossally abundant.

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements + definition sanity | `bash controls/plant_ca_infinite_fc.sh` | `RED AS PLANTED` (lines 6, 10 fail; FC's own `2 is CA` and `3 is not CA` proofs compile against our copy of the definition, so it is neither empty nor everything) |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/ca_infinite_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 3 planted edits |

## Incumbents

| who | object | status |
|---|---|---|
| Alaoglu–Erdős 1944 (Trans. AMS 56, 448–469) | the theorem, on paper | proved |
| formal-conjectures `ea8e3e19` | the statement | `sorry`, no `formal_proof` link |
| GitHub code search 2026-11-26 (scan in `standalone-2026-11-26/FC_TARGETS.md`) | a Lean proof | none found (a miss is not proof of absence) |
| formal-conjectures PRs (search 2026-11-26 ~20:40Z, open and closed) | a proof | none; only #8058 (merged), which added the statement with `sorry` |
| kimihiro64/Robin1984 `Robin1984/ColossallyAbundant/CAProfile.lean` (anonymous clone, default branch) | `exists_colossallyAbundantWith`: a CA number exists for each ε > 0 (our `exists_maximizer`, own definition) | no infinitude theorem, no FC wording |
| the-omega-institute/trureturing, GettysburgResearch/riemann, senamakel/robin-rh (code search) | colossally abundant material for Robin | no infinitude theorem found |
| this package | Lean proof of FC's exact statement | standard axioms only |

The mathematics is Alaoglu and Erdős's; the formal proof is ours.
