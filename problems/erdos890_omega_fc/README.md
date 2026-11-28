# erdos890_omega_fc: limsup ω(n) · log log n / log n = 1 (Erdős 890, variant `omega_limsup`), in formal-conjectures' wording

Status: built on Lean v4.35.0 / Mathlib 56a00585 (lean_classics' pins). lean-batch **PASS** at `ed7d488b`
(`verdicts/VERDICT_lean-batch_ed7d488b.txt`: build, 12 audited names on the standard axioms, planted sorry/axiom and
kernel plant red, replay 1 of 1); fidelity and plant-control outputs at the same commit in `verdicts/`. The next commit
adds only these verdict files and README text.
**Unconditional**: no RH, no GRH, no grh-lean. Uses only Mathlib and `LeanClassics.RobinMertensExplicit.theta_ge_third`
(`θ(n) ≥ n/3` for `n ≥ 2000`, from Mathlib's `Chebyshev.psi_ge`).

```lean
open Filter Finset Real
open scoped Nat.Prime ArithmeticFunction.omega

theorem Erdos890OmegaFC.erdos_890.variants.omega_limsup :
    limsup (fun n ↦ (ω n : EReal) * (log (log n) / log n)) atTop = 1
```

Token for token, the statement of `Erdos890.erdos_890.variants.omega_limsup` in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/890.lean`, commit `ea8e3e19`, category research solved, proof `sorry`), under the same
`open` lines. formal-conjectures is on another Lean toolchain and cannot be imported, so the statement is checked by
text (`controls/erdos890_omega_fc_fidelity.py`). Note that in this statement `log (log n) / log n` is a division in
`EReal` of two coerced reals; `EReal.coe_div` (true by `rfl`, including at `log n = 0`) makes it the coercion of the
real quotient, so nothing is lost at `n = 0, 1`.

## Proof (`Erdos890OmegaFC/Main.lean`, about 260 lines)

With `g n = ω(n) · (log log n / log n)` (real):

1. **Upper half** (`eventually_g_le`): `ω(n)! ≤ n` for `n ≠ 0` (`ω(n)` distinct positive integers have product at
   least `ω(n)!`, and the product of the prime factors divides `n`), and `k log k − k ≤ log k!` (from
   `k^k/k! ≤ e^k`). With `L = log n`: if `k > y = (1+ε)L/log L` then `k(log k − 1) ≥ y(log y − 1) ≥ (1 + ε/3)L > L`
   once `log log L ≤ c log L` and `1 ≤ c log L`, `c = ε/(3(1+ε))`. So eventually `g n ≤ 1 + ε`.
2. **Lower half** (`frequently_g_ge`): at the primorial `m#`, `ω(m#) = π(m)`, `log m# = θ(m)` and
   `π(m) log m ≥ θ(m)`, so `g(m#) ≥ log θ(m) / log m ≥ 1 − log 3 / log m` for `m ≥ 2000` (`g_primorial_ge`).
3. The `EReal` limsup is squeezed between `1 − ε` and `1 + ε` for every real `ε > 0`.

No prime number theorem: Chebyshev-level bounds suffice.

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements | `bash controls/plant_erdos890_omega_fc.sh` | `RED AS PLANTED` (line 7: value 2; line 11: liminf; the true restatement compiles) |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/erdos890_omega_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 3 planted edits |

## Incumbents

| who | object | status |
|---|---|---|
| classical (Hardy–Ramanujan 1917 and earlier; max order of ω) | the theorem, on paper | proved |
| formal-conjectures `ea8e3e19` | the statement | `sorry`, no `formal_proof` link |
| formal-conjectures PRs #2713, #3235 (closed unmerged) | relabel of the attribute only | body still `sorry` (refs/pull/3235/head c8c3e39) |
| rjwalters/lean-genius | `axiom classical_omega_limsup` | assumed, not proved |
| AllenGrahamHart FormalConjectures-Bench | task for this statement | `oracle_status = "none"`, no solution |
| plby/lean-proofs `UnitFractions/ForMathlib/BasicEstimates.lean` | Wigert-type `d(n) ≤ n^{(1+ε) log 2 / log log n}` | would give the upper half only via `2^ω ≤ d(n)`; no ω statement, no lower half |
| GitHub code search 2026-11-26 (scan in `standalone-2026-11-26/FC_TARGETS.md`, "Erdős-block scan") | a Lean proof | none found (a miss is not proof of absence) |
| this package | Lean proof of FC's exact statement | standard axioms only |

The mathematics is classical; the formal proof is ours.
