# ca_ratios_fc: colossally abundant ratios and ties (Alaoglu–Erdős 1944 + six exponentials), formal-conjectures wording

Targets (google-deepmind/formal-conjectures `FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean`, commit
`ea8e3e19`, both `research solved`, proof `sorry`, no formal proof anywhere as of 2026-11-26, see):

* `ColossallyAbundantNumber.alaoglu_erdos_prime_or_semiprime_ratio`
* `ColossallyAbundantNumber.encard_colossallyAbundant_maximizers_le_four`

Plan and rungs:. Lean v4.35.0 / Mathlib `56a00585` (lean_classics'
pins). Unconditional: no RH, no GRH.

## Status

| rung | content | state |
|---|---|---|
| R1 | vendored six exponentials theorem; FC definitions verbatim; `int_of_three_primes_rpow_rat` | lean-batch **PASS** at `8d04842d` (`verdicts/`: build, 5 names std axioms, plants red, replay 15/15 with `--replay-exact`); fidelity + plant outputs at the same commit |
| R2 | per-prime argmax structure, ≤ 4 global maximizers over `n ≥ 1` (`CARatiosFC/Local.lean`, `encard_maximizers_le_four`) | lean-batch **PASS** at `a8b1804b` (`verdicts/`: 20 names std axioms, plants red, replay 16/16 `--replay-exact`); `controls/plant_local.sh` RED AS PLANTED {5,7,9} |
| R3 | `encard_colossallyAbundant_maximizers_le_four`, FC wording verbatim (`CARatiosFC/Maximizers.lean`) | lean-batch **PASS** at `b55d0dc5` (`verdicts/`: 28 names std axioms, plants red, replay 17/17 `--replay-exact`, kernel plant red); `controls/plant_maximizers.sh` RED AS PLANTED {5,7,9}; fidelity 6/6 |
| R4 | `alaoglu_erdos_prime_or_semiprime_ratio`, FC wording verbatim (`CARatiosFC/Ratio.lean`) | lean-batch **PASS** at `bc8c90dd` (`verdicts/`: 37 names std axioms, plants red, replay 18/18 `--replay-exact`, kernel plant red); `controls/plant_ratio.sh` RED AS PLANTED {5,7,9}; fidelity 7/7 |

## Files

* `SixExponentials.lean`, `SixExponentials/Basic/*.lean`: **vendored, byte for byte**, from
  carlok/six-exponentials-lean @ `b42d65be` (Apache-2.0, Carlo Perassi), the source of LeanPool/lean-pool's
  `SixExponentials`. Provenance and sha256 in `vendor/` (`sha256sum -c vendor/SHA256SUMS`).
* `CARatiosFC/Defs.lean`: FC's four definitions, copied verbatim (Apache-2.0, The Formal Conjectures Authors).
* `CARatiosFC/SixExpPrimes.lean`: `int_of_three_primes_rpow_rat`: distinct primes `p, q, r` with `p^x, q^x, r^x ∈ ℚ`
  force `x ∈ ℤ` (irrational `x` contradicts six exponentials with `(1, x)` and `(log p, log q, log r)`; rational `x`
  is an integer by `p`-adic valuation). Also `linearIndependent_log_three_primes`, `int_of_rat_rpow_rat`.
* `CARatiosFC/Local.lean`: R2. `gEps ε n = σ(n)/n^(1+ε)` is multiplicative; per-prime argmax is `{A}` or, on a tie, `{A, A+1}` (`isMaxExp_iff`); a tie makes `p^ε` rational and `ε < 1`; global argmax = product (`isMaxG_iff`); no three primes tie (six exponentials), so at most 4 maximizers (`encard_maximizers_le_four`). `tie_two` shows the tie branch occurs.
* `CARatiosFC/Maximizers.lean`: R3, FC's `encard_colossallyAbundant_maximizers_le_four` (max over `k > 1`). If every FC maximizer has `g ε n ≥ 1 = g ε 1` it is an R2 maximizer, so `≤ 4`; otherwise `g ε 2 < 1`, every prime is large, `a ↦ g ε (p^a)` strictly decreases, and every `n > 1`, `n ≠ 2` has `g ε n < g ε 2` (`gEps_lt_gEps_two`), so the set is `⊆ {2}`.
* `CARatiosFC/Ratio.lean`: R4, FC's `alaoglu_erdos_prime_or_semiprime_ratio`. `crit p a = log_p(p + 1/σ(p^a)) - 1`; `a < topExp ε p ↔ ε < crit p a`, so exponents are antitone in `ε` and a tie is `ε = crit`. AE-CA `n` ⟺ `1 < n` and every exponent is the lower argmax at some `ε > 0` (`isLeastMax_of_AE`, `AE_of_isLeastMax`). For consecutive `m < n`, `ε₀` = least `crit p a` over the finite set of exponent drops; the least maximizer at `ε₀` lies in `[m, n)` and is AE-CA, so it is `m`, and `n/m` is squarefree on the ≤ 2 tied primes.
* `Census.lean`: replay census (every module, plain imports).

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements + definition sanity | `bash controls/plant_ca_ratios_fc.sh` | `RED AS PLANTED` (lines 7, 10 fail; FC's `2 is CA`, `3 is not CA`, `AE-CA ⇒ CA` proofs compile against our copied definitions) |
| R3 planted wrong statements | `bash controls/plant_maximizers.sh` | `RED AS PLANTED` {5,7,9}; true lines 11/13/15 compile |
| R4 planted wrong statements | `bash controls/plant_ratio.sh` | `RED AS PLANTED` {5,7,9}; true lines 11/13/15 compile |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/ca_ratios_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 7 planted edits (4 definitions, the R3 and R4 theorem statements, σ scope) |
| vendored bytes | `sha256sum -c vendor/SHA256SUMS` | 12 OK |

The mathematics is Alaoglu–Erdős's and Lang–Ramachandra's; the six exponentials formalization is Perassi's; the rest is ours.
