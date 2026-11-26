# rh_kpowers: under RH, a prime between n^2.9 and (n+1)^2.9 for every n ≥ 1

Status: built on Lean 4.35.0 / Mathlib v4.35.0. The lean-batch verdict is in `verdicts/` once it
has run. Conditional on RH, and the RH input is labelled **conditional on the grh-lean audit** until that audit
closes.

```lean
theorem RhKPowers.exists_prime_between_rpow_of_RH (hRH : RiemannHypothesis) (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (29 / 10 : ℝ) < p ∧ (p : ℝ) < ((n : ℝ) + 1) ^ (29 / 10 : ℝ)
theorem RhKPowers.exists_prime_pow_between_of_RH (hRH : RiemannHypothesis) (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 29 < p ^ 10 ∧ p ^ 10 < (n + 1) ^ 29
```

## How

* `n ≥ 9000000` (`Large.lean`, the only use of RH): `|ψ(x) − x| ≤ (7/8) √x log² x` for `x ≥ 5000` under RH
  (google-deepmind/cryptids, vendored byte for byte as in ryankalfus/rh-mills-cubes-lean 68bb40d9) and Mathlib's
  `0 ≤ ψ − θ ≤ 2 √x log x` give `θ((n+1)^2.9 − 2) > θ(n^2.9)`. The exact crossover of that argument is
  n = 8,719,890 (`gen` table below); the Lean proof uses 9,000,000 for a clean polynomial inequality.
* `1 ≤ n < 9000000` (`Certs/`, no hypothesis): one Pocklington certificate per n, checked by the Lean kernel
  (`decide +kernel`, no `native_decide`). Checker `Certs/Defs.lean`, soundness `Certs/Soundness.lean` (Pocklington
  part copied from ryankalfus' `Cubes/Soundness.lean`, Apache-2.0). n < 100000: full 89-bit certificates; above:
  one factor F = 2^i 3^j per block of 1000 and a 16-bit certificate per n.

## Comparison (contract row "comparative claim")

| result | k | hypothesis | all n? | formal? |
|---|---|---|---|---|
| Caldwell–Cheng 2005, Lemma 5; ryankalfus/rh-mills-cubes-lean (Lean, 2026-11-22) | 3 | RH | yes | yes (Lean 4.35) |
| **this package** | **2.9** | RH | yes | yes (Lean 4.35) |
| Literature: smallest k proved under RH for all n | NOT CHECKED | RH | | |
| Literature: unconditional, all n | NOT CHECKED (believed far larger k) | none | | |

The mathematics is a routine corollary of RH (Cramér 1920). What is new is the formal proof for a k below 3. Where
this is "new" rests on GitHub code search of 2026-11-26 (only the k = 3 repository found). The two NOT CHECKED rows
were not read from a source and must be filled before any outreach.

Cost of smaller k with the same 7/8 constant (exact crossover n₀ of the RH argument; every n < n₀ needs its own
certificate because the intervals are disjoint):

| k | n₀ | p at n₀ |
|---|---|---|
| 3 | 1,085,258 | 1.28e18 |
| 2.95 | 2,892,247 | 1.15e19 |
| 2.9 | 8,719,890 | 1.34e20 |
| 2.875 | 15,971,244 | 5.12e20 |
| 2.85 | 30,450,036 | 2.13e21 |
| 2.8 | 126,881,844 | 4.89e22 |
| 2.7 | 4,411,307,730 | 1.1e26 |
| 2.5 | 726,271,655,905,939 | 1.42e37 |

A sharper RH ψ constant (Schoenfeld's 1/(8π), not formalised anywhere we know of) would cut n₀ by roughly 480 at k = 3.

## Reproduce

```
cd problems/rh_kpowers
lake exe cache get && lake build RhKPowers                 # ~2 h on 4 cores, most of it the kernel checking certificates
lake env lean AxiomAudit.lean                              # only propext, Classical.choice, Quot.sound
lake env lean PlantedSorry.lean                            # must show sorryAx (planted)
lake env lean controls/GoodCertControl.lean                # must compile
lake env lean controls/BadCertPlant.lean                   # must FAIL (one certificate shifted, p composite)
python3 -I scripts/check_certs.py                          # independent Python re-check from the statement
python3 -I scripts/check_certs.py --plant                  # its planted run: all three plants caught
```

Regenerate: `scripts/gen_certs.py LO HI OUT` (needs gmpy2; ~25 min on 4 cores for all 9M) then
`scripts/gen_shards.py OUT...`.
