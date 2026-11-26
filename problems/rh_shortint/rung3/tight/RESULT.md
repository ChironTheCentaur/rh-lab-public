# Rung 3, tightened: certified C⁺(36/11) ≤ 1.2246 and C⁺(4) ≤ 1.2005

Status: CERTIFIED with the merged checker `../cert_dual.py` (unchanged) and `../controls_dual.py` 9/9 + 9/9.
Supersedes the numbers of `../RESULT.md` (1.2477, 1.2277); the weak-duality proof there is unchanged.
Numbers pasted from `certd_t9_a3611.out`, `certd_t9_a4.out`, `controls_t9_*.out`.

## Claim

* **C⁺(36/11) ≤ 1.2246**  (sup|G| ≤ [1.22454252898 +/- 4.84e-12], G from `gt9_a3611.json`)
* **C⁺(4) ≤ 1.2005**  (sup|G| ≤ [1.20044473039 +/- 9.69e-13], G from `gt9_a4.json`)

With rung 1: **1.1987 ≤ C⁺(36/11) ≤ 1.2246** and **1.1745 ≤ C⁺(4) ≤ 1.2005**.
Method floor (no test function in CMS's route does better): 1/C⁺(36/11) ≥ [0.8166314982 +/- 4.46e-11],
1/C⁺(4) ≥ [0.8330246072 +/- 6.29e-13].

## Comparative table (upper bounds on C⁺(A), finite A; every known value)

| Source | C⁺(36/11) ≤ | C⁺(4) ≤ | form |
|---|---|---|---|
| CMS 2019 (1.8) | 2 | 2 | paper |
| Quesada-Herrera 2024 survey (arXiv 2411.05095): "1 ≤ C⁺(A) ≤ 2" | 2 | 2 | survey |
| ours, rung 3 (main 9cc7b724) | 1.2477 | 1.2277 | certificate |
| **this** | **1.2246** | **1.2005** | certificate |
| lower bounds: CPdL 2021 / ours rung 1 | ≥ 1.1965 / ≥ 1.1987 | ≥ 1.17233 / ≥ 1.1745 | paper / certificate |

Incumbent recheck 2026-11-26 (web: CMS, CPdL, the 2024 survey, arXiv 2502.05106; GitHub code search
`"C+(A)" upper bound`, senamakel/cramer-rh): no other finite-A upper bound found. Not exhaustive.

## How G was found (float, not part of the certificate)

`dual3.py` (exchange LP): G^ piecewise linear on knots j/40, support T = 9; |G| ≤ m imposed on a 0.004 grid over
[0, 20] and a 0.02 grid over [20, 120], then every local max of |G| above m on a 0.0005 grid over [0, 400] is added
and the LP re-solved. The merged G (T = 8, 0.01 grid, no exchange) had true sup 2.2 % above its sampled level; here
the gap is 0.4 %. Logs: `dual3_t9_a3611.out` (4 rounds), `dual3_t9_a4.out` (1 round), plus two killed runs
(`dual3_t6_a3611_killed.out`: LP level 1.223374 at T = 6; `dual3_t9_a4_3rounds_killed.out`).

Trend (float LP levels, A = 36/11): T = 6: 1.22337, T = 9: 1.21935. The dual keeps improving slowly with T, and a
crude a + b/T fit points near 1.21, not at the lower bound 1.1987. Which side is loose is not determined.

## Verify

```
pip install python-flint numpy
cd problems/rh_shortint/rung3 && sha256sum -c tight/SHA256SUMS
python3 -I cert_dual.py tight/gt9_a3611.json 12246/10000 10   # exit 0, ~80 s
python3 -I cert_dual.py tight/gt9_a4.json 12005/10000 10      # exit 0
python3 -I controls_dual.py tight/gt9_a3611.json 1.2246 1.1987  # 9/9
python3 -I controls_dual.py tight/gt9_a4.json 1.2005 1.1745     # 9/9
```
Labkit items: `r3t_a3611`, `r3t_a4` (+ planted `@over`) in `../../labkit_check.py`.
