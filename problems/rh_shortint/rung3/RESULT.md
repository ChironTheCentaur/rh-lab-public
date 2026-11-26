# Rung 3: certified UPPER bounds for CMS's C⁺(36/11) and C⁺(4), i.e. where their method stops

Status: CERTIFIED (exact rational constraint checks + Arb interval sup bound, 9/9 + 9/9 planted controls as expected).
Red-teamed 2026-11-26: CONFIRMED, no defect (../REDTEAM.md); its two LOW findings (R2 float tie-break in picking the max cell, R3 control D5 compared with the claim instead of the certified sup) are fixed. Numbers pasted from `certd_a3611.out`, `certd_a4.out`, `controls_dual_*.out`.

## Claim

* **C⁺(36/11) ≤ 1.2477**  (certified sup|G| ≤ [1.24765990517 +/- 2.88e-12], G from `gd_a3611.json`)
* **C⁺(4) ≤ 1.2277**  (certified sup|G| ≤ [1.22761707995 +/- 1.59e-12], G from `gd_a4.json`)

Together with rung 1: **1.1987 ≤ C⁺(36/11) ≤ 1.2477** and **1.1745 ≤ C⁺(4) ≤ 1.2277**.

Meaning: Carneiro–Milinovich–Soundararajan's route bounds the RH prime-gap lim sup by 1/C⁺(B) with B the
short-interval Brun–Titchmarsh constant. At Iwaniec's B = 36/11 no choice of test function can give a constant
below 1/1.2477 = **0.8015**; with the explicit Montgomery–Vaughan B = 4 none can go below 1/1.2277 = **0.8145**.
Our certified constant 0.8343 is therefore within 0.033 (absolute) of the method's floor at B = 36/11. Going much
lower needs a better B (sieve) or a different method, not a better test function. This is a statement about the
method, not about primes.

## Weak duality (the whole proof)

Let G^ ∈ L¹ be even and real with G^ = 1 on [−1,1] and 1 − A ≤ G^ ≤ 1 on |t| > 1; G its inverse transform
(bounded, continuous). Let F be even, real, continuous, F ∈ L¹, F^ ∈ L¹ (CMS reduce to this case: otherwise the
quotient in (1.3) is −∞). Then F(0) = ∫F^, and by Fubini ∫F^ G^ = ∫F G ≤ ‖G‖∞ ‖F‖₁. For |t| > 1,
F^(t)(1 − G^(t)) ≤ A F^(t)₊ because 0 ≤ 1 − G^ ≤ A (check both signs of F^(t)). Hence
F(0) − A∫_{|t|>1} F^₊ = ∫F^ G^ + ∫_{|t|>1} [F^(1 − G^) − A F^₊] ≤ ‖G‖∞ ‖F‖₁, so C⁺(A) ≤ ‖G‖∞.

## Comparative table (upper bounds on C⁺)

| Source | C⁺(36/11) ≤ | C⁺(4) ≤ | method floor for the gap constant |
|---|---|---|---|
| CMS 2019 (1.8): min{1.2/(1 − (A−1)^−0.222), 2} | 2 | 2 | ≥ 1/2 |
| CMS 2019 Thm 2 (a.2) (A = ∞ only, a different quantity) | — | — | C⁺(∞) < 1.2 |
| **this work** | **1.2477** | **1.2277** | **≥ 0.8015 (B = 36/11), ≥ 0.8145 (B = 4)** |

Incumbent search: CMS and CPdL publish only lower bounds at finite A besides (1.8); the 2024 survey (Quesada-Herrera,
arXiv 2411.05095) states the exact values are unknown and quotes 1 ≤ C⁺(A) ≤ 2. Not exhaustive: a later paper
proving a finite-A upper bound would be the incumbent; none found by web or GitHub search on 2026-11-26.

## Checker (`cert_dual.py`)

Exact checks: 1/h integer; G^ = 1 at all knots in [0,1]; every knot value in [1 − A, 1] (so the piecewise linear
G^, including its last segment to 0, satisfies the constraints since A ≥ 1). sup|G| on [0, X], X = 9.5·40: cells of
width 1/8, degree-30 Chebyshev interpolant (Arb values, exact rational coefficients), Bernstein error
(2π·8)^31 · ∫|G^| · (1/16)^31 / (2^30 · 31!), max |p| from Arb-isolated roots of p′ plus endpoints. x > X: |G| ≤
(h|v₀| + 2h Σ|v_j|)/(π (K − ½))² (largest value 0.0201946, far below the claim).

## Controls (9/9 for each certificate)

D1 certificate PASS; D2 claim lowered by 1e-3 FAILs; D3 three constraint plants (G^ > 1 outside, G^ < 1 − A,
G^ ≠ 1 inside) are REJECTED; D4 trapezoid G^ with known sup|G| = 2 + h: claim 2 + h − 1e-9 FAILs, 2 + h + 1e-9 PASSes
(the bound is tight to 1e-9 on a known value); D5 independent numpy max|G| on [0, 400] with step 1e-4 is ≤ the claim
(1.247658214 and 1.227615759, both below the certified sups); D6 primal lower ≤ dual upper.

## Where this stops

The float LP that produced G sampled |G| on a grid and under-estimated its sup (1.2204 sampled vs 1.2477 true).
A cutting-plane variant (`dual_lp2.py`) did not converge in 5 rounds. A finer dual (denser constraints, larger
support T) should push the upper bound toward the lower bound 1.1987; NOT ATTACKED further.

## Verify

```
pip install python-flint numpy
cd problems/rh_shortint/rung3 && sha256sum -c SHA256SUMS
python3 -I cert_dual.py gd_a3611.json 12477/10000 10     # exit 0, ~70 s
python3 -I cert_dual.py gd_a4.json 12277/10000 10        # exit 0
python3 -I controls_dual.py gd_a3611.json 1.2477 1.1987  # 9/9, ~3 min
python3 -I controls_dual.py gd_a4.json 1.2277 1.1745     # 9/9
```
