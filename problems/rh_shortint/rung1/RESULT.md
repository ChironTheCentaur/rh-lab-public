# Rung 1: certified lower bounds for CMS's C⁺(36/11) and C⁺(4)

Status: CERTIFIED (interval arithmetic, 13/13 planted controls as expected). Red-teamed 2026-11-26: CONFIRMED, no defect (../REDTEAM.md; independent ‖F‖₁ by an exact period sum agrees, certified J sits 5e-7 below it).
Numbers below are pasted from `cert_a3611.out`, `cert_a4.out`, `controls.out` (machine-written), not typed.

## Claim

C⁺(A) is Carneiro–Milinovich–Soundararajan's extremal constant (arXiv 1708.04122 eq. (1.3)):
C⁺(A) = sup over even continuous real F ∈ L¹, F ≠ 0, of (F(0) − A ∫_{[−1,1]ᶜ} F̂(t)₊ dt)/‖F‖₁.

* **C⁺(36/11) ≥ 1.1987**  (certified J(F) ≥ [1.19870948098 +/- 3.75e-12] for the F in `f_a3611_h40.json`)
* **C⁺(4) ≥ 1.1745**  (certified J(F) ≥ [1.17454235626 +/- 3.78e-12] for the F in `f_a4_h40.json`)

Consequence, by CMS Theorem 3 / Corollary 4 (C⁺ is non-increasing and B ≤ 36/11, so C⁺(B) ≥ C⁺(36/11)):
assuming RH, lim sup (p_{n+1} − p_n)/(√p_n log p_n) ≤ 1/C⁺(B) **< 0.8343**, and for α ≥ 0 the CMS Theorem 3
infimum is < 0.8343 (1 + 2α). This is CMS's theorem with a better test function, exactly as Chirre–Pereira–de Laat used it.

## Comparative table (same quantity, every known value)

| Source | C⁺(36/11) ≥ | lim sup constant ≤ | C⁺(4) ≥ | 1/C⁺(4) ≤ |
|---|---|---|---|---|
| CMS 2019 (Thm 2 (c.3), eq. (1.9)) | 25/21 (1.1943 per CPdL) | 21/25 = 0.84 (0.8374 per CPdL) | 1.1405 (their H, explicit proof) | 0.877 |
| Chirre–Pereira–de Laat 2021 (arXiv 2005.02393, §1.3 and Thm 1) | 1.1965 | 0.8358 | 1.17233 | 0.8531 |
| **this work** | **1.1987** | **0.8343** | **1.1745** | **0.8515** |
| known upper bounds | 2 (CMS (1.8) gives nothing better here) | method limit 1/2 | 2 | — |

Units: all are pure numbers (C⁺ dimensionless; the gap constant multiplies √p log p). Gain: C⁺(36/11) up by
0.0022 absolute (0.18 % relative); lim sup constant down by 0.0015 absolute (0.18 % relative).

Incumbent search (2026-11-26): 2024 survey arXiv 2411.05095 names CPdL as the latest; GitHub code search for
`"0.8358" prime`, `"1.17233"`, `"0.8531" prime` found nothing relevant. Lean incumbent for the explicit 22/25
(senamakel/cramer-rh) does not address C⁺.

## Test function

F̂ even, piecewise linear, F̂(j/40) = u_j (j = 0..119), F̂(3) = 0, u_j rational (in the JSON). So
F(x) = sinc(πx/40)² · P(x), P(x) = u₀/40 + (1/20) Σ_{j≥1} u_j cos(2π j x/40). Found by `lp2.py` (float LP; not trusted).

## How the checker certifies (`cert.py`, independent of `lp2.py`)

* F(0) = ∫F̂ and ∫_{|t|>1} F̂₊ are exact rationals (positive part of each linear segment in closed form; t = 1 is a knot).
* ‖F‖₁ is bounded **above** by:
  * [0, X], X = 19.5·40: cells of width 1; on each cell a degree-30 Chebyshev interpolant from Arb values, exact
    rational coefficients, interpolation error from Bernstein's inequality |F^{(k)}| ≤ (2π·3)^k sup|F|,
    sup|F| ≤ ∫|F̂| (rational), plus coefficient rounding error; ∫|p| exact via Arb-isolated real roots of p
    (cells with ambiguous roots are split).
  * tail x > X: P and sin²(πx/40) have period 40, so |F| ≤ sin²(πx/40)|P|/(π(k−½))² on period k, and
    Σ_{k≥K}(k−½)⁻² ≤ 1/(K−3/2): tail ≤ Q/(π²(K−3/2)), Q = ∫ over one period of sin²|P|, computed the same way.

## Controls (`controls.out`, 13/13 as expected)

| Control | Plant | Expected | Got |
|---|---|---|---|
| C1 | single hat, ‖F‖₁ = 1 exactly | bound ≥ 1 | bound ≥ 1 |
| C2 | same, tail term dropped (`CERT_PLANT_NOTAIL`) | bound < 1 | bound < 1 (tail term is live) |
| C3 | the two certificates | PASS | PASS |
| C4 | claim raised by 1e-3 | FAIL | FAIL |
| C6 | u₁ negated | FAIL | FAIL |
| C7 | independent numpy ‖F‖₁ on [0, 4000] | ≤ certified bound, gap < 1e-4 | yes |
| C8 | independent numpy ∫F̂₊ | agrees < 1e-9 | yes |
| C9 | hand case with a sign change (truth 1/4) | 1/4 | 1/4 |

Also: the old adaptive-Arb integrator and the new cell integrator agree on the hat to 12 digits (I0 = 0.488714334050).

The Bernstein band (σ = 2π·N·h) is not attacked by a plant at degree 30 (no visible effect there); the red-team
closed it on paper (REDTEAM.md item 3) and showed at degree 4 that an understated band does lower the bound.

## Hashes (SHA256SUMS)

```
e6b28ecd6cffc387d1c35feaaa216db679de321d914ed1ccb79ff5d41e8c483e  cert.py
47b193b455644072069f6bc4340c6d0b65b888f02a29f819f8bf8b82b9637e00  f_a3611_h40.json
e6e54791b2d05fb48b9bf4ced89b6be45ca109ddba41a581a0cee0f8adedc317  f_a4_h40.json
f27f4a78c4878ef6dbf9a762fe91a77df099b976f0c73e4f99f96233aef35e9f  controls.py
```

## Verify

```
pip install python-flint numpy          # flint 0.9.0 used
cd problems/rh_shortint/rung1
sha256sum -c SHA256SUMS
python3 -I cert.py f_a3611_h40.json 11987/10000 20    # exit 0
python3 -I cert.py f_a4_h40.json 11745/10000 20       # exit 0
python3 -I controls.py                                # 13/13, ~3 min
```

## Not done
- Larger LPs (h = 1/80, T > 3): float model suggests ≈ +0.0003 more at most; NOT ATTACKED.
- Explicit (every x ≥ 4) constant using C⁺(4) ≥ 1.1745: rung 2, not chosen.
