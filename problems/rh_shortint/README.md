# rh_shortint: the Carneiro–Milinovich–Soundararajan constant C⁺(A), certified bounds

**A Python certificate in exact rational and Arb ball arithmetic, not a Lean proof.** The bounds on C⁺(A) are
unconditional; the prime-gap consequence uses CMS's theorem and is **conditional on RH**. The text below is copied
from `rung1/RESULT.md` and `rung3/RESULT.md` (machine-written numbers, not retyped); those files have the method,
the controls and the hashes. An independent red-team of both rungs is in `REDTEAM.md`.

## Lower bounds (rung 1: a better test function)

C⁺(A) is Carneiro–Milinovich–Soundararajan's extremal constant (arXiv 1708.04122 eq. (1.3)):
C⁺(A) = sup over even continuous real F ∈ L¹, F ≠ 0, of (F(0) − A ∫_{[−1,1]ᶜ} F̂(t)₊ dt)/‖F‖₁.

* **C⁺(36/11) ≥ 1.1987**  (certified J(F) ≥ [1.19870948098 +/- 3.75e-12] for the F in `f_a3611_h40.json`)
* **C⁺(4) ≥ 1.1745**  (certified J(F) ≥ [1.17454235626 +/- 3.78e-12] for the F in `f_a4_h40.json`)

Consequence, by CMS Theorem 3 / Corollary 4 (C⁺ is non-increasing and B ≤ 36/11, so C⁺(B) ≥ C⁺(36/11)):
assuming RH, lim sup (p_{n+1} − p_n)/(√p_n log p_n) ≤ 1/C⁺(B) **< 0.8343**, and for α ≥ 0 the CMS Theorem 3
infimum is < 0.8343 (1 + 2α). This is CMS's theorem with a better test function, exactly as Chirre–Pereira–de Laat used it.

### Every known value of the compared quantity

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

## Upper bounds (rung 3: where the CMS method stops)

* **C⁺(36/11) ≤ 1.2477**  (certified sup|G| ≤ [1.24765990517 +/- 2.88e-12], G from `gd_a3611.json`)
* **C⁺(4) ≤ 1.2277**  (certified sup|G| ≤ [1.22761707995 +/- 1.59e-12], G from `gd_a4.json`)

Together with rung 1: **1.1987 ≤ C⁺(36/11) ≤ 1.2477** and **1.1745 ≤ C⁺(4) ≤ 1.2277**.

Meaning: Carneiro–Milinovich–Soundararajan's route bounds the RH prime-gap lim sup by 1/C⁺(B) with B the
short-interval Brun–Titchmarsh constant. At Iwaniec's B = 36/11 no choice of test function can give a constant
below 1/1.2477 = **0.8015**; with the explicit Montgomery–Vaughan B = 4 none can go below 1/1.2277 = **0.8145**.
Our certified constant 0.8343 is therefore within 0.033 (absolute) of the method's floor at B = 36/11. Going much
lower needs a better B (sieve) or a different method, not a better test function. This is a statement about the
method, not about primes.

## How to check

Rung 1:

```
pip install python-flint numpy          # flint 0.9.0 used
cd problems/rh_shortint/rung1
sha256sum -c SHA256SUMS
python3 -I cert.py f_a3611_h40.json 11987/10000 20    # exit 0
python3 -I cert.py f_a4_h40.json 11745/10000 20       # exit 0
python3 -I controls.py                                # 13/13, ~3 min
```

Rung 3:

```
pip install python-flint numpy
cd problems/rh_shortint/rung3 && sha256sum -c SHA256SUMS
python3 -I cert_dual.py gd_a3611.json 12477/10000 10     # exit 0, ~70 s
python3 -I cert_dual.py gd_a4.json 12277/10000 10        # exit 0
python3 -I controls_dual.py gd_a3611.json 1.2477 1.1987  # 9/9, ~3 min
python3 -I controls_dual.py gd_a4.json 1.2277 1.1745     # 9/9
```

`model/` holds the float LP that found the test functions (`lp2.py`, `dual_lp*.py` likewise); it is not trusted and
nothing above depends on it.
