# xi_taylor: the Taylor coefficients γ(n) of Riemann's Ξ are positive, in Lean

Status (2026-10-23): **`XiTaylor.xiGamma_pos : 0 < JensenPolya.xiGamma n` for every `n`, unconditionally.**
No sorry, no new axioms. Scripted check: labkit lean-batch **PASS** at 5e0fb8f3 (`verdicts/VERDICT_lean-batch_5e0fb8f3.txt`).

`JensenPolya.xiGamma` is GORZ's γ(n) (Griffin–Ono–Rolen–Zagier, arXiv:1902.07321v2 eq. (1):
`(−1 + 4z²) Λ(1/2 + z) = Σ γ(n) z^{2n}/n!`), defined and fidelity-reviewed in `problems/jensen_polya`
(`gorz_unique`, review. Riemann's kernel `Φ(u) = Σ_n (2π²n⁴e^{9u} − 3πn²e^{5u}) exp(−πn²e^{4u})`
and `H_t(z) = ∫_0^∞ e^{tu²} Φ(u) cos(zu) du` are `DeBruijnNewman.Φ` and `DeBruijnNewman.H` from
`problems/debruijn_newman` ('s branch; Rodgers–Tao arXiv:1801.05914v3 §1), reused, not redefined.

Lake package on PNT+ `127b50e33f6033e2147921167a117af96d9ba4ea` (Lean `v4.35.0`, Mathlib `56a00585`, the
same pins as `problems/jensen_polya` and `problems/laguerre_polya`). It requires `../debruijn_newman` and
`../jensen_polya` by path; `lake-manifest.json` is hand-pinned (from laguerre_polya's) so that PNT+'s
Mathlib wins; debruijn_newman's Hurwitz git dependency (rh-lab d5991d3d) resolves as inherited.

## Theorems (namespace `XiTaylor`, file `XiTaylor/Basic.lean`)

| statement | Lean name |
|---|---|
| `moment k = ∫_0^∞ Φ(u) uᵏ du` (def) and **`0 < moment k`** for every `k` (Φ > 0 on [0, ∞), `DeBruijnNewman.Φ_pos`) | `moment`, `moment_pos` |
| `cosFam k z = ∫_0^∞ Φ(u) cos(zu) uᵏ du` (def); `(cosFam k)'' = −cosFam (k+2)` (differentiation under the integral, `DeBruijnNewman.hasDerivAt_family`) | `cosFam`, `deriv_deriv_cosFam` |
| `H_0^{(2n)} = (−1)ⁿ cosFam (2n)` | `iteratedDeriv_H_zero` |
| PNT+'s `riemannXi` = debruijn_newman's `xi`; `8 ξ(1/2 + w) = 64 H_0(−2iw)` | `xi_eq_riemannXi`, `xiShift_eq_H` |
| `ξShift^{(2n)}(0) = 64 · 4ⁿ · moment (2n)` | `iteratedDeriv_xiShift_eq` |
| **`γ(n) = 64 · 4ⁿ · n!/(2n)! · ∫_0^∞ Φ(u) u^{2n} du`** | `xiGamma_eq_moment` |
| **`0 < γ(n)` for every `n`** | `xiGamma_pos` |
| `ξ(1/2)` is real and positive | `riemannXi_half_pos` |
| `J^{d,n}_γ ≠ 0` for every `d, n` (removes the `≠ 0` side condition of `JensenPolya.isHyperbolic_jensenPoly_of_shift` and `isHyperbolic_jensenPoly_two_iff` for γ) | `jensenPoly_xiGamma_ne_zero` |

Sanity of the constant (not a proof, a reading): `n = 0` gives `γ(0) = 64 ∫_0^∞ Φ = 64 H_0(0) = 8 ξ(1/2)`,
which agrees with `JensenPolya.Controls.xiGamma_zero : xiGamma 0 = 8 (ξ(1/2)).re` (used in
`riemannXi_half_pos`).

## Not proved here

* **The Turán inequalities `γ(n)² ≥ γ(n−1) γ(n+1)`** (Csordas–Norfolk–Varga 1986). With the moment formula
  they are `μ_{2n}² ≥ (2n−1)/(2n+1) · μ_{2n−2} μ_{2n+2}` for `μ_k = moment k`. Cauchy–Schwarz gives only
  the opposite inequality `μ_{2n}² ≤ μ_{2n−2} μ_{2n+2}`, so the factor `(2n−1)/(2n+1) < 1` is the whole
  content; CNV's proof needs fine properties of Φ (sign of `(Φ'(u)/u)'`-type expressions), none of which
  are formalized. Not cheap; left open. Degree-2 hyperbolicity of `J^{2,n}_γ` therefore stays open here
  (`JensenPolya.isHyperbolic_jensenPoly_two_iff` would convert it).
* Hyperbolicity of any particular `J^{d,n}_γ`, GORZ Theorems 1–2.

## Checks

```
lake build                                   # XiTaylor + DeBruijnNewman + JensenPolya + PNT+ files
python3 controls/gen_audit.py                # regenerates AxiomAudit.lean and names.txt (15 names)
lake env lean AxiomAudit.lean                # 15 names on the 3 standard axioms; Plants.* must be flagged
lake env lean PlantedSorry.lean              # must be flagged (sorryAx)
bash controls/statement_plant.sh             # 10 wrong statements red as a set of names; true forms green
```

Results: labkit `lean-batch` at 5e0fb8f3: **PASS** (14 checks, 4 planted controls red, 22 self-plants
caught): build; 15 names on propext, Classical.choice, Quot.sound only; `Plants.plant_sorry` and
`Plants.plant_axiom` flagged; `PlantedSorry.lean` flagged; statement plant 10 of 10 red, true forms green;
leanchecker replay of XiTaylor.Basic and the 9 DeBruijnNewman, 7 JensenPolya and 2 Hurwitz modules as built on
this Mathlib, plus the kernel plant (red). The per-module replay does not re-check PNT+ or Mathlib.

Statement plant (`controls/statement_plant.out`): `γ(n) < 0`; the constant 32 for 64; `2ⁿ` for `4ⁿ`; the odd
moment; a negative moment; the sign `(−1)ⁿ` dropped; `8 H_0` for `64 H_0`; an odd derivative equal to a
positive moment; `ξ(1/2) < 0`; `J^{d,n}_γ = 0`. All ten red as a set; the true forms green.

## Incumbents (2026-10-23)

| statement | Mathlib v4.35.0 (56a00585) | PNT+ 127b50e | TauCeti b4b3ce57 | openai/math 1581d4cb | formal-conjectures 7f2c2ec | rh-lab | this package |
|---|---|---|---|---|---|---|---|
| γ(n) > 0 / Ξ's Taylor coefficients positive / ξ(1/2) > 0 | none (no `riemannXi` in Mathlib) | none: its `riemannXi` lemmas are `_zero`, `_one_sub`, `_nontrivial`, `_eq_mul_completedRiemannZeta`, entire-of-order-1 and Hadamard forms | none (no ξ) | none (ξ appears only in a Siegel-zero log-derivative file) | none (no ξ) | jensen_polya: only under RH (`xiGamma_zero_mul_xiGamma_pos_of_RH`), README lists γ(n) > 0 as open | **here** |
| moments of Φ, Φ > 0 | none | none | none | none | none | debruijn_newman `Φ_pos` (used); laguerre_polya `K t k z` (same integral family, separate package) | `moment_pos` |
| Turán inequalities for γ | none (`Turán` hits are graph theory) | none | none | none | none | none | not done |

BLIND: open Mathlib/PNT+ pull requests, Zulip, repositories other than those named. A web search
(2026-10-23, "Lean 4 formalization Riemann Xi Taylor coefficients positive Φ kernel") found nothing relevant.

Source of the mathematics: Pólya 1927 / Csordas–Norfolk–Varga 1986 write Ξ(t) = 2∫_0^∞ Φ(u) cos(tu) du and
read off positive Taylor coefficients `b_m = ∫ Φ(u) u^{2m}/(2m)!`; GORZ §1 states γ(n) > 0 citing this.
