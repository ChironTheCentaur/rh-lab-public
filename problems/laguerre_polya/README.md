# laguerre_polya: the Laguerre–Pólya class and Pólya's up-set theorem for H_t, in Lean

Status (2026-10-23): **`LaguerrePolya.mem_deBruijnNewmanSet_of_le` proved**: if every zero of `H_{t₀}` is
real and `t₀ ≤ t`, then every zero of `H_t` is real; equivalently `IsUpperSet deBruijnNewmanSet`
(`isUpperSet_deBruijnNewmanSet`). No sorry, no new axioms; no Hurwitz theorem is used. Scripted check:
labkit lean-batch **PASS** at 5f4ba49c (`verdicts/VERDICT_lean-batch_5f4ba49c.txt`).

Lake package on PNT+ `127b50e33f6033e2147921167a117af96d9ba4ea` (Lean `v4.35.0`, Mathlib `56a00585`, the same
pins as `problems/jensen_polya`; PNT+ supplies the Hadamard factorization). It requires
`../debruijn_newman` by path; those files (H_t, Φ, the heat equation; and #72) build unchanged against
this Mathlib (`lake-manifest.json` pins Mathlib from PNT+, not debruijn_newman's 51e6992e).

Sources: Rodgers–Tao, arXiv:1801.05914v3 §1 (H_t, Λ, and "if H_{t₀} has only real zeros then so does
H_t for t > t₀", attributed there to Pólya / de Bruijn); de Bruijn 1950, *The roots of trigonometric
integrals*, Theorem 13; Pólya 1927 for the operator e^{−tD²}.

## Definitions (namespace `LaguerrePolya`)

| name | meaning |
|---|---|
| `RealRooted p` | `p : ℝ[X]` is `0`, or every complex zero of `p` is real (from jensen_polya) |
| `IsLaguerrePolya f` | `f : ℂ → ℂ` is a locally uniform limit on ℂ, along a nontrivial filter, of real-rooted real polynomials (Pólya's closure definition of 𝓛-𝓟; here the zero function is included and theorems that need `f ≢ 0` assume it) |
| `NormMonoIm f` | `‖f(x+iy)‖ ≤ ‖f(x+iy')‖` whenever `\|y\| ≤ \|y'\|` |
| `K t k z` | `∫_0^∞ e^{tu²} Φ(u) cos(zu) u^k du` |
| `Hq t q z` | `∫_0^∞ e^{tu²} Φ(u) cos(zu) q(u²) du` for `q : ℝ[X]`; `Hq t 1 = H t` |

## Theorems

| statement | Lean name | file |
|---|---|---|
| Laguerre: `p' − r p` real-rooted (r real) | `RealRooted.derivative_sub_C_mul` (copied from jensen_polya) | Poly.lean |
| `p − a p''` real-rooted for `a ≥ 0` (`1 − aD² = (1 − √a D)(1 + √a D)`) | `RealRooted.sub_C_mul_derivative_derivative` | Poly.lean |
| `1 − X²/b` real-rooted for `b > 0`; products | `realRooted_one_sub_C_mul_X_sq`, `realRooted_prod` | Poly.lean |
| real-rooted ⇒ `‖p(x+iy)‖` monotone in `\|y\|` | `RealRooted.norm_aeval_mono` (from jensen_polya) | Poly.lean |
| members of the class are entire, satisfy `NormMonoIm` | `IsLaguerrePolya.differentiable`, `IsLaguerrePolya.normMonoIm` | Class.lean |
| `NormMonoIm` passes to pointwise limits | `NormMonoIm.of_tendsto` | Class.lean |
| entire, `≢ 0`, `NormMonoIm` ⇒ only real zeros (identity theorem, no Hurwitz) | `NormMonoIm.im_eq_zero`, `IsLaguerrePolya.im_eq_zero` | Class.lean |
| class closed under `f ↦ f − a f''`, `a ≥ 0` (Weierstrass on derivatives) | `IsLaguerrePolya.sub_smul_deriv_deriv` | Class.lean |
| even entire `f` is `G(z²)` with `G` entire | `exists_comp_sq_of_even` | Product.lean |
| **even entire `f` with `‖f z‖ ≤ exp(K(1+‖z‖²)^ρ)`, `0 ≤ ρ < 1`, `f(0)` real and `≠ 0`, only real zeros, is in the class** (PNT+ Hadamard, genus 0, on `G`) | `isLaguerrePolya_of_even` | Product.lean |
| `Φ(u) > 0` for `u ≥ 0`; `H_t(0) > 0` real | `Φ_pos`, `H_zero_ne`, `H_zero_im` | Flow.lean |
| `‖H_t z‖ ≤ exp(K(1+‖z‖²)^{3/4})` (order < 2) | `norm_H_le` | Flow.lean |
| `∂_z² Hq t q = −Hq t (X q)`, so `Hq t q − a ∂_z² Hq t q = Hq t ((1 + aX) q)` | `deriv_deriv_Hq`, `Hq_step` | Flow.lean |
| `Hq t ((1 + (s/n)X)ⁿ) z → H_{t+s}(z)` for `s ≥ 0` (dominated convergence) | `tendsto_Hq` | Flow.lean |
| `t ∈ deBruijnNewmanSet` ⇒ `H_t` in the class | `isLaguerrePolya_H` | Flow.lean |
| **t₀ ∈ deBruijnNewmanSet, t₀ ≤ t ⇒ t ∈ deBruijnNewmanSet** | `mem_deBruijnNewmanSet_of_le`, `isUpperSet_deBruijnNewmanSet` | Flow.lean |
| `Λ < t` (EReal) ⇒ `t ∈ deBruijnNewmanSet` | `mem_deBruijnNewmanSet_of_constant_lt` | Flow.lean |
| controls: `1 − z²` in the class, `1 + z²` not; `X² + 1` not real-rooted; `1 + z²` not `NormMonoIm` | `Controls.*` | Controls.lean |

Proof route: `H_{t₀}` (even, entire, order < 2, positive at 0, real zeros by hypothesis) is the limit of the
partial Hadamard products `H_{t₀}(0) ∏ (1 − z²/a)` (a > 0), so it is in the class. On the Fourier side
`1 − aD²` multiplies the weight by `1 + au²`, so `Hq t₀ ((1 + (s/n)X)ⁿ) = (1 − (s/n)D²)ⁿ H_{t₀}` is in the
class; as `n → ∞` it tends pointwise to `H_{t₀+s}` because `(1 + su²/n)ⁿ ≤ e^{su²}`. `NormMonoIm` survives
the pointwise limit and, with `H_t(0) ≠ 0`, forces real zeros.

## Not proved here

* Closedness of `deBruijnNewmanSet` (Newman's "real zeros iff t ≥ Λ") and the assembly Λ ≤ 0 ⇒ RH: other packages. (The pointwise-limit route used here would also give closedness from continuity of t ↦ H_t(z),
  without Hurwitz.)
* That the class as defined equals the Hadamard-product description (the Laguerre–Pólya theorem); only the
  direction needed (`isLaguerrePolya_of_even`, even functions of order < 2) is here.
* Λ finite, Λ ≤ 1/2 (de Bruijn), Λ ≥ 0 (Rodgers–Tao).

## Checks

```
lake build                                   # 5 modules + DeBruijnNewman + PNT+ Hadamard files
python3 controls/gen_audit.py                # regenerates AxiomAudit.lean and names.txt (69 names)
lake env lean AxiomAudit.lean                # 69 names on the 3 standard axioms; Plants.* must be flagged
lake env lean PlantedSorry.lean              # must be flagged (sorryAx)
bash controls/statement_plant.sh             # 12 wrong statements red as a set of names; true forms green
```

Results: labkit `lean-batch` at 5f4ba49c: **PASS** (14 checks, 4 planted controls red, 22 self-plants
caught): build; 69 names on propext, Classical.choice, Quot.sound only; `Plants.plant_sorry` and
`Plants.plant_axiom` flagged; `PlantedSorry.lean` flagged; statement plant RED AS PLANTED 12 of 12 with the
true forms GREEN (`controls/statement_plant.out`); leanchecker replay of the 5 LaguerrePolya modules AND the
7 DeBruijnNewman modules as built on this Mathlib, plus the kernel plant (red). The per-module replay does
not re-check PNT+ or Mathlib.

## Incumbents (2026-10-23)

| statement | Mathlib v4.35.0 and master 4dc4384 | PNT+ 127b50e | TauCeti f2abc166 | openai/math 1581d4cb | rh-lab | this package |
|---|---|---|---|---|---|---|
| Laguerre–Pólya class, real-rooted polynomial closure under `1 − aD²` | none (grep `Laguerre`, `Pólya`/`Polya`, `realRooted`, `multiplier sequence`: 0 Lean hits) | none | none | none | jensen_polya: `RealRooted`, Laguerre `p' − rp` (reused) | **here** |
| Hadamard factorization | none | `hadamard_factorization_of_order` (used) | — | — | used by jensen_polya | used |
| Hurwitz's theorem | none | none | `TauCeti.hurwitz_forall_ne` (Analysis/Complex/Conformal/Hurwitz.lean) | uses TauCeti's | problems/hurwitz | not needed |
| Pólya / de Bruijn up-set for H_t | none | none | none | none | debruijn_newman README lists it as not done | **here** |

BLIND: open Mathlib/PNT+ pull requests, Zulip, and repositories other than those named.
