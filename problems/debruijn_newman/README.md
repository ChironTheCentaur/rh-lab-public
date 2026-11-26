# debruijn_newman: the de Bruijn–Newman family H_t and RH ⇒ Λ ≤ 0, in Lean

Pin (2026-11-04): Mathlib `56a00585` (Lean `v4.35.0`), moved by `labkit.pinbump` from `51e6992e` / `v4.33.0-rc2`
with source bytes unchanged; lean-batch PASS `verdicts/VERDICT_lean-batch_9f0ffb0a.txt`. The status text below
describes the old pin.

Status (2026-10-23): all 9 modules build (Heat.lean, Assembly.lean and Closed.lean added 2026-10-23 on Mathlib `51e6992e` (Lean `v4.33.0-rc2`, the Mathlib that
lean_classics inherits from zeta23); dependencies: Mathlib and rh-lab's `problems/hurwitz` (d5991d3d, same Mathlib). No sorry, no admit, no new axioms;
`#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` for the 49 audited names
(`AxiomAudit.lean`). The scripted check: lean-batch PASS at f6715228 (`verdicts/VERDICT_lean-batch_f671522.txt`:
build, audit with plants, planted-sorry audit, DBNPlant 16 of 16 red, leanchecker replay of all 9 modules
plus the kernel plant, source scan).

Prior art searched 2026-10-23 (shallow clones, grep for Bruijn/Newman/Φ-kernel/ξ-as-Fourier-integral):
Mathlib master, PrimeNumberTheoremAnd, TauCeti, openai/math, anthropics/zeta-23-lean, rh-lab. None
formalizes H_t, Λ, or Riemann's formula ξ(1/2 + iz/2) = 8∫_0^∞ Φ(u) cos(zu) du. (TauCeti's
`NumberTheory/LSeries/Newman/*` is Newman's short proof of the PNT, a different Newman.)

## Definitions (namespace `DeBruijnNewman`)

| name | definition |
|---|---|
| `Φ u` | `∑' n : ℕ, (2π²(n+1)⁴e^{9u} − 3π(n+1)²e^{5u}) · exp(−π(n+1)²e^{4u})`, i.e. Φ(u) = ∑_{n≥1}(2π²n⁴e^{9u} − 3πn²e^{5u})e^{−πn²e^{4u}} |
| `H t z` | `∫ u in Ioi 0, (e^{tu²} Φ(u) : ℂ) * Complex.cos (z * u)`, i.e. H_t(z) = ∫_0^∞ e^{tu²}Φ(u)cos(zu)du, t ∈ ℝ, z ∈ ℂ |
| `xi s` | `s(s−1)/2 · completedRiemannZeta₀ s + 1/2` (entire; equals s(s−1)/2·π^{−s/2}Γ(s/2)ζ(s) off s = 0, 1, `xi_eq_completed`) |
| `deBruijnNewmanSet` | `{t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0}` |
| `deBruijnNewmanConstant` | `sInf ((↑) '' deBruijnNewmanSet : Set EReal)`. Taken in `EReal` so no junk value enters: it is ⊤ if the set is empty and ⊥ if the set is unbounded below. That it is a finite real (de Bruijn 1950: ≤ 1/2; Newman 1976: > −∞) is NOT proved here. |

Notation and normalisation are those of Rodgers–Tao, "The de Bruijn–Newman constant is non-negative",
arXiv:1801.05914v3 (pdf sha256 e9506383…), §1 equations (1)-(4): H_0(z) = (1/8) ξ(1/2 + iz/2),
ξ(s) = s(s−1)/2 π^{−s/2} Γ(s/2) ζ(s), Φ as above, H_t(z) = ∫_0^∞ e^{tu²} Φ(u) cos(zu) du (checked
against the pdf 2026-10-23).

## Theorems

| statement | Lean name | file |
|---|---|---|
| Φ is even: Φ(−u) = Φ(u) | `Φ_neg` | Even.lean |
| theta functional equation as a(−u) = a(u), a(u) = e^u θ(e^{4u}) | `a_neg` | Even.lean |
| Mellin identity: ∫_0^∞ x^{s/2−1} G(x) dx = s(s−1)/2 · Λ(s) for 1 < Re s, G(x) = ∑_{n≥1}(2π²n⁴x² − 3πn²x)e^{−πn²x}, Λ = `completedRiemannZeta` | `integral_G` | Mellin.lean |
| ∫_ℝ Φ(u) e^{(2s−1)u} du = s(s−1)/2 · Λ(s) / 4 for 1 < Re s | `integral_Φ_mul_exp` | Line.lean |
| \|Φ(u)\| ≤ 480 exp(−(π/2)e^{4\|u\|}) for all u | `abs_Φ_le` | Entire.lean |
| e^{tu²} e^{K\|u\|} \|Φ(u)\| ≤ C e^{−u²} (explicit C) for all t, K | `master_bound` | Entire.lean |
| the integral defining H_t(z) converges absolutely, every t, z | `integrable_H` | Entire.lean |
| every H_t is entire | `differentiable_H` | Entire.lean |
| H_t(−z) = H_t(z) | `H_neg` | Constant.lean |
| H_t(z̄) = conj H_t(z) (so H_t is real on ℝ) | `H_conj` | Heat.lean |
| ∂_z H_t(z) = −∫_0^∞ e^{tu²}Φ(u) u sin(zu) du; ∂_z² H_t(z) = −∫_0^∞ e^{tu²}Φ(u) u² cos(zu) du | `hasDerivAt_H`, `deriv_deriv_H` | Heat.lean |
| **backward heat equation** ∂_t H_t(z) = −∂_z² H_t(z), every t ∈ ℝ, z ∈ ℂ | `hasDerivAt_H_time` | Heat.lean |
| **H_0(z) = ξ((1 + iz)/2)/8 for every z ∈ ℂ** | `H_zero_eq` | Constant.lean |
| RH ↔ every zero of ξ has real part 1/2 (Mathlib's `RiemannHypothesis`, Mathlib only) | `riemannHypothesis_iff_xi_zeros` | Constant.lean |
| **RH ↔ every zero of H_0 is real** | `riemannHypothesis_iff_H_zero_real_zeros` | Constant.lean |
| RH ↔ 0 ∈ deBruijnNewmanSet | `riemannHypothesis_iff_zero_mem_deBruijnNewmanSet` | Constant.lean |
| **RH ⇒ Λ ≤ 0** | `deBruijnNewmanConstant_le_zero` | Constant.lean |
| Φ(u) > 0 for u ≥ 0 (each term of the series is positive there) | `Φ_pos` | Closed.lean |
| H_t(0) = ∫_0^∞ e^{tu²}Φ(u) du > 0, so H_t ≢ 0, every t | `H_zero_pos`, `H_zero_ne_zero` | Closed.lean |
| H_s → H_t locally uniformly on ℂ as s → t | `tendstoLocallyUniformly_H` | Closed.lean |
| **the de Bruijn–Newman set is closed** (Hurwitz's theorem, `Hurwitz.im_eq_zero_of_tendstoLocallyUniformly` from `problems/hurwitz`, rh-lab main d5991d3d | `isClosed_deBruijnNewmanSet` | Closed.lean |
| the set, if nonempty and bounded below, contains its infimum | `csInf_mem_deBruijnNewmanSet` | Closed.lean |
| **Λ ≤ 0 ⇒ RH (and RH ⇔ Λ ≤ 0) given only the up-set hypothesis** (closedness discharged) | `riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet`, `riemannHypothesis_iff_deBruijnNewmanConstant_le_zero_of_upSet` | Closed.lean |
| **Λ ≤ 0 ⇒ RH, given the up-set and closedness as hypotheses** (`hup`, `hcl`) | `riemannHypothesis_of_deBruijnNewmanConstant_le_zero` | Assembly.lean |
| RH ⇔ Λ ≤ 0, given the same two hypotheses | `riemannHypothesis_iff_deBruijnNewmanConstant_le_zero` | Assembly.lean |

Proof route: Φ = (B'' − B)/8 with B(u) = ∑ e^u e^{−πn²e^{4u}} (termwise derivatives, locally uniform
bounds); e^u θ(e^{4u}) = e^u + 2B is even by Mathlib's `evenKernel_functional_equation`, so Φ is even.
The Mellin identity is Euler's integral term by term (`hasSum_integral_of_summable_integral_norm`). For
Im z < −1 the line integral splits by evenness into 2H_0(z); both sides are entire, so the identity
theorem extends H_0(z) = ξ((1+iz)/2)/8 to ℂ.

## Not proved here (what is left)

* **Λ ≤ 0 ⇒ RH.** Assembly.lean proves it with two inputs as explicit hypotheses: `hup`, the set is an
  up-set (if H_t has only real zeros so does H_{t'} for t' > t; Rodgers–Tao §1 attribute this to Pólya),
  and `hcl`, the set is closed. Closedness is now proved (`isClosed_deBruijnNewmanSet`, Closed.lean,
  via Hurwitz), and `riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet` takes only `hup`. The
  up-set property is NOT proved, so the unconditional converse is not proved.
* Λ is a finite real: de Bruijn's Λ ≤ 1/2 and Newman's Λ > −∞ (1976).
* Rodgers–Tao (2020) Λ ≥ 0, and Polymath 15's Λ ≤ 0.22.

## Checks

```
lake build                                  # 8 modules
lake env lean AxiomAudit.lean               # 49 names on the 3 standard axioms; Plants.* must be flagged
lake env lean PlantedSorry.lean             # must be flagged (sorryAx)
lake env lean controls/DBNPlant.lean        # exactly the 16 lines marked FAIL must error
```

Mathlib at this pin has no Hurwitz theorem, Rouché theorem, argument principle or Hadamard factorization
for general entire functions. Hurwitz's theorem (zero-location forms) is taken from the rh-lab package
`problems/hurwitz` (a lake `git` dependency pinned to rh-lab d5991d3d, `subDir = "problems/hurwitz"`, same
Mathlib); its own lean-batch PASS is `problems/hurwitz/verdicts/VERDICT_lean-batch_45c91df8.txt`. The
per-module replay here re-checks this package's modules only, not that dependency. The remaining step
toward Λ ≤ 0 ⇒ RH is Pólya's up-set (Laguerre–Pólya class machinery).
