# mills_uncond: Mills' theorem with no hypothesis

Local cloud build 2026-11-26: PASS (Lean 4.35.0, Mathlib 56a00585 via Sidon 735de6d).

- `MillsUncond.eventually_prime_interval_two_thirds`: for every C > 0, every large x has a prime in [x - C x^{2/3}, x].
  Rescales the detector step of TomasOrtega/Sidon's `exists_primeIntervalBound_two_thirds` (constant 128).
- `MillsUncond.eventually_prime_between_cubes`: a prime between n^3 and (n+1)^3 for all large n.
- `MillsUncond.mills_exists'`, `MillsUncond.mills_exists_least`: formal-conjectures `Mills.exists'` and
  `Mills.exists_least`, no RH.

Third-party: `Sidon` (lake dependency, Apache-2.0, github.com/TomasOrtega/Sidon at 735de6d);
`MillsUncond/Vendor/{Defs,Construction,Least}.lean` copied from ryankalfus/rh-mills-cubes-lean 68bb40d
(Apache-2.0, LICENSE-ryankalfus), import paths changed only. Defs copies formal-conjectures (Apache-2.0).

Audit (`audit/`): all four theorems depend on [propext, Classical.choice, Quot.sound] only. Planted controls go red:
a `sorry` shows `sorryAx`, an added axiom shows `plant_ax`. `audit/Audit.lean` also elaborates the two formal-conjectures
statements against our theorems. `IsMills`/`IsMinMills` lines match formal-conjectures main (grep -F, 2026-11-26).
Files checked: `audit/hashes.txt`.

Scripted check: lean-batch PASS at 97946a9a (`verdicts/VERDICT_lean-batch_97946a9a.txt`). Per-module replay covers this package. Full kernel replay of the whole MillsUncond.Main closure (6093 modules: Sidon incl. its vendored RiemannGaussian, Mathlib, core) PASS at 6433bf89 with KPLANT red (`verdicts/VERDICT_lean-batch_6433bf89.txt`). Second kernels: nanoda 0.4.19 (70210 declarations) and con-leche --verified (68015) accept the export of the four theorems' whole closure, both reject the sorry and axiom plants; component axiom census PASS (`second_kernel/VERDICT.md`).
Not covered: Mills' digits (`mem_Ioo`, `lower_bound_of_RH`) still need RH.
