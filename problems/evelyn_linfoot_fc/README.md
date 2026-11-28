# evelyn_linfoot_fc: Evelyn–Linfoot 1931 in formal-conjectures' exact wording

Status: builds on Lean v4.35.0 / Mathlib 56a00585 (lean_classics' pins); `#print axioms` on every audited name shows
only `propext, Classical.choice, Quot.sound`. lean-batch **PASS** at `0e887513`
(`verdicts/VERDICT_lean-batch_0e887513.txt`: build, 9 audited names on the standard axioms, planted sorry/axiom and
kernel plant red, replay 4 of 4). The next commit adds only this verdict and README/STATUS text.
**Unconditional**: no RH, no zero certificate, no grh-lean.

```lean
theorem Erdos969.erdos_969.variants.evelyn_linfoot :
    ¬(fun x => |squarefreeCountingError x|) =o[atTop]
      (fun x : ℕ => (x : ℝ) ^ (1 / 4 : ℝ))
-- squarefreeCounting x = ((Finset.Icc 1 x).filter Squarefree).card
-- squarefreeCountingError x = (squarefreeCounting x : ℝ) - 6 / Real.pi ^ 2 * x
```

This is, token for token, the statement in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/969.lean`, commit `ea8e3e19`, category research solved, proof `sorry`), with their
definitions `squarefreeCounting`, `squarefreeCountingError` and the test `squarefreeCounting_ten` copied verbatim
(Apache-2.0, The Formal Conjectures Authors) into `EvelynLinfootFC/Defs.lean`. formal-conjectures is on another
toolchain and cannot be imported, so the copy is checked by `controls/evelyn_linfoot_fc_fidelity.py`.

## Proof (`EvelynLinfootFC/Mellin.lean`, `EvelynLinfootFC/Main.lean`)

Assume `E(n) = o(n^{1/4})`. Let `G(s) = ∫_1^∞ E(⌊t⌋) t^{-s-1} dt` (Mathlib's `mellin`).

1. `mul_G_eq`: `s G(s) = ζ(s)/ζ(2s) − (6/π²) ζ(s)` on `Re s > 1` (Mathlib `LSeries_eq_mul_integral` on the coefficients
   `μ(n)² − 6/π²`, and `LeanClassics.SquarefreeLSeries.LSeries_moebius_sq`).
2. `differentiableAt_G`: `G` is holomorphic on `Re s > 1/4` (`mellin_differentiableAt_of_isBigO_rpow`).
   `norm_G_le` + `exists_bound`: for every `η > 0` there is `B` with `‖G(s)‖ ≤ B/σ + η/(σ − 1/4)`.
3. `identity`: `ζ(s)(1 − (6/π²)ζ(2s)) = ζ(2s) · s G(s)` on `U = {Re s > 1/4, Im s > 0}` (identity theorem; `U` is
   convex and avoids `s = 1` and `s = 1/2`).
4. Take a zero `ρ` of ζ with `Re ρ = 1/2`, `Im ρ > 0` (Hardy's theorem, `LeanClassics.riemannZeta_zeros_on_critical_line_infinite`;
   `Im ρ ≠ 0` since ζ has no zero in `(0, 1)`, `LeanClassics.RealZeros`).
   * `caseB`, `ζ(ρ/2) ≠ 0`: at `s = ρ/2 + ε` the left side of (3) tends to `ζ(ρ/2)`, the right side is
     `≤ 2Cε · M · (4B + η/ε) = 8BCMε + 2CMη` (ζ Lipschitz at its zero ρ). Pick `η`, then `ε`: contradiction.
   * `caseA`, `ζ(ρ/2) = 0`: functional equation gives the zero `T ρ = conj(1 − ρ/2)` (`Re = 3/4`). For any zero `w`
     with `1/2 < Re w < 1`, `Im w > 0`, (3) at `s = w/2` forces `ζ(w/2) = 0`, so `T w` is again such a zero, and
     `‖T w − 2/3‖ = ‖w − 2/3‖/2`. Zeros accumulate at `2/3`; ζ is analytic on the connected set `ℂ \ {1}`, so
     ζ ≡ 0 there, contradicting `ζ(2) = π²/6`.

The classical proofs (Evelyn–Linfoot 1931; Titchmarsh-style Landau arguments) split on RH; the case split here is on
`ζ(ρ/2)` instead, which removes the need for any numerical zero.

## Incumbents (comparative claim, per the contract)

| who | what | status |
|---|---|---|
| Evelyn–Linfoot 1931 | `E(x) = Ω(x^{1/4})` | the mathematics (on paper) |
| Moser–MacLeod 1966 (FC's reference) | elementary/other treatments of `E(x)` | on paper |
| formal-conjectures `erdos_969.variants.evelyn_linfoot` (ea8e3e19) | the statement | `sorry` |
| senamakel (RH⇒ upper bounds), lean-genius (numerics), plby/lean-proofs | searched 2026-11-26 (FC_TARGETS.md row 7) | no Ω proof found (a miss is not proof of absence; re-run the code search before the FC link PR) |
| this package | the FC statement, proved | build + audit below |

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements | `bash controls/plant_evelyn_linfoot_fc.sh` | `RED AS PLANTED` (errors at exactly lines 7, 11, 15) |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/evelyn_linfoot_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 6 planted edits |
