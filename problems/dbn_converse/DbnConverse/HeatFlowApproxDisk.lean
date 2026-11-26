import DbnConverse.HeatFlowNormLarge
import DbnConverse.HeatFlowRSFormula

/-!
# Heat-flow rung D4d-9 R7: `ApproxDisk X` with no heat-flow approximation hypothesis

The three named statements that
`approxDisk_of_ariasNorm` (D4d-9 R0, `HeatFlowAriasNorm.lean`) takes are now all theorems:

* `RSFormula` — the Riemann–Siegel integral formula (Titchmarsh 2.10.6): `RSForm.rsFormula` (D4d-8b, #592 + #599);
* `RSResidues` — its residue expansion: `Residues.rsResidues` (D4d-8a, #590);
* `AriasNorm` — the corrected Arias de Reyna bound `‖Q_⌊a⌋(u)‖ ≤ 1/2 + ariasB'(a, u)`: `NormLarge.ariasNorm`
  (D4d-9 R1–R6, #604–#609).

So HB's approximation lemma in the form D4c-5c consumes, `ApproxDisk X`, holds outright (`approxDisk_X`), and the
`Λ ≤ 0.13963` chain keeps only the hypotheses that do not concern the heat-flow approximation (`ZetaZeroFreeRight b`,
`HeadLemma X`, `RowScalarsAll`, `TopSimpleAttain`).

PROVED here (no hypotheses, standard axioms): `approxDisk_X`, `deBruijnNewmanConstant_le_heatFlow_of_rows'`.
-/

noncomputable section

namespace DbnConverse.HeatFlow.ApproxDiskX

open DbnConverse.HeatFlow

/-- **D4d-9 R7: HB's approximation lemma `ApproxDisk X` holds** (no hypotheses). -/
theorem approxDisk_X : Assembly.ApproxDisk PointBounds.X :=
  NormLarge.approxDisk_of_rs RSForm.rsFormula Residues.rsResidues

/-- D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` discharged: only `ZetaZeroFreeRight b`, `HeadLemma X`,
`RowScalarsAll` and `TopSimpleAttain` remain. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_rows' {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma PointBounds.X)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  NormLarge.deBruijnNewmanConstant_le_heatFlow_of_rs hb1 hb2 hb hhead RSForm.rsFormula Residues.rsResidues hs hk

end DbnConverse.HeatFlow.ApproxDiskX
