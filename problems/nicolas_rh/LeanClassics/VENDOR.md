# Vendored LeanClassics files

Copied from `problems/lean_classics/LeanClassics/` (first at rh-lab commit a74dc2d9 on Lean v4.33.0-rc2; since
2026-11-05 both packages are on Lean v4.35.0 / Mathlib 56a00585, this one via `problems/robin1984_v435`, and
`Gronwall.lean` and `Robin.lean` were re-copied from the ported lean_classics). The table is recomputed from the files. Every file below except `MertensThird.lean` is byte-identical to its source;
`controls/vendor_check.sh` re-checks that. `MertensThird.lean` is a replacement: same theorem name and type
(`LeanClassics.MertensThird.tendsto_prod_div_log`), proved from the PNT+ fork's `Mertens.E₃.bound''`.

| file | sha256 | source sha256 |
|---|---|---|
| LeanClassics/EulerGammaBounds.lean | 97fb3133bb370759 | 97fb3133bb370759 |
| LeanClassics/Extraordinary.lean | 6f4ccb4266357248 | 6f4ccb4266357248 |
| LeanClassics/ExtraordinaryCerts.lean | ecce16b856e48fe8 | ecce16b856e48fe8 |
| LeanClassics/ExtraordinaryDefs.lean | 0d2004eccd6fe6d0 | 0d2004eccd6fe6d0 |
| LeanClassics/Gronwall.lean | efd19be5f726763a | efd19be5f726763a |
| LeanClassics/MertensThird.lean | 8550a58e783ffa1f | f1ad5be761e9423a |
| LeanClassics/Robin.lean | cf614d0cb164611d | cf614d0cb164611d |
| LeanClassics/RobinCheck.lean | a1b264ff20a70e64 | a1b264ff20a70e64 |
| LeanClassics/RobinFinite.lean | 29ef1515b44975c3 | 29ef1515b44975c3 |
| LeanClassics/RobinFiniteA.lean | 872e29cbe0d258aa | 872e29cbe0d258aa |
| LeanClassics/RobinFiniteB.lean | 1a4c5c4cea4ec5e1 | 1a4c5c4cea4ec5e1 |
| LeanClassics/RobinFiniteC.lean | 62a47ed94ed5f469 | 62a47ed94ed5f469 |
| LeanClassics/RobinFiniteD.lean | acae0df43b9091f9 | acae0df43b9091f9 |
| LeanClassics/RobinFiniteE.lean | 8ef9ed71ebdd9b34 | 8ef9ed71ebdd9b34 |
| LeanClassics/RobinSuperabundant.lean | 96fc4b34995f7a62 | 96fc4b34995f7a62 |
