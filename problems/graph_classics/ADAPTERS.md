# Comparator adapters (private; nothing submitted)

Two outside `sorry` / `theorem_wanted` targets, stated on verbatim copies of the outside definitions and proved from
this package. Submission to either repository is outreach and waits for the maintainer.

| outside target | outside commit | our theorem | built from | incumbent (earlier formal proof) |
|---|---|---|---|---|
| formal-conjectures `RamseyNumbers.ramsey_number_three_three` (R(3,3)=6) | 9097e2f90e66 | `GraphClassics.FCRamsey.ramsey_number_three_three` | `Ramsey.lean`, `SmallRamsey.lean` | b-mehta/exponential-ramsey 2cdad38 (Lean 3) |
| formal-conjectures `ramsey_number_three_four` (R(3,4)=9) | 9097e2f90e66 | `...FCRamsey.ramsey_number_three_four` | `SmallRamsey.lean` | b-mehta/exponential-ramsey (Lean 3) |
| formal-conjectures `ramsey_number_three_five` (R(3,5)=14) | 9097e2f90e66 | `...FCRamsey.ramsey_number_three_five` | `SmallRamsey.lean` | none found (GitHub code search 2026-11-26) |
| formal-conjectures `ramsey_number_four_four` (R(4,4)=18) | 9097e2f90e66 | `...FCRamsey.ramsey_number_four_four` | `SmallRamsey.lean` | b-mehta/exponential-ramsey (Lean 3) |
| atlas-lean `HookLengthWanted.sytCount_mul_prod_hookLength` | 5e526a1dd744 | `GraphClassics.AtlasHookLength.sytCount_mul_prod_hookLength` | `HookLength.lean` + explicit `equivSYT` | TauCeti d99245820701 `standardCount_mul_prod_hookLength` (Lean 4) |

formal-conjectures' R(3,6), R(3,7), R(3,8), R(3,9), R(4,5) are NOT covered.

## Re-check

```
cd problems/graph_classics/lean && lake build GraphClassics.FCRamsey GraphClassics.AtlasHookLength
lake env lean ../audit/FCAdaptersAudit.lean           # 16 names on the standard axioms, 3 plants flagged
lake env lean ../controls/FCRamseyPlant.lean          # MUST fail (wrong value R(3,5)=13)
git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout 9097e2f90e66
git clone https://github.com/facebookresearch/atlas-lean AT && git -C AT checkout 5e526a1dd744
python3 -I ../audit/fc_ramsey_defs.py FC  ; python3 -I ../audit/fc_ramsey_defs.py FC --selftest
python3 -I ../audit/atlas_hook_defs.py AT ; python3 -I ../audit/atlas_hook_defs.py AT --selftest
```

The two scripts compare the copied definition blocks and the statements token for token with the outside files
(exit 0 = all match); each `--selftest` mutates the copy and must exit 0 only because every mutation was caught.
Caveat: the outside repos pin other Mathlib versions (formal-conjectures Lean 4.33.1, atlas-lean 4.36.0); the copies
compile here against Mathlib 49fd9dee. A real submission would rebuild inside each repo.
