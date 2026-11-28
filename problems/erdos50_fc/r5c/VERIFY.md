# R5c verification (one command each, from problems/erdos50_fc)

R5C_LEMMAS.md §1–§4 are paper (prose proofs, red-team); no machine certificate covers them. A fresh review reads them.
§5 is evidence from the R5b certified enclosures; re-check it:

```
python3 -I r5c/selftest_deepbal.py numerics/r5b                  # SELFTEST PASS; planted bugs 'caught at'
PR=<R5b production dir>; W=$(for k in $(cat numerics/r5b/results/windows.txt); do echo $PR/w$k; done)
(cd $PR && sha256sum -c <path>/numerics/r5b/results/SHA256SUMS)   # bind the bytes first: 49 OK
python3 -I r5c/deepbal.py numerics/r5b OUT.json $W --mink 2916 3071 3610 5842 8106 12195 && cmp OUT.json r5c/deepbal.json
python3 -I r5c/gen_tables.py r5c/deepbal.json | cmp - r5c/deepbal_tables.md   # and the table is included verbatim in R5C_LEMMAS.md §5
python3 -I r5c/meddens.py numerics/r5b $W | cmp - r5c/meddens.out
```
