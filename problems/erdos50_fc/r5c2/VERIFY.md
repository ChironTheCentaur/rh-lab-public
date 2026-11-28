# R5c2 verification (one command each, from problems/erdos50_fc)

R5C2.md §2 (Lemmas H, W, K; the Poisson model) is paper: prose proofs plus a HEURISTIC model; a fresh review reads it.
§1 and §3 are evidence from the R5b certified enclosures; re-check them:

```
python3 -I r5c2/selftest_subtree.py numerics/r5b | cmp - r5c2/selftest_subtree.out          # SELFTEST PASS, 4 plants caught
PR=<R5b production dir>; W=$(for k in $(cat numerics/r5b/results/windows.txt); do echo $PR/w$k; done)
(cd $PR && sha256sum -c <path>/numerics/r5b/results/SHA256SUMS)                               # bind the bytes first: 49 OK
python3 -I r5c2/subtree.py numerics/r5b OUT.json $W --mink 2916 3071 3610 5842 8106 12195 > OUT.out
cmp OUT.json r5c2/subtree.json && cmp OUT.out r5c2/subtree.out
python3 -I r5c2/gen_tables2.py r5c2/subtree.json | cmp - r5c2/tables2.md
python3 -I r5c2/model_count.py r5c2/subtree.json | cmp - r5c2/model_count.out                # needs mpmath
python3 -I r5c2/build_doc.py r5c2 | cmp - r5c2/R5C2.md                                       # tables included verbatim
```
