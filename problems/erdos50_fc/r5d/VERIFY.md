# R5d verification (one command each, from problems/erdos50_fc)

R5D.md §1–§4 are paper: prose proofs (Lemmas T′-lo, T′-up, N, P, D; Propositions Λ, B), a stated OPEN hypothesis
(BG) and HEURISTIC parts, all labelled. A fresh review reads them. The scripts re-derive every number the document
quotes and run a float sanity check (EVIDENCE) of Lemma T′-lo's explicit inequality with two planted bugs.

```
python3 -I r5d/constants_r5d.py ../lean_classics/LeanClassics/ThetaCorS.lean | cmp - r5d/constants_r5d.out   # needs mpmath
python3 -I r5d/spike_check.py | cmp - r5d/spike_check.out                                                    # SPIKECHECK PASS, ~4 s
(python3 -I r5d/spike_check.py --plant P1 | tail -1; python3 -I r5d/spike_check.py --plant P2 | tail -1) | cmp - r5d/spike_plants.out
python3 -I r5d/sqfree_count.py | cmp - r5d/sqfree_count.out                                                  # ~10 s
python3 -I r5d/build_doc.py r5d | cmp - r5d/R5D.md                                                           # numbers pasted, none typed
```
The Rosser–Schoenfeld digits are cut from the Lean statement of `ThetaCorS.primeCounting_lt_S` (lean_classics), so a
change there changes `constants_r5d.out`.
