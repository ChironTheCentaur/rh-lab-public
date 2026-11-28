# R5b: how to re-check

Everything here is **numerical evidence about the open question, not a proof of anything about it**. What is
certified is narrower: each enclosure `[lo, hi]` of a dyadic mass of the law of U = −log X contains the true mass,
under IEEE long-double arithmetic with the error bounds written in `enclose.c`.

```
gcc -O3 -march=native -o enclose enclose.c -lm
python3 -I selftest.py ./enclose /tmp/r5b_selftest        # ~2 min, prints SELFTEST PASS, exits 0
./run_prod.sh ./enclose /tmp/r5b_prod                     # ~6 min V law + ~25 min for 24 windows, 4 cores, 12 GB
python3 -I analyse.py /tmp/r5b_an /tmp/r5b_prod/w* --mink 2916 3071 3610 5842 8106 12195
sha256sum -c SHA256SUMS_prod                               # (run inside /tmp/r5b_prod) bytes of the production run
```

Self-test (`selftest.py`): the true law of Σ_{p ≤ Ptrue} B_p a_p is enumerated by brute force (2^18 and 2^24
subsets, numpy) and checked against every enclosure on every dyadic interval of the window at all levels 4..16:

| run | what it exercises | expected | 
|---|---|---|
| finite | sparse + window + V stages + convolution, truth = primes ≤ 61 | 0 violations |
| tail | as finite, truth = primes ≤ 89, tail bound for 61 < p ≤ 89 | 0 violations |
| discard | window with discards active (z = 23, c = 8) | 0 violations |
| plant_shift | hi lattice uses floor shifts (coupling broken) | violations |
| plant_dropD | lo side forgets discarded mass | violations |
| plant_notail | tail ignored, truth has primes ≤ 89 | violations |
| plant_sc0 | tail shift s dropped (η_T kept) | violations |
| vsmall | V law range cut at c = 3: lost V mass nonzero | 0 violations |
| plant_lostV0 / plant_convhalf | lost V mass ignored / convolution halved | violations |
| sieve / plant_sieve | prime count π(10^9) − π(10^5) = 50837942 / one prime dropped | match / mismatch |

BLIND in the self-test (named, checked analytically by the fresh review instead): the Chernoff return bound η_r
(the discard run's return probability is exactly 0) and the tail bound η_T (P(T > s) = 0 for the test truth); the
production regime (D = 30, P = 1.2·10^10) runs the same code with other numbers. The scripted check reruns one
production window from scratch and compares bytes (`ldcmp.py` for vlaw.bin, whose header padding was not zeroed in
the production run).
