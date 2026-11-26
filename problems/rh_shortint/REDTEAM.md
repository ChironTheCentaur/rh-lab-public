# REDTEAM: rh_shortint rung1 (lower bound on C+(A)) and rung3 (dual upper bound)

VERDICT: CONFIRMED (no defect affecting either certificate; 2 LOW + 2 INFO findings, see end)

Reviewer: independent adversarial red-team, 2026-11-26.
Bytes reviewed: `sha256sum -c` OK for rung1/SHA256SUMS (cert.py e6b28ecd..., f_a3611 47b193b4..., f_a4 e6e54791...,
controls.py f27f4a78...) and rung3/SHA256SUMS (cert_dual.py 71c494f9..., gd_a3611 d5506580..., gd_a4 1060a438...,
controls_dual.py 6923b7cd...). No repo file edited.

## 1. Statement fidelity -- CONFIRMED

Source read: CMS arXiv 1708.04122 (downloaded 2026-11-26, pdftotext), sec. 1.1 and Thm 2/3, Cor 4.
* Fourier convention: CMS `F^(t) = int e^{-2 pi i x t} F(x) dx`. cert.py docstring uses the same; the inverse
  `F(x) = int F^(t) e^{2 pi i x t} dt` is what the sinc^2-cosine formula implements (item 2 checks it numerically).
* (1.3): `C+(A) = sup_{F in A+, F != 0} (F(0) - A int_{[-1,1]^c} F^(t)_+ dt)/||F||_1`, A+ = even, continuous,
  real-valued, F in L^1. cert.py: `num = F0 - A*Ipos`, `Ipos = 2*pos` with `pos` = int_1^{Nh} F^_+ (one side),
  so the factor 2 for both halves of [-1,1]^c is present; F0 = h u0 + 2h sum u_j = int F^ (piecewise linear,
  both sides), and F(0) = P(0) = the same expression, so F(0) = int F^ holds exactly here (F^ compactly supported).
* Class A+: F = sinc^2(pi h x) P(x) is real, even (cosines), continuous, |F| <= S/(pi h x)^2 so F in L^1, F != 0. OK.
* Thm 3 / Cor 4 (RH): lim sup (p_{n+1}-p_n)/(sqrt(p_n) log p_n) <= 1/C+(B), B in [1, 36/11] by (1.12).
  CMS p.3: "A -> C+(A) non-increasing for 1 <= A <= inf". Hence C+(B) >= C+(36/11) >= 1.19870948 and
  1/C+(B) <= 0.834230492 < 0.8343. The Thm 3 form (1+2 alpha)/C+(B) < 0.8343(1+2 alpha) follows identically.
* CMS note (sec. 2): quotients with F^ not in L^1 are -inf. Verified independently: F^ is continuous so F^_+ in
  L^1 on [-1,1]; if int_{|t|>1} F^_+ < inf, Fejer means at the continuity point 0 force F^_- in L^1. So the
  restriction is harmless.
* Comparative table cross-checked against CPdL text: C+(36/11) >= 1.1965 (lim sup < 0.8358) and C+(4) >= 1.17233
  (0.8531) are verbatim in CPdL sec. 1.3 / Thm 1; CMS's example gives 1.1943 (CPdL eq. after (1.4)) and 25/21.
  (1.8) evaluated by hand: 1.2/(1-(25/11)^-0.222) ~ 7.2 and 1.2/(1-3^-0.222) ~ 5.5, so min = 2 at both A. OK.

## 2. Hat-basis transform -- CONFIRMED

Algebra: F^ = sum_{j>=0} u_j L(t - jh) + sum_{j>=1} u_j L(t + jh), L(t) = (1-|t|/h)_+, and the inverse transform of
L is h sinc^2(pi h x) (sinc z = sin z/z); shifts by +-jh give 2h cos(2 pi j h x). So F = sinc^2(pi h x)(h u0 +
2h sum u_j cos(2 pi j h x)), with F^(Nh) = 0 handled by the last hat.
Numerical (own code `rt/item2.py`, 80-point Gauss-Legendre on each linear segment of F^, no repo import),
absolute differences quadrature vs formula:

| file | x = 0 | 0.37 | 1.9 | 7.123 | 33.3 | 101.7 | 555.5 |
|---|---|---|---|---|---|---|---|
| f_a3611_h40 | 0.0e+00 | 1.1e-16 | 1.0e-16 | 1.1e-16 | 4.8e-17 | 5.9e-16 | 4.3e-15 |
| gd_a3611 | 2.2e-14 | 8.7e-15 | 7.8e-15 | 3.1e-14 | 1.6e-14 | 6.4e-15 | 3.6e-14 |

(absolute, float64 roundoff level; values of F range 1.5 down to 1.2e-12.) flint `acb.sinc` = sin z / z and
numpy `np.sinc(h x)` = sin(pi h x)/(pi h x): consistent.

## 3. Rigor of L1 upper bound (cert.py) -- CONFIRMED

* Interpolation: n+1 = 31 first-kind Chebyshev nodes theta_k = pi(2k+1)/(2(n+1)); discrete coefficients
  c_m = 2/(n+1) sum f(x_k) cos(m theta_k), c_0 halved: correct interpolant. Error |f-p| <= M rad^{n+1}/(2^n (n+1)!)
  with M >= sup|f^{(n+1)}|: correct standard bound (node polynomial <= rad^{n+1}/2^n).
* Derivative bound: F(x) = int_{-Nh}^{Nh} F^(t) e^{2 pi i x t} dt, so |F^{(k)}| <= (2 pi N h)^k int|F^| directly
  (no Bernstein needed). sigma = 2 pi N h = 6 pi (N = 120, h = 1/40) matches supp F^ = [-3, 3]. S = h|u0| + 2h sum|u_j|
  >= int|F^| (segment-wise int|linear| <= h(|p|+|q|)/2, summed both sides gives exactly S). For the tail integrand
  g = sin^2(pi h y) P(y): frequencies <= (N-1)h + h = Nh, and l1 norm of its exponential coefficients <= 1 * l1(P) = S,
  so the same (sigma, S) is valid for g. Correct.
* Coefficient rounding: cq = exact rational of the ball midpoint; delta = sum |c_m - cq_m| upper, |T_m| <= 1. Correct.
* int|p|: exact fmpq_poly; squarefree check; arb_fmpz_poly_complex_roots returns real roots with exactly-zero imag
  part, others with imag excluding 0; any root ball touching +-1 or of ambiguous position -> split (depth <= 6, then
  raises, i.e. fails closed); separation of sorted roots checked rigorously; |P(b)-P(a)| on sign-constant pieces with
  P the exact antiderivative evaluated on balls. Correct. Cell total rad*int|p| + (b-a)(eps+delta). Correct.
* Cells: width 1 over [0, X], X = 19.5*40 = 780, last cell clipped. Tail: sin^2(pi h x) and P have period 1/h = 40
  (shift adds pi resp. 2 pi j); on [(k-1/2)/h, (k+1/2)/h], (pi h x)^2 >= (pi(k-1/2))^2; per-period integral = Q =
  2 int_0^{20} sin^2|P| (even); sum_{k>=K}(k-1/2)^-2 <= int_{K-1}^inf (x-1/2)^-2 dx = 1/(K-3/2), K = 20. Correct.
  Total 2(I0 + tail) for both half-lines. Final J_low = num / L1_up taken .lower(), num > 0 checked exactly.
* Floats appear only in sorting keys (order of root balls; separation is then checked rigorously) and in printing.
  No midpoint is used in place of an enclosure. Nothing found that makes the bound too small.
* Empirical: bound exceeds the independent truth by 4.8e-7 (a3611) and 5.8e-7 (a4), absolute (item 8).

## 4. Exact positive-part integral -- CONFIRMED

Segments j = j1..N-1 with j1 = 1/h = 40 (assert 1/h integer, so t = 1 is the knot j = 40; the segment [1-h,1]
is correctly excluded). Cases: p,q >= 0 trapezoid h(p+q)/2; exactly one of p,q > 0 (other < 0, since the first
branch failed): positive triangle with base h*m/(|p|+|q|), height m, area h m^2/(2(|p|+|q|)); p = 0, q < 0 (or
reverse) and both <= 0 give 0. All correct. Last segment uses vals[N] = 0. Doubling for t < -1 by evenness.
Independent float (own code, 12e6-point trapezoid on [1, 3]): 4.479788249223e-02 vs exact 4.479788248597e-02
(a3611), 3.092275445432e-02 vs 3.092275445000e-02 (a4); absolute differences 6e-12, 4e-12 (trapezoid error at kinks).

## 5. Weak duality proof (rung3/RESULT.md) -- CONFIRMED (no gap)

Line by line, for F in A+ with finite numerator (else nothing to prove):
1. F^ in L^1: RESULT says "CMS reduce to this case: otherwise the quotient is -inf". CMS sec. 2 states exactly
   this; it is true (item 1: Fejer argument). OK.
2. F(0) = int F^: F in L^1, F^ in L^1, F continuous => Fourier inversion holds at every point. OK.
3. int F^ G^ = int F G: |F(x) G^(t)| in L^1(R^2) since F, G^ in L^1; Fubini gives int F(x) G(-x) dx and G is even.
   G^ in L^1 is needed and holds (compact support, bounded). G bounded continuous with ||G||_inf <= ||G^||_1. OK.
4. F(0) - int F^ G^ = int F^(1 - G^) = int_{|t|>1} F^(1-G^) (G^ = 1 on [-1,1]); splitting needs F^ in L^1 (step 1).
5. Pointwise for |t| > 1: 0 <= 1 - G^ <= A; F^ >= 0 gives F^(1-G^) <= A F^ = A F^_+; F^ < 0 gives <= 0 = A F^_+. OK.
6. So numerator <= int F G <= ||G||_inf ||F||_1. Sup over F: C+(A) <= ||G||_inf. OK.
cert_dual.py's checks enforce exactly: v_j = 1 for j h <= 1 (so G^ = 1 on [-1,1]), 1-A <= v_j <= 1 for all j and
G^ = 0 for |t| >= Nh (0 in [1-A,1] since A >= 1), piecewise linear interpolation preserves the bounds. sup|G| is
over all real x since G is even. No gap found.

## 6. Rigor of cert_dual.py sup bound -- CONFIRMED, with one LOW formal hole (R2)

* Interpolation identical to cert.py (n = 30, cells w = 1/8, rad = 1/16), sigma = 2 pi * 8 (N = 320, supp G^ = [-8,8]),
  S = int|G^| bound valid as in item 3. eps ~ 3e-28 * S. delta as before.
* max|p| on [-1,1]: endpoints +-1 always included; real roots of p' included unless the ball is certainly outside
  [-1,1]; a ball straddling +-1 is evaluated as a ball, which encloses p at the true critical point (overestimate,
  safe); a root certainly outside leaves p monotone up to the boundary, so the endpoint covers it. Ambiguous
  (imag contains 0) or repeated roots -> split, fails closed at depth 7. Correct.
* Tail x >= X = 9.5*40 = 380: |G| <= S_P/(pi h x)^2 <= S/(pi(K-1/2))^2 = 0.0194 (a3611), 0.0202 (a4). Correct; G even.
* Constraint checks exact (Fraction): 1/h integer, N > 1/h, v_j = 1 for j <= 40, 1-A <= v_j <= 1 for all j, A >= 1.
  Sufficient as argued in item 5.
* R2 (LOW): the running max over cells (`cell_max`, `poly_absmax`, and the best-vs-tail choice) is selected by
  comparing `float(mid + rad)` of the cell upper bounds; only the selected ball is then compared with the claim in
  Arb. Two cell bounds within one double ulp (relative 1.1e-16) could be mis-ordered, leaving a cell whose exact
  bound exceeds the selected one by < 1 ulp unchecked. Immaterial here (claims sit 4.0e-5 and 8.3e-5 absolute above
  the certified sups), but it is a non-rigorous step in a rigorous checker. Fix: assert `m <= claim` in Arb for every
  cell and for the tail.

## 7. Controls and new plants -- CONFIRMED (controls can fail), one LOW finding (R3)

Repo controls read: C1/C2, C4, C6, C7, C8, C9 (rung1) and D2, D3, D4, D5 (rung3) are capable of failing in
principle. New plants, each on a COPY of the script in `scratchpad/rt/pN/`, repo untouched:

| plant | what is corrupted | expected | got |
|---|---|---|---|
| P1 (cert.py) | `Ipos = 2*pos` -> `Ipos = pos` (missing factor 2 for both sides of [-1,1]^c) | controls.py exits 1 | exit 1, 8/13: C4 x2 (overclaim PASSes), C8 x2 (float 0.0448 vs exact 0.0224), C9 (1/8 vs 1/4) WRONG |
| P2 (cert.py) | tail sum bound 1/(K-3/2) -> 1/(4K) (too-small tail) | controls.py exits 1 | exit 1, 10/13: C1 (hat bound < 1), C7 x2 (float 1.1185635 > cert 1.1185585) WRONG. Note C3 alone still PASSes: the verdict itself does not see it |
| P3 (cert.py) | Bernstein band sigma / 1000 (the BLIND region), degree n lowered to expose it | bound < truth 1.118565239 | n = 4: 1.116931324 < truth (UNSOUND, as planted); n = 2 also; correct sigma at n = 4..12 gives 47729 .. 424 (>= truth). At n = 4 repo C7 would catch it. At default n = 30 an understated sigma changes nothing measurable, so this region stays BLIND to controls; it is closed analytically in item 3 |
| P3' | sigma / 10 on the hat (C1's function) | -- | no change at n = 4..8: C1 cannot discriminate a band plant (hat band 2 pi/20 is tiny) |
| P4 (cert_dual.py) | coverage hole: cells with 13/4 <= x < 15/4 forced to 0 (hides the true max at x = 3.49999) | controls_dual exits 1 | exit 1, 8/9: D2 WRONG (claim-1e-3 now PASSes) |
| P5 (cert_dual.py) | interpolation error eps + delta dropped, low degree, trapezoid G^ (truth 2+h = 81/40 exactly) | bound < 81/40 | n = 3: 2.02495237652, n = 4: 2.02499951352 -> claim 81/40 PASS (UNSOUND, as planted); correct eps: 2.02522923562, 2.02501065756 -> FAIL. n = 6 no-eps: 2.02500000037 (not exposed) |

R3 (LOW, controls): D5 compares the float max |G| with the CLAIM, not with the certified sup. P4 was caught only by D2
because the hole hid more than 1e-3; a hole that lowers the certified sup by less than 1e-3 but below the true sup
would pass every D control. Fix: D5 should assert float max <= certified sup (it is 1.247658214 vs 1.24765990517).
Similarly rung1 C7 asserts float L1 <= cert with gap < 1e-4, which is good, but its float only covers [0, 4000].

## 8. Independent recomputation -- CONFIRMED

Own code `rt/item8.py` (numpy only, no repo import). ||F||_1 by a DIFFERENT route from cert.py: using period 1/h,
||F||_1 = 2 int_0^{1/h} sin^2(pi h y)|P(y)| psi_1(h y)/pi^2 dy (psi_1 = trigamma, sums all periods exactly; no
truncation, no tail bound), 4e6-point midpoint rule. sup|G|: grid step 1e-4 on [0,400] via one-period P table,
golden-section refinement, tail x > 400 bounded by max|P|/(pi h 400)^2. All quantities pure numbers; diffs absolute.

| quantity | certified (cert*.out) | own float | cert - float |
|---|---|---|---|
| ||F||_1, f_a3611 | [1.11856572184393 +/- 9.00e-16] (upper) | 1.118565239329 | +4.8e-7 (bound above truth, OK) |
| J(F), f_a3611 | >= [1.19870948098 +/- 3.75e-12] | 1.198709998052 | -5.2e-7 (bound below truth, OK) |
| ||F||_1, f_a4 | [1.12467618784055 +/- 1.31e-15] (upper) | 1.124675605748 | +5.8e-7 |
| J(F), f_a4 | >= [1.17454235626 +/- 3.78e-12] | 1.174542964150 | -6.1e-7 |
| sup abs G, gd_a3611 | <= [1.24765990517 +/- 2.88e-12] | 1.247659905167 at x = 3.49998926 | ~ +3e-12 |
| sup abs G, gd_a4 | <= [1.22761707995 +/- 1.59e-12] | 1.227617079952 at x = 4.29988138 | ~ 0 (within radius) |

Float tails beyond 400: 0.002095 and 0.002149, far below. The primal certificates lose ~5e-7 to the crude
(k-1/2)^-2 tail bound; the dual sup bounds are tight to ~1e-12. Claimed thresholds 1.1987, 1.1745 (lower) and
1.2477, 1.2277 (upper) all hold with margins 1.0e-5, 4.3e-5, 4.0e-5, 8.3e-5 (absolute) against the float values.

## 9. Incumbents -- CONFIRMED (none found; not exhaustive)

Web search 2026-11-26 (2 queries) and arXiv API (abs "prime gaps" AND "Riemann hypothesis", newest first) returned
only CMS 1708.04122, CPdL 2005.02393, the survey 2411.05095 and unrelated papers. Survey text (pdftotext, lines
171-193) quotes 1 <= C+(A) <= 2, CMS 25/21 and CPdL 0.8358 as latest. CPdL sec. 4 says their verification "gives a
rigorous upper bound on C+(A)" but the procedure bounds the quotient of one feasible tuple, i.e. a LOWER bound
(apparent typo in CPdL); CPdL publishes no upper bound. CMS (6.11) J(F) = 1.1405 for C+(4)-type H confirmed in the
text. No published finite-A upper bound below 2 and no C+(36/11) lower bound above 1.1965 found.

| quantity | best published | this work |
|---|---|---|
| C+(36/11) lower | 1.1965 (CPdL 2021) | 1.1987 |
| C+(4) lower | 1.17233 (CPdL 2021) | 1.1745 |
| C+(36/11) upper | 2 (CMS (1.8)) | 1.2477 |
| C+(4) upper | 2 (CMS (1.8)) | 1.2277 |

## Overall verdict and defect list

VERDICT: CONFIRMED. Both certificates hold: C+(36/11) >= 1.1987, C+(4) >= 1.1745, C+(36/11) <= 1.2477,
C+(4) <= 1.2277 (independent float values 1.198709998, 1.174542964, 1.247659905, 1.227617080). The lim sup
consequence < 0.8343 under RH follows from CMS Cor 4 with monotonicity of C+ and B <= 36/11.

| id | severity | where | finding |
|---|---|---|---|
| R1 | INFO | rung1 RESULT.md "BLIND: Bernstein band" | closed analytically (item 3); plant P3 shows the eps term is load-bearing at low degree; no control can see it at n = 30 |
| R2 | LOW | cert_dual.py cell/tail max selection | max chosen by float key, only the chosen ball compared in Arb; < 1 ulp hole, immaterial at 4e-5 margin |
| R3 | LOW | controls_dual.py D5 | compares float max with claim, not with certified sup; a small coverage hole could pass all controls |
| R4 | INFO | CPdL sec. 4 wording | "upper bound on C+(A)" in CPdL is a lower bound; does not affect the comparative table |

No defect of severity MEDIUM or higher.
