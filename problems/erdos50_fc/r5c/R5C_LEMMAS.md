# Erdős #50 R5c: lemma list for a point with 0 < f' < ∞, and its red-team

Verdict class: **PARTIAL** (2026-11-27, session 1 of the 2–4 planned; revised after fresh review REVIEW_R5c.md). Nothing here is a result on the open question.
What this file holds: (§1–§2) exact reformulations and structure lemmas, **proved here in prose** (paper, not Lean);
(§3) the YES construction written as a lemma list with a status per lemma; (§4) the red-team of that list;
(§5) a new certified test on the R5b enclosures, using the exact criterion of §1 instead of R5b's depth-0 proxy.
The §5 data are **evidence (enclosures of counts in 24 windows), not a result**.

**Headline.** The R5b lean towards YES rested on a steering test that compares a node only with its neighbours
(depth 0). §1 proves that the derivative needs balance at every fixed depth M below the neighbourhood (Lemma D) and
that a separate drift condition is needed too (Lemma B0). Re-run with that exact criterion on the same certified
enclosures (§5), the φ(n)/n law's alive tree is **certified extinct** at (M, τ) = (3, 1.5/√j) by j = 21 and has no
certified survivor at (2, 1.5/√j), while the planted positive control keeps ≥ 178 surviving roots and Minkowski dies
at every (M, τ) except (0, 1.0), where it keeps 17 certified alive nodes (so the depth-0 test does not even separate
the two controls at τ = 1.0). At τ = 0.5 and τ = 1.0 φ is not extinct: at (3, 0.5) single subtrees keep 6 of 8 possible alive
descendants. **This removes the depth-0 evidence for YES; it is not evidence for NO**: any YES point lies in a
Lebesgue-null set, so shrinking alive counts are expected under both answers, and no control here covers a singular
measure with an isolated YES point. The direction is **undetermined**. The crux lemma C2 (§3) stays OPEN.

Status words: PROVED (here, in prose, complete), KNOWN (cited, in Lean where marked), OPEN, HEURISTIC (an argument,
not a proof).

## 0. Setting and notation

FC `Erdos50.erdos_50`: no x ∈ [0,1] with 0 < f'(x) < ∞ (derivative within Icc 0 1). f(c) = P(X < c),
X = ∏_p (1 − 1/p)^{B_p}, B_p independent Bernoulli(1/p). Work with U = −log X = Σ_p B_p a_p, a_p = −log(1 − 1/p)
∈ (1/p, 2/p], law μ, CDF G. μ has no atoms (f is continuous, R1 package). Since x = e^{−u} is a C¹ diffeomorphism
of (0, ∞) onto (0, 1) with derivative ≠ 0, and f(x) = 1 − G(−log x), f has a finite positive derivative at
x ∈ (0,1) iff G does at u = −log x (f'(x) = G'(u)/x). Endpoints: x = 1 is R1's (no derivative); at x = 0,
f(c) = P(U > log(1/c)) ≤ c²·E e^{2U} and E e^{2U} = ∏_p (1 + (e^{2a_p} − 1)/p) < ∞ (the terms are O(1/p²)), so
f'(0) = 0 within Icc. So everything below is about G on (0, ∞).

Dyadic: I_j(u) = the level-j dyadic interval [k2^{-j}, (k+1)2^{-j}) containing u; N_j(I) = I with its two
neighbours (a closed interval of length 3·2^{-j} containing [u − 2^{-j}, u + 2^{-j}] for every u ∈ closure(I));
D(J) = μ(J)/|J|; r(I) = μ(left half)/μ(I).

## 1. The exact criterion

**Lemma D (dyadic blow-up criterion). PROVED.** For u > 0 and L ∈ (0, ∞): G'(u) = L iff for every fixed M ≥ 0,
  ε_M(j) := max { |log D(J) − log L| : J a level-(j+M) dyadic interval, J ⊂ N_j(I_j(u)) } → 0 as j → ∞.

*Proof.* (⇐) Fix η > 0; pick M with 2^{-M} ≤ η and j0 with ε_M(j) ≤ η for j ≥ j0. For 0 < s ≤ 2^{-j0}, take j ≥ j0
with 2^{-j-1} < s ≤ 2^{-j}. Then [u, u+s] ⊂ N_j(I_j(u)); it contains every level-(j+M) interval it meets except at
most two partial ones at its ends, so with δ = 2^{-j-M} ≤ 2·2^{-M}s:
(s − 2δ)·L e^{−η} ≤ μ[u, u+s] ≤ (s + 2δ)·L e^{η}, i.e. |μ[u,u+s]/s − L| ≤ L(e^{η}(1 + 4η) − 1).
Same for [u − s, u]. η is arbitrary, so G'(u) = L. (⇒) G(v) = G(u) + L(v − u) + o(|v − u|). A level-(j+M) J = [a, a+δ]
inside N_j has |a − u|, |a + δ − u| ≤ 2·2^{-j}, so μ(J) = Lδ + o(2^{-j}) uniformly over such J, and
D(J) = L + 2^{M}·o(1) → L for fixed M. ∎

**Lemma B0 (path form). PROVED.** A point u with G'(u) ∈ (0, ∞) exists iff there are M_j → ∞, τ_j → 0, j0 and a
nested dyadic path (I_j)_{j ≥ j0} such that (i) every I_j is (M_j, τ_j)-good: every level-(j+M_j) dyadic J ⊂ N_j(I_j)
has |log D(J) − log D(I_j)| < τ_j; and (ii) log D(I_j) converges to a finite limit.

*Proof.* (⇐) Let u ∈ ∩ closure(I_j), L = lim D(I_j). For fixed M and j with M_j ≥ M, a level-(j+M) J ⊂ N_j is a
union of level-(j+M_j) intervals, each with density in D(I_j)·(e^{−τ_j}, e^{τ_j}), so D(J) is too; hence
ε_M(j) ≤ τ_j + |log D(I_j) − log L| → 0 and Lemma D applies (N_j(I_j) ⊇ [u − 2^{-j}, u + 2^{-j}], which is all Lemma D's
proof uses). (⇒) Lemma D gives ε_M(j) → 0 for each M; choose M_j → ∞ slowly enough that ε_{M_j}(j) → 0 (diagonal),
τ_j = 2ε_{M_j}(j) + 1/j; D(I_j) → L since I_j is a union of level-(j+M_j) J ⊂ N_j. ∎

Consequences for the plan. (a) R5b's steering test (node + two neighbours compared with the parent) is the M = 0
case only: necessary, far from sufficient. (b) Condition (ii) is a separate **drift** condition, not implied by (i).
Witness: density g(v) = 1/log(1/|v − u|) near u gives |log D(J) − log D(I_j)| ≍ M/j inside N_j, so (i) holds with
M_j = log j, τ_j = 3 log j/j, while log D(I_j) ≈ −log j → −∞ (G'(u) = 0). Chaining (i) over windows of length M_j
bounds the drift only by a sum of τ's along the chain, which may diverge.

## 2. Structure lemmas

**Lemma S (atom decomposition). PROVED.** For y ≥ 2, μ = Σ_{A ⊆ {p ≤ y}} w_A δ_{u_A} * ν_y, with
u_A = Σ_{p∈A} a_p = log(m_A/φ(m_A)) (m_A = ∏A), w_A = ∏_{p∈A}(1/p)·∏_{p≤y, p∉A}(1 − 1/p), ν_y = law of Σ_{p>y} B_p a_p.
(Independence of the B_p.)

**Lemma T (the spike kernel). PROVED.** With Π(y, x) = ∏_{y<p≤x}(1 − 1/p) (empty product 1): for s > 0 and K ≥ 4
with K/s ≥ 2,
  (1 − 4/K)·Π(y, K/s) ≤ ν_y([0, s]) ≤ Π(y, 1/s).
*Proof.* Upper: Σ_{p>y} B_p a_p ≤ s forces B_p = 0 whenever a_p > s, which holds for all p < 1/s (a_p > 1/p).
Lower: the event {B_p = 0 for y < p ≤ z} ∩ {T ≤ s}, z = K/s, T = Σ_{p>max(y,z)} B_p a_p, is an intersection of
independent events (T ≥ 0, so on it the sum is ≤ s). a_p ≤ 1/(p−1) ≤ 2/p, so E T ≤ Σ_{n>z} 2/n² ≤ 2/(z−1) ≤ 4/z and
P(T > s) ≤ 4/(zs) = 4/K (Markov). ∎ With Mertens, ν_y([0,s]) = (log y/log(1/s))(1 + O(1/log y) + O(1/K)
+ O(log K/log(1/s))): the Toulmonde spike, half of ν_y's mass lies within ≈ y^{-2} of 0.

**Lemma A (atom spike, y-free form). PROVED.** For squarefree m, s ≤ 1/P(m) (P(m) the largest prime factor) and K ≥ 4:
  μ([u_m, u_m + s]) ≥ (1 − 4/K)·Π(1, K/s)/φ(m) = (1 − 4/K)(1 + o(1)) e^{−γ}/(φ(m) log(K/s))   (s → 0).
*Proof.* Lemma S with y = P(m), the term A = primes of m, Lemma T, and w_A·Π(y, x) = Π(1, x)/φ(m) since
∏_{p|m}(1/p)/(1 − 1/p) = 1/φ(m). ∎ (This is R1's `spike` in u-coordinates, with the constant explicit.)

**Lemma Z (zones). KNOWN, in Lean (R5a, #765):** if |x − φ(m)/m| ≤ C/(m log m) for infinitely many m there is no
derivative of any value at x; Lebesgue-a.e. x avoids these zones eventually, for every C (`ae_not_approx`).
Note Σ_{m sqfree} 1/(m log m) = ∞, so the zones overlap massively (the atoms mp, p large, sit inside m's zone).
**Density zones are thinner:** by Lemma A the atom-m spike has density ≍ 1/(φ(m) d log²(1/d)) at distance d, which is
≥ κL only for d ≲ 1/(κL φ(m) log² φ(m)), and Σ_m 1/(m log² m) < ∞. HEURISTIC (not proved): the density zones are
not the binding constraint; the mass zones of Lemma Z are.

## 3. The YES construction as a lemma list

Target: produce the path of Lemma B0. Parameters: L ∈ (0, ∞) target density, κ_j (heavy-atom threshold), M_j → ∞,
τ_j → 0. Call a level-j node **heavy** if N_j contains u_m (or lies within Lemma Z's mass zone of u_m) for some m with
e^{−γ}/(φ(m)·j log 2) ≥ κ_j·L·2^{-j} (the atom's spike mass at scale 2^{-j} is at least κ_j of the target mass).

| # | statement (precise form) | role | status |
|---|---|---|---|
| D, B0 | §1 | exact target | PROVED |
| S, T, A | §2 | structure | PROVED |
| Z | §2 | necessary avoidance | KNOWN (Lean) |
| C1 (balance off heavy atoms) | ∃ j1: every level-j ≥ j1 node I with D(N_j(I)) ∈ [L/2, 2L] that is not heavy is (M_j, τ_j)-good, for κ_j = c·τ_j²·2^{-M_j} | turns "no heavy atom" into Lemma B0 (i) | OPEN; may be vacuous with this κ_j (HEURISTIC, §4 RT4) |
| C2 (hazard) | ∃ θ < 1/2, j0, a level-j0 node I0: for all j ≥ j0, among the children of (M_j, τ_j)-alive nodes in I0's subtree at most a fraction θ are (M_{j+1}, τ_{j+1})-bad | gives #alive ≥ (2(1−θ))^{j−j0} > 0, so (König) an infinite alive path: B0 (i) | OPEN; §5 neither supports nor refutes it (it needs one subtree, j0 free) |
| C3 (steering) | in the alive tree, from every alive node at level j there are alive descendants at level j + k_j whose log-densities lie on both sides of log L within g_j, with g_j → 0 and Σ over steering windows of the forced drift finite | gives B0 (ii) | OPEN; needs C2 with room to spare (two alive children often) |
| C4 (assembly) | C1–C3 ⇒ B0 ⇒ G'(u) = L | | PROVED given C1–C3 (it is Lemma B0 plus König) |

The notes's (c) ("both children good with probability ≥ p0 > 1/2", then Galton–Watson) is replaced by C2:
μ is a fixed measure, so the only meaningful forms are a deterministic count (C2) or a law on paths constructed
explicitly. C2 is the crux, as the notes said.

## 4. Red-team of the list

**RT1. The depth-0 proxy overstated the evidence.** Lemma D needs every fixed depth M. With the exact (M, τ)-goodness
of Lemma B0 (§5), φ's alive tree from j = 18 is certified extinct by j = 21 at (3, 1.5/√j) (possible counts
17 → 5 → 1 → 0) and keeps no certified survivor at (2, 1.5/√j), where R5b's depth-0 test had φ growing. *Effect:*
the R5b data no longer count as evidence for YES. They are not evidence for NO either (RT7).

**RT2. "Probability ≥ p0 > 1/2" is undefined, and siblings are correlated.** The neighbourhoods of two sibling
nodes share two of their three nodes, so two thirds of the deep descendants each examines are the same; their
goodness is far from independent, so even a Lebesgue-counted "probability" above 1/2 does not give a Galton–Watson
process. *Fix:* C2 (a deterministic count under alive ancestry, in one subtree). Done in §3.

**RT3. The hazard denominator (HEURISTIC).** The heavy fraction over all nodes (R5b Table 2: P(|r − ½| > 0.2) about
0.10–0.13, flat for j = 16–21) is the wrong quantity. An atom m is heavy for a node of density L at scale h iff
φ(m) ≲ 1/(κLhj); atoms per unit length with that property ≍ 1/(κLhj). So for **fixed κ** the fraction of all nodes
near one is ≲ 1/(κLj), while among nodes of density ≈ L it is at most ≲ 1/(κLj·ρ_j(L)) (an upper bound,
P(heavy, D ≈ L) ≤ P(heavy)), where ρ_j(L) is the Lebesgue fraction of nodes with density ≈ L. Lebesgue-typical
density drifts down (`meddens.out`: the median log(D/D_window) enclosure moves from about −0.10 at j = 16 to
[−0.48, −0.40] at j = 22), so ρ_j(L) may fall faster than 1/j, and atoms create density, so they may sit
preferentially in dense nodes. The global count therefore does not bound the hazard a path at density L sees; C2
needs a joint bound on (density, atom proximity) that §2 does not supply.

**RT4. C1 is not refuted; it may be vacuous (HEURISTIC).** (The first draft argued "LIKELY FALSE" from cluster regions around
atoms; that argument summed interval lengths, an upper bound on the excluded measure, and a single non-heavy atom
moves a sub-interval's log-density by at most about cτ² < τ, so it cannot make an eligible node bad. Withdrawn.)
The worry: with C1's κ_j = cτ_j²2^{-M_j}, RT3's count bounds the heavy fraction by ≲ 1/(κ_j L j) =
2^{M_j}/(cLτ_j² j). That sums neighbourhood lengths, so it is an UPPER bound only (overlaps ignored; the atoms are
strongly clustered), and an upper bound ≥ 1 does not show most nodes are heavy. It only says C1 is safe from
vacuity when 2^{M_j} ≪ τ_j² j (e.g. τ_j = j^{-1/4}, M_j = ¼ log₂ j); outside that range vacuity is possible, not
shown. Whether C1's conclusion holds is OPEN (imbalance from many medium atoms
clustered near a heavy one, the mp-atoms of RT8, is the untested mechanism).

**RT5. Drift (B0 (ii)).** §1's witness shows (i) can hold while log D → −∞. C3 needs alive nodes with two alive
children whose densities move in opposite directions at a positive density of levels, i.e. C2 with θ well below
1/2 plus a sign condition. Not addressed by the data.

**RT6. What separates the hypotheses.** (a) The median law (notes (a), "median |r − ½| ≈ C/j") is an empirical
observation from R5b for Lebesgue-counted nodes, not a lemma; the path of B0 is not Lebesgue-typical (it keeps
density L while typical density drifts down), so (a) is not an input to C2. (b) The mix has a flat heavy fraction
and survives at every (M, τ) of §5 with ≥ 178 surviving roots; φ's survival depends on τ: certified extinct at
(3, 1.5/√j), certified surviving in at least 4 roots at (3, 0.5) and 73 at (3, 1.0).

**RT7. What the data cannot say.** All counts start at j = 18 in 24 windows of width 2^{-14}; a YES point may have
j0 ≫ 21 and lies in a Lebesgue-null set, so the alive tree from a typical start node *should* die out even under
YES. Lemma B0 allows M_j to grow and τ_j to shrink arbitrarily slowly, so no finite table refutes YES. Only a
count certified to reach 0 is informative, and it says only that those start nodes at that (M, τ) fail. The mix and
Minkowski controls bracket "YES almost everywhere" and "NO everywhere"; neither is the case at issue.

**RT8 (the NO side, for R5d').** A NO proof needs: for every u, some M and τ > 0 with I_j(u) (M, τ)-bad infinitely
often. The bad nodes would have to be **unavoidable** (every path), which the zone lemma Z does not give (a.e. path
avoids zones). Candidate mechanism: around every atom m the atoms mp (p ≈ 1/d) sit at distance ≈ 1/p with weight
≈ d/(φ(m)j) and spacing ≈ d² log(1/d); for d ≳ √(h/j) they are resolved at scale h, so nodes there are either
single-atom heavy or empty-light. Whether a path at density L must cross such regions at every scale is the R5d'
lemma to try.

## 5. Certified deep-balance survival on the R5b enclosures (EVIDENCE)

Script `deepbal.py` (self-test `selftest_deepbal.py`, output `selftest_deepbal.out`: SELFTEST PASS; the verdict
asserts set equality on three exact synthetic families, including the alive recursion; planted "no neighbours" bug
caught in all 36 configurations; planted "depth M−1" bug caught exactly where depth matters (j + M = LS) and
indistinguishable elsewhere by construction; planted "parent array tiled instead of repeated" bug caught for every M).
Input: the R5b production enclosures (D = 30, 24 windows; SHA256SUMS identical to's `results/SHA256SUMS`,
all 49 files verified 2026-11-27). Alive = (M, τ)-good as in Lemma B0 (i) and parent alive; start level 18;
certified count = good for every value in the enclosures (lower bound); possible count = the pairwise condition is
satisfiable (upper bound); comparisons are made outward by 1e-9 in log units for float rounding. The two edge nodes
of each window at level 18 (2 of 16) and their descendants are dead for every law alike. Controls through the same
code: mix = (φ + Lebesgue)/2 (planted positive), mink = Minkowski ? on six windows at lattice 2^-28 (negative).
Generated by `gen_tables.py deepbal.json` (the ratio column is certified; no per-level growth is printed because a
ratio of two upper bounds is not a bound):

| M | τ | law | alive, certified (lower bound), j = 18.. | alive, possible (upper bound) | alive(end)/alive(18) certified in | roots alive at end, cert / poss | best single root at end, cert |
|---|---|---|---|---|---|---|---|
| 0 | 1.0 | phi | 285 → 528 → 980 → 1799 → 3314 → 5917 → 9815 | 285 → 528 → 985 → 1819 → 3460 → 6439 → 12453 | [34.44, 43.69] | 268 / 270 | 64 |
| 0 | 1.0 | mix | 328 → 653 → 1294 → 2554 → 5067 → 10031 → 19844 | 328 → 653 → 1294 → 2558 → 5077 → 10058 → 19922 | [60.50, 60.74] | 328 / 328 | 64 |
| 0 | 1.0 | mink | 33 → 28 → 22 → 20 → 17 | 33 → 28 → 22 → 20 → 17 | [0.52, 0.52] | 8 / 8 | 4 |
| 0 | 0.5 | phi | 214 → 352 → 573 → 844 → 1230 → 1467 → 1255 | 216 → 356 → 591 → 969 → 1628 → 2815 → 5086 | [5.81, 23.77] | 107 / 171 | 55 |
| 0 | 0.5 | mix | 317 → 615 → 1195 → 2321 → 4509 → 8897 → 17399 | 317 → 617 → 1199 → 2337 → 4561 → 9004 → 17756 | [54.89, 56.01] | 310 / 312 | 64 |
| 0 | 0.5 | mink | 11 → 5 → 1 → 0 → 0 | 11 → 5 → 1 → 0 → 0 | [0.00, 0.00] | 0 / 0 | 0 |
| 0 | 1.5/sqrt(j) | phi | 171 → 252 → 352 → 409 → 389 → 289 → 93 | 173 → 260 → 387 → 541 → 767 → 1154 → 2002 | [0.54, 11.71] | 18 / 98 | 13 |
| 0 | 1.5/sqrt(j) | mix | 302 → 579 → 1117 → 2141 → 4153 → 8015 → 15463 | 302 → 580 → 1121 → 2156 → 4192 → 8166 → 15853 | [51.20, 52.49] | 291 / 292 | 64 |
| 0 | 1.5/sqrt(j) | mink | 9 → 2 → 0 → 0 → 0 | 9 → 2 → 0 → 0 → 0 | [0.00, 0.00] | 0 / 0 | 0 |
| 1 | 1.0 | phi | 261 → 445 → 773 → 1339 → 2198 → 3437 | 261 → 447 → 782 → 1388 → 2446 → 4431 | [13.17, 16.98] | 212 / 215 | 32 |
| 1 | 1.0 | mix | 325 → 641 → 1248 → 2447 → 4806 → 9421 | 325 → 641 → 1252 → 2456 → 4827 → 9475 | [28.99, 29.15] | 321 / 321 | 32 |
| 1 | 1.0 | mink | 11 → 2 → 0 → 0 | 11 → 2 → 0 → 0 | [0.00, 0.00] | 0 / 0 | 0 |
| 1 | 0.5 | phi | 163 → 238 → 330 → 367 → 349 → 258 | 164 → 250 → 375 → 508 → 720 → 1118 | [1.57, 6.86] | 41 / 95 | 27 |
| 1 | 0.5 | mix | 302 → 567 → 1086 → 2080 → 4022 → 7760 | 302 → 568 → 1088 → 2093 → 4056 → 7893 | [25.70, 26.14] | 281 / 282 | 32 |
| 1 | 0.5 | mink | 3 → 0 → 0 → 0 | 3 → 0 → 0 → 0 | [0.00, 0.00] | 0 / 0 | 0 |
| 1 | 1.5/sqrt(j) | phi | 124 → 132 → 96 → 63 → 35 → 12 | 126 → 150 → 160 → 168 → 218 → 318 | [0.10, 2.56] | 3 / 36 | 9 |
| 1 | 1.5/sqrt(j) | mix | 286 → 525 → 994 → 1884 → 3570 → 6691 | 286 → 525 → 997 → 1896 → 3614 → 6868 | [23.40, 24.01] | 260 / 260 | 32 |
| 1 | 1.5/sqrt(j) | mink | 1 → 0 → 0 → 0 | 1 → 0 → 0 → 0 | [0.00, 0.00] | 0 / 0 | 0 |
| 2 | 1.0 | phi | 211 → 335 → 525 → 780 → 989 | 215 → 341 → 550 → 876 → 1429 | [4.60, 6.77] | 127 / 143 | 16 |
| 2 | 1.0 | mix | 314 → 607 → 1167 → 2251 → 4356 | 314 → 608 → 1169 → 2257 → 4379 | [13.87, 13.95] | 300 / 300 | 16 |
| 2 | 1.0 | mink | 2 → 0 → 0 | 2 → 0 → 0 | [0.00, 0.00] | 0 / 0 | 0 |
| 2 | 0.5 | phi | 106 → 121 → 82 → 60 → 37 | 115 → 143 → 157 → 176 → 224 | [0.32, 2.11] | 10 / 41 | 13 |
| 2 | 0.5 | mix | 278 → 511 → 958 → 1813 → 3408 | 279 → 512 → 961 → 1828 → 3470 | [12.22, 12.48] | 249 / 250 | 16 |
| 2 | 0.5 | mink | 0 → 0 → 0 | 0 → 0 → 0 | [nan, inf] | 0 / 0 | 0 |
| 2 | 1.5/sqrt(j) | phi | 58 → 27 → 3 → 0 → 0 | 68 → 51 → 28 → 19 → 19 | [0.00, 0.33] | 0 / 7 | 0 |
| 2 | 1.5/sqrt(j) | mix | 253 → 459 → 845 → 1532 → 2726 | 254 → 461 → 856 → 1559 → 2837 | [10.73, 11.21] | 221 / 223 | 16 |
| 2 | 1.5/sqrt(j) | mink | 0 → 0 → 0 | 0 → 0 → 0 | [nan, inf] | 0 / 0 | 0 |
| 3 | 1.0 | phi | 154 → 212 → 257 → 252 | 158 → 222 → 299 → 414 | [1.59, 2.69] | 73 / 92 | 8 |
| 3 | 1.0 | mix | 293 → 547 → 1033 → 1969 | 294 → 548 → 1036 → 1980 | [6.70, 6.76] | 272 / 273 | 8 |
| 3 | 1.0 | mink | 0 → 0 | 0 → 0 | [nan, inf] | 0 / 0 | 0 |
| 3 | 0.5 | phi | 44 → 22 → 9 → 10 | 56 → 45 → 30 → 27 | [0.18, 0.61] | 4 / 10 | 6 |
| 3 | 0.5 | mix | 238 → 437 → 789 → 1401 | 238 → 440 → 798 → 1460 | [5.89, 6.13] | 211 / 214 | 8 |
| 3 | 0.5 | mink | 0 → 0 | 0 → 0 | [nan, inf] | 0 / 0 | 0 |
| 3 | 1.5/sqrt(j) | phi | 9 → 1 → 0 → 0 | 17 → 5 → 1 → 0 | [0.00, 0.00] | 0 / 0 | 0 |
| 3 | 1.5/sqrt(j) | mix | 219 → 387 → 638 → 1084 | 219 → 393 → 656 → 1145 | [4.95, 5.23] | 178 / 183 | 8 |
| 3 | 1.5/sqrt(j) | mink | 0 → 0 | 0 → 0 | [nan, inf] | 0 / 0 | 0 |

Reading. At M = 0 (R5b's proxy) φ's alive count from j = 18 is certified to grow at τ = 1.0 and 0.5, and is
undetermined at τ = 1.5/√j. At τ = 1.5/√j and M = 2, 3 no certified survivor remains (certified extinct at M = 3).
At τ = 0.5 the aggregate ratio is undetermined at M = 2 and certified to shrink at M = 3 ([0.18, 0.61]), yet a
single root keeps 6 certified alive descendants at M = 3 (of at most 8), so C2's "one subtree" form is not
contradicted. At τ = 1.0, φ certainly survives at every M ≤ 3. The mix survives everywhere; Minkowski dies
at every (M, τ) except (0, 1.0). Per RT7, none of this decides the question.

BLIND (not load-bearing in the self-test): the enclosure-width logic (cert vs poss differ only on enclosures with
lo < hi; the synthetic families are exact, lo = hi), and strict versus non-strict comparison with τ. Both are the same
inequalities read in two directions, checked by reading (`deepbal.py` `good`) and by the fresh review.

Re-run (or see VERIFY.md): `python3 -I r5c/selftest_deepbal.py numerics/r5b` and
`python3 -I r5c/deepbal.py numerics/r5b OUT.json PROD/w* --mink 2916 3071 3610 5842 8106 12195`, PROD = R5b
production (`numerics/r5b/run_prod.sh`), then `gen_tables.py OUT.json`; 7 s on 4 cores.

## 6. Incumbents (rechecked 2026-11-27 ~07:30Z)

| source | status of `erdos_50` (the open question) |
|---|---|
| FC main 50.lean | `sorry`, research open (unchanged since R5) |
| conjectures.io contribution page erdos-50 (anonymous clone, index rebuilt 2026-11-03) | "Contributions (0)" |
| GitHub code search `IsDistributionOfPhiRatio`, `Erdos50.erdos_50`, `erdos_50 HasDerivWithinAt` | statement copies, benchmark tasks (FormalConjectures-Bench prove/refute tasks), our own repos; **no proof either way** |
| open-math-agents | `erdos_50_schoenberg` only (R2, see memory 11-27) |
| erdosproblems.com/50 | not fetchable (robots); 04:20Z recheck: open |

## 7. Next (R5c session 2, or R5d')

1. Decide between C2 and R5d' on paper, using the RT3/RT8 mechanism: compute, for a node of density ≈ L at scale h,
   the expected number of atoms mp in its cluster-resolved range (RT8) as a function of (L, h); if it is ≫ 1 for
   every L, write R5d' (unavoidable cluster nodes) as a lemma list.
2. Cheap evidence first: extend §5 with M = 4 at j ≤ 20 and with the hazard conditioned on density band
   (RT3's ρ_j(L)), both from the same enclosures (no new production run).
3. Lean only after a red-teamed lemma list survives a fresh review (R5d).
