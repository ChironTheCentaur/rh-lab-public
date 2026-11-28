# Erdős #50 R5f: single-prime replacements are top-segment replacements; one mass hypothesis for the rest

Verdict class: **PARTIAL** (2026-11-27, R5f session 1; fresh review PASS WITH NOTES, REVIEW_R5f.md, notes applied). Nothing here is a result on the open
question (`Erdos50.erdos_50`: no x with 0 < f'(x) < ∞). Notation as in `r5c/R5C_LEMMAS.md` §0, `r5c2/R5C2.md`,
`r5d/R5D.md` and `r5e/R5E.md` (U = Σ_p B_p a_p, law μ; h = 2^{−j}; u_m = log(m/φ(m)); Π(y, x); ℓ_m(d) =
e^{−γ}/(φ(m) d log²(1/d)); candidate pairs (m, J) with d_J ∈ [2h, h^θ], θ = 0.72; D_m, d_m = sup D_m, 𝒥_m, C_j;
N_j(J) = [kh − h, kh + 2h]; heavy at (j, M, τ, L): y = K2^M/h, m′ y-smooth, w_{m′} = Π(1, y)/φ(m′) ≥ τLh2^{−M};
own_m (Lemma N); prefix relation (Lemma P); for a close unrelated pair g = gcd(m, m′), b = m/g, b′ = m′/g, δ = u_{m′} − u_m
(Lemma E)). Every number below is printed by `constants_r5f.py` (→ `constants_r5f.out`, which reads θ from
`r5d/constants_r5d.out` and asserts R5e's c_top and 1 − log 2) or by `pair_census.py`, and is pasted by
`build_doc.py`, except small integers inside proofs and the hand-chosen evidence parameters (levels 18–24, L = 1,
M = 0, τ = 1, K = 1).

**Headline.**
1. **Lemma R (PROVED, elementary, every level j ≥ 3 at L = 1, no small-h assumption).** For every close unrelated pair,
   φ(g) ≤ 2β_j b′ with β_j = e^{−γ}/(Lθ²j² log² 2) → 0 (Lemma R′). For a single-prime replacement (b′ = p′ prime) this
   forces **b to be a top segment of m**: every prime of g = m/b lies below p′, and p′ lies below every prime of b. So
   an m has at most ω(m) replacement classes, not 2^{ω(m)} − 1.
2. **Proposition R (PROVED given KNOWN): R5e §4.1's average is done.** On the pairs with P(m)²d_m ≤ κ, all single-prime
   replacements together (top siblings included) add at most (4(1 + 2.5κ)·c_top + o(1))·(log j)/j·C_j to H_j, that is
   per candidate pair normalised by all C_j. On R5e's set P(m)²d_J ≤ 1 (κ = 3) that is (126.13 + o(1))·(log j)/j per candidate pair,
   (411.1 + o(1))·(log j)/j per pair of the set, → 0. No averaging of windows was needed: R5e's "+1 per (m, b)"
   loss summed over 2^{ω(m)} divisors, and Lemma R cuts that to ω(m). The bound is asymptotic only: it is below ½ only
   from j ≈ 6974 on (at j = 32 it is 39.8).
3. **Proposition U (PROVED, a mass count): the conditional count of every class is bounded by the background mass.**
   For each candidate pair, #{heavy atoms unrelated to m in N_j(J)} ≤ 2^{M+1}E(J)/((1 − 4/K)τ), where E(J)·Lh is the
   μ-mass of a 4h-window around J that is not m's own spike. So cousins (R5e §4.2) and BG_c (R5e §3) both follow from one
   hypothesis, **BG⁰ (OPEN)**: the average of E(J) over the strongly own-dominated pairs P(m)²d_J ≤ η_j (η_j → 0,
   η_j ≥ 1/j) tends to 0. Under BG⁰: the conditional count is o(1) per pair for 2^{M_j}/τ_j growing slowly enough, and
   BG_c holds for every c < 1 − log 2 = 0.3069 (Corollaries U1, U2, PROVED given BG⁰). These pairs still carry the
   Λ-fraction 1 − log 2 (Lemma S, PROVED given KNOWN).
4. **Why η_j and not R5e's P²d ≤ 1 (HEURISTIC).** Near P(m)²d ≍ 1 the comb of atoms (m/P)p′, p′ just above P, sits to the
   left of u_m, and its tails put background mass ≍ P²d·(log(1/d)/log P)²·own there (§3.3). So E does not → 0 on R5e's
   whole set. On P²d ≤ η_j it is O(η_j) by the same heuristic, plus the diffuse part.
5. **Evidence (floats, exhaustive at j = 18, 20, 22, 24, L = 1).** No single-prime replacement other than top siblings occurs
   at any of these levels, and no top sibling sits next to a P²d_J ≤ 1 pair. Cousins occur at
   0.0373–0.0484 per P²d_J ≤ 1 pair, flat in j, below the Poisson model's 2.4300/j. Lemma R′'s ratio
   φ(g)/(2β_j b′) never exceeds 0.2439. Every check went red on its plant.

Direction: **still UNDETERMINED.** Nothing here is evidence for NO; Proposition R points, if anywhere, to YES.

Status words as before: PROVED (here, prose, complete), KNOWN (cited), OPEN, HEURISTIC, EVIDENCE (floats).

## 0. The quantity and one constant

R5E §0's conditional (Palm) count H_j = Σ_{(m,J)} #{m′ heavy, prefix-unrelated to m, u_{m′} ∈ N_j(J)}. C2 needs
H_j ≤ θ′·#pairs, θ′ < ½, on the candidate pairs that matter. Put

  β_j := e^{−γ}/(Lθ²j² log² 2)   (β_j j²L = 2.2543).

**Fact 0. PROVED.** For a candidate pair (m, J), d_J ≤ β_j/φ(m).
*Proof.* ℓ_m(d_J) ≥ L gives φ(m)d_J log²(1/d_J) ≤ e^{−γ}/L, and d_J ≤ h^θ = 2^{−θj} gives log(1/d_J) ≥ θj log 2. ∎

β_j < ½ iff j > 2.123/√L, so at L = 1 from j = 3 on. Nothing below is asymptotic unless it says so.

## 1. Lemma R: only top segments are replaced by one prime

**Lemma R′. PROVED.** Let (m, J) be a candidate pair and m′ squarefree, prefix-unrelated to m, u_{m′} ∈ N_j(J). Then φ(g) ≤ 2β_j b′.
*Proof.* b′ ≠ 1, as δ > 0 (E(i)) while b′ = 1 would give δ = −u_b ≤ 0; b = 1 is allowed (then E(iii) reads
δ ≥ 1/b′, still exact). Lemma E(i) and (iii) give 1/(b′φ(b)) ≤ δ ≤ 2d_J (E(i) needs only d_J ≥ 2h; E(iii) is exact). Fact 0 gives
2d_J ≤ 2β_j/φ(m) = 2β_j/(φ(g)φ(b)). Multiply by b′φ(g)φ(b). ∎

**Lemma R (single-prime replacements). PROVED.** Let β_j < ½. In Lemma R′ let b′ = p′ be prime (so m′ = (m/b)p′,
p′ ∤ m). Then every prime of g is smaller than p′, and p′ is smaller than every prime of b. So b = ∏_{q|m, q ≥ q₀} q
for some prime q₀ | m: b is a **top segment** of m (b = P(m) is the top sibling case of R5E §2). Also φ(m/b) ≤ 2β_j p′.
*Proof.* δ = a_{p′} − u_b > 0 and u_b ≥ a_q for every prime q | b, so a_{p′} > a_q, and a is decreasing, so p′ < q.
Lemma R′ gives φ(g) ≤ 2β_j p′ < p′. Every prime q | g has q − 1 = φ(q) ≤ φ(g) < p′, so q ≤ p′, and q ≠ p′ because
p′ ∤ m. Finally b ≠ 1, with no small-h assumption: if b = 1 then g = m and m′ = mp′, and as m′ is not prefix-related to m,
p′ < P(m); then φ(m) ≤ 2β_j p′ < p′ ≤ P(m) − 1 ≤ φ(m), a contradiction. ∎

So for each m the single-prime classes are indexed by q₀ ∈ {primes of m}: ω(m) classes. R5E §4.1's bound summed over
all 2^{ω(m)} − 1 divisors b; only ω(m) of them can occur.

## 2. Proposition R: the average over candidate pairs

**Lemma Ω. PROVED given KNOWN.** Σ_{m squarefree, φ(m) ≤ X} ω(m) ≤ (1 + o(1))·X log log X.
*Proof.* The sum equals Σ_q #{k squarefree, q ∤ k: φ(k) ≤ X/(q − 1)} ≤ Σ_{q ≤ X+1} N(X/(q − 1)), with
N(z) = #{k squarefree: φ(k) ≤ z}. KNOWN (R5D §3): N(z) ~ z. Fix ε > 0 and z_ε with N(z) ≤ (1 + ε)z for z ≥ z_ε. The q with
q − 1 ≤ X/z_ε give ≤ (1 + ε)X Σ_{q≤X+1} 1/(q − 1) = (1 + ε)X(log log X + O(1)) (Mertens). The others give
≤ N(z_ε)·π(X + 1) = O_ε(X/log X). ∎

**Proposition R. PROVED given KNOWN.** Let β_j < ½. (i) For every candidate m,
  Σ_{J∈𝒥_m} #{single-prime replacements m′ = (m/b)p′ with u_{m′} ∈ N_j(J)} ≤ 4ω(m)(1 + 2.5·P(m)²d_m).
(ii) Hence, for κ > 0 fixed, the candidate pairs (m, J) with P(m)²d_m ≤ κ contribute to H_j at most
  4(1 + 2.5κ)(c_top + o(1))·C_j·(log j + log log 2 + o(1))/j,   c_top = 3.7098, log log 2 = -0.3665.
On the pairs with P(m)²d_J ≤ 1 (then P(m)²d_m ≤ 3, R5E Σ(a)) the factor is 4(1 + 2.5·3) = 34, i.e.
(126.13 + o(1))·C_j log j/j, and (411.1 + o(1))·log j/j per pair of that set (Corollary Σ(c): the set
has (1 − log 2 + o(1))C_j pairs). This includes top siblings (R5E Σ(a) is the q₀ = P(m) term).
*Proof.* (i) By Lemma R only the ω(m) top segments b occur. For each, R5E §4.1 (the proof of Σ(a)(i) with u_b in
place of a_P) gives Σ_J #{p′} ≤ 4(1 + (|D_m| + 3h)/u_b²). Every top segment contains P(m), so u_b ≥ a_{P(m)} > 1/P(m),
and |D_m| + 3h ≤ d_m + 1.5d_m (d_m ≥ 2h). (ii) Sum (i) over the m with D_m ≠ ∅ and P(m)²d_m ≤ κ, then drop the
restriction: these m have φ(m) ≤ X₀ = e^{−γ}/(2Lh log²(1/(2h))) (R5E Σ(a)(ii)), so Lemma Ω bounds the sum by
4(1 + 2.5κ)(1 + o(1))X₀ log log X₀. log X₀ = j log 2 + O(log j), so log log X₀ = log j + log log 2 + o(1), and
X₀ = (c_top + o(1))C_j/j (R5E Σ(a)(ii)). ∎

So R5E §4.1's OPEN average is PROVED, with rate log j/j in place of the 1/j that R5E's Poisson–Dirichlet heuristic
expected. It is a statement about j → ∞ only. The constant is large: the per-pair bound on P²d_J ≤ 1 first drops below ½
near j = 6974.

## 3. Proposition U: every class at once, against the background mass

### 3.1 The mass count

For a candidate pair (m, J), J = [kh, (k + 1)h), put s = 2^{−M}h, W⁺ = [kh − h, kh + 2h + s] (length ≤ 4h) and

  E(J) := (μ(W⁺) − own_m(W⁺))/(Lh) ≥ 0     (own_m ≤ μ as measures, Lemma N).

**Proposition U. PROVED.** Let K > 4 and h < τL/(16·2^M) (and h ≤ 1/12). For every candidate pair (m, J),
  #{n heavy at (j, M, τ, L), prefix-unrelated to m, u_n ∈ N_j(J)} ≤ 2^{M+1}·E(J)/((1 − 4/K)τ).
At K = 8 the factor is 4·2^M/τ.
*Proof.* Let A be the set of such n, ordered by the prefix relation.
(a) *Chains have at most two elements.* If n ≺ n′ in A (n a prefix of n′), then n′ = nr with every prime q | r above
P(n), and a_q ≤ u_r = u_{n′} − u_n ≤ 3h. As a_q > 1/q, q > 1/(3h), so φ(r) ≥ q − 1 > 1/(4h). A chain n ≺ n′ ≺ n″ would
give φ(n″) > 1/(16h²) > 2^M/(τLh) ≥ Π(1, y)2^M/(τLh), so n″ is not heavy.
(b) *#A ≤ 2·#A_max*, A_max the maximal elements. A non-maximal n has a successor in A, which is maximal by (a). Two
non-maximal n₁ ≠ n₂ with a common successor n′ would both be prefixes of n′, hence comparable (the prefixes of n′ are
nested), giving a chain of three. So choosing one successor is injective.
(c) *Mass.* A_max ∪ {m} is prefix-free (antichain; every n ∈ A is unrelated to m), so their own events are disjoint
(Lemma P) and Σ_{n∈A_max} own_n(W⁺) + own_m(W⁺) ≤ μ(W⁺). For n ∈ A: [u_n, u_n + s] ⊂ W⁺, and
own_n([u_n, u_n + s]) = (Π(1, P(n))/φ(n))·ν_{P(n)}([0, s]). As n is y-smooth (y = K/s), ν_{P(n)}([0, s]) ≥
Π(P(n), y)·P(R ≤ s), R = Σ_{p>y} B_p a_p, and E R ≤ Σ_{t>y} 2/t² ≤ 4/y = 4s/K, so P(R ≤ s) ≥ 1 − 4/K (Markov, as in
R5D Lemma T′-lo). Hence own_n(W⁺) ≥ (1 − 4/K)Π(1, y)/φ(n) ≥ (1 − 4/K)τLh2^{−M}. Combine with (b). ∎

The bound counts every unrelated class at once: top siblings, single-prime replacements and cousins. It is lossy
(a large E need not come from heavy atoms in N_j(J)), but it turns C2's count into a statement about μ alone.

### 3.2 The hypothesis, and what it gives

For η ∈ (0, 1] let S_j(η) = {candidate pairs: P(m)²d_J ≤ η}. R5E's set is S_j(1).

**Lemma S. PROVED given KNOWN.** If 1/j ≤ η_j ≤ 1, the pairs in S_j(η_j) have Λ-measure (1 − log 2 + o(1))Λ_j(L).
*Proof.* R5E Corollary Σ(c)(a), with the condition P²d > η_j in place of P²d > 1: it reads P > x(d)^{α(d)} with
α(d) = ½·log(η_j/d)/log x(d). Here log x(d) = log(1/d) − 2 log log(1/d) + O(1) and log(1/η_j) ≤ log j, while
log log(1/d) = log j + O(1), so α(d) > ½ and α(d) = ½ + O(log j/j) for large j. The rest of that proof (Lemma Φ's upper
bound at α(d), monotonicity and the lower bound at ½ + η) is unchanged. ∎

**Hypothesis BG⁰(L) (OPEN).** There are η_j → 0 with η_j ≥ 1/j such that
  ε_j := (1/#S_j(η_j))·Σ_{(m,J)∈S_j(η_j)} E(J) → 0.

**Corollary U1 (conditional count). PROVED given BG⁰.** Σ_{S_j(η_j)} #{unrelated heavy atoms in N_j(J)} ≤
(2^{M+1}ε_j/((1 − 4/K)τ))·#S_j(η_j), for K > 4 fixed and h < τL/(16·2^M) (Proposition U's hypotheses). So for
M_j → ∞, τ_j → 0 with 2^{M_j}/τ_j = o(1/ε_j) and h < τ_jL/(16·2^{M_j}) (true for large j when M_j = o(j) and
τ_j ≥ 2^{−o(j)}), the conditional count per pair of
S_j(η_j) tends to 0, for all classes together. *Proof.* Sum Proposition U. ∎

**Corollary U2 (BG_c). PROVED given BG⁰ and KNOWN.** BG⁰ implies BG_c(L) of R5E §3 for every c < 1 − log 2.
*Proof.* By Markov at most 5ε_j·#S_j(η_j) pairs of S_j(η_j) have E(J) > 1/5 (= 0.20). Take a pair with E(J) ≤ 1/5.
(i) J is a candidate for m only: another candidate pair (m″, J) has m″ unrelated to m (Lemma D), its own event is
disjoint from m's (Lemma P), and own_{m″}(J) ≥ (1/4 − o(1))Lh (Proposition Λ), so E(J) ≥ 1/4 − o(1) > 1/5.
(ii) μ − own_m is a nonnegative measure and J ⊂ W⁺, so μ(J) − own_m(J) ≤ E(J)Lh ≤ Lh/5 < own_m(J). So μ(J) <
2·own_m(J). By (i) different pairs give different cells, so the cells meeting BG's conditions have measure
≥ (1 − 5ε_j)h·#S_j(η_j) = (1 − 5ε_j)(1 − log 2 + o(1))Λ_j(L) (Lemma S). ∎

So R5E's two OPEN items for the conditional-count part of C2, cousins (§4.2) and BG_c (§3), reduce to BG⁰. BG⁰ is
a statement about μ near own-dominated cells and mentions no atom count.

### 3.3 Is BG⁰ plausible? (HEURISTIC)

The background μ(W⁺) − own_m(W⁺) has (a) the tails of the other atoms of the ancestor a = m/P(m)'s comb, (b) the spikes
of unrelated atoms (siblings, replacements, cousins) and their tails, and (c) the diffuse rest.
(a) The atoms ap′, p′ = P + t just above P, lie to the left of u_m at distance Δ_t ≈ t/P² + d from the cell. Their own
densities ℓ_{ap′}(Δ_t), summed over primes p′ ∈ (P, 4P/3], are ≈ (e^{−γ}/(φ(a)P log P log²P))·P²·Σ_{t≤P/3} 1/(t + P²d) ≈
e^{−γ}P²/(φ(m) log²P): the prime density 1/log P and the harmonic sum log P cancel. Against ℓ_m(d) that is
P²d·(log(1/d)/log P)². On P²d ≍ 1 this is ≍ 4 (log(1/d) ≈ 2 log P there), so **E does not tend to 0 on R5E's whole set
S_j(1)**; on S_j(η_j) it is O(η_j).
(b) By Proposition U read backwards, and by the census of §6, unrelated heavy atoms sit next to a few percent of the
S_j(1) pairs at j ≤ 24, and the Poisson model says ≍ 2^M/(τLj).
(c) The Lebesgue-typical cell density decays like 1/j (R5c, median log-density), which gives E = O(1/(Lj)) if the
cells next to own spikes see a typical diffuse part. That is the unproved step.
So BG⁰ is plausible with ε_j ≍ η_j + 1/(Lj). Two warnings. BG⁰ asks for more than BG_c: E → 0 on average, not E < 1/4. And
R5d's own heuristic for BG was off by a constant (R5e), so this one should be red-teamed before anything rests on it.

## 4. What C2 still needs

| item | status |
|---|---|
| top siblings on P²d_J ≤ 1 (R5E Σ(a)) | PROVED given KNOWN, O(1/j) |
| all single-prime replacements on P²d_m ≤ κ (Proposition R) | PROVED given KNOWN, O(log j/j) |
| cousins (ω(b′) ≥ 2) on S_j(η_j) | PROVED given BG⁰ (Corollary U1); BG⁰ OPEN |
| BG_c(L), c < 1 − log 2 | PROVED given BG⁰ (Corollary U2); BG⁰ OPEN |
| BG⁰ itself | OPEN; HEURISTIC §3.3 |
| subtree localisation (hazard among *alive* nodes, R5E RT1) | OPEN, not attacked |
| C1 (balance off heavy atoms), C3 (drift), R5d′ | OPEN, not attacked |

## 5. Red-team

* **RT1 (Lemma R's β_j < ½).** Explicit: at L = 1 from j = 3. For small L the threshold is j > 2.123/√L. It
  uses Fact 0 (d_J ≤ h^θ) and Lemma E(i), (iii), which need only d_J ≥ 2h. E(ii) (b, b′ ≠ 1) needs small h, but Lemma R
  assumes b ≠ 1 as part of the class and b′ = p′ ≠ 1.
* **RT2 (Proposition R sums over all of m's cells).** The bound for the pairs with P²d_J ≤ 1 sums over every cell of
  such m (an upper bound), and Lemma Ω over every m with φ(m) ≤ X₀, not only candidates. Both only enlarge it.
* **RT3 (the log j).** It comes from Σ ω(m) ≈ X₀ log log X₀ and is not optimised. Requiring φ(m/b) ≤ 2β_j p′ (Lemma R)
  as well would cut it further; not needed for → 0.
* **RT4 (Proposition U's chain step).** Needs h < τL/(16·2^M): for M_j = o(j) and τ_j → 0 slower than any power of h this
  holds for large j. Lemma P's disjointness is for the own *events*; own_n(W⁺) is the μ-mass of that event's U in W⁺,
  so disjoint events give additive masses. The (1 − 4/K) step uses that heavy atoms are y-smooth with y = K/s; that is in
  the definition (R5E §0).
* **RT5 (is Proposition U circular?).** No: it bounds a count by a mass, and BG⁰ is a hypothesis about the mass. It is
  lossy on S_j(1) (HEURISTIC, §3.3(a): E is large there, while the census shows few atoms). That is why BG⁰ is stated on S_j(η_j).
* **RT6 (Lemma S's range).** η_j ≥ 1/j keeps α(d) > ½. For η_j smaller than a power of 1/j the threshold moves on the
  Dickman scale and the fraction would have to be recomputed.
* **RT7 (evidence vs the asymptotics).** At j ≤ 24 the S_j(1) fraction of pairs is 0.673 (j = 24), far from
  1 − log 2; R5e saw the same slow approach at j = 32. The census says nothing about BG⁰'s limit.
* **RT8 (direction).** Nothing here bears on whether a point with 0 < f′ < ∞ exists. Proposition R removes one way the
  hazard could have been large. BG⁰ failing would not give NO either: it would block this route to C2.
* **Not attacked:** BG⁰, the subtree localisation, C1, C3, R5d′, Lean.

## 6. Evidence (floats; structural checks are exact, positions are float64)

`pair_census.py` lists, at j = 18, 20, 22, 24 with L = 1, θ = 0.72, M = 0, τ = 1, K = 1, **every** candidate pair
(census, no sampling) and every heavy atom n ≠ m with u_n ∈ N_j(J), drops the prefix-related ones and classifies the
rest. The single-prime hits are found twice: from the atom list, and by scanning the p′-window of every divisor b ≠ 1 of
m against a prime table; the two sets must be equal. Checks: C1 (Lemma R: no non-top b), C2 (Proposition R(i) per m),
C3 (Lemma E(iii) and Lemma R′ on every unrelated hit). Plants: P1 puts phantom primes in the scan's table at non-top b of
three shapes ({q_min}, {q_min, q₂}, {P, q_min}) and must be flagged as exactly that set at every level; P2 shrinks C3's
constant 2β_j to β_j/8; P3 shrinks C2's bound to ω(m); P4 raises Lemma E(iii)'s threshold δb′φ(b) ≥ 1 to 3 (must go red
at every level). The atom list is complete: the script asserts m/φ(m) < 7 for every m ≤ 7X′ (primorial bound). BLIND: an atom within float rounding of a window edge; the other
non-top shapes for P1 (the scan treats all divisors alike, but only three shapes were planted); every other (j, L, M, τ).

```
## j=18 h=2^-18 L=1 theta=0.72 beta_j=0.00696  X0=530  heavy X'=11795 atoms=11786  candidate m=420
pairs 1961, own-dominated (P^2 d_J <= 1) 1880 (fraction 0.959); prefix-related atoms dropped 0
class (hits in N_j)                 all        own     per pair per own pair
top siblings (b = P)                  7          0       0.0036       0.0000
other single-prime                    0          0       0.0000       0.0000
cousins omega(b')>=2                 93         91       0.0474       0.0484
  of which b top segment             93         91       0.0474       0.0484
  of which g = 1 (b = m)             39         37       0.0199       0.0197
pairs with >= 1 unrelated heavy atom in N_j: all 0.0500, own 0.0473;  Poisson model cK/j = 0.1350
C1 non-top single-prime b: 0 (real), census sets (a)=(b): True (7 hits)
C2 per-m Prop R: violations 0, worst ratio 0.0514;  C3/E: violations 0 / 0, worst phi(g)/(2 beta b') 0.2311
## j=20 h=2^-20 L=1 theta=0.72 beta_j=0.00564  X0=1697  heavy X'=42466 atoms=42476  candidate m=1345
pairs 7118, own-dominated (P^2 d_J <= 1) 6116 (fraction 0.859); prefix-related atoms dropped 0
class (hits in N_j)                 all        own     per pair per own pair
top siblings (b = P)                137          0       0.0192       0.0000
other single-prime                    0          0       0.0000       0.0000
cousins omega(b')>=2                242        228       0.0340       0.0373
  of which b top segment            242        228       0.0340       0.0373
  of which g = 1 (b = m)             92         78       0.0129       0.0128
pairs with >= 1 unrelated heavy atom in N_j: all 0.0499, own 0.0343;  Poisson model cK/j = 0.1215
C1 non-top single-prime b: 0 (real), census sets (a)=(b): True (137 hits)
C2 per-m Prop R: violations 0, worst ratio 0.1120;  C3/E: violations 0 / 0, worst phi(g)/(2 beta b') 0.2439
## j=22 h=2^-22 L=1 theta=0.72 beta_j=0.00466  X0=5557  heavy X'=154425 atoms=154400  candidate m=4491
pairs 26300, own-dominated (P^2 d_J <= 1) 19504 (fraction 0.742); prefix-related atoms dropped 0
class (hits in N_j)                 all        own     per pair per own pair
top siblings (b = P)               1357          0       0.0516       0.0000
other single-prime                    0          0       0.0000       0.0000
cousins omega(b')>=2                782        752       0.0297       0.0386
  of which b top segment            780        750       0.0297       0.0385
  of which g = 1 (b = m)            238        210       0.0090       0.0108
pairs with >= 1 unrelated heavy atom in N_j: all 0.0690, own 0.0346;  Poisson model cK/j = 0.1105
C1 non-top single-prime b: 0 (real), census sets (a)=(b): True (1357 hits)
C2 per-m Prop R: violations 0, worst ratio 0.1188;  C3/E: violations 0 / 0, worst phi(g)/(2 beta b') 0.2061
## j=24 h=2^-24 L=1 theta=0.72 beta_j=0.00391  X0=18531  heavy X'=566235 atoms=566238  candidate m=15071
pairs 97889, own-dominated (P^2 d_J <= 1) 65921 (fraction 0.673); prefix-related atoms dropped 0
class (hits in N_j)                 all        own     per pair per own pair
top siblings (b = P)              10812          0       0.1105       0.0000
other single-prime                    0          0       0.0000       0.0000
cousins omega(b')>=2               3075       2969       0.0314       0.0450
  of which b top segment           3059       2953       0.0312       0.0448
  of which g = 1 (b = m)            958        880       0.0098       0.0133
pairs with >= 1 unrelated heavy atom in N_j: all 0.0929, own 0.0355;  Poisson model cK/j = 0.1013
C1 non-top single-prime b: 0 (real), census sets (a)=(b): True (10812 hits)
C2 per-m Prop R: violations 0, worst ratio 0.1225;  C3/E: violations 0 / 0, worst phi(g)/(2 beta b') 0.2364
RF5CHECK PASS
PLANT P1 caught
PLANT P2 caught
PLANT P3 caught
PLANT P4 caught
```

Reading. Lemma R's top segments b ⊋ {P(m)} never produced a replacement atom at these levels; only top siblings did, and
none of those sits next to a P²d_J ≤ 1 pair (as at j = 32 in R5e). The P²d_J ≤ 1 pairs see cousins at
0.0373–0.0484 per pair with no visible trend in j, below the Poisson model's cK/j (cK = 2.4300, R5d). A
fraction 0.28–0.41 of them have g = 1 (the other cousins share a part g with φ(g) ≤ 2β_j b′, Lemma R′): they are
near-collisions of essentially unrelated numbers, the genuine pair correlation. Lemma R′'s ratio φ(g)/(2β_j b′) stays ≤ 0.2439.

## 7. Incumbents (rechecked 2026-11-27 ~10:30Z)

| source | status |
|---|---|
| open question `erdos_50` | GitHub code search (`erdos_50 IsDistributionOfPhiRatio`, `Erdos50.erdos_50`, `erdos_50 HasDerivWithinAt`): FC statement, statement copies, FormalConjectures-Bench tasks, conjectures-io pool, open-math-agents (`erdos_50_schoenberg` proof and a new `reductions/Erdos50.erdos_50_singular.R1.lean`, singular part only), our repos. No proof either way |
| pair correlation of φ(n)/n at fine scale; top-segment structure | not checked against the literature; no novelty is claimed. Tools (Lemma E's integrality, Mertens, N(z) ~ z) are classical |

## 8. Next

R5g (paper): BG⁰ on S_j(η_j). Split the background as in §3.3: (a) the ancestor comb, which should be provable with
Lemma T′-up applied to each ap′ and Brun–Titchmarsh over p′ (expected O(η_j)·own); (b) unrelated atoms, via Proposition U
read the other way only if (c) is in hand; (c) the diffuse part: an upper bound for μ on a 4h-window at distance d from an
own-dominated atom, by the first-hit decomposition of Lemma T′-up applied to μ itself. Then the subtree localisation
(R5E RT1). C1 and C3 after. No numerics on R5b enclosures. Lean only after a reviewed lemma list (Lemma R and
Proposition U are short and elementary: candidates for the first Lean rung).

## 9. Re-run

`VERIFY.md` in this directory.
