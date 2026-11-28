# Erdős #50 R5g: BG⁰ is false; own-domination is a condition on every level of m

Verdict class: **PARTIAL** (2026-11-27, R5g session 1; fresh review PASS WITH NOTES, REVIEW_R5g.md, notes N1–N8 applied). Nothing here is a result on the open question
(`Erdos50.erdos_50`: no x with 0 < f'(x) < ∞). It is a negative result about R5f's route to C2: the one open hypothesis
R5f reduced everything to, BG⁰, is false. Notation as in `r5c/R5C_LEMMAS.md` §0, `r5d/R5D.md`, `r5e/R5E.md` and
`r5f/R5F.md` (U = Σ_p B_p a_p, law μ; h = 2^{−j}; u_m = log(m/φ(m)); a_p = −log(1 − 1/p); Π(y, x); ν_y = law of
Σ_{p>y} B_p a_p; ℓ_m(d) = e^{−γ}/(φ(m) d log²(1/d)); candidate pairs (m, J) with θ = 0.72; D_m = (d_a, d_b] ∩ [2h, h^θ];
𝒥_m; C_j; own_m (Lemma N); the prefix relation (Lemma P); W⁺, E(J) and S_j(η) as in R5F §3). Every number below is
printed by `constants_r5g.py` (→ `constants_r5g.out`; it reads θ and the T′-lo exponent 1.4 from
`r5d/constants_r5d.out` and the Baker–Harman–Pintz exponent 0.525 from `r5e/constants_r5e.out`, and checks every exponent
inequality of Theorem G in exact rational arithmetic) or by `level_census.py`, and is pasted by `build_doc.py`, except
small integers inside proofs.

**Headline.**
1. **Theorem G (PROVED given KNOWN): BG⁰ is false.** For every fixed L > 0 and every choice η_j ∈ [1/j, 1], the average
   of E(J) over S_j(η_j) tends to infinity, at least like 2^{(0.261 − o(1))j}. R5f's Corollaries U1 and U2 are
   correct implications from a false hypothesis. The cause is not the top-level comb R5F §3.3(a) priced (that one is
   O(η_j), as R5f said) but a **lower-level ancestor comb**: when the second largest prime P₂ of m is much larger than
   the product of the primes below it, the atoms (m/(P₂P))·s·t, s just above P₂, put a background far larger than m's own
   spike next to u_m, through the tails of their spikes (Proposition V, PROVED given KNOWN).
2. **Lemma Dev (PROVED).** The background μ − own_m is an exact sum over the first prime q ≤ P(m) at which a path
   leaves m: one term per level q, each a ν_q-mass at distance ≈ u_{m≥q}.
3. **Own-domination is a condition on every level (HEURISTIC).** The level-q term has smooth density ≈
   r_q(m)·L with r_q(m) = e^{−γ}q/(Lφ(m_{<q}) log²q (q u_{m≥q})²), which does not depend on d. R5e/R5f's set S_j(η)
   (P(m)²d ≤ η) controls only q = P(m). A cell is own-dominated only if r_q ≲ 1 at every prime q of m, a
   "dense divisors" condition; by the Saias–Tenenbaum count such m are a fraction ≍ log j/j of the candidates. If so,
   **BG_c (R5e) fails for every fixed c > 0 as well** (HEURISTIC): the third change to R5d's BG in three rungs.
4. **Evidence (exhaustive census, floats, j = 20, 24, 28, 32, L = 1).** The fraction of S_j(1) pairs with some lower level
   r_q > 1 is 0.1239, 0.1047, 0.2511, 0.3462; at j = 32 the second largest prime carries 0.3306 of the 0.3462.
   Every check went red on its plant.

Direction: **still UNDETERMINED.** Theorem G is not evidence for NO: the cells it finds are dense (their background is
diffuse and large), so they belong to higher density bands, not to a density-L path. What it removes is the
own-spike picture of the density-L population that R5d–R5f built on. §8 says where the YES construction should look
instead.

Status words as before: PROVED (here, prose, complete), KNOWN (cited), OPEN, HEURISTIC, EVIDENCE (floats).

## 1. Lemma Dev: the background, level by level

For squarefree m and a prime q write m_{<q} = ∏_{p|m, p<q} p, u_{m<q} = Σ_{p|m, p<q} a_p, u_{m≥q} = Σ_{p|m, p≥q} a_p and u_{m>q} = Σ_{p|m, p>q} a_p.

**Lemma Dev. PROVED.** For squarefree m > 1 with largest prime P and every Borel set W,
  μ(W) − own_m(W) = Σ_{q|m} (Π(1, q)/φ(m_{<q}))·ν_q(W − u_{m<q}) + Σ_{q∤m, q<P} (Π(1, q)/((q − 1)φ(m_{<q})))·ν_q(W − u_{m<q} − a_q),
both sums over primes q ≤ P.
*Proof.* Let A be the set of chosen primes (B_p = 1). own_m(W) = P(A ∩ [1, P] = primes of m, U ∈ W) (Lemma N), so
μ(W) − own_m(W) is the probability of U ∈ W on the complement, which is the disjoint union over the least prime
q ≤ P with 1{q ∈ A} ≠ 1{q | m}. On that event A ∩ [1, q) = primes of m_{<q}, of probability
∏_{p<q}(1 − 1/p)·∏_{p|m_{<q}}(1/p)/(1 − 1/p) = Π(1, q⁻)/φ(m_{<q}), and q ∈ A iff q ∤ m, of probability 1 − 1/q or 1/q.
Π(1, q⁻)(1 − 1/q) = Π(1, q) and Π(1, q⁻)/q = Π(1, q)/(q − 1). Given these, U = u_{m<q} (+ a_q if q ∤ m) + Σ_{p>q} B_p a_p
with the last sum independent of everything before, of law ν_q. ∎

The q = P term is R5F §3.3(a)'s ancestor comb (paths through a = m/P that skip P). The other terms were not priced
before. A path that leaves m at q | m lands near u_m only if Σ_{p>q} B_p a_p ≈ u_{m≥q}; since every a_p with p > q is
below a_q ≤ u_{m≥q}, it needs at least two primes above q (when q = P as well). Write n₀ = m_{<q}.

## 2. A lower-level comb that the own spike cannot match

KNOWN inputs. (BHP) Baker–Harman–Pintz (R5E Σ(b)): there are y₀ and c_B > 0 with π(y) − π(y − y^{0.525}) ≥ c_B y^{0.525}/log y
for y ≥ y₀. Only c_B > 0 is used, not its value. (T′-lo) Corollary T′-lo of R5D §1 with Lemma N: as x → 0, uniformly in
primes t ≤ 1/(3x) and windows x^{1.4} ≤ H ≤ x, for squarefree n with largest prime t,
own_n(u_n + [x, x + H]) ≥ (1/4 − o(1))·Π(1, 1/x)H/(φ(n) x log(1/x)). (Mertens) Π(1, z) = (e^{−γ} + o(1))/log z.
(PNT) π(2x) − π(x) ≥ x/(2 log 2x) for large x. The inverse g(a) = 1/(1 − e^{−a}) of p ↦ a_p satisfies 1/a < g(a) ≤ 1 + 1/a
and e^{−a}/a² ≤ |g′(a)| ≤ 1/a² (R5D §1).

**Lemma B. PROVED given BHP.** If y ≥ 2y₀ and 2y^{0.525} ≤ Λ ≤ y/2, the interval (y − Λ, y] holds at least (c_B/4)Λ/log y primes.
*Proof.* Put N = ⌊Λ/y^{0.525}⌋ ≥ Λ/(2y^{0.525}) and z_i = y − i y^{0.525} (0 ≤ i < N). The intervals
(z_i − z_i^{0.525}, z_i] ⊂ (z_{i+1}, z_i] are disjoint, lie in (y − Λ, y], and have z_i ≥ y/2 ≥ y₀, so each holds
≥ c_B (y/2)^{0.525}/log y primes. The total is ≥ (Λ/(2y^{0.525}))·c_B y^{0.525}/(2^{0.525} log y), and
2·2^{0.525} = 2.88 ≤ 4. ∎

**Proposition V (a lower-level comb). PROVED given KNOWN.** Let m be squarefree, q a prime of m with q < P(m), n₀ = m_{<q},
R = u_{m>q}, and I = u_m + [δ, δ + H] with 0 < H ≤ δ ≤ R. Put X = H^{1/1.4} and x_* = max(2H, 142·R^{1.475}). Assume
  (i) R ≤ 1/(12q);   (ii) R(q − 1)² ≥ 4(2q)^{0.525};   (iii) X ≤ R/6;
and that q is large and H small enough for (BHP), Lemma B and (T′-lo) (q ≥ 2y₀, 1/(3R) ≥ 2y₀). Then
  (μ − own_m)(I) ≥ (1/4 − o(1))·(c_B²/25088)·Π(1, 1/H)·H·q·N_b / (φ(n₀)·log(1/H)·log(2q)·log(2/R)),
where N_b = max(0, ⌊log₂(X/x_*)⌋ + 1) and o(1) → 0 as X → 0. (Constants: 2e·9 = 48.93 ≤ 49,
49·2·2^{0.525} = 141.02 ≤ 142, 4·49 = 196, 2·196 = 392, 64·392 = 25088.)

*Proof.* **Step 0 (the family).** For primes q < s < t let n = n₀st. It is squarefree and agrees with m below q,
while q | m and q ∤ n. So m is not a prefix of n (q ∉ n), and n is not a prefix of m (q ∈ m/n lies below P(n) = t).
Two different such n have three more primes than n₀ each, so neither is a prefix of the other. By Lemma P (R5D §2),
applied to the prefix-free family {m} ∪ {n}, (μ − own_m)(I) ≥ Σ_{s,t} own_n(I).

**Step 1 (one atom).** I − u_n = [x, x + H] with x = x_{st} := a_q + R + δ − a_s − a_t. If H ≤ x ≤ X and t ≤ 1/(3x),
(T′-lo) gives own_n(I) ≥ (1/4 − o(1))·Π(1, 1/x)H/(φ(n)x log(1/x)). Here x ≥ H gives Π(1, 1/x) ≥ Π(1, 1/H) and
log(1/x) ≤ log(1/H), and φ(n) ≤ φ(n₀)st. So own_n(I) ≥ (1/4 − o(1))·(Π(1, 1/H)H/(φ(n₀) log(1/H)))·1/(s t x).

**Step 2 (the s-comb).** Let 𝒮 be the primes s with a_q − R ≤ a_s < a_q, i.e. s ∈ (q, y_s], y_s = g(a_q − R).
By (i) and a_q > 1/q, a_q − R ≥ (11/12)a_q, so y_s ≤ 1 + 12q/11 ≤ 2q. On [a_q − R, a_q], |g′| ≥ e^{−a_q}/a_q² ≥ (q − 1)²/2
(a_q ≤ 1/(q − 1) and a_q ≤ log 2), so y_s − q ≥ Λ := R(q − 1)²/2. By (i), Λ ≤ q/24 ≤ y_s/2; by (ii), Λ ≥ 2(2q)^{0.525}
≥ 2y_s^{0.525}. Lemma B on (y_s − Λ, y_s] ⊂ (q, y_s] gives #𝒮 ≥ (c_B/8)R(q − 1)²/log(2q), and as s ≤ 2q,
Σ_{s∈𝒮} 1/s ≥ (c_B/16)R(q − 1)²/(q log 2q) ≥ (c_B/64)Rq/log(2q).

**Step 3 (the t-comb of one s, in dyadic blocks).** Fix s ∈ 𝒮 and put b = a_q + R + δ − a_s ∈ [R + δ, 2R + δ] ⊂ [R, 3R].
For i ≥ 0 let x_i = 2^{−i}X and take the block of t with x_{st} ∈ (x_i/2, x_i], i.e. a_t ∈ [b − x_i, b − x_i/2), for every
i with x_i ≥ x_*; there are N_b such blocks, and every x in them satisfies H < x ≤ X. In t-space the block is
(g(b − x_i/2), y], y = g(b − x_i), of length ≥ (x_i/2)·e^{−3R}/(9R²) ≥ x_i/(49R²) =: Λ_i (|g′(a)| ≥ e^{−a}/a², a ≤ 3R ≤ 1).
Its right end satisfies y ≤ 1 + 1/(b − X) ≤ 1 + 6/(5R) ≤ 2/R (by (iii), b − X ≥ 5R/6), and its left end exceeds
1/b ≥ 1/(3R) ≥ 4q > s by (i). So every t counted is a prime above s, and t ≤ 2/R ≤ 1/(3x) for x ≤ X ≤ R/6: Step 1
applies. Lemma B: Λ_i ≥ 2y^{0.525} because x_i ≥ x_* ≥ 142R^{1.475} ≥ 49·2·2^{0.525}R^{1.475} and
y^{0.525} ≤ (2/R)^{0.525}; Λ_i ≤ X/(49R²) ≤ 1/(294R) ≤ y/2 because y > 1/(3R). So the block holds
≥ (c_B/4)Λ_i/log(2/R) = c_B x_i/(196R² log(2/R)) primes, each with 1/(t x) ≥ (R/2)/x_i, a block total of
≥ c_B/(392R log(2/R)). Summing the blocks: Σ_t 1/(t x_{st}) ≥ c_B N_b/(392R log(2/R)).

**Step 4.** Combine Steps 1–3: Σ_{s,t} own_n(I) ≥ (1/4 − o(1))(Π(1, 1/H)H/(φ(n₀) log(1/H)))·(c_B/64)(Rq/log 2q)·
c_B N_b/(392R log(2/R)). R cancels. ∎

What the proposition says, in the units of BG⁰. Per unit length and in units of L the bound is
≈ e^{−γ}c q N_b/(Lφ(n₀) log²(1/H) log(2q) log(2/R)): it is large when q is large compared with φ(n₀) times a few powers
of j. The own spike of m on I is ≈ ℓ_m·H ≈ L·H. The mass found comes from atoms n₀st at distance between x_* and X
to the LEFT of I (far outside N_j of any cell in I), through their spike tails: it is diffuse background, not a heavy
atom next to a cell. And the hypotheses never mention P(m)²d. (i)–(iii) ask for a jump R = u_{m>q} ≪ 1/q above q and
for P(m) in a window above H^{−0.4843}; the top level can be as own-dominated as one likes.

**Theorem G (BG⁰ is false). PROVED given KNOWN.** Fix L > 0 and put κ = 0.90, π₁ = 0.441, π₂ = 0.36,
ζ = κ − π₁ − π₂ = 0.099. For every choice of η_j ∈ [1/j, 1] there is A > 0 with
  (1/#S_j(η_j))·Σ_{(m,J)∈S_j(η_j)} E(J) ≥ 2^{(π₂ − ζ)j}/j^A = 2^{0.261·j}/j^A   for all large j.
So no η_j makes the averages ε_j of R5F §3.2 tend to 0: Hypothesis BG⁰(L) is false for every L.

*Proof.* The exponents satisfy, in exact arithmetic (`constants_r5g.out`, lines check_*): θ < κ < 1; κ/(1.4·1.475) < π₁
< min(κ/2, κ/1.4) (here 0.4358 < 0.441 < 0.45); π₁/1.475 < π₂ < π₁; 0 < ζ < π₂.
Let Z = 2^{ζj}, Y₂ = 2^{π₂j}, Y = 2^{π₁j} and V_j = {m = p₀P₂P: p₀, P₂, P primes, p₀ ∈ (Z, 2Z], P₂ ∈ (Y₂, 2Y₂], P ∈ (Y, 2Y]}.
For large j these ranges are disjoint and increasing, so m is squarefree with P(m) = P, second largest prime P₂, and
Φ/2 < φ(m) ≤ 8Φ, Φ = ZY₂Y = 2^{κj}.

(a) *Each m ∈ V_j is a candidate and all its pairs lie in S_j(η_j).* d_a and d_b solve d log²(1/d) = e^{−γ}/(cLφ(m)),
c ∈ {2, 1}, so log(1/d) = κj log 2 + O(log j) and d_a, d_b = 2^{−κj + O(log j)} ∈ [2h, h^θ] for large j (θ < κ < 1):
D_m = (d_a, d_b] whole. For every J ∈ 𝒥_m, P²d_J ≤ 4Y²d_b = 2^{(2π₁ − κ)j + O(log j)} (-0.018·j in the exponent)
< 1/j ≤ η_j.

(b) *One window per m.* Put δ = d_a + h and H = min(d_b − d_a − h, δ), I_m = u_m + [δ, δ + H]. Each point of
u_m + [d_a + h, d_b] lies in a cell whose left end is in u_m + (d_a, d_b], so I_m ⊂ ∪_{J∈𝒥_m} J (disjoint cells). As μ − own_m
is a nonnegative measure (Lemma N) and E(J)Lh ≥ (μ − own_m)(J) (J ⊂ W⁺), Σ_{J∈𝒥_m} E(J) ≥ (μ − own_m)(I_m)/(Lh).
Since d_b/d_a = 2 + O(1/j) (R5E Σ(a)), H ≥ d_a/2 for large j.

(c) *Proposition V with q = P₂, n₀ = p₀, R = a_P ∈ (1/(2Y), 2/Y].* δ ≤ R since δ = 2^{−κj+O(log j)}. (i): R ≤ 2/Y and
1/(12q) ≥ 1/(24Y₂), and Y/Y₂ = 2^{(π₁ − π₂)j} → ∞. (ii): R(q − 1)²/(4(2q)^{0.525}) ≥ 2^{(1.475π₂ − π₁)j − O(1)} → ∞.
(iii): X ≤ (2d_b)^{1/1.4} = 2^{−κj/1.4 + O(log j)} and R/6 ≥ 2^{−π₁j}/12, with π₁ < κ/1.4. Blocks: X/(2H) → ∞,
and X/(142R^{1.475}) ≥ 2^{(1.475π₁ − κ/1.4)j − O(log j)} with 1.475π₁ − κ/1.4 = 0.007618 > 0, so
N_b ≥ (0.007618 − o(1))j. Large q, small H, R: as j → ∞. Proposition V, with Π(1, 1/H) ≥ (e^{−γ} − o(1))/log(1/H),
log(1/H), log(2q), log(2/R) ≤ j, q > Y₂ and φ(n₀) < 2Z, gives (μ − own_m)(I_m) ≥ c₁·H·2^{(π₂ − ζ)j}/j³ for a c₁ > 0.

(d) *Sum.* By (PNT), #V_j ≥ ∏ over the three ranges of x/(2 log 2x) ≥ c₂Φ/j³. By (a), d_a log²(1/d_a) = e^{−γ}/(2Lφ(m)) ≥
e^{−γ}/(16LΦ) and log(1/d_a) ≤ j, so H ≥ d_a/2 ≥ c₃/(LΦj²). E ≥ 0 on every pair, so with (b) and (c),
Σ_{S_j(η_j)} E(J) ≥ Σ_{m∈V_j} Σ_{J∈𝒥_m} E(J) ≥ c₁c₂c₃·2^{(π₂−ζ)j}/(L²hj⁸). Finally #S_j(η_j) ≤ C_j = (c_Λ + o(1))/(Ljh)
(Proposition Λ, c_Λ = 0.1575). ∎

*Remarks.* (1) The family V_j carries a fraction ≍ j^{−4} of the pairs; the average blows up because their E is
exponentially large. So Theorem G refutes BG⁰ (an average), not the weaker "E(J) → 0 for all but o(#S_j) pairs".
(2) The window I_m has length ≍ d, so Theorem G says nothing about single cells; at the scale of one cell the tails
of the atoms n₀st are resolved only for d near h (§6, RT2).
(3) Nothing depends on the size of c_B or on y₀; the statement is asymptotic, like Proposition Σ(b) of R5e.

## 3. Own-domination is a condition on every level (HEURISTIC)

Price the level-q term of Lemma Dev with the smooth shape of Lemma T′-up (an upper bound; Proposition V shows the
shape is attained, up to constants and log factors, when the jump is large). For q | m, q < P, the ν_q-mass sits at
distance D = u_{m≥q} + d ≥ a_q from u_{m<q}, where Ψ(q, D) = 1/(qD² log(1/D)) (1/D < q). Against
own_m ≈ ℓ_m(d) = L per unit length, with φ(m)d log²(1/d) = e^{−γ}/L, the ratio is
  r_q(m) = e^{−γ}q/(Lφ(m_{<q}) log²q (q u_{m≥q})²)        (d-free: the log²(1/d) cancels).
At q = P it is R5f's P²d·(log(1/d)/log P)² with P² replaced by P(P − 1)/(P a_P)² and multiplied by ℓ_m(d)/L ∈ [1, 2).
At the bottom level (q = 2, m even) it is e^{−γ}·2/(L log²2·(2u_m)²) = 0.584/L at u_m = 1: a ν₂-mass of
order 1/L that is lumpy at scale h (a typical cell sees much less), the "mean versus median" effect of Remark 1.

So a cell next to u_m is own-dominated only if r_q(m) ≲ 1 at every prime q of m where the level-q mass is diffuse
at scale h, roughly: q ≤ c·L·φ(m_{<q})·log²q·(q u_{m≥q})² for every prime q | m above a bounded size. Up to the
factor (q u_{m≥q})² ≥ 1 and φ in place of the product, that is Tenenbaum's t-dense condition (p_{i+1} ≤ t·p_1⋯p_i) with
t ≍ L log² q. KNOWN (Saias 1997; Weingartner): #{n ≤ x: n is t-dense} ≍ x log t/log x uniformly for 2 ≤ t ≤ x. Transferred
to candidates (φ(m) ≍ 2^{κ j} with κ ∈ [θ, 1]), the own-dominated fraction of Λ_j(L) would be ≍ log(L j²)/j → 0,
not R5e's 1 − log 2. The transfer (squarefree m ordered by φ, the factor (q u_{m≥q})², "diffuse at scale h", and the
O(1)-sized bottom levels) is not proved. If it holds, **BG_c(L) of R5e fails for every c > 0**, and R5d's own-spike
lower bound for ρ_j(L) drops to ≍ (log j)/(L j²).

## 4. Evidence: how many S_j(1) pairs have a lower-level comb (EVIDENCE, floats)

`level_census.py` lists every candidate m at j = 20, 24, 28, 32 (L = 1, θ = 0.72), counts its cells exactly from
the endpoints of D_m, and computes r_q(m) for every prime q < P(m). Checks: C1 recomputes the factorisation and the
ratio vector with `sympy.factorint` on 3000 candidates per level and compares the SETS of (m, q, r_q) and of the rank of
the maximising prime; C2 enumerates
cells one by one from the definition on 2000 candidates per level and compares the SETS of (m, k, in S_j(1)); C3
checks that the prime walk and the φ sieve agree on every candidate (through the top-level identity above, which is
algebraic). Plants: P1 corrupts one candidate's smallest-prime-factor
entry per level (C1 must flag exactly that m at every level), P2 moves the left cell boundary by one (C2 must fail),
P3 drops a_q from u_{m≥q} (C1 must fail), P4 adds 1 to one sieve φ (C3 must fail). BLIND: C2 shares
the sieve's φ and d_b (C1, C3 cover φ); cell edges within float rounding; other (j, L); the threshold 1 for
r_q, whose constant the heuristic does not fix.

```
# R5g level census: j, L = 1, theta = 0.72; fractions are over candidate pairs (m, J)
## j=20 h=2^-20 X0=1697 candidates m=1345 pairs=7118
S_j(1) pairs 6116 (fraction 0.8592 of pairs)
among S_j(1) pairs: max_{q<P} r_q > 1: 0.1239   > 5: 0.0000   omega(m)=1 (no lower level): 0.1171
  argmax at the 2-th largest prime (r > 1): 0.1189
  argmax at the 3-th largest prime (r > 1): 0.0051
  argmax at the 4-th largest prime (r > 1): 0.0000
  argmax at the 5-th largest prime (r > 1): 0.0000
  argmax at the >= 6-th largest prime (r > 1): 0.0000
C1 sympy triples equal: True (subsample 1345, ranks compared 230, mismatching m 0);  C2 cell sets equal: True (7118 vs 7118);  C3 top-level identity max rel err 6.7e-16
## j=24 h=2^-24 X0=18531 candidates m=15071 pairs=97889
S_j(1) pairs 65921 (fraction 0.6734 of pairs)
among S_j(1) pairs: max_{q<P} r_q > 1: 0.1047   > 5: 0.0000   omega(m)=1 (no lower level): 0.0076
  argmax at the 2-th largest prime (r > 1): 0.0470
  argmax at the 3-th largest prime (r > 1): 0.0578
  argmax at the 4-th largest prime (r > 1): 0.0000
  argmax at the 5-th largest prime (r > 1): 0.0000
  argmax at the >= 6-th largest prime (r > 1): 0.0000
C1 sympy triples equal: True (subsample 3000, ranks compared 732, mismatching m 0);  C2 cell sets equal: True (13253 vs 13253);  C3 top-level identity max rel err 6.7e-16
## j=28 h=2^-28 X0=215154 candidates m=176768 pairs=1366481
S_j(1) pairs 851210 (fraction 0.6229 of pairs)
among S_j(1) pairs: max_{q<P} r_q > 1: 0.2511   > 5: 0.0000   omega(m)=1 (no lower level): 0.0000
  argmax at the 2-th largest prime (r > 1): 0.2053
  argmax at the 3-th largest prime (r > 1): 0.0451
  argmax at the 4-th largest prime (r > 1): 0.0007
  argmax at the 5-th largest prime (r > 1): 0.0000
  argmax at the >= 6-th largest prime (r > 1): 0.0000
C1 sympy triples equal: True (subsample 3000, ranks compared 891, mismatching m 0);  C2 cell sets equal: True (15710 vs 15710);  C3 top-level identity max rel err 7.8e-16
## j=32 h=2^-32 X0=2611403 candidates m=2148817 pairs=19385766
S_j(1) pairs 11584379 (fraction 0.5976 of pairs)
among S_j(1) pairs: max_{q<P} r_q > 1: 0.3462   > 5: 0.0035   omega(m)=1 (no lower level): 0.0000
  argmax at the 2-th largest prime (r > 1): 0.3306
  argmax at the 3-th largest prime (r > 1): 0.0053
  argmax at the 4-th largest prime (r > 1): 0.0103
  argmax at the 5-th largest prime (r > 1): 0.0000
  argmax at the >= 6-th largest prime (r > 1): 0.0000
C1 sympy triples equal: True (subsample 3000, ranks compared 999, mismatching m 0);  C2 cell sets equal: True (18061 vs 18061);  C3 top-level identity max rel err 8.9e-16
LEVCHECK PASS
PLANT P1 caught
PLANT P2 caught
PLANT P3 caught
PLANT P4 caught
```

Reading. Among the pairs with P²d_J ≤ 1, those whose m has a lower level with r_q > 1 are 0.1239 → 0.3462 of
the set from j = 20 to 32, rising, and at j = 32 the second largest prime carries 0.3306 of the 0.3462. The
levels j ≤ 32 are far from the asymptotic regime of §3 (log j/j is not small there), so this shows the direction of
the effect, not its limit.

## 5. What this does to C2

| item | before (R5f) | now |
|---|---|---|
| BG⁰ (average of E over S_j(η_j) → 0) | OPEN, the one hypothesis | **FALSE** (Theorem G, PROVED given KNOWN) |
| Corollaries U1, U2 | PROVED given BG⁰ | correct, but their hypothesis is false |
| BG⁰ in probability (E(J) ≤ ε for all but o(#S_j(η_j)) pairs) | not stated | OPEN; HEURISTICALLY false on S_j(η_j) (§3, §4) |
| BG_c(L), c < 1 − log 2 | OPEN, implied by BG⁰ | OPEN; HEURISTICALLY false for every c > 0 (§3) |
| cousins on own-dominated pairs | PROVED given BG⁰ | OPEN; needs a direct pair-correlation bound |
| Proposition U (count ≤ c·E pointwise), Propositions R, Σ(a), Lemma R | PROVED | unchanged |
| subtree localisation, C1, C3, R5d′ | OPEN | unchanged |

Two notes for whoever restates the hypotheses. (a) C2 needs the FRACTION of children with ≥ 1 unrelated heavy atom,
not the mean count; Proposition U gives count ≥ 1 ⇒ E(J) ≥ (1 − 4/K)τ2^{−M−1}, so a statement "E(J) small for all but
o(#) pairs" on the right set is what U1 needed, and an average was never necessary. (b) The right set is not S_j(η):
it is the pairs whose m passes every level of §3 ("dense" m), and by §3 it carries a fraction → 0 of Λ_j(L).

## 6. Red-team

* **RT1 (Proposition V's prime counts).** Both combs use BHP in intervals of length ≥ 2y^{0.525} (Lemma B), with
  y₀ not explicit: the result is asymptotic. Step 3's blocks need R^{1.475} ≪ X = H^{1/1.4}, i.e. P(m) ≳
  H^{−0.4843}, which is why Theorem G takes P = 2^{π₁j} in a thin window of exponents, κ/(1.4·1.475) = 0.4358 < π₁ < 0.45 = κ/2.
  With primes in almost all short intervals (Huxley) the window would widen; not needed for Theorem G.
* **RT2 (window versus cell).** Proposition V bounds the mass of a window of length H ≍ d, so Theorem G is about
  averages over m's cells. A per-cell version needs (T′-lo) at window h and distance x ≤ h^{1/1.4}, so blocks with
  x_* ≤ h^{1/1.4}: P(m) ≳ h^{−0.4843}, which with P²d ≤ η allows only d ≤ η·h^{0.9685}, the bottom end of
  the d-range (a fixed positive share of Λ_j on the Dickman scale). Done with care, that would put a positive fraction
  of S_j(η_j) outside BG⁰-in-probability rigorously. It is a sketch, not done.
* **RT3 (are the atoms n₀st really unrelated to m, and distinct from the own spike?).** Step 0: q | m, q ∤ n, and both
  agree below q, so neither is a prefix of the other; Lemma P then makes the own events disjoint. own_m is never
  counted, because own_m's event fixes q ∈ A and own_n's fixes q ∉ A.
* **RT4 (does Theorem G use P²d at all?).** Only to place V_j inside S_j(η_j): P²d_J is exponentially small there,
  so every η_j ∈ [1/j, 1] contains these pairs. The mechanism is the jump between P₂ and p₀, which S_j(η) does not see.
* **RT5 (is this evidence for NO?).** No. The cells found have background ≫ L: they are dense cells. A density-L path
  needs cells whose total density is ≈ L; Theorem G says the own spike is the wrong description of such cells, not
  that they do not exist. The mass bookkeeping of R5D §3(b) still says every density band carries ≍ 1/j of μ.
* **RT6 (the heuristic of §3).** r_q uses the T′-up shape, an upper bound, and the threshold 1 is not derived; the
  t-dense count is KNOWN for integers ordered by size, not for squarefree m ordered by φ with the extra factor
  (q u_{m≥q})². The census (§4) only shows the share of S_j(1) with a lower-level r_q > 1 growing over j = 20..32.
* **RT7 (R5f's §3.3(c)).** R5f estimated the diffuse part with the Lebesgue-typical (median) cell density ≈ 1/j.
  BG⁰ is an average, and averages over windows next to atoms see means, not medians. Theorem G's mechanism is
  different (a structured comb), but the same median-versus-mean slip would have sunk BG⁰ on its own.
* **Not attacked:** the per-cell version (RT2), the transfer in §3, a corrected hypothesis on dense m, C1, C3, the
  subtree localisation, R5d′, Lean (Lemma Dev and Lemma B are short; Proposition V needs T′-lo in Lean first).

## 7. Incumbents (rechecked 2026-11-27 ~10:40Z)

| source | status |
|---|---|
| open question `erdos_50` | GitHub code search (`erdos_50 IsDistributionOfPhiRatio`, `Erdos50.erdos_50`, `erdos_50 HasDerivWithinAt`): FC statement, statement copies (mathdb-lean, ryantuck/erdos-ai), FormalConjectures-Bench tasks, conjectures-io pool, open-math-agents (`erdos_50_schoenberg` proof, `erdos_50_singular.R1` reduction), our repos. No proof either way |
| local structure of φ(n)/n near φ(m)/m at several levels; t-dense counts | Toulmonde (Acta Arith. 121, 2006) and Tenenbaum–Toulmonde (FACM 35, 2006) give the one-atom asymptotic; Saias (1997) and Weingartner give the t-dense counts used heuristically in §3. Lemma Dev, Proposition V and Theorem G were not checked against the literature; no novelty is claimed |

## 8. Next (R5h)

The own-spike population is the wrong population. Cells whose mass is the diffuse tail of many atoms at distance
≫ h (Proposition V's mechanism) are, by Lemma T′, smooth at scale h, and balanced at every fixed depth M unless an atom
sits within ≈ 2^{−M}h: that is C1's conclusion for free on such cells. Proposed R5h (paper): (1) define *diffuse cells*
(no atom with own mass ≥ τLh2^{−M} in N_j, total background from tails at distance ≥ h^{1−ε}) and prove Lemma T′-type
two-sided bounds for their density from Lemma Dev; (2) count them per density band (mass bookkeeping, R5D §3(b));
(3) restate C2 on diffuse cells: a child stays diffuse unless a heavy atom lands in it, a pair-correlation hazard of
the R5e type but now against a smooth background. Do the per-cell version of Theorem G (RT2) only if R5h needs it.
No numerics on R5b enclosures. Lean candidates: Lemma Dev, Lemma B.

## 9. Re-run

`VERIFY.md` in this directory.
