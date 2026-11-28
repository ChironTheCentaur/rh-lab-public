# Erdős #50 R5e: the conditional (Palm) hazard: sibling combs, and what they do to BG

Verdict class: **PARTIAL** (2026-11-27, R5e session 1; fresh review PASS WITH NOTES, REVIEW_R5e.md, notes applied). Nothing here is a result on the open question
(`Erdos50.erdos_50`: no x with 0 < f'(x) < ∞). Notation as in `r5c/R5C_LEMMAS.md` §0, `r5c2/R5C2.md` and
`r5d/R5D.md` (U = Σ_p B_p a_p, law μ; h = 2^{-j}; u_m = log(m/φ(m)); Π(y, x); ℓ_m(d) = e^{−γ}/(φ(m) d log²(1/d));
candidate pairs (m, J) with θ = 0.72; Λ_j(L); prefix relation; heavy atoms of Lemma K). Every number below is
printed by `constants_r5e.py` (→ `constants_r5e.out`, which reads θ and c_Λ from `r5d/constants_r5d.out`) or by
`sibling_check.py`, and is pasted by `build_doc.py`, except small integers inside proofs and the BHP exponent
0.525 (a cited theorem's parameter, printed by the script from one literal; 1.475 = 2 − 0.525 below) and the
hand-chosen parameters c₁ = 6, κ ∈ {1, 3} and the evidence run's j = 32, L = 1, sample size.

**Headline.**
1. **Structure of a close unrelated pair (Lemma E, PROVED).** If a heavy atom m′ sits in N_j(J) for a candidate
   pair (m, J) and is prefix-unrelated to m, then after removing g = gcd(m, m′) both cores b = m/g and b′ = m′/g are
   ≠ 1, and the distance δ = u_{b′} − u_b satisfies δ ≥ 1/(b′φ(b)). So every pair that R5D §4's conditional count
   has to bound is a near-collision between two coprime squarefree cores.
2. **The simplest class, top siblings b = P(m), b′ = p′ prime, splits the candidates in three (Propositions Σ,
   Lemma Φ).** Fractions are of the own-spike candidate measure Λ_j(L), on R5d's proved range θ = 0.72:
   * P(m)²d ≤ 1, fraction → 1 − log 2 = 0.3069 (PROVED given KNOWN). There the top siblings contribute
     at most (126.13 + o(1))/j to the conditional count, averaged over all C_j candidate pairs, that is
     (411.1 + o(1))/j averaged over the P²d_J ≤ 1 pairs (PROVED given KNOWN), which → 0.
   * P(m) ≥ (c₁/h)^{1/1.475} (exponent 0.6780, c₁ = 6), fraction → 0.2154 (PROVED given KNOWN, Baker–Harman–Pintz). Every
     candidate cell of such an m holds a top-sibling atom, and its density is ≥ (0.7187 − o(1))·j·L. These
     are not density-L cells.
   * In between, fraction → 0.4777: OPEN. HEURISTIC: none of these cells is own-dominated either. In
     0.3045 of Λ the sibling comb is resolved inside J (bad, like the second bullet). In the remaining
     0.1732 the ancestor m/P(m)'s comb outweighs m's own spike.
3. **Correction to R5d (HEURISTIC, with a PROVED part).** R5d's hypothesis BG(L) asks that ≥ ½ of Λ be cells
   whose mass is at most twice the own spike. By point 2, at least 0.2154 of Λ fails this (PROVED given KNOWN). The
   heuristic says only 0.3069 of Λ can pass, so **BG with the constant ½ is heuristically false**. R5D §3(a)
   already printed this proportion (0.3069) and did not set it beside the ½. The fix is BG_c
   with c < 1 − log 2. That changes the constant of R5d's Corollary, not the exponent A = 1.
4. What stays OPEN for C2: the conditional count from every other unrelated class on the own-dominated candidates
   (single-prime replacements of a smaller divisor, §4.1; "cousins" with ω(b′) ≥ 2, §4.2), plus BG_c, C1 and C3.
   The Poisson model says these → 0 too. Nothing here is evidence for NO.

Direction: **still UNDETERMINED.**

Status words as before: PROVED (here, prose, complete), KNOWN (cited), OPEN, HEURISTIC, EVIDENCE (floats).

## 0. The quantity

Fix L > 0, θ = 0.72, and (M, τ) with M = o(j), τ ≤ 1. Candidate pairs (m, J) are as in R5D §2 (Lemma D):
J = [kh, (k + 1)h) with d_J := kh − u_m ∈ [2h, h^θ] and ℓ_m(d_J) ∈ [L, 2L). For a candidate m let
D_m = {d ∈ [2h, h^θ]: ℓ_m(d) ∈ [L, 2L)} (an interval, ℓ_m being decreasing), d_m = sup D_m, 𝒥_m its candidate
cells, and C_j = Σ_m #𝒥_m, so that h·C_j = Λ_j(L) = (c_Λ + o(1))/(L j) with c_Λ = 0.1575 (Proposition Λ).
R5D §4's conditional (Palm) count is

  H_j := Σ_{(m, J) candidate} #{m′ heavy at (j, M, τ, L), prefix-unrelated to m, u_{m′} ∈ N_j(J)},

and C2 via this route needs H_j ≤ θ′·C_j, θ′ < 1/2, on the candidate pairs that are actually alive.
"Heavy" is Lemma K's notion: m′ is y-smooth (y = K2^M/h) and w_{m′} = Π(1, y)/φ(m′) ≥ τ L h 2^{−M}. Two facts from
R5d are used repeatedly: for small h every candidate has P(m) ≤ m < 1/(3d) for each of its d ∈ D_m (proof of
Proposition Λ), and #{m: D_m ≠ ∅}·h = O(1/(L j²)).

## 1. Lemma E: the core of a close unrelated pair

**Lemma E. PROVED.** Let (m, J) be a candidate pair with distance d = d_J, small h, and let m′ be squarefree,
prefix-unrelated to m, with u_{m′} ∈ N_j(J). Put δ = u_{m′} − u_m, g = gcd(m, m′), b = m/g, b′ = m′/g. Then
(i) h ≤ δ ≤ 2d; (ii) b ≠ 1 and b′ ≠ 1; (iii) δ = u_{b′} − u_b ≥ 1/(b′φ(b)), so b′φ(b) ≥ 1/(2d).

*Proof.* (i) N_j(J) = [kh − h, kh + 2h], so δ ∈ [d − h, d + 2h]; d ≥ 2h gives d − h ≥ h and d + 2h ≤ 2d.
(ii) If b′ = 1 then m′ | m and δ = −u_b ≤ 0, against (i). If b = 1 then m | m′ and b′ = m′/m is coprime to m. As
m′ is not prefix-related to m, b′ has a prime q < P(m). Then δ = u_{b′} ≥ a_q > 1/q > 1/P(m) > 3d, against (i).
(iii) u is additive over coprime squarefree factors, so δ = u_{b′} − u_b = log R with R = b′φ(b)/(bφ(b′)) > 1.
log R ≥ 1 − 1/R = (b′φ(b) − bφ(b′))/(b′φ(b)), and the numerator is a positive integer. ∎

So the pairs fall into classes by the shape of (b, b′):

| class | b | b′ | where treated |
|---|---|---|---|
| top siblings | P(m) | a prime p′ | §2, §3 (PROVED parts) |
| single-prime replacements | any divisor ≠ 1, P(m) of m | a prime p′ | §4.1 (per-m bound PROVED, average OPEN) |
| cousins | any divisor ≠ 1 of m | ω(b′) ≥ 2 | §4.2 (OPEN) |

## 2. Top siblings

For a candidate m with P = P(m), its top siblings are the atoms m′ = (m/P)p′ with p′ prime, p′ ∤ m. Then
u_{m′} − u_m = a_{p′} − a_P. Put sib_N(m, J) = #{p′: u_{m′} ∈ N_j(J)} and sib_J(m, J) = #{p′: u_{m′} ∈ J}.

**Lemma Σ0 (siblings are heavy and unrelated). PROVED.** For j large (depending on M, τ ≤ 1, K ≤ j), every top
sibling counted by sib_N(m, J) is prefix-unrelated to m, is y-smooth, and is heavy.
*Proof.* m ∤ m′ (P ∤ m′) and m′ ∤ m (p′ ∤ m), so neither is a prefix of the other. δ > 0 gives a_{p′} > a_P, so
p′ < P and φ(m′) = φ(m)(p′ − 1)/(P − 1) < φ(m). Also p′ < P < 1/(3d) < y, so m′ is y-smooth. And
w_{m′} > Π(1, y)/φ(m) ≥ Π(1, y)·e^{γ}L d log²(1/d) (because ℓ_m(d) ≥ L). With d ≥ 2h, log(1/d) ≥ θ j log 2,
Π(1, y) ≥ (e^{−γ} − o(1))/log y and log y = (j + M) log 2 + log K = (1 + o(1)) j log 2, this is
≥ (2θ² log 2 − o(1))·j·L h, which exceeds τ L h 2^{−M} for large j. ∎

**Proposition Σ(a) (sparse comb). PROVED given KNOWN.** (i) For every candidate m,
  Σ_{J∈𝒥_m} sib_N(m, J) ≤ 4·(1 + (|D_m| + 3h)·P(m)²).
(ii) Hence for κ ≥ 1 fixed, the candidate pairs (m, J) with P(m)²d_m ≤ κ contribute
  Σ sib_N(m, J) ≤ (4 + 10κ)·(c_top + o(1))·C_j/j,  c_top = 1/((1/θ − 1) log 2) = 3.7098,
to H_j. In particular, the pairs with P(m)²d_J ≤ 1 (then P(m)²d_m ≤ 3, see below) contribute at most
(126.13 + o(1))·C_j/j.
*Proof.* (i) A sibling at position v lies in N_j(J) = [kh − h, kh + 2h] for at most 4 integers k. If it lies in
N_j(J) for some J ∈ 𝒥_m then δ′ = a_{p′} − a_P ∈ D_m⁺ := [min d_J − h, max d_J + 2h], an interval of length
≤ |D_m| + 3h inside (0, ∞). The p′ with a_{p′} ∈ a_P + D_m⁺ form the primes of the interval g(a_P + D_m⁺)
(g = inverse of t ↦ −log(1 − 1/t), decreasing). Its length is ≤ |D_m⁺|·sup_{a ≥ a_P}|g′(a)| ≤ |D_m⁺|/a_P² <
|D_m⁺|P², using |g′(a)| ≤ 1/a² (R5D §1) and a_P > 1/P. An interval of length Y holds ≤ Y + 1 integers.
(ii) If P²d_m ≤ κ then (|D_m| + 3h)P² ≤ (1 + 3h/d_m)·d_m P² ≤ 2.5κ, because d_m ≥ 2h. So each such m contributes
≤ 4 + 10κ. A candidate m needs ℓ_m(2h) ≥ L (ℓ_m is decreasing), that is φ(m) ≤ X₀ := e^{−γ}/(2Lh log²(1/(2h))).
KNOWN: #{m squarefree: φ(m) ≤ x} ~ x (R5D §3). So #{m: D_m ≠ ∅} ≤ (1 + o(1))X₀, and
X₀h = e^{−γ}/(2L(j − 1)² log² 2). Against h·C_j = (e^{−γ}(1/θ − 1)/(2 log 2) + o(1))/(L j) this gives
#{m: D_m ≠ ∅} ≤ (c_top + o(1))·C_j/j. Last claim: D_m = (d_a, d_b] ∩ [2h, h^θ] with ℓ_m(d_a) = 2L, ℓ_m(d_b) = L. Then
d_b/d_a = 2(log(1/d_a)/log(1/d_b))², and log(1/d_b) ≍ j even when d_b > h^θ, because
d_b log²(1/d_b) = 2d_a log²(1/d_a) ≤ 2h^θ(θj log 2)² → 0. So d_b/d_a = 2 + O(1/j) and d_m ≤ (2 + o(1))d_J for every J ∈ 𝒥_m. ∎

**Proposition Σ(b) (resolved comb). PROVED given KNOWN.** KNOWN (Baker–Harman–Pintz, "The difference between consecutive
primes II", Proc. LMS 83 (2001), main theorem; the constant 9/100 is quoted from memory and not re-read against the
paper, and only "≫ x^{0.525}/log x" is used): for x ≥ x₀, π(x) − π(x − x^{0.525}) ≥ (9/100)·x^{0.525}/log x. Let c₁ = 6 (any c₁ > 50/9 = 5.56 works). If h is small and
P(m) ≥ (c₁/h)^{1/1.475} (1/1.475 = 0.6780), then every candidate cell J of m holds a top sibling u_{m′} in
its left half, and
  μ(J)/h ≥ (0.7187 − o(1))·j·L   (0.7187 = 2θ² log 2).
So for every fixed C, once j is large no such J has density ≤ C·L, and no such J satisfies BG's mass condition
μ(J) ≤ 2·own_m(J) (own_m(J) ≤ (2C_up + o(1))Lh by Lemma N).
*Proof.* Let d = d_J and P = P(m). The primes p′ with a_{p′} ∈ [a_P + d, a_P + d + h/2] are those in an interval
[x − ℓ, x] with x = g(a_P + d) ≤ P. Every a in the range has a ≤ a_P + d + h/2 ≤ 1/(P − 1) + 2d ≤ (5/3 + o(1))/P,
because d < 1/(3P). So |g′(a)| ≥ e^{−a}/a² ≥ (9/25 − o(1))P², giving ℓ ≥ (9/50 − o(1))hP² and x ≥ 1/(a_P + d) ≥
(3/5 − o(1))P → ∞. The condition on P gives ℓ ≥ P^{0.525} ≥ x^{0.525}, so the interval holds ≥ (9/100)x^{0.525}/log x
primes. That is more than ω(m) = O(log m), so some p′ ∤ m is among them. Its sibling has
u_{m′} ∈ [kh, kh + h/2]. Lemma A applies to m′ with s = h/2, because P(m′) < P < 1/(3d) ≤ 1/(6h). With K = j it gives
μ([u_{m′}, u_{m′} + h/2]) ≥ (1 − 4/j)Π(1, 2j/h)/φ(m′) = (1 − o(1))e^{−γ}/(φ(m′) j log 2). That interval lies in J.
Finally φ(m′) < φ(m), and 1/φ(m) ≥ e^{γ}L d log²(1/d) ≥ e^{γ}L·2h·θ²j² log² 2. ∎

**Lemma Φ (largest prime factor of m ordered by φ(m)). PROVED given KNOWN.** Uniformly for α in compact subsets of
(1/2, 1),
  #{m squarefree: φ(m) ∈ (x/2, x], P(m) > x^α} = (log(1/α)/2 + o(1))·x   (x → ∞).
For every α ∈ [1/2, 1] the left side is ≤ (log(1/α)/2 + o(1))x, uniformly.
*Proof.* Write m = kp with p = P(m), so φ(k) ∈ (x/(2(p − 1)), x/(p − 1)]. **Upper bound, every α ∈ [1/2, 1]:** the
left side is ≤ Σ_{x^α < p ≤ x+1} N_p, where N_p = #{k squarefree: φ(k) ∈ (x/(2(p − 1)), x/(p − 1)]}. Put
Z = log log x. For p ≤ x/Z, KNOWN #{k: φ(k) ≤ z} ~ z gives N_p = (1/2 + o(1))x/(p − 1) uniformly, and
Σ_{x^α<p≤x/Z} 1/(p − 1) = log(1/α) + o(1) (Mertens). For p > x/Z, N_p ≤ #{k: φ(k) ≤ Z + 1} = O(Z) and there are
O(x/log x) such p, a total of o(x). **Lower bound, α > 1/2:** then every squarefree k with φ(k) ≤ x/(p − 1) has
k ≤ φ(k)·O(log log x) = O(x^{1−α} log log x) < x^α < p for large x. So kp is squarefree with P(kp) = p, and the
upper-bound sum is an exact count. ∎

**Corollary Σ(c) (the three parts of Λ). PROVED given KNOWN.** As j → ∞:
* the pairs with P(m)²d_J > 1 have Λ-measure (log 2 + o(1))·Λ_j(L) = (0.6931 + o(1))Λ_j(L), so the pairs
  with P(m)²d_J ≤ 1 (Σ(a)'s range) have (0.3069 + o(1))Λ_j(L);
* the pairs with P(m) ≥ (6/h)^{1/1.475} (Σ(b)'s range) have (c_bhp + o(1))Λ_j(L), where
  c_bhp = ∫_θ^1 log(1.475t) t^{−2} dt / ∫_θ^1 t^{−2} dt = 0.2154.
*Proof.* Proposition Λ's Fubini argument, with its per-d count (1/2 + o(1))x(d) of m with ℓ_m(d) ∈ [L, 2L)
(x(d) = e^{−γ}/(L d log²(1/d))) replaced by Lemma Φ's count. Write log(1/d) = t·j log 2, t ∈ [θ, 1]. Then
log x(d) = t j log 2 + O(log j). (a) The condition P²d > 1 is P > x(d)^{α(d)} with α(d) = ½·log(1/d)/log x(d)
= ½ + O(log j/j), and α(d) > 1/2. The upper bound of Lemma Φ gives at most log 2 + o(1). For every η > 0, monotonicity
in α and the lower bound at α = ½ + η give at least log(2/(1 + 2η)) − o(1). (b) Here α(d) = 1/(1.475t) + O(1/j),
which lies in [0.6780, 0.9416] + o(1), a compact subset of (1/2, 1). (c) Integrating
e^{−γ} log(1/α)/(2L d log²(1/d)) dd over d ∈ [2h, h^θ] and substituting t (dd/(d log²(1/d)) = dt/(t² j log 2))
gives the stated ratios to Λ_j(L) = (e^{−γ}/(2L j log 2))∫_θ^1 t^{−2}dt·(1 + o(1)). ∎

**The part in between (OPEN; HEURISTIC thresholds).** Pairs with P(m)²d_J > 1 and P(m) < (6/h)^{1/1.475} carry
(0.4777 + o(1))Λ_j(L). Two heuristic thresholds cut it:
* *Comb resolved inside J* once hP² ≳ log P (the expected number of top siblings in J is ≈ hP²/log P, by the prime
  number theorem on the window). On the Dickman scale this is α → 1/(2t), giving the fraction
  c_half = ∫_θ^1 log(2t)t^{−2}dt / ∫_θ^1 t^{−2}dt = 0.5199 of Λ (it is 0.3069 = 1 − log 2 on the
  heuristic range θ = ½). These cells behave as in Σ(b). Proving it needs primes in intervals of length ≈ log x
  (Hardy–Littlewood), far below BHP. Huxley's almost-all theorem (intervals x^{1/6+ε}) would reach a fraction
  0.4329 for almost all such cells. That is a sketch, not proved here.
* *Ancestor-dominated* when 1 ≲ P²d and hP² ≲ log P (fraction 0.1732). The siblings are then spaced
  more than h apart, but the ancestor m/P(m) has spike density ≍ P²/(φ(m) log² P) near u_m + d. Its ratio to
  ℓ_m(d) is ≍ P²d·log²(1/d)/log²P, so its comb, through the tails of its nearest atoms, outweighs m's own spike.

## 3. What this does to BG and to the conditional hazard

**BG (R5D §3) needs its constant changed.** BG(L) asks that the single-candidate cells with μ(J) ≤ 2·own_m(J)
have Lebesgue measure ≥ ½Λ_j(L). Σ(b) and Σ(c) remove a fraction 0.2154 of Λ (PROVED given KNOWN). The
heuristics of §2 remove all but 0.3069. So BG(L) with ½ is heuristically false on the proved range, and on
the heuristic range θ = ½ as well. R5D §3(a)'s own Dickman estimate (the same 0.3069, "a positive proportion")
already said this, and R5d did not set it beside the ½. Restated:

  **BG_c(L) (OPEN):** the single-candidate cells with μ(J) ≤ 2·own_m(J) have measure ≥ c·Λ_j(L), for some c ∈ (0, 1 − log 2).

Under BG_c the Corollary of R5D §3 reads ρ_j(...) ≥ (c·c_Λ − o(1))/(L j). The exponent A = 1 is unchanged, and so
is R5D §4's conclusion about route (b).

**The conditional hazard on the cells that matter.** A cell of density ≈ L that is dominated by one atom's own
spike has, heuristically, P(m)²d ≲ 1 (§2). On the pairs with P(m)²d_J ≤ 1 Σ(a) is PROVED: top siblings add at most
(126.13 + o(1))/j to H_j per candidate pair, normalised by all of C_j. Normalised by the P²d_J ≤ 1 pairs
only, that is (411.1 + o(1))/j, still → 0. Per candidate the count is not small, it is
concentrated: an m with P²d_m ≤ 3 has ≤ 34 top siblings next to all its ≍ d_m/h cells together. So the simplest
deterministic correlation, which the Poisson model of R5C2 leaves out, does **not** push the conditional hazard up
on the P²d_J ≤ 1 pairs (PROVED); that these are the own-dominated cells is HEURISTIC. It does remove most own-spike candidates from the density-L population.

## 4. The other unrelated classes (OPEN)

### 4.1 Single-prime replacements of a smaller divisor

For b | m, b ∉ {1, P(m)} and p′ ∤ m prime with u_{(m/b)p′} ∈ N_j(J): the proof of Σ(a)(i), with u_b in place of a_P,
gives **(PROVED)** Σ_{J∈𝒥_m} #{such p′} ≤ 4(1 + (|D_m| + 3h)/u_b²) for each b. Here u_b > 1/q for every prime
q | b, and every b ∉ {1, P(m)} contains a prime ≤ P₂(m) (second largest), so u_b^{−2} < P₂(m)². Summed over b this
is ≤ 4·2^{ω(m)}(1 + 2.5·P₂(m)²d_m). The "+1" term then averages to Σ_m 2^{ω(m)}/C_j ≍ 1. That does not → 0, so the
**average is OPEN**. The loss is the rounding: a window of length ≪ 1 in p′-space mostly holds no prime, and an
upper bound that sees this needs the windows (one per (m, b)) to have positions that do not correlate with the primes.
HEURISTIC: with Σ_{b} u_b^{−2} ≤ Σ_i 2^{i−1}P_i(m)² (P_i the i-th largest prime of m) and Poisson–Dirichlet gaps,
E[Σ_{i≥2} 2^{i−1}(P_i/P₁)²] = O(1/log m), so this class adds O(1/j) as top siblings do.

### 4.2 Cousins (ω(b′) ≥ 2)

Write b′ = c·p′ with p′ = P(b′). For fixed (m, b, c), the p′ form a comb at u_m − u_b + u_c + a_{p′}, as in §2.
But now c ranges over all squarefree c coprime to m with φ(g)φ(c)p′ ≤ X′, and u_c can come arbitrarily close to
u_b + d. Summing the combs over c re-creates the local intensity of the heavy atoms near u_m + d. In the Poisson model
that is ≍ X′ × (coarse density), which gives R5D §4's ≍ 2^M/(τL′j). Bounding it in μ is the genuine pair-correlation
problem, and Lemma E(iii) (b′φ(b) ≥ 1/(2d)) is the only rigidity used so far. **OPEN.**

**The R5f target, precisely.** On the candidate pairs with P(m)²d_J ≤ 1 (the same set on which BG_c should then be
stated, replacing its mass condition, so that both live on one set):
  Σ #{heavy m′ unrelated to m, u_{m′} ∈ N_j(J), m′ not a top sibling} ≤ θ′·#{such pairs},  θ′ < 1/2,
for M_j → ∞ and τ_j → 0 slowly. Together with BG_c, C1, the subtree localisation and C3, that is what C2 still needs.

## 5. Red-team

* **RT1 (normalisation).** Σ(a)(ii) divides by all candidate pairs C_j. Dividing by the own-dominated pairs only
  multiplies by 1/(1 − log 2 + o(1)), which is stated in §3. Neither is the hazard among *alive* nodes, which C2
  needs. That gap is the subtree localisation, not attacked here.
* **RT2 (Σ(b)'s inputs).** BHP holds for x ≥ x₀ with x₀ not explicit, so Σ(b) is asymptotic. That is all C2 uses.
  The prime p′ must not divide m: there are ≫ x^{0.525}/log x candidates for it and ω(m) = O(log m). Lemma A needs
  s ≤ 1/P(m′). Here P(m′) ≤ max(P(m/P), p′) < P, and P < 1/(3d) for candidates.
* **RT3 (are Σ(b)'s cells a problem for YES?).** No. They are dense cells, D(J) ≥ cjL, so they belong to higher
  density bands, not to a density-L path. What they change is the candidate population (BG), not C2's hazard on a
  density-L path.
* **RT4 (Lemma Φ at α = ½).** The lower bound needs k < p and is proved only for α > 1/2. Σ(c)(a)'s limit log 2 is
  reached through α ↓ 1/2 by monotonicity, as written. The upper bound at α = ½ needs no k < p.
* **RT5 (is this evidence for NO?).** No. It removes candidates from the density-L population (the BG correction),
  but A = 1 and the hazard picture on own-dominated cells are unchanged. The O(1/j) top-sibling bound points, if
  anywhere, to YES, but it covers one class of pairs.
* **RT6 (the heuristic thresholds).** "Resolved" and "ancestor-dominated" in §2 are HEURISTIC. Only the two ends
  (Σ(a)'s P²d ≤ 1 and Σ(b)'s P ≥ (6/h)^{1/1.475}) are proved. The finite-j evidence (§6) shows the asymptotic
  fractions are approached slowly: at j = 32 only 0.106 of candidate cells hold a top sibling, against the
  asymptotic c_half = 0.5199. The poly-log factors in x(d) and in the threshold shift the Dickman exponent by
  O(log j/j).
* **Not attacked:** §4.1's average, §4.2, BG_c, C1, C3, the subtree localisation, R5d′.

## 6. Evidence (floats, not a certificate)

`sibling_check.py` (j = 32, L = 1, θ = 0.72) samples 40000 of the m with a nonempty candidate range uniformly, so
cell counts are Λ-weighted, and counts top siblings exactly against a prime table. It checks Σ(a)(i) for every
sampled m (C1) and Σ(a)(ii) with K = 1 (C2). Three plants must be caught: P1 (bound /log P without the 4), P2 (P² → P)
and P3 (C2's restriction dropped). It also prints the hazard table by r = hP²/log P and a finite-x check of Lemma Φ.
BLIND: float64 cell assignment within rounding of a cell edge, and anything at other (j, L).

```
# R5e sibling check: j=32 h=2^-32 L=1 theta=0.72 sample=40000 of 2611259 candidate-range m (seed 20261127)
# r = h P(m)^2/log P(m); cells = candidate cells of sampled m; inJ = fraction with a top sibling in J;
# meanN = mean number of top siblings in N_j(J) (3 cells)
r bin             cells      inJ    meanN
[0,0.03)         228023    0.002    0.005
[0.03,0.1)        18125    0.053    0.157
[0.1,0.3)         14885    0.175    0.534
[0.3,1)           12115    0.470    1.677
[1,3)              8895    0.862    5.260
[3,10)             7247    0.997   16.778
[10,inf)           6961    1.000   83.275
m with cells 32884; cells 296251; Lambda-weighted fraction of cells with a top sibling in J: 0.106
C1 per-m bound: violations 0 of 32884, worst lhs/bound 0.3533
cells with P^2 d_m > 1: fraction 0.415;  cells with P^2 d_m <= 1: 173282, fraction with a top sibling in N_j: 0.0000
C2 per-m total for P^2 d_m <= 1: max 0 (bound 14), violations 0
# Dickman transfer: x, alpha, fraction of squarefree m with phi(m) in (x/2,x] and P(m) > x^alpha, log(1/alpha)
  262144 0.55 0.7268 0.5978
  262144 0.60 0.6413 0.5108
  262144 0.70 0.4878 0.3567
  262144 0.80 0.3534 0.2231
  262144 0.90 0.2377 0.1054
 2097152 0.55 0.7092 0.5978
 2097152 0.60 0.6234 0.5108
 2097152 0.70 0.4693 0.3567
 2097152 0.80 0.3381 0.2231
 2097152 0.90 0.2192 0.1054
SIBCHECK PASS
PLANT P1 caught
PLANT P2 caught
PLANT P3 caught
```

Reading. The fraction of cells with a top sibling in J increases with r: ≈ 0 for r < 0.03 and ≈ 1 for
r > 3, as the resolved/sparse split predicts. Σ(a)(i) holds with room (worst ratio 0.3533). The cells with
P²d_m ≤ 1 had no top sibling in N_j at all. Lemma Φ's fractions at x ≤ 2^21 lie above log(1/α) and move down from
2^18 to 2^21. Primes m alone add ≈ 1/log x ≈ 0.069 at x = 2^21, which is consistent with slow convergence and is not a check of
the limit.

## 7. Incumbents (rechecked 2026-11-27 ~10:00Z)

| source | status |
|---|---|
| open question `erdos_50` | GitHub code search `erdos_50 IsDistributionOfPhiRatio`: FC statement, statement copies (mathdb-lean `E50_prove.lean`: statement only, `source_has_lean_proof: false`), FormalConjectures-Bench prove/refute tasks, conjectures-io task pool, our repos. No proof either way |
| sibling combs / pair correlation of φ(m)/m at fine scale | not checked against the literature; no novelty is claimed. Tools (BHP, Brun–Titchmarsh, Dickman-type counts) are classical |

## 8. Next

R5f (paper): the §4 target on own-dominated pairs, single-prime replacements first. The averaged version needs the
rounding loss removed, for example by averaging the windows over m with the same m/b. Then cousins, then BG_c with the
same tool. C1 and C3 after that. No numerics on R5b enclosures. Lean only after a red-teamed list survives a fresh
review.

## 9. Re-run

`VERIFY.md` in this directory.
