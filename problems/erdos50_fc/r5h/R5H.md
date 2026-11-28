# Erdős #50 R5h: diffuse cells satisfy C1, but they do not persist along a path

Verdict class: **PARTIAL** (2026-11-27, R5h session 1). Nothing here is a result on the open question
(`Erdos50.erdos_50`: no x with 0 < f'(x) < ∞). Notation as in `r5c/R5C_LEMMAS.md` §0, `r5d/R5D.md`, `r5f/R5F.md` and
`r5g/R5G.md` (U = Σ_p B_p a_p, law μ; h = 2^{−j}; u_m = log(m/φ(m)); a_p = −log(1 − 1/p); g(a) = 1/(1 − e^{−a}), the inverse
of p ↦ a_p; Π(y, x); ν_y = law of Σ_{p>y} B_p a_p; ℓ_m(d) = e^{−γ}/(φ(m) d log²(1/d)); own_m, w_m = Π(1, P(m))/φ(m) (Lemma N);
the prefix relation (Lemma P); N_j(I) = I with its two neighbours; Lemma B0's (M, τ)-goodness). Every number below is
printed by `constants_r5h.py` (→ `constants_r5h.out`; it reads the T′-lo exponent 1.4, C_up, the coefficient
12.5506 and the Huxley exponent from `r5d/constants_r5d.out`, and checks every exponent inequality used here in
exact rational arithmetic) or by `split_check.py`, and is pasted by `build_doc.py`, except small integers inside proofs.

**Headline.**
1. **Lemma T″ (PROVED given KNOWN): the spike kernel is asymptotically flat on short windows.** Uniformly in
   1 ≤ y ≤ 1/(3d) and d^κ ≤ s ≤ d/log²(1/d), for any fixed κ < 17/12, ν_y([d, d + s]) = (1 + o(1))·Π(y, 1/d)·s/(d log(1/d)).
   R5d's Lemma T′ had the constants 1/4 and 135; here both are 1 + o(1). Part (b), **Lemma X**, splits that mass by
   where the first chosen prime lands: the share whose remaining distance is below X is (1 + o(1))·log(1/d)/log(1/X),
   Toulmonde's law, at window scale.
2. **C1 holds on diffuse nodes (PROVED given KNOWN).** Lemma F decomposes μ on N_j exactly into a *far* part (own
   spikes of atoms at distance between j³h and s^{1/1.4}, s = 2^{−M}h) and a *near* part. By Lemma T″ the far
   part is flat to 1 + o(1) at every depth M = o(j) (Proposition C1♭). So a node whose near part is a small fraction of
   one subcell's mass is (M, τ)-good, with no τ² and no Poisson input, and its density is Σ ℓ_n(d_n) over its far atoms.
   This is the first population on which R5c's C1 is proved; the population may be empty (by the HEURISTIC of §4 it is
   empty at large j), so this is a statement about where C1 can hold, not that it holds somewhere.
3. **Diffuseness costs a tax at every exit (PROVED given KNOWN).** A far atom leaves the far band within 0.4·j₀
   levels, and when it leaves, at least 0.7143 − o(1) of its mass in the new window is carried by near children
   (Corollary X, from Lemma X). Hence a path that is diffuse on [j₀, 1.4j₀] needs η·2^{−M} ≥ (5.36 − o(1))/(A j₀)
   (Proposition P), and a node dominated by one atom stops being diffuse when that atom leaves (Corollary P′). In
   particular, wherever Proposition P's density bound holds, R5d's own-spike cells stay diffuse for at most
   (1.4 − 1)·log₂(1/d) levels after the node, the time their atom needs to leave the band.
4. **HEURISTIC: diffuse nodes do not exist at large j.** Read Lemma X at the point instead of the window, and the
   successive atoms that carry the density at a point form a renewal chain; the share that ends near is
   ≈ 12/17 = 0.7059 (the Huxley horizon), not small, and 0.5000 of it rides on sparse combs (parents
   farther than h^{1/2}, children spaced more than a subcell apart) where no prime-counting theorem can apply. So
   C2 restated on diffuse cells asks for something the heuristic says is false.
5. **Evidence (floats).** The two exact identities the proofs of Lemma X use (first-hit decomposition, coupling) hold to
   rounding on a truncated law, three planted errors are caught, and the split's shape follows Toulmonde's law where
   the window resolves the primes and breaks into lumps where it does not.

**Route status, plainly.** This rung closes its route without a new opening. The closing is a judgement: what is PROVED
is that balance via Lemma T″ reaches only the Huxley horizon (§1–§3); the shares below and the claim that the rest is as
hard as the question come from the HEURISTIC of §4, not from a proof. Provable balance (Lemma T″) reaches only
the density carried by atoms within the Huxley horizon; everything else needs equidistribution of the points u_m at
scales below the cell. By §4 (HEURISTIC), for roughly half of the density (the sparse combs) that is a Poisson or pair-correlation
statement about the u_m themselves, which I judge to be as strong as the question. Under RH, Selberg's almost-all short-interval
theorem would cover the remaining ≈ 0.2059 (the Huxley gap) but not the sparse half. I do not propose an R5i.
Direction: **still UNDETERMINED**; nothing here is evidence for NO.

Status words as before: PROVED (here, prose, complete), KNOWN (cited), OPEN, HEURISTIC, EVIDENCE (floats).

## 1. Lemma T″ and Lemma X

KNOWN inputs, all as in R5D §1: (Hux) Huxley: π(t) − π(t − Δ) = (1 + o(1))Δ/log t uniformly for t^{7/12+ε} ≤ Δ ≤ t;
(MV) π(x + Y) − π(x) ≤ 2Y/log Y for Y > 1; (Mertens) Π(y, z) = (log y/log z)(1 + O(1/log y)) uniformly in z ≥ y ≥ 2;
Lemma T (R5c): (1 − 4/K)Π(y, K/s) ≤ ν_y([0, s]) ≤ Π(y, 1/s) for K ≥ 4, K/s ≥ 2; Lemma T′-up and Corollary T′-lo (R5d,
the latter with any exponent below 2 − 7/12 = 17/12 in place of 1.4, as R5D §1 notes). |g′(a)| ∈ [e^{−a}/a², 1/a²].

**First-hit decomposition.** For y ≥ 1, ν_y = Σ_{p>y} c_p·δ_{a_p} * ν_p with c_p = c_p(y) := (1/p)Π(y, p⁻)
(condition on the least chosen prime p > y; it exists almost surely because Σ 1/p = ∞, and the sum over q > p is
independent of it). For squarefree n and p > P(n) this reads w_{np} = w_n·c_p(P(n)), so
Σ_{p>P(n)} own_{np} = own_n as measures on (u_n, ∞).

**Coupling (C). PROVED.** For primes y < p₁ < p₂ and Borel V ⊂ [0, a_{p₂}): ν_{p₁}(V) = Π(p₁, p₂)·ν_{p₂}(V).
*Proof.* Σ_{q>p₁} B_q a_q ∈ V forces B_q = 0 for p₁ < q ≤ p₂ (otherwise the sum is ≥ a_q ≥ a_{p₂} > sup V); on that
event, of probability Π(p₁, p₂) and independent of the rest, the sum is Σ_{q>p₂} B_q a_q. ∎

Fix κ with 1.4 ≤ κ ≤ 1.41 (`check_kappa_order`: 1.4 < 1.41 < 17/12 ≤ 3/2); the same proof works for any fixed κ < 17/12, see the remark after Corollary C1♭.

**Lemma T″. PROVED given KNOWN.** As d → 0, uniformly in 1 ≤ y ≤ 1/(3d), d^κ ≤ s ≤ d/log²(1/d), and (for (b))
s·log(1/d) ≤ X ≤ d/√log(1/d):
(a) ν_y([d, d + s]) = (1 + o(1))·Π(y, 1/d)·s/(d log(1/d));
(b) (**Lemma X**) Σ_{p>y, a_p>d−X} c_p·ν_p([d − a_p, d − a_p + s]) = (1 + o(1))·(log(1/d)/log(1/X))·Π(y, 1/d)·s/(d log(1/d)).
(c) The lower bound in (b) holds, as ≥ (1 − o(1))·(log(1/d)/log(1/X))·Π(y, 1/d)s/(d log(1/d)), for every X with
s·log(1/d) ≤ X ≤ d/3.
In atom form (first-hit decomposition with y = P(n), and w_nΠ(P(n), 1/d) = Π(1, 1/d)/φ(n)): for squarefree n with
P(n) ≤ 1/(3d), own_n(u_n + [d, d + s]) = (1 + o(1))ℓ_n(d)s (**Corollary N″**), and the children np whose distance
d − a_p to the window's left end is below X carry the fraction (1 + o(1))·log(1/d)/log(1/X) of it.

*Proof of (b) and (c).* Let Q = {p > y: a_p ∈ (d − X, d + s]} and W_p = [d − a_p, d − a_p + s]. Primes with a_p > d + s have
W_p ⊂ (−∞, 0) and contribute nothing, so the sum is over Q. Every p ∈ Q lies in [g(d + s), g(d − X)], above
1/(d + s) ≥ 1/(2d) > y. Let p* = min Q.
*Coupling.* For p ∈ Q, W_p ∩ [0, ∞) ⊂ [0, X + s] ⊂ [0, a_{p′}) for every p′ ∈ Q, because a_{p′} > d − X ≥ X + s (X ≤ d/3,
s ≤ X/log(1/d)). By (C), ν_p(W_p) = θ_p·ν_{p*}(W_p) with Π_Q ≤ θ_p ≤ 1/Π_Q, Π_Q := ∏_{q∈[g(d+s), g(d−X)]}(1 − 1/q).
That interval has length ≤ (X + s)/(d − X)² + 1 ≤ 3X/d² for small d (X ≤ d/3, X ≥ s ≥ d^κ, κ < 2) and Y := 3X/d² ≥ d^{κ−2},
so log Y ≥ (2 − κ)log(1/d); by (MV) it holds ≤ 2Y/log Y primes, each with 1/q ≤ 2d, so
1 − Π_Q ≤ Σ 1/q ≤ 12X/((2 − κ) d log(1/d)) ≤ 21·X/(d log(1/d)) (`couple_exact` 20.34) → 0 when X ≤ d/√log(1/d).
For (c) with X ≤ d/3 the same count gives Σ 1/q ≤ 21/(3 log(1/d)) → 0. So Π_Q = 1 − o(1) in both cases.
*Fubini.* Σ_{p∈Q} c_p ν_{p*}(W_p) = ∫_{[0,∞)} Σ_{p∈Q} c_p 1{a_p ∈ [d − x, d − x + s]} ν_{p*}(dx). For x ∈ [0, X − s] every p
with a_p ∈ [d − x, d − x + s] is in Q; for x > X + s no p ∈ Q qualifies. With S(a) := Σ_{p>y, a_p∈[a, a+s]} c_p:
  ν_{p*}([0, X − s])·inf_{0≤x≤X−s} S(d − x) ≤ Σ_{p∈Q} c_p ν_{p*}(W_p) ≤ ν_{p*}([0, X + s])·sup_{0≤x≤X+s} S(d − x).
*The prime sum.* For a ∈ [d − X − s, d] the primes with a_p ∈ [a, a + s] fill [g(a + s), g(a)], of length
ℓ ∈ [s e^{−2d}/(a + s)², s/a²]. Here t = g(a) ≤ 1 + 1/a and ℓ ≥ (1 − o(1))·s/a² ≥ (1 − o(1))·d^{κ−2}·(d/a)² ≥ t^{7/12+ε} for small d
because 2 − κ > 7/12 (take ε = (17/12 − κ)/2). By (Hux) the count is (1 + o(1))ℓ/log(1/a), each 1/p = 1 − e^{−a_p} ∈
[a − a²/2, a + s], and Π(y, p⁻) = (1 + o(1))Π(y, 1/a) by (Mertens), since all these p lie in [1/(2a), 2/a]. So
S(a) = (1 + o(1))·Π(y, 1/a)·s/(a log(1/a)). Under (b), X/d → 0 gives a = (1 + o(1))d and S(a) = (1 + o(1))Π(y, 1/d)s/(d log(1/d)).
Under (c), a ∈ [2d/3 − s, d], so Π(y, 1/a) = (1 + o(1))Π(y, 1/d) (Mertens) and a log(1/a) ≤ d log(1/d), hence
S(a) ≥ (1 − o(1))Π(y, 1/d)s/(d log(1/d)).
*The ν_{p*} factor.* Lemma T with K = log(1/X) and (Mertens): ν_{p*}([0, X ± s]) = (1 + o(1))·log p*/log(1/X), and
log p* = log(1/d) + O(1). (Here X − s ≥ X(1 − 1/log(1/d)), log(K/(X − s)) = (1 + o(1))log(1/X), and 1/(X + s) ≥ p*.)
Multiplying the three estimates gives (b), and their lower halves give (c). ∎

*Proof of (a).* Split the first-hit decomposition of ν_y([d, d + s]) by a_p.
(i) a_p > d − X₀ with X₀ = d/√log(1/d): this is (b) with X = X₀ (allowed: s·log(1/d) ≤ d/log(1/d) ≤ X₀), and
log(1/d)/log(1/X₀) = 1 − o(1). This is the main term.
(ii) d/2 < a_p ≤ d − X₀: put d′ = d − a_p ∈ [X₀, d/2). Lemma T′-up applies to ν_p at d′ (d′ ≤ d ≤ d0; s ≥ d^κ ≥ d′^{3/2};
s ≤ d/log²(1/d) ≤ X₀ ≤ d′) and gives ν_p([d′, d′ + s]) ≤ 135·s/(p d′² log(1/d′)) (use Π ≤ 1 and min(1, 1/(pd′)) ≤ 1/(pd′)).
Also c_p ≤ Π(y, 1/d)/p (all these p exceed 1/d) and 1/p² ≤ a_p² ≤ d². Group the p by t = d′ ∈ (2^{−i−1}d, 2^{−i}d],
1 ≤ i ≤ i₁ = ⌈log₂(d/X₀)⌉ (so 2^{i₁} ≤ 2d/X₀): such a_p lie in an interval of length 2^{−i−1}d inside [d/2, d], whose g-image
has length ≤ Y_i := 2^{1−i}/d (|g′| ≤ 4/d² there); Y_i ≥ X₀/d², so log Y_i ≥ ½ log(1/d), and (MV) gives ≤ 2^{3−i}/(d log(1/d))
primes, each with
1/(p²t²) ≤ 2^{2i+2}. Summing, Σ 1/(p² d′²) ≤ 2^{6+i₁}/(d log(1/d)) ≤ 128/(d√log(1/d)), and part (ii) is
≤ (1 + o(1))·17280·Π(y, 1/d)s/(d log(1/d))·(1/√log(1/d)) = o(main).
(iii) a_p ≤ d/2: this is exactly the part (ii) of R5d's proof of Lemma T′-up with h replaced by s (case y < 1/d), run on
the untruncated ν_y (the first-hit decomposition is exact, and Lemma T′-up is proved for every ν_p); it is
≤ (12.5506/log(1/d))·C_up·Ψ(y, d)s = (1694.3/log(1/d))·Π(y, 1/d)s/(d log(1/d)) = o(main).
Lower bound: Corollary T′-lo with exponent κ gives ≥ (1 − o(1))(d/(d + s))²·Π(y, 1/d)s/(d log(1/d)), and s/d → 0. ∎

*Remarks.* (1) The window must exceed d^κ: below the spacing d² log(1/d) of the a_p near d no flatness can hold
(R5D §1 Remark 2), and between d² and d^{17/12} it holds only under a short-interval prime hypothesis stronger than
Huxley's. (2) (b) is Toulmonde's spike law (the remaining distance x after the first hit has P(x ≤ X) ≈ log(1/d)/log(1/X))
proved at window scale with a uniform error.

## 2. Far and near: an exact decomposition, and C1 on diffuse nodes

Fix a level j, a depth M = M_j with M_j = o(j) nondecreasing, s = 2^{−M}h, a node I and N = N_j(I) = [c, c + 3h]. For a
squarefree n (n = 1 allowed, with P(1) := 1, u_1 = 0) put d_n = c − u_n. Call n
* *far-eligible* if j³h ≤ d_n ≤ s^{1/1.4} − 3h and P(n)·(d_n + 2h) ≤ 1/4;
* *near-eligible* if d_n < j³h.
(The band is non-empty for large j because M = o(j).) F_far(N) is the set of far-eligible n no proper prefix of which
is far- or near-eligible, F_near(N) likewise with near-eligible. Far := Σ_{n∈F_far} own_n, Near := Σ_{n∈F_near} own_n.

**Lemma F (stopping decomposition). PROVED.** For every Borel W ⊂ [c, ∞), μ(W) = Far(W) + Near(W).
*Proof.* F = F_far ∪ F_near is prefix-free by construction, so the own events of its members are disjoint (Lemma P).
Let ω have U ∈ W and chosen primes p₁ < p₂ < … (infinitely many, almost surely); put n₀ = 1, n_k = p₁⋯p_k. Then
u_{n_k} ↑ U ≥ c, so d_{n_k} ↓ c − U ≤ 0 and some n_k is near-eligible. Let k* be the least k with n_k far- or
near-eligible; n_{k*} ∈ F and ω lies in its own event. Conversely, on the own event of n ∈ F the prefixes of the chosen
set up to P(n) are exactly the prefixes of n, so the least eligible one is n. Hence P(U ∈ W) = Σ_{n∈F} own_n(W). ∎

**Proposition C1♭ (the far part is flat). PROVED given KNOWN.** There is ε_j → 0, depending only on j and (M_j),
such that for every level-j node I and every level-(j + M) dyadic J′ ⊂ N:
  |Far(J′)/s − Far(N)/(3h)| ≤ ε_j·Far(N)/(3h),
and Far(N)/(3h) = (1 + O(ε_j))·Σ_{n∈F_far} φ_n with φ_n := w_nΠ(P(n), 1/d_n)/(d_n log(1/d_n)) = (1 + o(1))ℓ_n(d_n).
*Proof.* Let n ∈ F_far and J′ = [c + o′, c + o′ + s], 0 ≤ o′ ≤ 3h − s; then own_n(J′) = w_n·ν_{P(n)}([x, x + s]) with
x = d_n + o′ ∈ [d_n, d_n + 3h]. Check Lemma T″(a) with κ = 1.4: x ≤ s^{1/1.4}, so x^{1.4} ≤ s; x ≥ j³h and
log(1/x) < j, so x/log²(1/x) ≥ jh ≥ s; P(n) ≤ 1/(4(d_n + 2h)) ≤ 1/(3x) because x ≤ d_n + 3h ≤ (4/3)(d_n + 2h). So
own_n(J′) = (1 + o(1))·w_nΠ(P(n), 1/x)s/(x log(1/x)), with o(1) uniform in n and J′ since x ≤ 2^{−j/1.4} → 0. On
[d_n, d_n + 3h] the function x ↦ Π(P(n), 1/x)/(x log(1/x)) varies by a factor 1 + O(1/j³) + o(1) (3h/d_n ≤ 3/j³; Mertens).
Hence own_n(J′)/s = (1 + o(1))φ_n uniformly; N is a disjoint union of 3·2^M such J′, so own_n(N)/(3h) = (1 + o(1))φ_n too.
Sum over n (non-negative terms). Corollary N″ gives φ_n = (1 + o(1))ℓ_n(d_n). ∎

**Definition (diffuse).** I is *(M, η)-diffuse* if Near(N) ≤ η_*·μ(N) with η_* := η·2^{−M}/3, i.e. the near part is at most
η times the mass of an average subcell.

**Corollary C1♭ (C1 on diffuse nodes). PROVED given KNOWN.** If I is (M, η)-diffuse, η ≤ 1 and ε_j ≤ 1/3, then for every
level-(j + M) dyadic J′ ⊂ N_j(I), |log D(J′) − log D(I)| ≤ (3/2)η + (5/2)ε_j; so I is (M, τ)-good in the sense of Lemma B0 (i)
whenever (3/2)η + (5/2)ε_j < τ. Moreover D(I) = (1 + O(η + ε_j))·Σ_{n∈F_far(N)} ℓ_n(d_n) (**Lemma Dens**).
*Proof.* Put F̄ = Far(N)/(3h). Since μ(N) = Far(N) + Near(N) ≤ Far(N) + η_*μ(N), μ(N) ≤ Far(N)/(1 − η_*), and for J′ as above
0 ≤ Near(J′) ≤ Near(N) ≤ η_*·3hF̄/(1 − η_*) = ηsF̄/(1 − η_*) ≤ (3/2)ηsF̄ (η_* ≤ 1/3). With Proposition C1♭,
D(J′) = μ(J′)/s ∈ F̄·[1 − ε_j, 1 + ε_j + (3/2)η]. I is a union of 2^M such J′, so D(I), their average, lies in the same range.
Hence |log D(J′) − log D(I)| ≤ log(1 + ε_j + (3/2)η) − log(1 − ε_j) ≤ (3/2)η + (5/2)ε_j (log(1 + z) ≤ z; −log(1 − z) ≤ (3/2)z for
z ≤ 1/3). The density formula is the same range for D(I) together with Proposition C1♭ and Corollary N″. ∎

What this does and does not do. C1 of R5c asked for balance off heavy atoms with a heavy threshold κ_j = cτ²2^{−M}, which
needs a law of large numbers over light atoms. C1♭ needs none: the far part is flat because each far atom is flat on
its own (Lemma T″), and a sum of flat measures is flat. The price is the definition: everything not carried by an atom in
the band [j³h, s^{1/1.4}] is "near", whether or not it is in fact balanced. The band exponent can be raised to any
κ < 17/12 (the Huxley horizon); §3–§4 are unchanged with 1/1.4 replaced by 1/κ, and the coupling
constant in the proof of T″(b) stays below 21 for all such κ (`couple_max` 20.57 = 12/(2 − 17/12)).

## 3. The exit tax, and what persistence costs

Now let (I_i)_{i≥j₀} be a nested dyadic path, N_i = N_i(I_i) = [c_i, c_i + 3h_i], s_i = 2^{−M_i}h_i, and let all F_far, F_near,
Near be taken with respect to N_i. Facts about the path: c_{i+1} − c_i ∈ {h_i/2, h_i}, so c_i is non-decreasing,
c_i − c_{j₀} ≤ 2h_{j₀}, and N_{i+1} ⊂ N_i; i³h_i is decreasing for i ≥ 5; the band top s_i^{1/1.4} − 3h_i is decreasing for large i.

**Corollary X (exit tax). PROVED given KNOWN.** Let n ∈ F_far(N_{j₀}) and let i_n be the least i > j₀ with
d_n(i) := c_i − u_n > s_i^{1/1.4} − 3h_i (its exit level). Then every child np (p > P(n)) with d_{np}(i_n) < i_n³h_{i_n}
belongs to F_near(N_{i_n}), and these children together carry at least (0.7143 − o(1))·own_n(N_{i_n}).
*Proof.* Membership: n is not far-eligible at i_n (band top), and not near-eligible (d_n(i_n) ≥ d_n(j₀) ≥ j₀³h_{j₀} > i_n³h_{i_n}).
A proper prefix n″ of n has d_{n″}(i_n) ≥ d_n(i_n), so it fails the band top as well and is not near-eligible. The
proper prefixes of np are n and the prefixes of n, none of them eligible, and np is near-eligible: np ∈ F_near(N_{i_n}).
Mass: apply Lemma T″(c) to the atom n at distance x = d_n(i_n), window N_{i_n} (length 3h_{i_n}), y = P(n), X = i_n³h_{i_n}.
Conditions: P(n)·x ≤ P(n)(d_n(j₀) + 2h_{j₀}) ≤ 1/4 (far-eligibility at j₀, and c_{i_n} − c_{j₀} ≤ 2h_{j₀}); x ≤ d_n(i_n − 1) + h_{i_n−1}
≤ s_{i_n−1}^{1/1.4}, so x^{1.41} ≤ s_{i_n−1}^{1.00714} ≤ 3h_{i_n} for large i_n (`check_exit_window`: 1.41/1.4 > 1, and
s_{i−1} ≤ 2h_i), so κ = 1.41 is admissible; x ≥ j₀³h_{j₀} gives 3h_{i_n} ≤ x/log²(1/x); X ≥ 3h_{i_n} log(1/x) and
X ≤ x/3 because x > s_{i_n}^{1/1.4} − 3h_{i_n} ≫ i_n³h_{i_n}. Lemma T″(c) and (a) give the share
≥ (1 − o(1))·log(1/x)/log(1/X) ≥ (1 − o(1))·((i_n − 1 + M)/1.4)/(i_n − 3 log₂ i_n) ≥ 0.7143 − o(1). ∎

**Proposition P (persistence budget). PROVED given KNOWN.** Suppose that for all i ∈ [j₀, ⌈1.4j₀⌉] the node I_i is
(M_i, η)-diffuse and μ(N_i)/(3h_i) ≤ A·μ(N_{j₀})/(3h_{j₀}). Then, with η_* := η·2^{−M_{j₀}}/3 (the largest over the window,
as M_i is non-decreasing),
  η_* ≥ (1.786 − o(1))(1 − η_*)/(A j₀),   i.e.   η·2^{−M} ≥ (5.36 − o(1))/(A j₀) for small η.
*Proof.* Every n ∈ F_far(N_{j₀}) exits by level 1.4j₀: d_n(i) ≥ j₀³h_{j₀} while the band top is below 2^{−i/1.4},
which is ≤ j₀³2^{−j₀} once i ≥ 1.4(j₀ − 3 log₂ j₀). By Corollary X, and because children of different n are different
atoms of F_near(N_i), Σ_{j₀<i≤1.4j₀} Near(N_i)/(3h_i) ≥ (0.7143 − o(1))·Σ_n own_n(N_{i_n})/(3h_{i_n}). By Lemma T″(a)
(with κ = 1.41, as in Corollary X) own_n(N_{i_n})/(3h_{i_n}) = (1 + o(1))φ_n(d_n(i_n)) ≥ (1 − o(1))φ_n(d_n(j₀)), since d_n
grows by at most 2h_{j₀} ≤ 2d_n(j₀)/j₀³. By Proposition C1♭, Σ_n φ_n(d_n(j₀)) = (1 + o(1))Far(N_{j₀})/(3h_{j₀}) ≥
(1 − o(1))(1 − η_*)μ(N_{j₀})/(3h_{j₀}). The left side is ≤ (0.4j₀ + 1)·η_*·A·μ(N_{j₀})/(3h_{j₀}); divide by μ(N_{j₀}) > 0 (every cell has positive
mass, since the points u_m are dense). ∎

**Corollary P′ (one dominant atom). PROVED given KNOWN.** If some n ∈ F_far(N_{j₀}) has own_n(N_{j₀}) ≥ q·μ(N_{j₀}) and the
density bound of Proposition P holds up to i_n, then Near(N_{i_n}) ≥ (0.7143 − o(1))(q/A)·μ(N_{i_n}): I_{i_n} is not
(M, η)-diffuse once η_*(i_n) < (0.7143 − o(1))q/A, where η_*(i_n) is the diffuseness threshold at level i_n. *Proof.* Corollary X and the comparison of φ_n in the proof of P. ∎

Reading. Proposition P is a budget, not a contradiction: with τ_j → 0 and M_j → ∞ slowly, η2^{−M} ≫ 1/j is allowed. What
it rules out is a far part concentrated on a few atoms: by Corollary P′ an R5d own-spike cell (q ≈ 1) loses diffuseness
when its atom m leaves the band, i.e. after at most (1.4 − 1)·log₂(1/d) levels. To stay diffuse, a path's density must be
spread over atoms each carrying ≲ A·η_*/0.7143 of it, and every level the exits must be paid for out of η_*.

## 4. Do diffuse nodes persist? (HEURISTIC)

The exit tax is proved at the exit level only, at window scale. Extend Lemma X from windows to the point:
**(H)** for an atom n at distance d to the left of a point v (in the stopping family of v's cells), the share of n's
contribution to the density at v carried by children whose distance to v is below X is log(1/d)/log(1/X).
Lemma T″(b) is (H) for windows of length ≥ d^κ, κ < 17/12; below that (H) is the Toulmonde law with the primes
replaced by their mean density.

*The chain.* Write λ = log₂(1/distance). Under (H), the successive atoms n₀ = 1, n₁, n₂, … on the way to v (the
prefix chain of the event that carries the density) have P(λ_{k+1} > t | λ_k) = λ_k/t for t ≥ λ_k: the increments of log λ
are i.i.d. Exp(1), so {log λ_k} is a rate-one Poisson process. At level j with band λ ∈ [bJ, j] (J = j + M, b = 1/1.4,
or b = 12/17 at the Huxley horizon), the chain is absorbed *near* iff it has no point in [log bJ, log j]:
probability bJ/j → b. So the near share is ≈ 0.7143 with the band of §2 and ≈ 0.7059 at the horizon; the far share
is ≈ 0.2857 or 0.2941 (5/17).
*Two kinds of near.* The near share splits by the last chain point before absorption. If it is in [j/2, bJ] (the **Huxley
gap**: parents at distance between s^{1/κ} and h^{1/2}) the parent's children are spaced at most about jh apart, so many of
them fall in the near range j³h; their
sum is flat if primes near 1/d are equidistributed in intervals of length s/d² < (1/d)^{7/12}, which is beyond Huxley but
is the content of Selberg's almost-all theorem on RH (primes in almost all intervals of length log^{2+ε}). Its share is
b − 1/2 = 0.2059 at the horizon. If the last point is below j/2 (share P(no point in [log(j/2), log j]) = 0.5000), the
parent is farther than h^{1/2} and its children are spaced more than h apart: **sparse combs**. Each cell sees a few
light atoms from many such combs, and flatness of their sum is a Poisson (pair-correlation) statement about the
points u_m at scale s. I know of no prime-counting theorem, conditional or not, that gives it.

*Consequence (HEURISTIC).* A node is diffuse only if its near share is ≤ η_* → 0. By (H) and the chain, cells whose
density is carried by many chains have near share ≈ b (law of large numbers over chains); cells carried by a few chains
lose diffuseness at the first exit of a dominant one (Corollary P′, PROVED). So for large j no node is diffuse, and the
"subtree of diffuse nodes" that C2 restated on diffuse cells would need does not exist. This is the same obstruction as
R5g's §3 seen from the other side: R5g found that own-domination fails at the lower levels of m; here the lower levels
are exactly the parents beyond the band, and they push a fixed share of every cell's mass into the near part.

What would reopen the route: a theorem that light near atoms are balanced, i.e. for most cells along a density-L path,
the points u_m (m squarefree, φ(m) ≲ 2^{M}/(τ²Lh)) are equidistributed at scale s within N_j. That is R5c's original C1
(light-atom form) and needs Poisson-type statistics of log(m/φ(m)) at fine scale; it is not a smaller problem than
`erdos_50`. I do not see a further rung on this route.

## 5. Evidence (floats; the identities are exact for the rounded walk)

`split_check.py` computes the law of Σ_{30<q≤20000} B_q a_q *(parameters)* on a lattice of step 2^{−20} on [0, 0.02), with
each a_q rounded to the lattice (monotone in q, so the identities below are exact for the rounded walk), by a backward
pass that records ν_p (the law of the sum over q > p) at every p. Checks: I1, the first-hit decomposition
ν_Y(W) = Σ_p c_p ν_p(W − a_p) on six windows W = [d, d + d/sk] (relative error below the script's float threshold); I2, the coupling (C) on four
prime pairs with V = [0, a_{p₂}). Plants: P1 drops Π(Y, p⁻) from c_p, P3 records ν_p after adding p (both must fail I1 on
the SET of all six windows), P2 runs V twenty cells past a_{p₂} (must fail I2 on the set of all four pairs). The shape
rows give, for X = d/2 … d/256, the share f(X) of ν_Y([d, d + d/sk]) carried by first hits with d − a_p < X, next to
ν_{p*}([0, X]) for the truncated law (what coupling and Fubini predict up to the near-constant prime sum S) and to the
untruncated asymptotic log(1/d)/log(1/X). BLIND: the asymptotic estimates (Huxley, Lemma T′-up, Mertens) are not tested;
d ≥ 0.002 is far from the regime d → 0.

```
# R5h split check: nu over (30, 20000], lattice 2^-20 on [0, 0.02)
# I1 first-hit decomposition, window [d, d + d/sk]: lhs nu_Y, rhs sum_p c_p nu_p, rel err
ok   d=0.002 sk=16 4.6610414401e-03 4.6610414401e-03 3.7e-16
ok   d=0.002 sk= 4 2.0521046491e-02 2.0521046491e-02 3.4e-16
ok   d=0.004 sk=16 5.5503839871e-03 5.5503839871e-03 1.6e-16
ok   d=0.004 sk= 4 2.1204179092e-02 2.1204179092e-02 3.3e-16
ok   d=0.008 sk=16 3.4994694521e-03 3.4994694521e-03 2.5e-16
ok   d=0.008 sk= 4 3.0857272254e-02 3.0857272254e-02 2.2e-16
# I2 coupling, V = [0, a_p2) (cells): nu_p1(V), Pi(p1,p2) nu_p2(V), rel err
ok   p1=307 p2=499 9.0935158507e-01 9.0935158507e-01 0.0e+00
ok   p1=499 p2=521 9.8001151287e-01 9.8001151287e-01 1.1e-16
ok   p1=997 p2=1999 9.0099194522e-01 9.0099194522e-01 1.2e-16
ok   p1=1999 p2=4001 9.1017598923e-01 9.1017598923e-01 2.4e-16
# shape: f(X) = near-children share of nu_Y([d, d+d/sk]), nu_p*([0,X]) (truncated), log(1/d)/log(1/X) (untruncated asymptotic)
d=0.002 sk=16 p*=503 | X=d/2 0.991 0.894 0.900 | X=d/4 0.871 0.815 0.818 | X=d/16 0.726 0.695 0.691 | X=d/64 0.675 0.634 0.599 | X=d/256 0.659 0.634 0.528
d=0.002 sk= 4 p*=503 | X=d/2 0.995 0.894 0.900 | X=d/4 0.915 0.815 0.818 | X=d/16 0.815 0.695 0.691 | X=d/64 0.788 0.634 0.599 | X=d/256 0.777 0.634 0.528
d=0.004 sk=16 p*=251 | X=d/2 0.990 0.880 0.888 | X=d/4 0.845 0.797 0.799 | X=d/16 0.679 0.668 0.666 | X=d/64 0.609 0.577 0.570 | X=d/256 0.609 0.565 0.499
d=0.004 sk= 4 p*=251 | X=d/2 0.994 0.880 0.888 | X=d/4 0.882 0.797 0.799 | X=d/16 0.753 0.668 0.666 | X=d/64 0.711 0.577 0.570 | X=d/256 0.711 0.565 0.499
d=0.008 sk=16 p*=127 | X=d/2 0.973 0.868 0.874 | X=d/4 0.686 0.776 0.777 | X=d/16 0.322 0.640 0.635 | X=d/64 0.203 0.546 0.537 | X=d/256 0.000 0.498 0.465
d=0.008 sk= 4 p*=127 | X=d/2 0.993 0.868 0.874 | X=d/4 0.896 0.776 0.777 | X=d/16 0.771 0.640 0.635 | X=d/64 0.738 0.546 0.537 | X=d/256 0.691 0.498 0.465
SPLITCHECK PASS
PLANT P1 caught
PLANT P2 caught
PLANT P3 caught
```

Reading. I1 and I2 hold to rounding, and each plant breaks its identity everywhere. I1 is the backward recursion
unrolled, so it checks the bookkeeping (c_p, which ν_p, which window), not the law itself. With the short window (sk = 16)
and X inside Lemma X's range (X ≤ d/3), f(X) sits a few hundredths above ν_{p*}([0, X]) at d = 0.002 and 0.004, the gap being
the middle piece and the variation of S that the asymptotics remove; with the long window (sk = 4, far outside
s ≤ d/log²(1/d)) the gap is larger. With the truncation at 20000 the law keeps an atom at 0, so the middle column stops
following log(1/d)/log(1/X) for small X. At d = 0.008 with the short window d/16 (only slightly above the spacing d² log(1/d) of
the a_p near d, and falling in a gap between consecutive primes near 1/d, so few first hits land just below d), the split collapses to lumps (the share drops to nothing at the smallest X while the prediction stays near
one half): the sparse-comb regime of §4 in miniature.

## 6. What this does to the route

| item | before (R5g) | now |
|---|---|---|
| spike kernel on short windows | two-sided with constants 1/4, 135 (T′) | asymptotic 1 + o(1) for d^κ ≤ s ≤ d/log², κ < 17/12 (T″, PROVED given KNOWN) |
| Toulmonde split at window scale | not stated | Lemma X, PROVED given KNOWN |
| C1 | OPEN (all populations) | PROVED on diffuse nodes (C1♭); OPEN elsewhere, needs light-atom statistics |
| diffuse cells persist (C2 on diffuse cells) | proposed (R5G §8) | budget PROVED (Proposition P, Corollary P′); persistence HEURISTICALLY false (§4) |
| count of diffuse cells per density band | proposed | not done: by §4 it would count an empty set at large j |
| own-spike population | wrong population for C2 (R5g) | also not diffuse beyond its atom's exit (Corollary P′) |
| direction | UNDETERMINED | UNDETERMINED |

## 7. Red-team

* **RT1 (Lemma T″'s ranges).** The window must be ≥ d^κ with κ < 17/12 (Huxley) and ≤ d/log²(1/d) (so the
  density does not vary across it and part (ii)'s blocks start below the window). Both are used, nowhere loosened. The
  o(1) is not effective (Huxley's asymptotic); nothing here needs a rate, because Lemma B0 lets τ_j → 0 as slowly as needed.
* **RT2 (coupling).** (C) needs V below a_{p₂}; in (b) V ⊂ [0, X + s] and every a_{p′}, p′ ∈ Q, exceeds d − X ≥ X + s. Checked
  numerically as I2 (exact for the rounded walk) with a plant that breaks exactly this condition.
* **RT3 (Lemma F's stopping rule).** Eligibility depends only on the atom and the base point c, so the stopping time is a
  function of the prefix, and the own events of F partition {U ∈ W} up to a null set. n = 1 is handled (P(1) = 1).
* **RT4 (Corollary C1♭'s constant).** The bound (3/2)η + (5/2)ε_j uses Near(J′) ≤ Near(N), i.e. it allows the whole near part
  to sit in one subcell; that is the worst case and the right one, since near atoms are spikes. No later statement uses
  the constant.
* **RT5 (exit tax at the exit level only).** Corollary X uses Lemma T″ at the exit level with κ = 1.41, which needs
  1.41/1.4 > 1 and large i. One level later the parent may be beyond the Huxley horizon, and nothing is proved
  about it; §4's persistence claim is HEURISTIC for exactly that reason.
* **RT6 (Proposition P's density hypothesis).** It assumes μ(N_i)/(3h_i) ≤ A·(its value at j₀) on the window. A path with
  G′(u) = L has this with A → 1; Lemma B0's path only gives log D(I_j) convergent, which implies it for large j₀.
* **RT7 (is §4 evidence for NO?).** No. It says the provable class of balanced cells is too small, not that balanced
  cells are rare. Under (H) and the Poisson heuristics for light atoms, cells are balanced; what is missing is a proof.
* **RT8 (the chain heuristic).** (H) replaces each parent's children by their mean density; for sparse combs that is
  false cell by cell (the lumps in §5) and true only on average. The share 0.5000 is an average over chains, so
  a cell carried by few chains can have no sparse-comb near mass; Corollary P′ is what removes those cells (PROVED).
* **Not attacked:** an effective rate in Lemma T″; Lean (Lemma F and the coupling (C) are short and elementary; T″
  needs Huxley in Lean, which is not available); a proof of (H) in any range below the horizon.

## 8. Incumbents (rechecked 2026-11-27 ~11:20Z)

| source | status |
|---|---|
| open question `erdos_50` | GitHub code search (`erdos_50 IsDistributionOfPhiRatio`, `Erdos50.erdos_50`, `erdos_50 HasDerivWithinAt`): FC statement, statement copies (ryantuck/erdos-ai, others), FormalConjectures-Bench tasks, conjectures-io pool, open-math-agents (`erdos_50_schoenberg`, now also `proofs/Erdos50.erdos_50_singular.lean` and reductions `…singular.R1…`: singular part only), our repos. No proof either way |
| asymptotic local density of the spike kernel; Toulmonde split at window scale | Toulmonde (Acta Arith. 121, 2006) and Tenenbaum–Toulmonde (FACM 35, 2006) give the one-atom asymptotics of f near φ(m)/m; Lemma T″, Lemma X, Lemma F, Corollary X and Proposition P were not checked against the literature; no novelty is claimed. Selberg (1943, on RH) and Huxley (1972) are the short-interval prime results named in §4 |

## 9. Next

None proposed on this route (see the route status at the top). If the open question is pursued again, it should start
from a different reduction, not from another refinement of C1/C2. The Lean candidates from this rung (Lemma F, coupling
(C), Lemma Dev and Lemma B from R5g) are elementary and could be formalised if a Lean rung is wanted for its own sake.

## 10. Re-run

`VERIFY.md` in this directory.
