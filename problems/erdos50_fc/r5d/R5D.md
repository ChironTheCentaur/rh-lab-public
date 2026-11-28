# Erdős #50 R5d: the short-interval spike lemma, and how much of the line has density near L

Verdict class: **PARTIAL** (2026-11-27, R5d session 1). Nothing here is a result on the open question
(`Erdos50.erdos_50`: no x with 0 < f'(x) < ∞). Notation as in `r5c/R5C_LEMMAS.md` §0 and `r5c2/R5C2.md`
(U = −log X = Σ_p B_p a_p, a_p = −log(1 − 1/p), law μ; ν_y = law of Σ_{p>y} B_p a_p; Π(y, x) = ∏_{y<p≤x}(1 − 1/p);
h = 2^{-j}; level-j cells; Lemma K). Every number below is printed by `constants_r5d.py` (→ `constants_r5d.out`) and
pasted by `build_doc.py`, except hand-chosen parameters (marked *(parameter)*: d0 = e^{−26}, θ = 0.72, the exponent 1.4, §6's grid) and small integers inside proofs.

**Headline.**
1. **Lemma T′ (PROVED, prose).** The spike kernel ν_y has, on short windows away from 0, the density its CDF
   predicts, up to constants: for d small, y ≤ 1/(3d) and d^{1.4} ≤ h ≤ d,
   (1/4 − o(1)) ≤ ν_y([d, d + h])·d log(1/d) / (Π(y, 1/d)·h) ≤ 135.
   The upper bound is explicit (d ≤ e^{-26}, all y, window d^{3/2} ≤ h ≤ d) and uses only Brun–Titchmarsh
   (Montgomery–Vaughan) and π(x) < 1.25506 x/log x; the lower bound is explicit in terms of a prime sum and becomes
   the displayed asymptotic by Huxley's primes-in-short-intervals theorem. So R5C2 §4(a)'s first lemma is done.
2. **The density-L count (PROVED with multiplicity, OPEN as a union).** Cells at distance d ∈ [2h, h^{0.72}] to the
   right of an atom u_m carry, from m's own spike alone, density between (1/4 − o(1)) and 135 times
   ℓ_m(d) = e^{−γ}/(φ(m) d log²(1/d)). Counting pairs (m, cell) with ℓ_m(d) ∈ [L, 2L) gives Lebesgue measure
   (c + o(1))/(L j), c = 0.1575. Turning this into ρ_j(L) (measure of the union, with the rest of μ
   controlled) needs a background hypothesis BG, stated precisely in §3. **The own-spike count has exponent exactly 1, so this route cannot give A < 1.** That ρ_j(L) itself is O(1/(Lj)) is HEURISTIC (§3(b)), not proved, even under BG.
3. **Consequence: R5C2 §4's route (b) cannot give C2 (HEURISTIC, with a PROVED budget).** Lemma K's bound is
   ≍ 2^M/(τLj) as well, so Lemma K / ρ_j(L) does not tend to 0. With the own-spike count as ρ, the ratio is
   6.00·2^M/τ on the heuristic range (15.43·2^M/τ on the proved range), against the 1/2 that
   C2 needs. A proved mass budget (Proposition B) caps the number of dyadic density bands where route (b) can hold at
   level j by (0.2058 + o(1))·τ log₂ y/2^M. **This is not evidence for NO**: route (b) is a union bound, and
   it fails because a union bound divides by ρ. C2 needs a conditional ("Palm") hazard: how often a heavy atom sits
   next to a cell that is already known to have density ≈ L. In the Poisson model (HEURISTIC) that is ≍ 2^M/(τ L′ j) → 0.
   §4 states it as the next lemma (R5e).

Direction: **still UNDETERMINED.**

Status words as before: PROVED (here, prose, complete), KNOWN (cited), OPEN, HEURISTIC, EVIDENCE (floats).

## 1. Lemma T′: the spike kernel on short windows

Write g(a) = 1/(1 − e^{−a}), the inverse of t ↦ −log(1 − 1/t) on t > 1, so a_p = a ⇔ p = g(a). Facts used:
1/p < a_p ≤ 1/(p − 1) ≤ 2/p; and |g′(a)| = e^{−a}/(1 − e^{−a})² ≤ 1/a² (because 1 − e^{−a} = 2e^{−a/2} sinh(a/2)
≥ a e^{−a/2}). For y ≥ 1 and Q ≥ 1 put S_{y,Q}(x, h) = Σ_{y<p≤Q, a_p∈[x, x+h]} 1/p.

**Lemma T′-lo (explicit). PROVED.** For y ≥ 1, d > 0, h > 0, 0 < η ≤ 1, K > 0 with Q := K/(ηd) ≥ 1:
  ν_y([d, d + h]) ≥ (1 − 4/K)·Π(y, Q)·inf_{0≤r≤ηd} S_{y,Q}(d − r, h).
The same holds for the truncated law of Σ_{y<p≤P} B_p a_p, any P (read Π(y, min(Q, P)) and p ≤ min(Q, P)).

*Proof.* Let R = Σ_{p>Q} B_p a_p. E R ≤ Σ_{n>Q} 2/n² ≤ 2/⌊Q⌋ ≤ 4/Q, so P(R > ηd) ≤ 4/(Qηd) = 4/K (Markov). For a
prime p0 ∈ (y, Q] let E_{p0} = {B_{p0} = 1; B_q = 0 for every other q ∈ (y, Q]; R ≤ ηd; a_{p0} ∈ [d − R, d − R + h]}.
On E_{p0} the sum is a_{p0} + R ∈ [d, d + h]; the E_{p0} are disjoint; R is independent of (B_q)_{q≤Q}. So
P(E_{p0}) = (1/p0)·∏_{y<q≤Q, q≠p0}(1 − 1/q)·P(R ≤ ηd, a_{p0} ∈ [d − R, d − R + h]), the product is ≥ Π(y, Q), and
summing over p0, ν_y([d, d + h]) ≥ Π(y, Q)·E[1{R ≤ ηd}·S_{y,Q}(d − R, h)] ≥ Π(y, Q)(1 − 4/K)·inf_r S_{y,Q}(d − r, h). ∎

**Corollary T′-lo (asymptotic). PROVED given KNOWN.** As d → 0, uniformly in 1 ≤ y ≤ 1/(3d) and d^{1.4} ≤ h ≤ d,
  ν_y([d, d + h]) ≥ (1 − o(1))·(d/(d + h))²·Π(y, 1/d)·h/(d log(1/d)) ≥ (1/4 − o(1))·Π(y, 1/d)·h/(d log(1/d)).
*Proof.* Take η = 1/K = 1/log(1/d), so Q = log²(1/d)/d, 1 − 4/K → 1, and Π(y, Q) = Π(y, 1/d)·Π(1/d, Q) =
(1 − O(log log(1/d)/log(1/d)))·Π(y, 1/d) (Mertens; y ≤ 1/(3d) < 1/d). For x ∈ [(1 − η)d, d] the primes with
a_p ∈ [x, x + h] are those in [g(x + h), g(x)]; g(x + h) > 1/(x + h) ≥ 1/(2d) > y and g(x) ≤ 1 + 1/x ≤ Q, so the
restrictions y < p ≤ Q are void. The window has length ≥ h·min_{[x,x+h]}|g′| ≥ h e^{−2d}/(x + h)² ≥ (1 − o(1))d^{−0.6}/4,
and g(x) ≤ 2/d; since 0.6 > 7/12 the window is longer than g(x)^{7/12+ε} for small d, so by Huxley's theorem
(KNOWN: π(t) − π(t − Δ) ~ Δ/log t uniformly for t^{7/12+ε} ≤ Δ ≤ t) it holds (1 + o(1))·length/log(1/x) primes, each
with 1/p ≥ 1 − e^{−x} ≥ (1 − o(1))x. Hence S ≥ (1 − o(1))·x·h/((x + h)² log(1/x)) ≥ (1 − o(1))(d/(d + h))²h/(d log(1/d))
(x ≥ (1 − η)d, η → 0). Lemma T′-lo finishes. ∎
(*Parameter*: the exponent 1.4 may be any number below 2 − 7/12; with Baker–Harman–Pintz the range extends to
h ≥ 2d^{1.475} with a constant in place of 1/4.)

**Lemma T′-up. PROVED given KNOWN.** Put Ψ(y, d) = Π(y, 1/d)·min(1, 1/(yd))/(d log(1/d)). For every real y ≥ 1,
every 0 < d ≤ d0 = e^{−26} *(parameter)* and every d^{3/2} ≤ h ≤ d:
  ν_y([d, d + h]) ≤ C_up·Ψ(y, d)·h,   C_up = 135.
KNOWN inputs: (MV) π(x + Y) − π(x) ≤ 2Y/log Y for x > 0, Y > 1 (Montgomery–Vaughan 1973); (RS) π(x) < 1.25506 x/log x
for x > 1 (Rosser–Schoenfeld 1962, unconditional; the digits are cut from the Lean statement `ThetaCorS.primeCounting_lt_S`, which in this repo is proved under three hypotheses (LiuHalfPlane, RHUpTo 12800, CertLowTable); the maths here rests on the unconditional 1962 theorem, not on that Lean proof). From (RS), by partial
summation, Σ_{p>x} 1/p² ≤ 2∫_x^∞ π(t)t^{−3}dt ≤ 2.51012/(x log x) for x > 1.

*Proof.* First for the truncated sums S = Σ_{y<p≤P} B_p a_p, by induction on the number n of primes in (y, P]; n = 0
is trivial (S = 0 ∉ [d, d + h]). Let J = [d, d + h]. Since 0 ∉ J, decomposing on the first chosen prime,
  P(S ∈ J) = Σ_{y<p≤P} (1/p)·Π(y, p⁻)·P(a_p + S_p ∈ J),  S_p = Σ_{p<q≤P} B_q a_q,  Π(y, p⁻) = ∏_{y<q<p}(1 − 1/q).
Split by (i) a_p > d/2 and (ii) a_p ≤ d/2.

(i) Realise all B_q on one space; then the (i)-part is E Σ_{p∈W}(1/p)Π(y, p⁻)1{f(p) ∈ J}, W = {p: d/2 < a_p ≤ d + h},
f(p) = a_p + S_p. For p < p′ in W, f(p) − f(p′) = a_p − a_{p′} + Σ_{p<q≤p′} B_q a_q ≥ a_p − a_{p′} > 0, so for each
outcome the p ∈ W with f(p) ∈ J have their a_p in one interval of length h inside [d/2, 2d]. Its g-image has length
≤ h·(2/d)² = 4h/d² =: Δ*, and Δ* ≥ 4d^{−1/2} > e. An interval of length Y holds ≤ 2Y/log Y primes if Y > 1 (MV;
closed intervals by continuity in Y) and ≤ 2 if Y ≤ 1; as 2Y/log Y ≥ 2e on (1, ∞) and increases on (e, ∞), it holds
≤ 2Δ*/log Δ* ≤ 16h/(d² log(1/d)) primes (log Δ* ≥ ½ log(1/d)). Each term has 1/p < a_p ≤ 2d and
Π(y, p⁻) ≤ Π(y, 1/(d + h)) ≤ r·Π(y, 1/d), where r = 1/(1 − 2/log(1/(2d0))) = 1.0858 bounds 1/Π(1/(2d), 1/d) by (MV)
(Σ_{x<p≤2x}1/p ≤ (π(2x) − π(x))/x ≤ 2/log x). So (i) ≤ 32r·Π(y, 1/d)h/(d log(1/d)). If y ≥ 1/d, W ≠ ∅ forces
y < p < 1 + 2/d, so yd < 2 + d and min(1, 1/(yd)) > 1/(2 + d). In all cases (i) ≤ A_i·Ψ(y, d)h, A_i = 32r(2 + d0) = 69.49.

(ii) Here p > 2/d and d′ := d − a_p ∈ [d/2, d). If a_p ≥ h: [d′, d′ + h] has start d′ < d ≤ d0 and length
h ∈ [d′^{3/2}, d′], so the induction hypothesis (for (p, P], fewer primes) gives ≤ C_up Ψ(p, d′)h. If a_p < h:
[d′, d′ + h] ⊂ [d′, d′ + ℓ] ∪ [d, d + h] with ℓ = max(a_p, d′^{3/2}) ∈ [d′^{3/2}, d′] and ℓ ≤ h, giving
≤ C_up(Ψ(p, d′) + Ψ(p, d))h. Since p > 2/d ≥ 1/d′, Ψ(p, x) = 1/(p x² log(1/x)) for x ∈ {d′, d}, and
Ψ(p, d′) + Ψ(p, d) ≤ 5/(p d² log(1/d)). Hence
  (ii) ≤ C_up h·5/(d² log(1/d))·Σ_{p>max(y, 2/d)} Π(y, p⁻)/p².
If y < 1/d: Π(y, p⁻) ≤ Π(y, 1/d) and Σ_{p>2/d}1/p² ≤ 2.51012·d/(2 log(2/d)), so (ii) ≤ C_up Ψ(y, d)h·(5·1.25506/log(2/d)).
If y ≥ 1/d: Π ≤ 1 and Σ_{p>y}1/p² ≤ 2.51012/(y log y), so (ii) ≤ C_up Ψ(y, d)h·(10·1.25506/log y). Either way
(ii) ≤ ε·C_up Ψ(y, d)h with ε = 12.5506/log(1/d) ≤ 0.4827.

So P(S ∈ J) ≤ (A_i + ε C_up)Ψh ≤ C_up Ψh because C_up ≥ A_i/(1 − ε) = 134.34. The untruncated ν_y: the
truncated laws converge weakly, ν_y has no atoms (an atom would give μ an atom; μ has none, R1 package), so
ν_y([d, d + h]) = ν_y((d, d + h)) ≤ liminf_P P(S ∈ (d, d + h)) ≤ C_up Ψ(y, d)h. ∎

*Remarks.* (1) For y ≤ 1/d, Ψ(y, d)h = Π(y, 1/d)h/(d log(1/d)) ≈ log y·h/(d log²(1/d)): the derivative of the
Toulmonde CDF log y/log(1/s) of Lemma T. So on windows h ≥ d^{1.4} the kernel is "smooth at scale h, distance d",
with the two constants (1/4 − o(1), C_up). (2) Below h ≈ d² log(1/d) (the spacing of the a_p near d) no such
two-sided bound can hold: the window [a_p, a_p + h] alone carries ≈ d·Π(y, 1/d)·log(1/d)/log(1/h). (3) The case
split in (ii) keeps every recursive window's start ≤ d, so the induction never leaves d ≤ d0.

## 2. Atom shells

**Lemma N (own spike of an atom). PROVED given T′.** For squarefree m and a window J = u_m + [d, d + h], let
own_m(J) = P(the set of chosen primes ≤ P(m) is exactly the primes of m, and U ∈ J) (P(m) = largest prime factor;
own_1 uses no primes). Then own_m(J) = w_m·ν_{P(m)}([d, d + h]) ≤ μ(J) (Lemma S), with w_m := Π(1, P(m))/φ(m), and with
w_m·Π(P(m), 1/d) = Π(1, 1/d)/φ(m) and Mertens Π(1, 1/d) = (e^{−γ} + o(1))/log(1/d):
* if P(m) ≤ 1/(3d), d → 0, d^{1.4} ≤ h ≤ d: own_m(J) ≥ (1/4 − o(1))·ℓ_m(d)·h, ℓ_m(d) := e^{−γ}/(φ(m) d log²(1/d));
* if P(m) ≤ 1/d, d ≤ d0, d^{3/2} ≤ h ≤ d: own_m(J) ≤ (C_up + o(1))·ℓ_m(d)·h.

**Lemma P (prefix structure). PROVED.** The events of own_m and own_{m′} (m ≠ m′) intersect only if one is a
*prefix* of the other: m | m′ and every prime of m′/m exceeds P(m) (or the same with m, m′ swapped). So
Σ_{m∈F} own_m(J) ≤ μ(J) for every prefix-free family F. *Proof.* Both events fix the chosen primes ≤ min(P(m), P(m′)). ∎

**Lemma D (no double candidates along a prefix chain). PROVED.** Fix L, h and call (m, J) a *candidate* if J is a
level-j cell with left end u_m + d, d ∈ [2h, h^{θ}] (θ = 0.72 *(parameter)*; this θ is unrelated to C2's hazard θ in §4: then h ≥ d^{1/θ} with
1/θ < 2 − 7/12, so Corollary T′-lo applies, and h ≥ d^{3/2}, so Lemma T′-up applies), and ℓ_m(d) ∈ [L, 2L). If
(m, J) and (mq′, J) are both candidates, where q′ > 1 has only primes > P(m), then for small h they cannot both hold.
*Proof.* Let d′ be mq′'s distance and D = d′ + u_{q′} m's distance (u_{q′} = Σ_{p|q′} a_p). Then
ℓ_m(D)/ℓ_{mq′}(d′) = φ(q′)·(d′/D)·(log(1/d′)/log(1/D))² ≥ φ(q′)d′/D, and both in [L, 2L) forces this ratio < 2.
Let Q be the least prime of q′ and ω its number of primes: u_{q′} > 1/Q and u_{q′} ≤ D ≤ h^{θ}, so Q > h^{−θ};
u_{q′} ≤ 2ω/Q and φ(q′) ≥ (Q − 1)^{ω}, so φ(q′)/u_{q′} ≥ (Q − 1)²/2. If d′ ≥ u_{q′} then D ≤ 2d′ and the ratio is
≥ (Q − 1)/2; otherwise D < 2u_{q′} and the ratio is ≥ φ(q′)d′/(2u_{q′}) ≥ (Q − 1)²d′/4 ≥ (Q − 1)²h/2. Both → ∞
as h → 0 (θ > 1/2). ∎
(So candidate pairs on one cell come from prefix-unrelated atoms only. Lemma P then says their own-spike masses add.)

## 3. How much of the line has density ≈ L

**Proposition Λ (the candidate count, with multiplicity). PROVED given KNOWN.** With θ as in Lemma D and L > 0
fixed, as j → ∞,
  Λ_j(L) := h·#{candidate pairs (m, J)} = (c_Λ + o(1))/(L j),  c_Λ = e^{−γ}(1/θ − 1)/(2 log 2) = 0.1575.
For every candidate, own_m(J)/h ∈ [(1/4 − o(1))L, (2C_up + o(1))L].
*Proof.* KNOWN: #{m squarefree: φ(m) ≤ x} ~ x. (Σ_{m sqfree} φ(m)^{−s} = ζ(s)·H(s) with
H(s) = ∏_p(1 + (p − 1)^{−s})(1 − p^{−s}); each factor of H(1) equals 1 exactly and H is analytic for Re s > 1/2,
so Wiener–Ikehara gives the residue H(1) = 1. Note this is smaller than the all-m constant ζ(2)ζ(3)/ζ(6) used in
R5C2's Lemma K; see §4. Evidence: `sqfree_count.out`.) For fixed d, ℓ_m(d) ∈ [L, 2L) iff
φ(m) ∈ (x/2, x], x = e^{−γ}/(L d log²(1/d)) → ∞ uniformly on d ≤ h^{θ}; there are (1/2 + o(1))x such m, all with
P(m) ≤ m ≤ φ(m)·O(log log x) < 1/(3d). The cell distances d = kh − u_m depend on m, so argue per m: the set
D_m = {d ∈ [2h, h^θ]: ℓ_m(d) ∈ [L, 2L)} is an interval (ℓ_m is monotone in d), and the cells whose left end falls in
u_m + D_m have total length |D_m| + O(h). Summing over m (Fubini, Σ_m |D_m| = ∫ #{m: d ∈ D_m} dd), the O(h) terms add
O(h·#{m: D_m ≠ ∅}) = O(1/(L j²)) since #{m: D_m ≠ ∅} ≪ x at d = 2h. The main term is
∫_{2h}^{h^θ} e^{−γ}/(2L d log²(1/d)) dd = (e^{−γ}/2L)·[1/log(1/d)]_{2h}^{h^θ} = (e^{−γ}/2L)(1/θ − 1 + o(1))/(j log 2). ∎

On the heuristic smooth range d ≤ h^{1/2} (where the a_p near d are spaced below h; Lemma T′ is not proved there)
the same computation gives c = 0.4050 (θ = 1/2).

**Hypothesis BG(L) (OPEN).** For all large j, the candidate cells J whose total mass satisfies
μ(J) ≤ 2·max_{(m,J) cand} own_m(J), and which are candidates for a single m, have Lebesgue measure ≥ ½Λ_j(L).
(What BG excludes: two prefix-unrelated candidate atoms on one cell, and a cell where the rest of μ (ancestors'
tails, siblings, unrelated atoms) more than doubles the own spike.)

**Corollary (conditional). PROVED given BG.** ρ_j([L(1/4 − o(1)), 4(C_up + o(1))L]) ≥ (c_Λ/2 − o(1))/(L j).

**Why A = 1 is the true exponent (HEURISTIC).** (a) BG is plausible where the atom m is "smooth enough": an ancestor
m/P(m) contributes at u_m + d a density ≍ P(m)²/(φ(m) log² P(m)), below ℓ_m(d) iff P(m) ≲ d^{−1/2}, which holds for
a positive proportion of m (Dickman: ≈ 0.3069 for candidate m ≍ 1/(L d j²), whose log is ≈ log(1/d)); siblings sit ≳ P(m)^{−2} away, which is ≫ d under
the same condition; and in the Poisson model two unrelated candidate atoms within h^{θ} have expected number
≍ 1/(L j²). (b) Upper side: mass bookkeeping. In band [L, 2L) the candidate mass is ≍ L·Λ ≍ 1/j, the same for every
band, and over the ≍ j bands where Λ's formula holds this adds up to O(1), the whole of μ. So there is no room for
a band to carry much more than the own-spike count at every level. The Lebesgue tail of the cell density is then
≍ c/(L j) for 1/j ≲ L ≲ h^{−1}j^{−2}: Cauchy-like at scale 1/j, which is also what makes the Lebesgue-typical density
decay like 1/j (R5c `meddens.out`: the median log-density falls ≈ log j).

## 4. What this does to R5C2 §4's route (b)

Route (b) bounded the heavy fraction among density-L nodes by (Lemma K)/ρ_j(L) and needed it < 1/2. Two inputs, same scale (the Lemma K constants assume M = o(j), so that log y ~ j log 2):

| quantity (level j, depth M, tolerance τ, density L) | value | status |
|---|---|---|
| Lemma K, R5C2 form (all m, constant ζ(2)ζ(3)/ζ(6)) | (4.7230 + o(1))·2^M/(τ L j) | PROVED (R5c2) |
| Lemma K, squarefree count (atoms are squarefree, residue 1) | (2.4300 + o(1))·2^M/(τ L j) | PROVED given KNOWN |
| Λ_j(L) (stand-in for ρ_j(L)), own-spike count on the proved range θ = 0.72 | ≈ 0.1575/(L j) | PROVED with multiplicity; union needs BG |
| Λ_j(L), own-spike count on the heuristic range θ = 1/2 | ≈ 0.4050/(L j) | HEURISTIC |
| route (b) ratio, proved / heuristic range | 15.43·2^M/τ / 6.00·2^M/τ | HEURISTIC (Λ in place of ρ); ≥ 6.00 for every M ≥ 0, τ ≤ 1 |
| what C2 via route (b) needs | ratio < 1/2 | would need ρ ≥ 12.0·2^M/τ × the heuristic own-spike count (30.9·2^M/τ × the proved one) |

So route (b) fails by a factor ≥ 12.0·2^M/τ unless cells away from own spikes supply most of ρ_j(L), which
§3(b) argues against. A rigorous version of the "no room" half:

**Proposition B (route (b)'s budget). PROVED given KNOWN.** Let K_j(L) = 3h·#{m sqfree: φ(m) ≤ Π(1, y)2^M/(τLh)}
(Lemma K's bound; y = K2^M/h) and ρ_j(b) the Lebesgue measure of level-j cells with μ(J)/h ∈ [2^b, 2^{b+1}). Among
the bands with 2^b ≤ h^{−1}/j², route (b)'s condition ρ_j(b) ≥ 2K_j(2^b) holds for at most
(0.2058 + o(1))·τ log₂ y/2^M of them.
*Proof.* Band cells are disjoint and a band-b cell has mass ≥ 2^b h, so Σ_b 2^b ρ_j(b) ≤ μ(ℝ) = 1. Where the condition
holds, 2^b ρ_j(b) ≥ 2·2^b K_j(2^b) = (6 + o(1))Π(1, y)2^M/τ (the count is ~ x with x → ∞ on these bands), and
Π(1, y) = (e^{−γ} + o(1))/log y. ∎
Since log₂ y = j + M + O(1) and there are ≍ 2j bands with 2^{−j} ≤ 2^b ≤ h^{−1}/j², route (b) can hold on at most a
fraction ≈ τ(log 2)/(12 e^{−γ}2^M) of them. This does not exclude one fixed L; with §3 it makes route (b) a dead end.

**What C2 needs instead (OPEN, the R5e lemma).** A conditional count: for candidate pairs (m, J),
  Σ_{(m,J) cand} #{heavy atoms A′, prefix-unrelated to m, with u_{A′} ∈ N_j(J)} ≤ θ·#{candidate pairs}, θ < 1/2,
for M_j → ∞, τ_j → 0 slowly. This is a pair-correlation bound for the points u_m = log(m/φ(m)) at separation
d ∈ [2h, h^{θ}] and resolution h. In the Poisson model its left side is ≍ 3h·(heavy intensity) ≍ 2.4300·2^M/(τL′j)
per candidate, which → 0. Two things inside the R5c/R5c2 lemma list it would not settle: the subtree localisation of
C2, and C1/C3 (balance off heavy atoms, drift).

## 5. Red-team

* **RT1 (T′-up's range).** d ≤ e^{−26} is far below any computable scale; the lemma is about the limit, which is what
  C2 needs. The constant is not optimised; nothing downstream needs its size, only that it is a constant (the ratio in
  §4 uses Lemma K and Λ, not C_up). The induction's base and its recursion range were checked case by case (§1 (ii)).
* **RT2 (T′-lo's Huxley step).** Uniformity in x over the shifted windows [d − r, d − r + h] holds because Huxley's
  asymptotic is uniform in t. The constant 1/4 comes from (d/(d + h))² at h = d; for h = o(d) it is 1 − o(1).
* **RT3 (Lemma N needs P(m) ≤ 1/(3d)).** Automatic for candidates (φ(m) ≍ 1/(L d j²) forces m < 1/(3d)).
* **RT4 (Λ counts with multiplicity).** Lemma D removes double counting along prefix chains only. Unrelated atoms can
  share a cell; that is inside BG. The headline claims A = 1 for Λ (proved) and for ρ only under BG.
* **RT5 (is A = 1 evidence for NO?).** No. R5C2 §4(b) already said A ≥ 1 says nothing either way. §4 sharpens why:
  the union bound divides the heavy measure by ρ, so it fails whenever density-L cells and heavy cells shrink at the
  same rate, whatever the answer to the open question. No model of a singular measure with a YES point is available
  to test this against, so it is an argument, not a control.
* **RT6 (bands).** Lemma N's sandwich is [1/4, 2C_up] wide in density, so "density ≈ L" in §3 means a band of width
  ≈ log₂(8C_up) dyadic steps, not one. A path in C2 needs log D(I_j) to converge (B0 (ii)), which a wide band does not
  give. This matters for C3, not for the A = 1 count.
* **RT7 (Lemma K's constant).** R5C2 used ζ(2)ζ(3)/ζ(6) (all m); atoms are squarefree, residue 1. The R5c2 bound was
  valid (larger); the table shows both.
* **Not attacked here:** C1 (balance off heavy atoms), C3 (drift), the subtree localisation, BG itself, R5d′.

## 6. Evidence (floats; a sanity check of the explicit inequality, not a certificate)

`spike_check.py` computes the truncated law of Σ_{30<p≤20000} B_p a_p on a lattice 2^{−22} restricted to [0, 0.08)
and tests Lemma T′-lo's explicit form on 120 configurations (d ∈ {0.002, …, 0.03}, h ∈ {d^{1.4}, d/8, d/2, d},
η ∈ {0.25, 0.5}, K ∈ {8, 16, 64}); left sides use the window shrunk by 64 lattice cells (rounding of up to 128 chosen
primes). Plants: P1 (prime window [x, x + 2h]) and P2 (no (1 − 4/K), no shift, Π doubled) must each fail somewhere.
BLIND (fresh review, three single-step plants, 0 of 120 caught each): dropping the inf over the shift, dropping
(1 − 4/K), and Π(y, Q) replaced by Π(y, 1/d). The check catches only errors that inflate the bound by more than the
worst margin (≈ 1.65×); the single steps are covered by the proof and its review, not by this script.

```
configs 120 fails 0 worst lhs/rhs 1.650 at d=0.002 h=d/2 eta=0.25 K=64
# shape (point estimates, no slack): nu[d,d+h] * d log(1/d) / (Pi(Y,1/d) h), for d^1.5 <= h <= d (Lemma T' says in [1/4 - o(1), C_up] as d -> 0)
d=0.001 1.033 0.889 0.825 0.789 0.714
d=0.002 0.834 0.891 0.900 0.828 0.730
d=0.004 0.765 0.969 1.014 0.763 0.723
d=0.008 0.341 0.477 0.500 0.698 0.679
d=0.016 0.968 0.930 0.976 0.761 0.654
SPIKECHECK PASS
PLANT P1 caught in 17 of 120 configs
PLANT P2 caught in 120 of 120 configs
```

The shape rows are point estimates of ν·d log(1/d)/(Π(y, 1/d)h) at d ≥ 0.001, far above d0; they are consistent with
a bounded ratio and show nothing about the constants of Lemma T′.

## 7. Incumbents (rechecked 2026-11-27 ~09:00Z)

| source | status |
|---|---|
| open question `erdos_50` | still `sorry` in FC; GitHub code search (`erdos_50 IsDistributionOfPhiRatio`, `Erdos50.erdos_50`, `erdos_50 HasDerivWithinAt`): statement copies, FormalConjectures-Bench prove/refute tasks, conjectures-io task pool, our repos; no proof either way |
| open-math-agents | `erdos_50_schoenberg` only (unchanged) |
| spike CDF (Lemma T's asymptotic) | Toulmonde, Acta Arith. 121 (2006), asymptotic of f near φ(m)/m; Tenenbaum–Toulmonde FACM 35 (2006) |
| short-window version (Lemma T′) | not checked against the literature; no novelty is claimed. Its tools (first-hit decomposition, Brun–Titchmarsh, Huxley) are classical |

## 8. Next

R5e (paper): the conditional count of §4 for candidate pairs, i.e. a pair-correlation upper bound for
{(m, m′): φ(m) ≍ X, φ(m′) ≤ X′, prefix-unrelated, |u_{m′} − u_m − d| ≤ 2h}. Then BG (same tool). C1 and C3 after that.
No numerics on the R5b enclosures. Lean only after a red-teamed list survives a fresh review.

## 9. Re-run

`VERIFY.md` in this directory.
