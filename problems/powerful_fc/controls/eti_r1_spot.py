"""ETI rung R1 spot check (exact integers): the d-hyperbola identity
   sum_{d<=N} mu(d) S(N//d^6) = sum_{d<=E} mu(d) S(N//d^6)
                                + sum_{a,b>=1, a^2 b^3 (E+1)^6 <= N} (M(r) - M(E)),
   r = max{d : d^6 a^2 b^3 <= N},
and the large-d bound with |M(n)| <= C n^a replaced by the true M (checks the shape, not RH).
Plants: small part summed to E-1, dropping -M(E), r from the 5th root, must FAIL.
Control: loosening the cut to E^6 m <= N must still PASS (those pairs contribute M(E) - M(E) = 0).
Run: python3 -I controls/eti_r1_spot.py"""
import sys

def mobius_upto(n):
    mu = [1] * (n + 1); mu[0] = 0
    is_p = [True] * (n + 1)
    for p in range(2, n + 1):
        if is_p[p]:
            for k in range(2 * p, n + 1, p): is_p[k] = False
            for k in range(p, n + 1, p): mu[k] = -mu[k]
            for k in range(p * p, n + 1, p * p): mu[k] = 0
    return mu

def S(M):
    c = 0; b = 1
    while b ** 3 <= M:
        a = 1
        while a * a * b ** 3 <= M: c += 1; a += 1
        b += 1
    return c

def powerful_count(N):
    # brute force from the definition: every prime factor divides with exponent >= 2
    cnt = 0
    for n in range(1, N + 1):
        m, p, ok = n, 2, True
        while p * p <= m:
            if m % p == 0:
                e = 0
                while m % p == 0: m //= p; e += 1
                if e < 2: ok = False; break
            p += 1
        if ok and m > 1: ok = False
        cnt += ok
    return cnt

def rhs(N, E, mu, Mf, variant="true"):
    top = E + 1 if variant != "smallE" else E
    small = sum(mu[d] * S(N // d ** 6) for d in range(1, top))
    # the cut (E+1)^6 m <= N may be loosened to E^6 m <= N: the extra pairs have r = E (harmless)
    bound = (E + 1) ** 6 if variant != "loose" else E ** 6
    large = 0; b = 1
    while b ** 3 * bound <= N:
        a = 1
        while a * a * b ** 3 * bound <= N:
            m = a * a * b ** 3
            r = 0
            while (r + 1) ** 6 * m <= N: r += 1
            if variant == "root":
                r = 0
                while (r + 1) ** 5 * m <= N: r += 1
            large += Mf[r] - (Mf[E] if variant != "dropME" else 0)
            a += 1
        b += 1
    return small + large

def main():
    Nmax = 200000
    mu = mobius_upto(Nmax)
    Mf = [0] * (Nmax + 1)
    for n in range(1, Nmax + 1): Mf[n] = Mf[n - 1] + mu[n]
    cases = [(N, E) for N in (64, 729, 5000, 46656, 117649, 200000) for E in (1, 2, 3, 5)]
    ok = True
    for N, E in cases:
        lhs = sum(mu[d] * S(N // d ** 6) for d in range(1, N + 1) if d ** 6 <= N)
        if lhs != rhs(N, E, mu, Mf): ok = False; print("FAIL identity", N, E)
    for N in (1, 64, 1000, 5000):
        if powerful_count(N) != sum(mu[d] * S(N // d ** 6) for d in range(1, N + 1) if d ** 6 <= N):
            ok = False; print("FAIL Q identity", N)
    print("identity on", len(cases), "(N,E) cases:", "PASS" if ok else "FAIL")
    caught = 0
    loose_ok = all(sum(mu[d] * S(N // d ** 6) for d in range(1, N + 1) if d ** 6 <= N) == rhs(N, E, mu, Mf, "loose")
                   for N, E in cases)
    print("control loose cut", "PASS" if loose_ok else "FAIL"); ok = ok and loose_ok
    for v in ("smallE", "dropME", "root"):
        bad = any(sum(mu[d] * S(N // d ** 6) for d in range(1, N + 1) if d ** 6 <= N) != rhs(N, E, mu, Mf, v)
                  for N, E in cases)
        print("plant", v, "CAUGHT" if bad else "MISSED"); caught += bad
    allok = ok and caught == 3
    print("PASS" if allok else "FAIL")
    sys.exit(0 if allok else 1)

main()
