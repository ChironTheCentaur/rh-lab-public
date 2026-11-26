#!/usr/bin/env python3
"""Generate ConnesCvS/WeilX3N20.lean: the ground-state certificate of rung X3-3 at x = 3, N = 20.

    python3 controls/gen_x3n20.py      (from problems/connes_cvs; needs mpmath only)

Adapted from controls/gen_x2n20.py (x = 2, N = 20). The centre is NOT recomputed here: it is `M3` of the committed
`ConnesCvS/EntryBoxX3Data.lean` (rung X3-2, generated from Lean's own interval evaluation), read from that file, with
`S0 = 2^S3` and `dS = 2^D3` read from it too. So the box this certificate consumes is exactly the box `hbox_x3` proves:
|Bre (log 3) i j - M3 i j / 2^S3| <= 2^D3 / 2^S3. Cosine coordinates, W = diag(4, 2, ..., 2), as at x = 2.

Everything written to the Lean file is an exact integer computed here; the Lean side re-checks each certificate in the
kernel (`decide +kernel`) or with `norm_num`. Changes from x = 2: G2's shift sigma2 is half the complement gap
(l2 - c) * wmin instead of a flat 0.2 (the x = 3 second eigenvalue is 1.5e-3, not 0.66), and the trial-vector margins are
printed to stderr before the asserts.

Writes also controls/gen_x3n20.json (margins) and prints a one-line summary.
"""
import json, os, pathlib, re, sys
from fractions import Fraction as Fr

ROOT = pathlib.Path(__file__).resolve().parent.parent
APPROX = ROOT.parent / "connes_approximants"
import mpmath  # noqa: E402

PREC = 256
mpmath.mp.prec = PREC
mp = mpmath

X, N = 3, 20
n = N + 1
S0 = 2 ** 60          # scale of the centre M0 = M3 (EntryBoxX3Data.S3)
DS = 2 ** 28          # delta = DS / S0 = 2^-32: the X3-2 box radius (EntryBoxX3Data.D3)
UBITS = 30            # trial vector scale
DEPTH = 7             # unimodality cover depth (2^7 pieces)


def ldl(C):
    C = [[mp.mpf(x) for x in row] for row in C]
    L = [[mp.mpf(0)] * n for _ in range(n)]
    D = [mp.mpf(0)] * n
    for j in range(n):
        D[j] = C[j][j] - sum(L[j][k] ** 2 * D[k] for k in range(j))
        L[j][j] = mp.mpf(1)
        for i in range(j + 1, n):
            L[i][j] = (C[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    return L, D


def cert(Mfun, sig, p, q):
    """Integer certificate for the integer matrix T*Mfun with T = 2^(2p+q): |T M - T sig I - L D L^T| <= rho."""
    C = [[Mfun(i, j) - (sig if i == j else 0) for j in range(n)] for i in range(n)]
    L, D = ldl(C)
    assert all(d > 0 for d in D), "LDL pivot not positive"
    T = 2 ** (2 * p + q)
    Lr = [[int(mp.nint(L[i][k] * 2 ** p)) for k in range(n)] for i in range(n)]
    Dr = [int(mp.nint(D[k] * 2 ** q)) for k in range(n)]
    sigc = T * sig
    rho = max(abs(T * Mfun(i, j) - (sigc if i == j else 0) - sum(Lr[i][k] * Dr[k] * Lr[j][k] for k in range(n)))
              for i in range(n) for j in range(n))
    return T, Lr, Dr, sigc, rho


def ucoef(N):
    U = [[1], [0, 2]]
    for m in range(2, N):
        a = [0] + [2 * c for c in U[m - 1]]
        b = U[m - 2] + [0] * (len(a) - len(U[m - 2]))
        U.append([x - y for x, y in zip(a, b)])
    return U


def hshift(a, B, p):
    q = []
    for idx in range(len(p) - 1, -1, -1):
        L = len(p) - 1 - idx
        nq = [0] * (len(q) + 1)
        for i, x in enumerate(q):
            nq[i] += a * x
            nq[i + 1] += x
        nq[0] += p[idx] * B ** L
        q = nq
    return q


def check(k, p):
    B = 2 ** k
    for j in range(B):
        q = hshift(-B + 1 + 2 * j, B, p)
        if not sum(abs(x) for x in q[1:]) < q[0]:
            return False
    return True


def read_box():
    """M3, S3, D3 from the committed X3-2 data file (machine-written by gen_entry_box_x3.py), never retyped."""
    src = (ROOT / "ConnesCvS" / "EntryBoxX3Data.lean").read_text()
    S3 = int(re.search(r"^def S3 : ℕ := (\d+)$", src, re.M).group(1))
    D3 = int(re.search(r"^def D3 : ℕ := (\d+)$", src, re.M).group(1))
    body = src[src.index("def M3 : List (List ℤ) :="):]
    body = body[body.index("["):body.rindex("]") + 1]
    M3 = json.loads(body)
    assert len(M3) == n and all(len(r) == n for r in M3)
    return M3, S3, D3


def main():
    M0, s3, d3 = read_box()
    assert 2 ** s3 == S0 and 2 ** d3 == DS, (s3, d3)
    assert all(M0[i][j] == M0[j][i] for i in range(n) for j in range(n))
    w = [4] + [2] * N
    # approximate generalized spectrum (only chooses the constants; the Lean side re-checks everything)
    E = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            E[i, j] = mp.mpf(M0[i][j]) / S0 / mp.sqrt(w[i] * w[j])
    ev, Q = mp.eigsy(E)
    order = sorted(range(n), key=lambda k: ev[k])
    l1, l2 = ev[order[0]], ev[order[1]]
    v = [Q[k, order[0]] / mp.sqrt(w[k]) for k in range(n)]
    if sum(x * (1 if k == 0 else 2) for k, x in enumerate(v)) < 0:   # h(0) > 0
        v = [-x for x in v]
    U = [int(mp.nint(x * 2 ** UBITS)) for x in v]
    wU = [w[k] * U[k] for k in range(n)]
    # G1: B - m W >= 0
    mS = int(mp.nint(l1 / 2 * S0))
    sig1 = int(mp.nint(l1 / 2 * S0))
    T1, L1, D1, sig1c, rho1 = cert(lambda i, j: M0[i][j] - (mS * w[i] if i == j else 0), sig1, 40, 40)
    g1 = (sig1c - n * rho1) - n * DS * T1
    # G2: F2 (B - c W) + KS (wU)(wU)^T >= 0
    cS = int(mp.nint(l2 / 2 * S0))
    F2 = sum(x * x for x in wU)
    KS = 10 * S0
    sig2 = int(mp.nint(F2 * (l2 * S0 - cS)))   # half the complement gap (l2 - c) * wmin; x = 2 used 0.2 flat
    T2, L2, D2, sig2c, rho2 = cert(lambda i, j: F2 * (M0[i][j] - (cS * w[i] if i == j else 0)) + KS * wU[i] * wU[j],
                                   sig2, 40, 0)
    g2 = (sig2c - n * rho2) - n * DS * T2 * F2
    # G3
    qf = sum(U[i] * M0[i][j] * U[j] for i in range(n) for j in range(n))
    l1U = sum(abs(x) for x in U)
    wn = sum(w[i] * U[i] ** 2 for i in range(n))
    g3 = cS * wn - (qf + DS * l1U ** 2)
    # G4
    mu = Fr(qf, wn)  # Rayleigh quotient in units of 1/S0
    muS = round(mu)
    mv = [sum(M0[k][j] * U[j] for j in range(n)) for k in range(n)]
    resid = sum((abs(mv[k] - muS * w[k] * U[k]) + DS * l1U) ** 2 for k in range(n))
    wmin = 2
    R2 = -(-resid // wmin)
    # sup radius e = eN / 1
    eN = int(mp.ceil(mp.sqrt(mp.mpf(R2) / (wmin * (cS - muS) ** 2)))) + 1
    assert R2 <= eN ** 2 * wmin * (cS - muS) ** 2
    # unimodality around U (D = 1)
    Uc = ucoef(N)
    P = [0] * N
    for m in range(1, n):
        for i, c in enumerate(Uc[m - 1]):
            P[i] += U[m] * m * c
    Mg = eN * sum(m * m for m in range(n))
    pc = [P[0] - Mg] + P[1:]
    print("diag", dict(e_over_maxU=float(Fr(eN, max(abs(x) for x in U))), Mg_over_P0=float(Fr(Mg, P[0])),
          alt_over_maxU=float(Fr(sum((-1) ** m * U[m] for m in range(n)), max(abs(x) for x in U))),
          g1=float(Fr(g1, T1 * S0)), g2=float(Fr(g2, T2 * F2 * S0)), g3=g3 > 0), file=sys.stderr)
    assert check(DEPTH, pc), "unimodality certificate fails at this depth"
    alt = sum((-1) ** m * U[m] for m in range(n))
    hend = alt - eN * n
    for name, g in (("g1", g1), ("g2", g2), ("g3", g3), ("hend", hend)):
        assert g > 0, name
    summary = dict(x=X, N=N, S0=S0, dS=DS, delta=float(Fr(DS, S0)), lambda1=mp.nstr(l1, 10), lambda2=mp.nstr(l2, 10),
                   m=float(Fr(mS, S0)), c=float(Fr(cS, S0)), mu=float(Fr(muS, S0)),
                   margin_g1=float(Fr(g1, T1 * S0)), margin_g2=float(Fr(g2, T2 * F2 * S0)),
                   margin_g3=float(Fr(g3, S0)), e_over_maxU=float(Fr(eN, max(abs(x) for x in U))),
                   Mg_over_P0=float(Fr(Mg, P[0])), depth=DEPTH, h_end_margin=float(Fr(hend, alt)))
    # Lean
    def lst(xs):
        return "[" + ", ".join(str(x) for x in xs) + "]"

    def mat(A):
        return "[" + ",\n    ".join(lst(r) for r in A) + "]"
    out = f"""import ConnesCvS.EvenGround
import ConnesCvS.EntryBoxX3Data

/-!
# Connes x = 3, rung X3-3: the ground-state certificate at x = 3, N = 20 (GENERATED by controls/gen_x3n20.py; do not edit)

The centre is `EntryBoxX3.M3 / 2^S3` and the radius `2^D3 / 2^S3` (= 2^-32) of rung X3-2's entry box, used as they
are. Every constant below is a certificate re-checked here by the kernel; the only input about the real matrix is the
entry box, which `EntryBoxX3.hbox_x3` proves for `Bre (log 3)`.
Margins (generator): ground eigenvalue {mp.nstr(l1, 6)}, second {mp.nstr(l2, 6)}; eigenvector sup error / max |U| =
{float(Fr(eN, max(abs(x) for x in U))):.3g}; end value h(L/2) margin {float(Fr(hend, alt)):.3g}.
-/

open Real Finset Matrix

namespace ConnesCvS.WeilX3N20

open PsdCert CertTools PolyPos UnimodalCert EvenGround SineForm Autocorr EntryBoxX3

def U : List ℤ := {lst(U)}
def L1 : List (List ℤ) :=
   {mat(L1)}
def D1 : List ℤ := {lst(D1)}
def L2 : List (List ℤ) :=
   {mat(L2)}
def D2 : List ℤ := {lst(D2)}
def w : ℕ → ℤ := fun k => if k = 0 then 4 else 2
def Uf : ℕ → ℤ := fun k => U.getD k 0

theorem cert1 : certOKr 21 (fun i j => {T1} * (ent M3 i j - if i = j then {mS} * w i else 0)) L1 D1
    {sig1c} {rho1} = true := by decide +kernel

theorem cert2 : certOKr 21 (fun i j => {T2} * ({F2} * (ent M3 i j - if i = j then {cS} * w i else 0) +
    {KS} * (w i * Uf i) * (w j * Uf j))) L2 D2 {sig2c} {rho2} = true := by decide +kernel

theorem certG3 : qform 21 (ent M3) Uf + ((2 ^ D3 : ℕ) : ℤ) * l1 21 Uf ^ 2 < {cS} * wnorm 21 w Uf := by decide +kernel

theorem certG4 : resid 21 (ent M3) w Uf {muS} (2 ^ D3) ≤ 2 * {R2} := by decide +kernel

theorem certUni : check {DEPTH} (pcoef 20 Uf {Mg}) = true := by decide +kernel

theorem certMg : ({eN} : ℤ) * lsum 21 (fun n => (n : ℤ) ^ 2) ≤ {Mg} * 1 := by decide +kernel

theorem certEnd : ({eN} : ℤ) * (20 + 1) < 1 * lsum 21 (fun n => (-1) ^ n * Uf n) := by decide +kernel

/-- **x = 3, N = 20.** Every real symmetric `B` in rung X3-2's entry box has a simple smallest generalized eigenvalue
`l > 0` for `B a = l W a`, and its eigenvector's test function `h = Σ a_n cos(c_n y)` is symmetric decreasing on
`[−L/2, L/2]` with `h(0) > 0`, for every `L > 0`. -/
theorem ground_x3N20 (B : Matrix (Fin 21) (Fin 21) ℝ) (hBs : B.IsSymm)
    (hB : ∀ i j : Fin 21, |B i j - ent M3 i j / ((2 ^ S3 : ℕ) : ℝ)| ≤ ((2 ^ D3 : ℕ) : ℝ) / ((2 ^ S3 : ℕ) : ℝ))
    {{L : ℝ}} (hL : 0 < L) :
    ∃ (l : ℝ) (a : Fin 21 → ℝ), (∀ k, (B *ᵥ a) k = l * w k * a k) ∧ a ≠ 0 ∧ 0 < l ∧
      (∀ (l' : ℝ) (b : Fin 21 → ℝ), (∀ k, (B *ᵥ b) k = l' * w k * b k) → b ≠ 0 →
        l ≤ l' ∧ (l' < ({cS} : ℤ) / ((2 ^ S3 : ℕ) : ℝ) → l' = l ∧ ∃ s : ℝ, b = s • a)) ∧
      SymmDecreasing (cut L (cosPoly L 20 (extV 21 a))) ∧ 0 < cosPoly L 20 (extV 21 a) 0 :=
  ground_of_certs (N := 20) (ent M3) (S0 := 2 ^ S3) (by positivity) w (wmin := 2) (by norm_num) (by decide) Uf
    (dS := 2 ^ D3) cert1 (by norm_num) (by norm_num) (by norm_num [D3]) cert2 (by norm_num) (by norm_num)
    (by norm_num [D3]) certG3 (μS := {muS}) (R2 := {R2}) (by norm_num) certG4 (eN := {eN}) (eD := 1) (by norm_num)
    (by norm_num) certUni certMg certEnd B hBs hB hL

end ConnesCvS.WeilX3N20
"""
    (ROOT / "ConnesCvS" / "WeilX3N20.lean").write_text(out)
    (ROOT / "controls" / "gen_x3n20.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
