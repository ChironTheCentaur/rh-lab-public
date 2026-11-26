#!/usr/bin/env python3
"""Generate ConnesCvS/WeilX2N20.lean: the integer data of chain step L2d at x = 2, N = 20.

    PYTHONPATH=$HOME/.cache/labkit-pydeps python3 controls/gen_x2n20.py      (from problems/connes_cvs)

Source of the matrix: problems/connes_approximants/weil_matrix.py (WeilData, Arb balls) and certify.blocks, the even block
`Ae` of CCM's Weil matrix in the coordinates xi_0..xi_N, with Gram `Ge = diag(1, 2, ..., 2)`. Here it is moved to the
cosine coefficients of the test function, h(y) = sum a_n cos(c_n y), a_0 = xi_0 / 2, a_n = (-1)^n xi_n (certify's
EvenApproximant and unimodal.py: f_j = (-1)^j xi_j, h = f_0/2 + sum f_j cos), i.e. B = S^{-1} Ae S^{-1}, W = S^{-1} Ge S^{-1}
with S = diag(1/2, -1, 1, ...), so W = diag(4, 2, ..., 2).

Everything written to the Lean file is an exact integer computed here; nothing is typed by hand. What the Lean side
assumes about the REAL matrix B is only |B_ij - M0_ij/S0| <= dS/S0 (chain step L3 must prove it for the Weil matrix);
every other number is re-checked by the kernel (`decide`) or by `norm_num` there.

Writes also controls/gen_x2n20.json (margins, for the README) and prints a one-line summary.
"""
import json, os, pathlib, sys
from fractions import Fraction as Fr

ROOT = pathlib.Path(__file__).resolve().parent.parent
APPROX = ROOT.parent / "connes_approximants"
sys.path.insert(0, str(APPROX))
import flint, mpmath  # noqa: E402

PREC = 256
flint.ctx.prec = PREC
mpmath.mp.prec = PREC
mp = mpmath
from weil_matrix import WeilData  # noqa: E402
import certify  # noqa: E402
from certify_lib import arb_to_frac  # noqa: E402

X, N = 2, 20
n = N + 1
S0 = 2 ** 40          # scale of the centre M0
DS = 2 ** 20          # delta = DS / S0 = 2^-20: the entry accuracy L3 must deliver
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


def main():
    W = WeilData(X, N)
    Ae, Ge, _, _ = certify.blocks(W)
    s = [Fr(1, 2)] + [Fr((-1) ** j) for j in range(1, n)]
    w = [4] + [2] * N
    assert all(Fr(int(Ge[i]), 1) / (s[i] * s[i]) == w[i] for i in range(n))
    mids = [[arb_to_frac(Ae[i][j]) for j in range(n)] for i in range(n)]
    Bf = [[mids[i][j][0] / (s[i] * s[j]) for j in range(n)] for i in range(n)]
    Brad = max(mids[i][j][1] / abs(s[i] * s[j]) for i in range(n) for j in range(n))
    M0 = [[round(Bf[i][j] * S0) for j in range(n)] for i in range(n)]
    assert all(M0[i][j] == M0[j][i] for i in range(n) for j in range(n))
    round_err = max(abs(Bf[i][j] - Fr(M0[i][j], S0)) for i in range(n) for j in range(n))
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
    sig2 = int(mp.nint(F2 * S0 * mp.mpf("0.2")))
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
    assert check(DEPTH, pc), "unimodality certificate fails at this depth"
    alt = sum((-1) ** m * U[m] for m in range(n))
    hend = alt - eN * n
    for name, g in (("g1", g1), ("g2", g2), ("g3", g3), ("hend", hend)):
        assert g > 0, name
    summary = dict(x=X, N=N, S0=S0, dS=DS, delta=float(Fr(DS, S0)), entry_radius_arb=float(Brad),
                   centre_rounding=float(round_err), lambda1=mp.nstr(l1, 10), lambda2=mp.nstr(l2, 10),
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

/-!
# Chain step L2d, part c: the certified data at x = 2, N = 20 (GENERATED by controls/gen_x2n20.py; do not edit)

`M0 / S0` is the centre of the even block of the Weil matrix in cosine coordinates (`B = S⁻¹ Ae S⁻¹`, `W = diag(4, 2, …, 2)`);
every other constant is a certificate re-checked here by the kernel. The only input about the real matrix is
`|B_ij − M0_ij / S0| ≤ dS / S0` (`dS / S0 = 2^-20`), to be supplied by chain step L3.
-/

open Real Finset Matrix

namespace ConnesCvS.WeilX2N20

open PsdCert CertTools PolyPos UnimodalCert EvenGround SineForm Autocorr

def M0 : List (List ℤ) :=
   {mat(M0)}
def U : List ℤ := {lst(U)}
def L1 : List (List ℤ) :=
   {mat(L1)}
def D1 : List ℤ := {lst(D1)}
def L2 : List (List ℤ) :=
   {mat(L2)}
def D2 : List ℤ := {lst(D2)}
def w : ℕ → ℤ := fun k => if k = 0 then 4 else 2
def Uf : ℕ → ℤ := fun k => U.getD k 0

theorem cert1 : certOKr 21 (fun i j => {T1} * (ent M0 i j - if i = j then {mS} * w i else 0)) L1 D1
    {sig1c} {rho1} = true := by decide +kernel

theorem cert2 : certOKr 21 (fun i j => {T2} * ({F2} * (ent M0 i j - if i = j then {cS} * w i else 0) +
    {KS} * (w i * Uf i) * (w j * Uf j))) L2 D2 {sig2c} {rho2} = true := by decide +kernel

theorem certG3 : qform 21 (ent M0) Uf + {DS} * l1 21 Uf ^ 2 < {cS} * wnorm 21 w Uf := by decide +kernel

theorem certG4 : resid 21 (ent M0) w Uf {muS} {DS} ≤ 2 * {R2} := by decide +kernel

theorem certUni : check {DEPTH} (pcoef 20 Uf {Mg}) = true := by decide +kernel

theorem certMg : ({eN} : ℤ) * lsum 21 (fun n => (n : ℤ) ^ 2) ≤ {Mg} * 1 := by decide +kernel

theorem certEnd : ({eN} : ℤ) * (20 + 1) < 1 * lsum 21 (fun n => (-1) ^ n * Uf n) := by decide +kernel

/-- **x = 2, N = 20.** Every real symmetric `B` within `2^-20` of the certified centre (entrywise) has a simple smallest
generalized eigenvalue `l > 0` for `B a = l W a`, and its eigenvector's test function `h = Σ a_n cos(c_n y)` is symmetric
decreasing on `[−L/2, L/2]` with `h(0) > 0`, for every `L > 0`. -/
theorem ground_x2N20 (B : Matrix (Fin 21) (Fin 21) ℝ) (hBs : B.IsSymm)
    (hB : ∀ i j : Fin 21, |B i j - ent M0 i j / ({S0} : ℕ)| ≤ ({DS} : ℕ) / ({S0} : ℕ)) {{L : ℝ}} (hL : 0 < L) :
    ∃ (l : ℝ) (a : Fin 21 → ℝ), (∀ k, (B *ᵥ a) k = l * w k * a k) ∧ a ≠ 0 ∧ 0 < l ∧
      (∀ (l' : ℝ) (b : Fin 21 → ℝ), (∀ k, (B *ᵥ b) k = l' * w k * b k) → b ≠ 0 →
        l ≤ l' ∧ (l' < ({cS} : ℤ) / ({S0} : ℕ) → l' = l ∧ ∃ s : ℝ, b = s • a)) ∧
      SymmDecreasing (cut L (cosPoly L 20 (extV 21 a))) ∧ 0 < cosPoly L 20 (extV 21 a) 0 :=
  ground_of_certs (N := 20) (ent M0) (S0 := {S0}) (by norm_num) w (wmin := 2) (by norm_num) (by decide) Uf
    (dS := {DS}) cert1 (by norm_num) (by norm_num) (by norm_num) cert2 (by norm_num) (by norm_num) (by norm_num)
    certG3 (μS := {muS}) (R2 := {R2}) (by norm_num) certG4 (eN := {eN}) (eD := 1) (by norm_num) (by norm_num)
    certUni certMg certEnd B hBs hB hL

end ConnesCvS.WeilX2N20
"""
    (ROOT / "ConnesCvS" / "WeilX2N20.lean").write_text(out)
    (ROOT / "controls" / "gen_x2n20.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
