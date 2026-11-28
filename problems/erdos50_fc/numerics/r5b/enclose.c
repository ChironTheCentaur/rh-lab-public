/* Erdős #50 R5b: rigorous enclosures of the law of U = -log X = sum_p B_p a_p, a_p = -log(1-1/p),
   B_p ~ Bernoulli(1/p) independent, on a dyadic window [u0, u0 + 2^-J0], lattice delta = 2^-D.

   Two coupled lattice processes S_lo <= S <= S_hi (shifts floor/ceil of a_p/delta, outward margins),
   primes split into three stages:
     sparse : p <= z, all subsets enumerated, exact long-double position, binned once (floor / ceil)
     window : z < p <= Q, forward DP on cells [lo_p, top]; mass below lo_p discarded into D (its return
              into the region of interest needs a climb >= c/p, bounded by a Chernoff bound eta_r);
              mass above top dropped (sums only increase, it never returns)
     V      : Q < p <= P, law of the lattice sum computed separately (mode vlaw, reverse DP, range
              R(p) = ceil(c 2^D / p) + 12, lost mass above the range tracked exactly), then convolved
   Tail T = sum_{p>P} B_p a_p handled by P(T > s) <= eta_T (Chernoff), s = cT / P.

   CDF brackets (U has no atoms):  F_U(u) <= F_lo(u),  F_U(u) >= (1-eta_T) F_hi(u - s).
   All Chernoff sums over primes are bounded by sums over all integers n (terms are positive).

   Modes:
     enclose vlaw D Q P c OUT.bin
     enclose win  D J0 K0 z Q c cT P VLAW.bin OUTPREFIX
   Env PLANT=shift (corrupt one hi shift), PLANT=dropD (forget discarded mass), PLANT=notail (eta_T=0,s=0)
   are planted defects for the self-test; production runs leave PLANT unset. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef long double LD;
#include <float.h>
_Static_assert(LDBL_MANT_DIG >= 64, "error bounds assume a 64-bit long-double mantissa");

static const char *PLANT = NULL;
static int plant(const char *s) { return PLANT && strstr(PLANT, s) != NULL; }
static int finite_model(void) { return getenv("FINITE_MODEL") != NULL; } /* self-test truth = primes <= P only */

/* ---------- primes ---------- */
static uint32_t *base; static long nbase;
static void base_primes(long lim) {
  char *c = calloc(lim + 1, 1); base = malloc(sizeof(uint32_t) * (lim / 2 + 10)); nbase = 0;
  for (long i = 2; i <= lim; i++) { if (c[i]) continue; base[nbase++] = (uint32_t)i;
    for (long j = i * i; j <= lim; j += i) c[j] = 1; }
  free(c);
}
/* sieve odd numbers in [lo, hi) (lo odd); seg[k] = 1 if lo+2k composite */
static void sieve_seg(long lo, long hi, char *seg) {
  long n = (hi - lo + 1) / 2; memset(seg, 0, n);
  for (long b = 1; b < nbase; b++) { long q = base[b]; if (q * q >= hi) break;
    long st = ((lo + q - 1) / q) * q; if (st < q * q) st = q * q; if ((st & 1) == 0) st += q;
    for (long m = st; m < hi; m += 2 * q) seg[(m - lo) / 2] = 1; }
  for (long k = 0; k < n; k++) if (lo + 2 * k < 2) seg[k] = 1;
}

/* ---------- shifts ---------- */
static LD SC; /* 2^D */
static LD ap(long p) { return -log1pl(-1.0L / (LD)p); }
static long klo(long p) { return (long)floorl(ap(p) * SC * (1.0L - 1e-17L)); }
static long khi(long p) { return (long)ceill(ap(p) * SC * (1.0L + 1e-17L)); }

/* ---------- Chernoff bounds ---------- */
static LD Ein(LD L) { LD s = 0, t = 1; for (int k = 1; k < 200; k++) { t *= L / k; s += t / k; } return s; }
/* P(sum_{n>p} B_n a'_n >= c/p) with a'_n <= a_n + extra*delta (extra in {0,1}) for n <= Nmax, lambda = L p.
   exponent <= -L c + Ein(L) + (e^L-1)/(p+1) + extra * e^L (e^{L p / SC} - 1) (log(Nmax/p) + 1); doubled. */
static LD eta_bound(long p, LD c, int extra, LD Nmax) { /* p = first stage; extra term uses p_last = Nmax */
  LD best = 1;
  for (LD L = 1; L <= 12; L += 0.25L) {
    LD e = -L * c + Ein(L) * 1.0001L + (expl(L) - 1) / (p + 1);
    /* stages p' in [p, Nmax]: (e^{L p'/SC}-1)(log(Nmax/p')+1) <= (e^{L Nmax/SC}-1)(log(Nmax/p)+1) */
    if (extra) e += expl(L) * (expl(L * Nmax / SC) - 1) * (logl(Nmax / p) + 1);
    LD v = 2 * expl(e); if (v < best) best = v; }
  return best;
}

/* ---------- mode vlaw ---------- */
static int vlaw(int D, long Q, long P, LD c, const char *out) {
  SC = ldexpl(1.0L, D);
  long Rmax = (long)ceill(c * SC / Q) + 12;
  LD *vl = calloc(Rmax + 1, sizeof(LD)), *vh = calloc(Rmax + 1, sizeof(LD));
  vl[0] = vh[0] = 1; LD lostl = 0, losth = 0; long Rl = 12, Rh = 12; long np = 0;
  base_primes((long)sqrtl((LD)P) + 2);
  long SEG = 1L << 24; char *seg = malloc(SEG / 2 + 2);
  long hiP = P + 1; if ((hiP & 1) == 0) hiP++;   /* sieve odd numbers in [lo, hi) descending */
  for (long hi = hiP; hi > Q + 1; hi -= SEG) {
    long lo = hi - SEG; if (lo < Q + 1) lo = Q + 1; if ((lo & 1) == 0) lo++;
    sieve_seg(lo, hi, seg);
    for (long k = (hi - lo + 1) / 2 - 1; k >= 0; k--) {
      long p = lo + 2 * k; if (p > P || p <= Q || seg[k]) continue; np++;
      LD w = 1.0L / p, v = 1.0L - w; long R = (long)ceill(c * SC / p) + 12; if (R > Rmax) R = Rmax;
      for (int side = 0; side < 2; side++) {
        LD *a = side ? vh : vl; long *Rc = side ? &Rh : &Rl; LD *lost = side ? &losth : &lostl;
        long s = side ? khi(p) : klo(p);
        if (side && plant("shift")) s = klo(p);  /* planted: hi lattice uses floor */
        if (R < *Rc) R = *Rc; /* never shrink */
        if (s == 0) { *Rc = R; continue; }
        for (long j = (R - s + 1 > 0 ? R - s + 1 : 0); j <= *Rc; j++) *lost += w * a[j];
        for (long i = R; i >= 0; i--) { LD add = (i - s >= 0 && i - s <= *Rc) ? a[i - s] : 0; a[i] = v * a[i] + w * add; }
        *Rc = R;
      }
    }
  }
  LD totl = 0, toth = 0; for (long i = 0; i <= Rmax; i++) { totl += vl[i]; toth += vh[i]; }
  FILE *f = fopen(out, "wb");
  long hdr[5] = {D, Q, P, Rmax, np}; fwrite(hdr, sizeof(long), 5, f);
  LD meta[4]; memset(meta, 0, sizeof meta);  /* zero the 6 padding bytes of each long double: reproducible bytes */
  meta[0] = lostl; meta[1] = losth; meta[2] = totl; meta[3] = toth; fwrite(meta, sizeof(LD), 4, f);
  fwrite(vl, sizeof(LD), Rmax + 1, f); fwrite(vh, sizeof(LD), Rmax + 1, f); fclose(f);
  printf("vlaw D=%d Q=%ld P=%ld primes=%ld Rmax=%ld lost_lo=%.6Le lost_hi=%.6Le tot_lo=%.18Lf tot_hi=%.18Lf\n",
         D, Q, P, np, Rmax, lostl, losth, totl, toth);
  return 0;
}

/* ---------- mode win ---------- */
static long sp_primes[64]; static int nsp; static LD sp_a[64], sp_w1[64], sp_w0[64];
static LD *ml, *mh; static long LO, TOP; static LD Dl, Dh;
static void dfs(int k, LD pos, LD wt) {
  if (pos * SC - 1e-6L > (LD)TOP + 1) return;   /* both lattices above top: never returns */
  if (k == nsp) {
    long cl = (long)floorl(pos * SC - 1e-6L), ch = (long)ceill(pos * SC + 1e-6L);
    if (plant("shift")) ch = cl;
    if (cl < LO) Dl += wt; else if (cl <= TOP) ml[cl - LO] += wt;
    if (ch < LO) Dh += wt; else if (ch <= TOP) mh[ch - LO] += wt;
    return; }
  dfs(k + 1, pos, wt * sp_w0[k]);
  dfs(k + 1, pos + sp_a[k], wt * sp_w1[k]);
}
static int win(int D, int J0, long K0, long z, long Q, LD c, LD cT, long P, const char *vfile, const char *pre) {
  SC = ldexpl(1.0L, D);
  FILE *f = fopen(vfile, "rb"); if (!f) { perror(vfile); return 1; }
  long hdr[5]; fread(hdr, sizeof(long), 5, f); long nV = hdr[4];
  if (hdr[0] != D || hdr[1] != Q || hdr[2] != P) { fprintf(stderr, "vlaw parameter mismatch\n"); return 1; }
  long R = hdr[3]; LD meta[4]; fread(meta, sizeof(LD), 4, f);
  LD *vl = malloc(sizeof(LD) * (R + 1)), *vh = malloc(sizeof(LD) * (R + 1));
  fread(vl, sizeof(LD), R + 1, f); fread(vh, sizeof(LD), R + 1, f); fclose(f);
  LD lostVl = meta[0], lostVh = meta[1];
  if (plant("lostV0")) lostVl = lostVh = 0;      /* planted: lost V mass ignored */
  long Rconv = plant("convhalf") ? R / 2 : R;     /* planted: convolution truncated */

  long i0 = K0 << (D - J0); TOP = i0 + (1L << (D - J0));
  LD eta_T = eta_bound(P, cT, 0, 0); LD s = cT / (LD)P; long sc = (long)ceill(s * SC);
  if (plant("notail") || finite_model()) { eta_T = 0; sc = 0; }
  if (plant("sc0")) sc = 0;                      /* planted: tail shift dropped, eta_T kept */
  long base_lo = i0 - 2 - sc - R;               /* region of interest for F_S: m >= base_lo */
  if (base_lo < 0) base_lo = 0;                 /* no mass at negative positions */
  LO = base_lo - (long)ceill(c * SC / z); if (LO < 0) LO = 0;
  long N = TOP - LO + 1;
  ml = calloc(N, sizeof(LD)); mh = calloc(N, sizeof(LD)); if (!ml || !mh) { fprintf(stderr, "oom\n"); return 1; }
  Dl = Dh = 0;
  nsp = 0; for (long p = 2; p <= z; p++) { int pr = 1; for (long d = 2; d * d <= p; d++) if (p % d == 0) pr = 0;
    if (pr) { sp_primes[nsp] = p; sp_a[nsp] = ap(p); sp_w1[nsp] = 1.0L / p; sp_w0[nsp] = 1.0L - 1.0L / p; nsp++; } }
  dfs(0, 0, 1);
  long lo = LO; long np = nsp;
  base_primes(Q + 2);
  for (long b = 0; b < nbase; b++) { long p = base[b]; if (p <= z) continue; if (p > Q) break; np++;
    LD w = 1.0L / p, v = 1.0L - w;
    for (int side = 0; side < 2; side++) {
      LD *m = side ? mh : ml; long s = side ? khi(p) : klo(p);
      if (side && plant("shift")) s = klo(p);
      if (s == 0) continue;
      for (long i = TOP; i >= lo; i--) { LD add = (i - s >= lo) ? m[i - s - LO] : 0; m[i - LO] = v * m[i - LO] + w * add; }
    }
    long nlo = base_lo - (long)ceill(c * SC / p); if (nlo < LO) nlo = LO;
    for (long i = lo; i < nlo; i++) { if (!plant("dropD")) Dl += ml[i - LO]; Dh += mh[i - LO];  /* planted: lo side forgets */ ml[i - LO] = mh[i - LO] = 0; }
    if (nlo > lo) lo = nlo;
  }
  /* eta_r: return of discarded mass, climb >= c/p from primes in (p, Q], hi shifts <= a + delta */
  LD eta_r = eta_bound(z, c, 1, (LD)Q);
  if (base_lo < lo) { fprintf(stderr, "window too small\n"); return 1; }
  /* F_S,X(m) = Wb_X + D_X - Ret_X(m) + Wd_X(m) for m >= base_lo, Wb = mass in [LO, base_lo), Ret in [0, eta_r]
     F_X(n) = sum_k P(V=k) F_S,X(n-k) + P(lost) theta. Hence, with o_X(n) = sum_k v_k Wd_X(n-k):
       F_lo(n) <= o_lo(n) + Wb_lo + D_lo + lostV_lo ;  F_hi(n) >= o_hi(n) + Wb_hi + D_hi - lostV_hi - eta_r
     upper mu(a,b] = F_lo^+(b) - (1-eta_T) F_hi^-(a-sc) ; lower = (1-eta_T) F_hi^-(b-sc) - F_lo^+(a)
     files: ol = o_lo, oh = (1-eta_T) o_hi;  upper = ol[b]-oh[a-sc]+Delta0+eps, lower = oh[b-sc]-ol[a]-Delta0-eps */
  long n0 = i0 - 2 - sc, nout = TOP - n0 + 1;
  LD Wbl = 0, Wbh = 0; for (long i = LO; i < base_lo; i++) { Wbl += ml[i - LO]; Wbh += mh[i - LO]; }
  long M = TOP - base_lo + 1;
  LD *Wl = calloc(M, sizeof(LD)), *Wh = calloc(M, sizeof(LD)); LD al = 0, ah = 0;
  for (long i = base_lo; i <= TOP; i++) { al += ml[i - LO]; ah += mh[i - LO]; Wl[i - base_lo] = al; Wh[i - base_lo] = ah; }
  double *ol = malloc(sizeof(double) * nout), *oh = malloc(sizeof(double) * nout); LD omax = 0;
  for (long n = n0; n <= TOP; n++) {
    LD cl = 0, ch = 0;
    for (long k = 0; k <= Rconv; k++) { long m = n - k; if (m < base_lo) break; cl += vl[k] * Wl[m - base_lo]; ch += vh[k] * Wh[m - base_lo]; }
    ol[n - n0] = (double)cl; oh[n - n0] = (double)((1 - eta_T) * ch); if (cl > omax) omax = cl; if (ch > omax) omax = ch;
  }
  LD Delta0 = (Wbl + Dl) - (1 - eta_T) * (Wbh + Dh);
  LD u = ldexpl(1.0L, -63);                                  /* 2 x long-double unit roundoff */
  LD gw = (6 * (LD)np + 2 * (LD)N + 1000) * u;               /* relative, window stage values (incl. D, Wb sums) */
  LD gv = (6 * (LD)nV + 2 * (LD)R + 2 * (LD)M + 1000) * u;   /* relative, convolution values o_X */
  LD gam = 4 * gw + 4 * gv * omax + 1e-18L;                  /* absolute: Delta0 (two terms <= 1) + two o values */
  LD eps = (lostVl + lostVh) * (1 + 1e-6L) + eta_r + gam;
  char fn[512]; snprintf(fn, sizeof fn, "%s.bin", pre);
  FILE *o = fopen(fn, "wb"); fwrite(ol, sizeof(double), nout, o); fwrite(oh, sizeof(double), nout, o); fclose(o);
  snprintf(fn, sizeof fn, "%s.json", pre); o = fopen(fn, "w");
  fprintf(o, "{\"D\":%d,\"J0\":%d,\"K0\":%ld,\"z\":%ld,\"Q\":%ld,\"P\":%ld,\"c\":%.3Lf,\"cT\":%.3Lf,"
             "\"i0\":%ld,\"top\":%ld,\"n0\":%ld,\"nout\":%ld,\"sc\":%ld,\"Delta0\":\"%.21Le\",\"eps\":\"%.6Le\","
             "\"eta_r\":\"%.3Le\",\"eta_T\":\"%.3Le\",\"lostV_lo\":\"%.3Le\",\"lostV_hi\":\"%.3Le\",\"gamma\":\"%.3Le\","
             "\"finite_model\":%d,\"D_lo\":\"%.18Le\",\"D_hi\":\"%.18Le\",\"window_primes\":%ld,\"V_primes\":%ld,\"omax\":\"%.3Le\",\"plant\":\"%s\"}\n",
          D, J0, K0, z, Q, P, c, cT, i0, TOP, n0, nout, sc, Delta0, eps, eta_r, eta_T, lostVl, lostVh, gam,
          finite_model(), Dl, Dh, np, nV, omax, PLANT ? PLANT : "");
  fclose(o);
  printf("win K0=%ld u0=%.6f cells=%ld Delta0=%.3Le eps=%.3Le eta_r=%.2Le eta_T=%.2Le D=%.6Lf/%.6Lf\n",
         K0, (double)i0 / (double)SC, N, Delta0, eps, eta_r, eta_T, Dl, Dh);
  return 0;
}

int main(int argc, char **argv) {
  PLANT = getenv("PLANT");
  if (argc >= 7 && !strcmp(argv[1], "vlaw")) return vlaw(atoi(argv[2]), atol(argv[3]), atol(argv[4]), strtold(argv[5], 0), argv[6]);
  if (argc >= 12 && !strcmp(argv[1], "win"))
    return win(atoi(argv[2]), atoi(argv[3]), atol(argv[4]), atol(argv[5]), atol(argv[6]), strtold(argv[7], 0),
               strtold(argv[8], 0), atol(argv[9]), argv[10], argv[11]);
  fprintf(stderr, "usage: see header\n"); return 2;
}
