"""Markdown tables for R5C_LEMMAS.md §5 from deepbal.json (no typed numbers). Usage: python3 -I gen_tables.py deepbal.json

Columns: certified (lower-bound) and possible (upper-bound) alive totals per level from j = 18; the end-to-end ratio
alive(j_end)/alive(18) is CERTIFIED to lie in [cert_end/poss_start, poss_end/cert_start] (a ratio of two upper bounds
is not a bound, so no per-level growth is printed); the number of level-18 roots that keep a certified (possible)
alive descendant at j_end, and the largest certified alive count under a single root at j_end."""
import sys, json
d = json.load(open(sys.argv[1]))['res']
print('| M | τ | law | alive, certified (lower bound), j = 18.. | alive, possible (upper bound) | alive(end)/alive(18) certified in | roots alive at end, cert / poss | best single root at end, cert |')
print('|---|---|---|---|---|---|---|---|')
for M in (0, 1, 2, 3):
    for t in ('1.0', '0.5', '1.5/sqrt(j)'):
        for k in ('phi', 'mix', 'mink'):
            r = d.get(f'M={M} tau={t} js=18 {k}')
            if r is None: continue
            c, p = r['alive_cert'], r['alive_poss']
            lo = c[-1] / p[0] if p[0] else float('nan'); hi = p[-1] / c[0] if c[0] else float('inf')
            print(f"| {M} | {t} | {k} | {' → '.join(map(str, c))} | {' → '.join(map(str, p))} | [{lo:.2f}, {hi:.2f}] | "
                  f"{r['roots_with_alive_at_end_cert']} / {r['roots_with_alive_at_end_poss']} | {r['best_root_alive_at_end_cert']} |")
