"""Render the R5b tables from results/stats.json (numbers are never retyped). Usage: python3 -I gen_tables.py"""
import json, os
d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'stats.json')))
dev = d['deviation']
print('### Table 1. Median |r − 1/2| per level j (enclosure [lo, hi]); j·median; midpoint estimate (NOT certified)\n')
print('| j | intervals φ | φ median ∈ | j·median ∈ | φ est. j·med | mix median ∈ | Minkowski median |')
print('|---|---|---|---|---|---|---|')
mk = {r['j']: r for r in dev['mink']}; mx = {r['j']: r for r in dev['mix']}
for r in dev['phi']:
    j = r['j']; m = mk.get(j); x = mx.get(j)
    print(f"| {j} | {r['n']} | [{r['med_lo']:.4f}, {r['med_hi']:.4f}] | [{j*r['med_lo']:.2f}, {j*r['med_hi']:.2f}] | {j*r['med_mid']:.2f} | "
          f"[{x['med_lo']:.4f}, {x['med_hi']:.4f}] | {m['med_lo']:.4f} |" if m else
          f"| {j} | {r['n']} | [{r['med_lo']:.4f}, {r['med_hi']:.4f}] | [{j*r['med_lo']:.2f}, {j*r['med_hi']:.2f}] | {j*r['med_mid']:.2f} | "
          f"[{x['med_lo']:.4f}, {x['med_hi']:.4f}] | — |")
print('\n### Table 2. Mean of (r − 1/2)² and heavy fractions P(|r − 1/2| > t) per level (enclosures)\n')
print('| j | φ E(r−½)² ∈ | φ P(>0.1) ∈ | φ P(>0.2) ∈ | mix E(r−½)² ∈ | mix P(>0.2) ∈ | Minkowski E(r−½)² | Minkowski P(>0.2) |')
print('|---|---|---|---|---|---|---|---|')
for r in dev['phi']:
    j = r['j']; m = mk.get(j); x = mx[j]
    ms = f"{m['mean_sq_lo']:.4f} | {m['heavy']['0.2'][0]:.3f}" if m else '— | —'
    print(f"| {j} | [{r['mean_sq_lo']:.4f}, {r['mean_sq_hi']:.4f}] | [{r['heavy']['0.1'][0]:.3f}, {r['heavy']['0.1'][1]:.3f}] | "
          f"[{r['heavy']['0.2'][0]:.3f}, {r['heavy']['0.2'][1]:.3f}] | [{x['mean_sq_lo']:.4f}, {x['mean_sq_hi']:.4f}] | "
          f"[{x['heavy']['0.2'][0]:.3f}, {x['heavy']['0.2'][1]:.3f}] | {ms} |")
print('\n### Table 3. Steering survival: certified-alive / possibly-alive counts per level from j = %d\n' % d['survival']['2/j']['phi']['jstart'])
print('| τ_j | law | counts (certified) | counts (possible) |')
print('|---|---|---|---|')
for tau, v in d['survival'].items():
    for kind in ('phi', 'phi+band0.5', 'mix', 'mink'):
        if kind in v:
            print(f"| {tau} | {kind} | {' → '.join(map(str, v[kind]['cert']))} | {' → '.join(map(str, v[kind]['poss']))} |")
