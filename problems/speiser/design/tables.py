"""Print the README's certificate tables from cert.json (so no figure is retyped)."""
import json
from fractions import Fraction as F
d = json.load(open(__file__.rsplit('/', 1)[0] + '/cert.json'))
print('| exterior point `k + iτ` | certified `Re L ≤ U` |')
print('|---|---|')
for k, u in d['ext'].items():
    kk, t = k.split(',')
    print(f'| `{kk} + {t} i` | `{u}` |')
print()
print('| zero-free window: `|γ|` in | point `3 + iτ` | radius `d` |')
print('|---|---|---|')
for lo, hi, t, dd in d['cover']:
    print(f'| [{lo}, {hi}] | τ = {t} | {dd} |')
print()
print('| region | bound on the zero sum `Σ 2λU` (absolute) | checked constant `c` (absolute) | sampled extremum of the G side (absolute, design only) |')
print('|---|---|---|---|')
for r in d['regions']:
    side = '−Re L ≤ Σ < c ≤ −(Aval + ε) ≤ −Re G' if r['kind'] == 're' else 'Im L ≤ Σ < c ≤ Bval − ε ≤ Im G'
    print(f"| `{r['T1']} ≤ t ≤ {r['T2']}`: {side} | {float(F(r['wb'])):.6f} | {r['c']} | {float(r['sampled_min']):.6f} |")
