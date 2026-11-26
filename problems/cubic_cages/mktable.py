"""Prints the certificate table of RESULT.md from runs/*/cert.json and search.out (machine-written; no typed numbers)."""
import json, glob, os
HERE = os.path.dirname(os.path.abspath(__file__))
print("| level | claim | search | CNF clauses | CNF sha256 | LRAT (lrat_check.py) | DRAT (drat-trim) | models |")
print("|---|---|---|---|---|---|---|---|")
for d in sorted(glob.glob(f"{HERE}/runs/*/")):
    c = json.load(open(d + "cert.json")); s = json.loads(open(d + "search.out").read().strip().splitlines()[-1])
    lvl = os.path.basename(d.rstrip("/"))
    claim = (f"no cubic graph on {c['n']} vertices has girth >= {c['g']}" if lvl.startswith("none")
             else f"every cubic graph on {c['n']} vertices of girth >= {c['g']} is the cage")
    nm = c["validate"].split("clauses=")[1].split()[0]
    ch = c["checks"]
    print(f"| {lvl} | {claim} | {s['mode']} {s['verdict']}, {s['iterations']} solves, {s['blocked_cycles']} blocked cycles |"
          f" {nm} | `{c['cnf_sha256'][:16]}…` | {'s VERIFIED' if ch['lrat_check'] else 'NO'} | {'s VERIFIED' if ch['drat_trim'] else 'NO'} |"
          f" {s['models'] if ch['models'] is True else '-'} |")
