#!/usr/bin/env python3
"""Regenerate the corollary table in README.md from RestsOnGRHPkgs/Packages.lean and audit_output.txt.

    python3 -I gen_readme_table.py            # rewrite README.md in place
    python3 -I gen_readme_table.py --check    # exit 1 if README.md is stale

Source column: the term each theorem is proved by (`SOURCE riemannHypothesis ...`), read from the Lean file.
Axioms column: the saved `bash audit.sh` output. Rows are keyed on the declaration name; key sets are asserted equal.
"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "RestsOnGRHPkgs", "Packages.lean"), encoding="utf-8").read()
decls = re.findall(r"^theorem (\S+)", src, flags=re.M)
source = {}
for n in decls:
    m = re.search(r"^theorem " + re.escape(n) + r"\b.*?:=\n\s+(\S+) riemannHypothesis", src, flags=re.M | re.S)
    assert m, f"no `SOURCE riemannHypothesis` term for {n}"
    source["RestsOnGRH." + n] = m.group(1)
txt = open(os.path.join(HERE, "audit_output.txt"), encoding="utf-8").read()
flat = re.sub(r"\s+", " ", txt)
ax = dict(re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", flat))
pas = re.findall(r"AUDIT PASS: (\d+) declarations", txt)
assert len(pas) == 1, "audit_output.txt has no single AUDIT PASS line"
assert int(pas[0]) == len(ax)
names = set(source)
assert {k for k in ax if k.startswith("RestsOnGRH.")} == names, "audit names != declared names"
for c in names:
    assert {a.strip() for a in ax[c].split(",")} <= {"propext", "Classical.choice", "Quot.sound"}, c
rows = ["| Corollary | Source theorem | `#print axioms` | Label |", "|---|---|---|---|"]
for n in decls:
    c = "RestsOnGRH." + n
    rows.append(f"| `{c}` | `{source[c]}` | {ax[c]} | RESTS_ON_GRH |")
table = "\n".join(rows) + "\n"
readme_p = os.path.join(HERE, "README.md")
readme = open(readme_p, encoding="utf-8").read()
new = re.sub(r"<!-- TABLE -->\n.*?<!-- /TABLE -->", "<!-- TABLE -->\n" + table + "<!-- /TABLE -->", readme, count=1, flags=re.S)
new = re.sub(r"\(\d+ declarations; \d+ corollaries\)", f"({len(ax)} declarations; {len(names)} corollaries)", new)
if "--check" in sys.argv:
    if new != readme:
        print("README.md is stale: run gen_readme_table.py"); sys.exit(1)
    print(f"README.md up to date: {len(names)} corollaries, {len(ax)} audited declarations"); sys.exit(0)
open(readme_p, "w", encoding="utf-8").write(new)
print(f"wrote README.md: {len(names)} corollaries, {len(ax)} audited declarations")
