#!/usr/bin/env python3
"""Regenerate the README corollary table, the "Superseded" table and the audit counts from the package's own files.

    python3 -I gen_readme_table.py            # rewrite README.md in place
    python3 -I gen_readme_table.py --check    # exit 1 if README.md differs from what would be generated

Inputs (never typed numbers):
  * RestsOnGRH/*.lean          the `theorem` declarations in namespace RestsOnGRH (the corollaries)
  * audit_output.txt           the saved `bash audit.sh` output: axioms per declaration, and the PASS count
  * README.md (current table)  the source-theorem column, keyed by corollary name (the only column not derivable
                               from the two files above; it was generated at 5cb09c95 and checked then)
  * SUPERSEDED below           corollary -> RH-free LeanClassics theorem -> remaining hypothesis, for the wrappers
                               retired because main proves them without RH (G1, 2026-11-26). The pairing is
                               elaboration-checked by G1Check.lean;
                               the Siegel row (G2b) by g2b_check/.

Rows are paired on the declaration name, never by position; the key sets are asserted equal before anything is written.
"""
from __future__ import annotations

import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FILE_ORDER = ["Basic", "SectionA", "SectionB", "GRHSide"]

SUPERSEDED = [
    ("frequently_Li_add_lt_primeCounting_onGRH", "LeanClassics.PiLiIngham.primeCounting_sub_Li_add_sign_changes", ".1", "none"),
    ("frequently_Li_lt_primeCounting_onGRH", "LeanClassics.PiLiIngham.primeCounting_sub_Li_sign_changes", ".1", "none"),
    ("frequently_Li_add_sqrt_lt_primeCounting_onGRH", "LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm", ".1", "none"),
    ("frequently_primeCounting_lt_Li_sub_sqrt_onGRH", "LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm", ".2", "none"),
    ("frequently_rate_onGRH", "LeanClassics.PiLiRate.frequently_rate", "", "none"),
    ("frequently_rate_lower_onGRH", "LeanClassics.PiLiRateLower.frequently_rate_lower", "", "none"),
    ("exists_theta_gt_rate_sq_onGRH", "LeanClassics.LittlewoodELI2.exists_theta_gt_rate_sq", "", "`ELI2` (open conjecture)"),
    ("exists_theta_lt_rate_sq_onGRH", "LeanClassics.LittlewoodELI3.exists_theta_lt_rate_sq", "", "`ELI2` (open conjecture)"),
    ("theta_gt_rate_sq_sharp_onGRH", "LeanClassics.SharpLittlewood.theta_gt_rate_sq_sharp", "", "`ELI2At A` (open conjecture)"),
    # G2b (2026-11-26): proved in problems/siegel_zeros (openai/math workspace, not LeanClassics); checked by
    # g2b_check/ (statement text equal + elaboration in that workspace), since one file cannot import both
    ("exists_siegel_constant_onGRH", "RhSiegel.exists_siegel_constant", "",
     "none (problems/siegel_zeros; constant ineffective)"),
]


def declared() -> list[tuple[str, str]]:
    out = []
    for stem in FILE_ORDER:
        src = open(os.path.join(HERE, "RestsOnGRH", stem + ".lean"), encoding="utf-8").read()
        for name in re.findall(r"^theorem (\S+)", src, flags=re.M):
            out.append((stem, "RestsOnGRH." + name))
    extra = set(os.path.basename(p)[:-5] for p in glob.glob(os.path.join(HERE, "RestsOnGRH", "*.lean"))) - set(FILE_ORDER)
    assert not extra, f"unlisted source files {extra}"
    return out


def audit() -> tuple[dict[str, str], int]:
    txt = open(os.path.join(HERE, "audit_output.txt"), encoding="utf-8").read()
    flat = re.sub(r"\s+", " ", txt)
    ax = {}
    for name, lst in re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", flat):
        assert name not in ax, f"duplicate audit record {name}"
        ax[name] = lst
    m = re.findall(r"AUDIT PASS: (\d+) declarations", txt)
    assert len(m) == 1, "audit_output.txt has no single AUDIT PASS line"
    n = int(m[0])
    assert n == len(ax), (n, len(ax))
    return ax, n


def main() -> int:
    readme_p = os.path.join(HERE, "README.md")
    readme = open(readme_p, encoding="utf-8").read()
    rows = re.findall(r"^\| (\w+) \| `(RestsOnGRH\.[^`]+)` \| `([^`]+)` \| ([^|]+) \| RESTS_ON_GRH \|$", readme, flags=re.M)
    source = {c: s for _, c, s, _ in rows}
    decls = declared()
    ax, n_audit = audit()
    names = {c for _, c in decls}
    assert len(names) == len(decls), "duplicate declaration"
    retired = {"RestsOnGRH." + c for c, *_ in SUPERSEDED}
    assert not (retired & names), f"retired names still declared: {sorted(retired & names)}"
    assert set(source) - retired >= names, f"no source theorem for {sorted(names - set(source))}"
    for c in names:
        assert c in ax, f"{c} missing from audit_output.txt"
        assert set(a.strip() for a in ax[c].split(",")) <= {"propext", "Classical.choice", "Quot.sound"}, c
    audited_corollaries = {k for k in ax if k.startswith("RestsOnGRH.")}
    assert audited_corollaries == names, (sorted(audited_corollaries ^ names))
    n_cor = len(names)

    table = ["| File | Corollary | Source theorem | `#print axioms` | Label |", "|---|---|---|---|---|"]
    for stem, c in decls:
        table.append(f"| {stem} | `{c}` | `{source[c]}` | {ax[c]} | RESTS_ON_GRH |")
    sup = ["| Retired corollary | RH-free theorem on main | Remaining hypothesis |", "|---|---|---|"]
    for c, thm, proj, hyp in SUPERSEDED:
        sup.append(f"| `RestsOnGRH.{c}` | `{thm}`{(' `' + proj + '`') if proj else ''} | {hyp} |")

    new = re.sub(r"^\| File \| Corollary \|.*?\n(?=\n)", "\n".join(table) + "\n", readme, count=1, flags=re.M | re.S)
    new = re.sub(r"\((\d+) declarations; (\d+) corollaries\)", f"({n_audit} declarations; {n_cor} corollaries)", new)
    new = re.sub(r"AUDIT PASS: \d+ declarations", f"AUDIT PASS: {n_audit} declarations", new)
    marker = "## Superseded by RH-free theorems on main\n"
    if marker in new:
        new = re.sub(r"^\| Retired corollary \|.*?\n(?=\n)", "\n".join(sup) + "\n", new, count=1, flags=re.M | re.S)
    else:
        block = (marker + "\n"
                 "Retired 2026-11-26 (G1). Each statement below was a corollary here, but LeanClassics proves it without RH\n"
                 "(RH branch: the conditional source theorem; ¬RH branch: Landau's oscillation theorem), so it never needed\n"
                 "grh-lean. These rows are **not** RESTS_ON_GRH. The first six are unconditional; the last three keep only\n"
                 "Littlewood's effective-linear-independence hypothesis, which is open. Each pairing was checked by\n"
                 "elaboration: the retired statement, copied verbatim, is proved by the RH-free term with only\n"
                 "`import LeanClassics` (no grh-lean).\n\n" + "\n".join(sup) + "\n\n")
        new = new.replace("## Verify\n", block + "## Verify\n", 1)
    if "--check" in sys.argv:
        if new != readme:
            print("README.md is stale: run gen_readme_table.py"); return 1
        print(f"README.md up to date: {n_cor} corollaries, {n_audit} audited declarations, {len(SUPERSEDED)} superseded")
        return 0
    open(readme_p, "w", encoding="utf-8").write(new)
    print(f"wrote README.md: {n_cor} corollaries, {n_audit} audited declarations, {len(SUPERSEDED)} superseded")
    return 0


if __name__ == "__main__":
    sys.exit(main())
