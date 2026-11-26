#!/usr/bin/env python3
"""Check that GraphClassics/AtlasHookLength.lean copies atlas-lean's definitions verbatim and proves the wanted
statement word for word.

Usage: python3 -I atlas_hook_defs.py <atlas-lean checkout> [<AtlasHookLength.lean>] [--selftest]

Each definition block (from its `structure`/`def`/`noncomputable def` line up to the next blank line) is cut from the
atlas source files and from ours and compared whitespace-normalised. The theorem_wanted statement (signature through
`μ.card.factorial`) must equal ours with `theorem_wanted` -> `theorem`. Exit 0 only if all match.
`--selftest` corrupts the copy in three places (a definition body, a structure field, the statement) and must see
three failures.
"""
import pathlib
import re
import sys

SRC = {
    "MathlibExt/Combinatorics/SymmetricFunctionsYoungTableaux.lean":
        [("structure", "SkewShape"), ("structure", "SkewSemistandardYoungTableau"),
         ("structure", "SkewStandardYoungTableau")],
    "MathlibExt/Combinatorics/YoungTableaux/HookLength.lean":
        [("def", "straightShape"), ("def", "hookLength"), ("noncomputable def", "sytCount")],
}
WANTED = "WantedExt/Combinatorics/YoungTableaux/HookLengthWanted.lean"


def block(text, kw, name):
    lines = text.splitlines()
    for i, ln in enumerate(lines):
        if re.match(rf"{kw} {name}\b", ln):
            out = []
            for ln2 in lines[i:]:
                if not ln2.strip():
                    break
                out.append(ln2)
            return " ".join(" ".join(out).split())
    return None


def statement(text, kw):
    # signature only: up to ` :=` (ours) or the next blank line (theorem_wanted has no body)
    m = re.search(rf"{kw} sytCount_mul_prod_hookLength(.*?)(?: :=|\n\s*\n)", text, re.S)
    return " ".join(m.group(1).split()) if m else None


def check(root, ours):
    root = pathlib.Path(root)
    ok = True
    for f, items in SRC.items():
        t = (root / f).read_text()
        for kw, n in items:
            a, b = block(t, kw, n), block(ours, kw, n)
            same = a is not None and a == b
            print(f"{'MATCH' if same else 'DIFF '} {kw} {n}")
            ok &= same
    a = statement((root / WANTED).read_text(), "theorem_wanted")
    b = statement(ours, "theorem")
    same = a is not None and a == b
    print(f"{'MATCH' if same else 'DIFF '} statement sytCount_mul_prod_hookLength")
    return ok and same


def main():
    args = [a for a in sys.argv[1:] if a != "--selftest"]
    ours_p = pathlib.Path(args[1]) if len(args) > 1 else \
        pathlib.Path(__file__).resolve().parent.parent / "lean/GraphClassics/AtlasHookLength.lean"
    ours = ours_p.read_text()
    if "--selftest" in sys.argv:
        bad = [ours.replace("μ.rowLen c.1 - c.2 + (μ.colLen c.2 - c.1) - 1", "μ.rowLen c.1 - c.2 + (μ.colLen c.2 - c.1)", 1),
               ours.replace("    entry i1 j < entry i2 j", "    entry i1 j ≤ entry i2 j", 1),
               ours.replace("= μ.card.factorial := by\n  rw [sytCount_eq_numSYT]", "= μ.card.factorial + 0 := by\n  rw [sytCount_eq_numSYT]", 1)]
        assert all(b != ours for b in bad), "a selftest mutation did not apply"
        res = [check(args[0], b) for b in bad]
        print("SELFTEST", "PASS" if not any(res) else "FAIL", res)
        sys.exit(0 if not any(res) else 1)
    r = check(args[0], ours)
    print("VERDICT", "PASS" if r else "FAIL")
    sys.exit(0 if r else 1)


if __name__ == "__main__":
    main()
