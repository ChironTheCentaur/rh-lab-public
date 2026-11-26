#!/usr/bin/env python3
"""Check that GraphClassics/FCRamsey.lean copies formal-conjectures' Ramsey definitions verbatim.

Usage: python3 -I fc_ramsey_defs.py <formal-conjectures checkout> [<FCRamsey.lean>]

For each name in NAMES, cut the definition block (from the `noncomputable def <name>` line up to the next blank
line) out of both files and compare the token sequences (whitespace-normalised). Also check the four theorem
statements in RamseyNumbers.lean are `R(k, l) = r` with `R(` the local notation for `SimpleGraph.classicalRamsey`, and
that FCRamsey.lean proves `classicalRamsey k l = r` for the same (name, k, l, r) set.
Exit 0 only when every block matches and the statement sets are equal.
Self-test: `--selftest` corrupts one token of a copy and must exit 1.
"""
import pathlib
import re
import sys

NAMES = ["graphRamsey", "classicalRamsey"]
FC_DEFS = "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean"
FC_STMTS = "FormalConjectures/Wikipedia/RamseyNumbers.lean"
WANT = {"ramsey_number_three_three", "ramsey_number_three_four", "ramsey_number_three_five",
        "ramsey_number_four_four"}


def block(text, name):
    lines = text.splitlines()
    for i, ln in enumerate(lines):
        if re.match(rf"\s*noncomputable def {name}\b", ln):
            out = []
            for ln2 in lines[i:]:
                if not ln2.strip():
                    break
                out.append(ln2)
            return " ".join(" ".join(out).split())
    return None


def fc_statements(text):
    pat = re.compile(r"theorem (ramsey_number_\w+) : R\((\d+), (\d+)\) = (\d+) :=")
    notation_ok = 'local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l' in text
    return notation_ok, {m.group(1): (int(m.group(2)), int(m.group(3)), int(m.group(4)))
                         for m in pat.finditer(text)}


def ours_statements(text):
    pat = re.compile(r"theorem (ramsey_number_\w+) : classicalRamsey (\d+) (\d+) = (\d+) :=")
    return {m.group(1): (int(m.group(2)), int(m.group(3)), int(m.group(4))) for m in pat.finditer(text)}


def check(fc_root, ours_text):
    fc_root = pathlib.Path(fc_root)
    defs = (fc_root / FC_DEFS).read_text()
    ok = True
    for n in NAMES:
        a, b = block(defs, n), block(ours_text, n)
        same = a is not None and a == b
        print(f"{'MATCH' if same else 'DIFF '} def {n}")
        ok &= same
    notation_ok, fc = fc_statements((fc_root / FC_STMTS).read_text())
    print(f"{'OK   ' if notation_ok else 'FAIL '} R( notation = SimpleGraph.classicalRamsey")
    ok &= notation_ok
    fc_w = {k: v for k, v in fc.items() if k in WANT}
    ours = ours_statements(ours_text)
    print(f"fc statements wanted: {sorted(fc_w.items())}")
    print(f"ours proved:          {sorted(ours.items())}")
    eq = set(fc_w.items()) == set(ours.items()) and set(fc_w) == WANT
    print(f"{'OK   ' if eq else 'FAIL '} statement sets equal")
    return ok and eq


def main():
    args = [a for a in sys.argv[1:] if a != "--selftest"]
    fc_root = args[0]
    ours_path = pathlib.Path(args[1]) if len(args) > 1 else \
        pathlib.Path(__file__).resolve().parent.parent / "lean/GraphClassics/FCRamsey.lean"
    ours = ours_path.read_text()
    if "--selftest" in sys.argv:
        bad = [ours.replace("Cᶜ }", "C }", 1), ours.replace("classicalRamsey 3 5 = 14", "classicalRamsey 3 5 = 13", 1)]
        res = [check(fc_root, b) for b in bad]
        print("SELFTEST", "PASS" if not any(res) else "FAIL", res)
        sys.exit(0 if not any(res) else 1)
    r = check(fc_root, ours)
    print("VERDICT", "PASS" if r else "FAIL")
    sys.exit(0 if r else 1)


if __name__ == "__main__":
    main()
