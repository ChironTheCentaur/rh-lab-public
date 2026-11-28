#!/usr/bin/env python3
"""Statement fidelity for ZetaMomentsFC/Main.lean against formal-conjectures.

    python3 -I controls/zeta_moments_fc_fidelity.py FC_CHECKOUT [--self-test]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (the script refuses another commit).
Compares, after whitespace normalisation,
  * the `moment` definition (ours must equal theirs, statement and body),
  * the statement of `moment_isEquiv₁` (up to `:= by`),
  * the namespace and the `open` lines in force (both files must open the same names, so that `I`, `π`, `~[atTop]`
    elaborate the same way).
Exit 0 iff every item is equal. --self-test mutates one token in each of our items and requires each mutation to be
reported (set comparison of the failing items against the mutated ones).
"""
import pathlib, re, subprocess, sys

PIN = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
HERE = pathlib.Path(__file__).resolve().parent.parent
OURS = HERE / "ZetaMomentsFC" / "Main.lean"
FC = "FormalConjectures/Paper/RiemannZetaMoments.lean"

# (name, keyword, statement_only, mutation (old, new) applied once inside our declaration)
ITEMS = [
    ("moment", "noncomputable def moment ", False, ("2 * k", "2 + k")),
    ("moment_isEquiv1", "theorem moment_isEquiv₁ ", True, ("moment 1", "moment 2")),
    ("namespace", "namespace RiemannZetaMoments", False, ("RiemannZetaMoments", "RiemannZetaMoment")),
    ("open", "open Complex Filter Real", False, ("open scoped Asymptotics Nat", "open scoped Asymptotics")),
]


def block(text, keyword, statement_only):
    i = text.find(keyword)
    if i < 0:
        return None
    rest = text[i:]
    end = re.search(r"\n\s*\n", rest)  # a declaration ends at the first blank line
    body = rest[: end.start()] if end else rest
    if statement_only:
        body = body.split(":= by")[0]
    return " ".join(body.split())


def compare(ours_text, fc_text):
    bad = set()
    for name, kw, stmt_only, _ in ITEMS:
        a = block(ours_text, kw, stmt_only)
        b = block(fc_text, kw, stmt_only)
        ok = a is not None and b is not None and a == b
        print(f"{'EQUAL' if ok else 'DIFFERENT'}  {name}")
        if not ok:
            bad.add(name)
    return bad


def main():
    fc = pathlib.Path(sys.argv[1])
    head = subprocess.run(["git", "-C", str(fc), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        print(f"FAIL: formal-conjectures checkout is at {head}, want {PIN}")
        return 1
    fc_text = (fc / FC).read_text()
    ours = OURS.read_text()
    bad = compare(ours, fc_text)
    if "--self-test" in sys.argv:
        caught = set()
        for name, kw, _, (old, new) in ITEMS:
            i = ours.find(kw)
            j = ours.find("\n\n", i)
            seg = ours[i:j]
            m = seg.replace(old, new, 1)
            if m == seg:
                print(f"SELF-TEST BROKEN: no mutation site in {name}")
                return 1
            print(f"-- plant {name}: {old!r} -> {new!r}")
            if name in compare(ours[:i] + m + ours[j:], fc_text):
                caught.add(name)
        want = {n for n, *_ in ITEMS}
        print(f"self-test: caught {sorted(caught)} want {sorted(want)}")
        if caught != want:
            print("FAIL: self-test")
            return 1
    print("FAIL" if bad else "PASS: every item equal to formal-conjectures " + PIN[:8])
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
