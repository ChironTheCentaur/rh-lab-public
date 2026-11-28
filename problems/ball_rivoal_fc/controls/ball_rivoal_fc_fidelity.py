#!/usr/bin/env python3
"""Statement fidelity for ball_rivoal_fc against formal-conjectures.

    python3 -I controls/ball_rivoal_fc_fidelity.py FC_CHECKOUT [--self-test]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (the script refuses another commit).
Compares, after whitespace normalisation, the CONCLUSION of FC's `infinite_irrational_at_odd` (everything after
`infinite_irrational_at_odd :` up to `:= by`) with
  * R1: the conclusion of our `infinite_irrational_at_odd_of_sprangForms` (Endgame.lean, everything after
    `(h : ∀ m, SprangForms m) :` up to `:=`; it adds the hypothesis `h` and so has its own name), and
  * R8: our unconditional `infinite_irrational_at_odd` (Assembly.lean: same name, no binders, everything after
    `theorem infinite_irrational_at_odd :` up to `:=`),
and that each sits in FC's namespace `RiemannZetaValues`.
Exit 0 iff every item is equal. --self-test mutates one token in each of our items and requires each mutation to be
reported (set comparison of the failing items against the mutated ones).
"""
import pathlib, re, subprocess, sys

PIN = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
HERE = pathlib.Path(__file__).resolve().parent.parent
ENDGAME = HERE / "BallRivoalFC" / "Endgame.lean"
ASSEMBLY = HERE / "BallRivoalFC" / "Assembly.lean"
FCFILE = "FormalConjectures/Wikipedia/RiemannZetaValues.lean"

ITEMS = [  # (name, our file, our keyword, our split, FC keyword, FC split, mutation (old, new) inside our item)
    ("infinite_irrational_at_odd (R1, of_sprangForms)", "endgame",
     "theorem infinite_irrational_at_odd_of_sprangForms", "(h : ∀ m, SprangForms m) :",
     "theorem infinite_irrational_at_odd :", "theorem infinite_irrational_at_odd :",
     ("(2 * n + 1)", "(2 * n + 3)")),
    ("infinite_irrational_at_odd (R8, unconditional)", "assembly",
     "theorem infinite_irrational_at_odd :", "theorem infinite_irrational_at_odd :",
     "theorem infinite_irrational_at_odd :", "theorem infinite_irrational_at_odd :",
     ("Irrational x", "¬ Irrational x")),
]


def concl(text, kw, split, stop):
    i = text.find(kw)
    if i < 0:
        return None
    rest = text[i:]
    j = rest.find(stop)
    if j < 0:
        return None
    body = rest[:j]
    parts = body.split(split)
    if len(parts) != 2:
        return None
    return " ".join(parts[1].split())


def ns_ok(text, kw):
    i = text.find(kw)
    if i < 0:
        return False
    opens = [m.start() for m in re.finditer(r"^namespace RiemannZetaValues$", text, re.M)]
    ends = [m.start() for m in re.finditer(r"^end RiemannZetaValues$", text, re.M)]
    return any(o < i and any(e > i for e in ends) for o in opens)


def compare(files, fc):
    bad = set()
    for name, f, okw, osp, fkw, fsp, _ in ITEMS:
        ours = files[f]
        a = concl(ours, okw, osp, ":=")
        b = concl(fc, fkw, fsp, ":= by")
        ok = a is not None and b is not None and a == b
        print(f"{'EQUAL' if ok else 'DIFFERENT'}  {name}: ours={a!r} fc={b!r}")
        if not ok:
            bad.add(name)
    for f in sorted(files):
        kw = next(it[2] for it in ITEMS if it[1] == f)
        okns = ns_ok(files[f], kw)
        print(f"{'EQUAL' if okns else 'DIFFERENT'}  namespace RiemannZetaValues ({f})")
        if not okns:
            bad.add("namespace " + f)
    return bad


def main():
    fcdir = pathlib.Path(sys.argv[1])
    head = subprocess.run(["git", "-C", str(fcdir), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        print(f"FAIL: formal-conjectures checkout is at {head}, want {PIN}")
        return 1
    fc = (fcdir / FCFILE).read_text()
    files = {"endgame": ENDGAME.read_text(), "assembly": ASSEMBLY.read_text()}
    bad = compare(files, fc)
    if "--self-test" in sys.argv:
        caught, want = set(), set()
        plants = [(it[0], it[1], it[2], it[6]) for it in ITEMS] + \
                 [("namespace " + f, f, "namespace RiemannZetaValues\n", ("namespace RiemannZetaValues", "namespace RZV"))
                  for f in sorted(files)]
        for name, f, kw, (old, new) in plants:
            ours = files[f]
            i = ours.find(kw)
            seg_end = ours.find("\n\n", i)
            seg = ours[i:seg_end]
            m = seg.replace(old, new, 1)
            if m == seg:
                print(f"SELF-TEST BROKEN: no mutation site in {name}")
                return 1
            print(f"-- plant {name}")
            want.add(name)
            if name in compare({**files, f: ours[:i] + m + ours[seg_end:]}, fc):
                caught.add(name)
        print(f"self-test: caught {sorted(caught)} want {sorted(want)}")
        if caught != want:
            print("FAIL: self-test")
            return 1
    print("FAIL" if bad else "PASS: every item equal to formal-conjectures " + PIN[:8])
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
