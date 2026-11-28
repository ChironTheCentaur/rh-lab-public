#!/usr/bin/env python3
"""Statement fidelity for PowerfulFC against formal-conjectures.

    python3 -I controls/powerful_fc_fidelity.py FC_CHECKOUT [--self-test]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (the script refuses another commit).
Compares, after whitespace normalisation,
  * `Nat.Full` and `Nat.Powerful` (PowerfulFC/Defs.lean vs FormalConjecturesForMathlib/Data/Nat/Full.lean),
  * `Q`, `A`, `B` and the statement of `asymptotic_erdos_szekeres` (PowerfulFC/Main.lean vs
    FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean; no rename is needed),
  * the statement of `asymptotic_bateman_grosswald` (PowerfulFC/BatemanGrosswald.lean vs the same FC file),
  * the statement of `error_term_improvement` (FC) against `error_term_improvement_of_RH (hRH : RiemannHypothesis)`
    (PowerfulFC/ErrorTerm.lean): everything after the theorem's name-and-hypothesis header must be equal,
  * that the statement files open the same namespaces (`open Filter Asymptotics Real`).
Exit 0 iff every item is equal. --self-test mutates one token in each of our items and requires each mutation to be
reported (set comparison of the failing items against the mutated ones).
"""
import pathlib, re, subprocess, sys

PIN = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
HERE = pathlib.Path(__file__).resolve().parent.parent
MAIN = ("PowerfulFC/Main.lean", "FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean")
BG = ("PowerfulFC/BatemanGrosswald.lean", "FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean")
ETI = ("PowerfulFC/ErrorTerm.lean", "FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean")
# For ETI the keyword is a pair (ours, FC): the headers differ by the name and the RH hypothesis only, and the
# compared text is what follows each header.
ETI_KW = ("theorem error_term_improvement_of_RH (hRH : RiemannHypothesis) :", "theorem error_term_improvement :")
DEFS = ("PowerfulFC/Defs.lean", "FormalConjecturesForMathlib/Data/Nat/Full.lean")

ITEMS = [  # (name, files, keyword, statement_only, mutation (old, new) inside our item)
    ("Full", DEFS, "def Full (k : ℕ)", False, ("p^k", "p^(k+1)")),
    ("Powerful", DEFS, "abbrev Powerful", False, ("(2)", "(3)")),
    ("Q", MAIN, "noncomputable abbrev Q", False, ("0 < n", "1 < n")),
    ("A", MAIN, "noncomputable abbrev A", False, ("(3 / 2)", "(5 / 2)")),
    ("B", MAIN, "noncomputable abbrev B", False, ("(2 / 3)", "(1 / 3)")),
    ("erdos_szekeres", MAIN, "theorem asymptotic_erdos_szekeres", True, ("(1 : ℝ) / 3", "(1 : ℝ) / 4")),
    ("open_namespaces", MAIN, "open Filter Asymptotics Real", False, ("Real", "NNReal")),
    ("bateman_grosswald", BG, "theorem asymptotic_bateman_grosswald", True, ("(1 : ℝ) / 6", "(1 : ℝ) / 7")),
    ("bg_open_namespaces", BG, "open Filter Asymptotics Real", False, ("Real", "NNReal")),
    ("error_term_improvement", ETI, ETI_KW, True, ("(1 : ℝ) / 6 - δ", "(1 : ℝ) / 6 + δ")),
    ("eti_open_namespaces", ETI, "open Filter Asymptotics Real", False, ("Real", "NNReal")),
]


def find_line(text, keyword):
    """Index of `keyword` at the start of a line (so a mention inside a docstring is never matched), or -1."""
    m = re.search(r"(?m)^" + re.escape(keyword), text)
    return m.start() if m else -1


def block(text, keyword, statement_only):
    if isinstance(keyword, tuple):
        raise TypeError("pass one side of a keyword pair")
    i = find_line(text, keyword)
    if i < 0:
        return None
    rest = text[i:]
    if keyword.startswith("open "):
        return rest.split("\n", 1)[0].strip()
    end = re.search(r"\n\s*\n", rest)  # a declaration ends at the first blank line
    body = rest[: end.start()] if end else rest
    if statement_only:
        body = body.split(":= by")[0]
    return " ".join(body.split())


def compare(texts, fc):
    """texts: our file path -> text; fc: FC file path -> text."""
    bad = set()
    for name, (ours_f, fc_f), kw, stmt_only, _ in ITEMS:
        kw_o, kw_f = kw if isinstance(kw, tuple) else (kw, kw)
        a = block(texts[ours_f], kw_o, stmt_only)
        b = block(fc[fc_f], kw_f, stmt_only)
        if isinstance(kw, tuple):  # compare what follows each header
            a = a[len(" ".join(kw_o.split())):] if a is not None else None
            b = b[len(" ".join(kw_f.split())):] if b is not None else None
        ok = a is not None and b is not None and a == b
        print(f"{'EQUAL' if ok else 'DIFFERENT'}  {name}")
        if not ok:
            bad.add(name)
    return bad


def main():
    fcdir = pathlib.Path(sys.argv[1])
    head = subprocess.run(["git", "-C", str(fcdir), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        print(f"FAIL: formal-conjectures checkout is at {head}, want {PIN}")
        return 1
    fc = {f: (fcdir / f).read_text() for f in (MAIN[1], DEFS[1], BG[1], ETI[1])}
    ours = {f: (HERE / f).read_text() for f in (MAIN[0], DEFS[0], BG[0], ETI[0])}
    bad = compare(ours, fc)
    if "--self-test" in sys.argv:
        caught = set()
        for name, (ours_f, _), kw, _, (old, new) in ITEMS:
            text = ours[ours_f]
            i = find_line(text, kw[0] if isinstance(kw, tuple) else kw)
            seg_end = text.find("\n\n", i)
            seg = text[i:seg_end]
            m = seg.replace(old, new, 1)
            if i < 0 or m == seg:
                print(f"SELF-TEST BROKEN: no mutation site in {name}")
                return 1
            planted = dict(ours)
            planted[ours_f] = text[:i] + m + text[seg_end:]
            print(f"-- plant {name}")
            if name in compare(planted, fc):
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
