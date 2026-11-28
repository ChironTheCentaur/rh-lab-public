#!/usr/bin/env python3
"""Statement fidelity for refactorable_fc against formal-conjectures.

    python3 -I controls/refactorable_fc_fidelity.py FC_CHECKOUT [--self-test]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (the script refuses another commit).
Compares, after whitespace normalisation and with docstrings excluded,
  * the definitions `Nat.IsRefactorable`, `Set.partialDensity`, `Set.HasDensity` (ours must equal theirs),
  * the statements of `refactorable_hasDensity_zero` and `zelinsky_refactorable_progression_conjecture`
    (ours must equal theirs, token for token; ours sit in namespace RefactorableFC, theirs in RefactorableNumber),
  * that our definitions sit in the same namespaces (`namespace Nat`, `namespace Set`) as theirs,
  * the CONCLUSION of `no_three_consecutive_refactorable` (everything after `(n : ℕ) :` up to `:= by`) against our
    `no_three_consecutive_refactorable_of_ljunggren`, which adds the hypothesis `hL : Ljunggren` and so has its own name,
  * the full statement of `no_three_consecutive_refactorable` against ours (NoThreeFC.lean, unconditional).
Exit 0 iff every item is equal. --self-test mutates one token in each of our items and requires each mutation to be
reported (set comparison of the failing items against the mutated ones).
"""
import pathlib, re, subprocess, sys

PIN = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
HERE = pathlib.Path(__file__).resolve().parent.parent
OURS = {
    "defs": HERE / "RefactorableFC" / "Defs.lean",
    "zel": HERE / "RefactorableFC" / "Zelinsky.lean",
    "dens": HERE / "RefactorableFC" / "Density.lean",
    "three": HERE / "RefactorableFC" / "NoThree.lean",
    "threefc": HERE / "RefactorableFC" / "NoThreeFC.lean",
}
FC = {
    "defs_ref": "FormalConjecturesForMathlib/NumberTheory/Refactorable.lean",
    "defs_dens": "FormalConjecturesForMathlib/Data/Set/Density.lean",
    "wiki": "FormalConjectures/Wikipedia/RefactorableNumber.lean",
}

ITEMS = [  # (name, our file, FC file, keyword, statement_only, mutation (old, new) inside our item)
    ("IsRefactorable", "defs", "defs_ref", "def IsRefactorable (n : ℕ) : Prop", False, ("1 ≤ n", "2 ≤ n")),
    ("partialDensity", "defs", "defs_dens", "noncomputable abbrev partialDensity", False, ("(S ∩ A)", "(S ∪ A)")),
    ("HasDensity", "defs", "defs_dens", "def HasDensity", False, ("(𝓝 α)", "(𝓝 0)")),
    ("ns_Nat", "defs", "defs_ref", "namespace Nat", False, ("namespace Nat", "namespace NatX")),
    ("ns_Set", "defs", "defs_dens", "namespace Set", False, ("namespace Set", "namespace SetX")),
    ("refactorable_hasDensity_zero", "dens", "wiki", "theorem refactorable_hasDensity_zero", True,
     ("HasDensity 0", "HasDensity 1")),
    ("zelinsky_refactorable_progression_conjecture", "zel", "wiki",
     "theorem zelinsky_refactorable_progression_conjecture", True, ("n₀ < n", "n < n₀")),
    # keyword pair (ours, FC) and mode "concl": compare only what follows `(n : ℕ) :`
    ("no_three_conclusion", "three", "wiki",
     ("theorem no_three_consecutive_refactorable_of_ljunggren", "theorem no_three_consecutive_refactorable ("),
     "concl", ("(n + 2).IsRefactorable", "(n + 3).IsRefactorable")),
    # the unconditional theorem (Ljunggren discharged in RefactorableFC/Ljunggren/): full statement, same name
    ("no_three_consecutive_refactorable", "threefc", "wiki", "theorem no_three_consecutive_refactorable (", True,
     ("(n + 2).IsRefactorable", "(n + 3).IsRefactorable")),
]


def block(text, keyword, statement_only):
    concl = statement_only == "concl"
    i = text.find(keyword)
    if i < 0:
        return None
    rest = text[i:]
    if keyword.startswith("namespace "):
        return rest.split("\n", 1)[0].strip()
    end = re.search(r"\n\s*\n", rest)  # a declaration ends at the first blank line
    body = rest[: end.start()] if end else rest
    if statement_only:
        body = body.split(":= by")[0]
    if concl:
        parts = body.split("(n : ℕ) :")
        if len(parts) != 2:
            return None
        body = parts[1]
    return " ".join(body.split())


def compare(ours, fc):
    bad = set()
    for name, of, ff, kw, stmt_only, _ in ITEMS:
        kw_o, kw_f = kw if isinstance(kw, tuple) else (kw, kw)
        a = block(ours[of], kw_o, stmt_only)
        b = block(fc[ff], kw_f, stmt_only)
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
    fc = {k: (fcdir / v).read_text() for k, v in FC.items()}
    ours = {k: v.read_text() for k, v in OURS.items()}
    bad = compare(ours, fc)
    if "--self-test" in sys.argv:
        caught = set()
        for name, of, ff, kw, _, (old, new) in ITEMS:
            text = ours[of]
            i = text.find(kw[0] if isinstance(kw, tuple) else kw)
            seg_end = text.find("\n\n", i)
            seg = text[i:seg_end]
            m = seg.replace(old, new, 1)
            if m == seg:
                print(f"SELF-TEST BROKEN: no mutation site in {name}")
                return 1
            planted = dict(ours)
            planted[of] = text[:i] + m + text[seg_end:]
            print(f"-- plant {name}")
            if name in compare(planted, fc):
                caught.add(name)
        want = {it[0] for it in ITEMS}
        print(f"self-test: caught {sorted(caught)} want {sorted(want)}")
        if caught != want:
            print("FAIL: self-test")
            return 1
    print("FAIL" if bad else "PASS: every item equal to formal-conjectures " + PIN[:8])
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
