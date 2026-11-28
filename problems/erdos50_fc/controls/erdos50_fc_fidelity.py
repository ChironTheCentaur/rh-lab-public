#!/usr/bin/env python3
"""Statement fidelity for erdos50_fc against formal-conjectures (FC).

    python3 -I controls/erdos50_fc_fidelity.py FC_CHECKOUT [--self-test] [--only erdos50]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (any other commit is refused).
Compares, after whitespace normalisation, every definition `IsDistributionOfPhiRatio` depends on outside Mathlib
(`Set.partialDensity`, `Set.HasDensity`), the two FC definitions of ErdosProblems/50.lean, the namespace, the
`open` lines in force, and the statement of `erdos_50_singular` (proved here, R4b; statement only, up to `:=`). Exit 0 iff every item is equal. --self-test mutates one token in each of OUR items and
requires every mutation to be reported (set comparison of caught items against planted items, not a count).
Adapted from problems/hardy_omega_fc/controls/hardy_omega_fc_fidelity.py (same comparison code).
"""
import pathlib, re, subprocess, sys

PIN = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
HERE = pathlib.Path(__file__).resolve().parent.parent

TARGETS = {
    "erdos50": ("Erdos50FC/Statement.lean", ["FormalConjectures/ErdosProblems/50.lean",
                                             "FormalConjecturesForMathlib/Data/Set/Density.lean"], [
        ("partialDensity", "noncomputable abbrev partialDensity ", False, ("(S ∩ A) ∩ Iio b", "(S ∩ A) ∩ Iic b"), 1),
        ("HasDensity", "def HasDensity ", False, ("(𝓝 α)", "(𝓝 (α + 1))"), 1),
        ("density_namespace", "namespace Set\n", False, ("Set", "Sett"), 1),
        ("IsDistributionOfPhiRatio", "def IsDistributionOfPhiRatio ", False, ("(φ n : ℝ) < c * n", "(φ n : ℝ) ≤ c * n"), 0),
        ("IsPurelySingularOn", "def IsPurelySingularOn ", False, ("derivWithin f s x = 0", "derivWithin f s x = 1"), 0),
        ("namespace", "namespace Erdos50", False, ("Erdos50", "Erdos5O"), 0),
        ("open1", "open Filter Set MeasureTheory Topology", False, ("MeasureTheory Topology", "Topology"), 0),
        ("open2", "open scoped Nat Topology", False, ("Nat Topology", "Topology"), 0),
        ("erdos_50_singular", "theorem erdos_50_singular ", True, ("(Icc 0 1)", "(Icc 0 2)"), 0,
         "Erdos50FC/Singular.lean"),
    ]),
}


def block(text, keyword, statement_only):
    i = text.find(keyword)
    if i < 0:
        return None
    rest = text[i:]
    end = re.search(r"\n\s*\n", rest)  # a declaration ends at the first blank line
    body = rest[: end.start()] if end else rest
    if statement_only:
        body = body.split(":=")[0]  # the statement ends at the first `:=` (term or tactic proof)
    return " ".join(body.split())


def ofile_of(item, default):
    return item[5] if len(item) > 5 else default


def compare(ours_texts, fc_texts, items, default):
    """ours_texts: our file path -> text."""
    bad = set()
    for item in items:
        name, kw, stmt_only, _, k = item[:5]
        a = block(ours_texts[ofile_of(item, default)], kw, stmt_only)
        b = block(fc_texts[k], kw, stmt_only)
        ok = a is not None and b is not None and a == b
        print(f"{'EQUAL' if ok else 'DIFFERENT'}  {name}")
        if not ok:
            bad.add(name)
    return bad


def main():
    args = sys.argv[1:]
    fc = pathlib.Path(args[0])
    ours_dir = HERE
    if "--ours" in args:
        ours_dir = pathlib.Path(args[args.index("--ours") + 1])
    only = args[args.index("--only") + 1] if "--only" in args else None
    head = subprocess.run(["git", "-C", str(fc), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        print(f"FAIL: formal-conjectures checkout is at {head!r}, want {PIN}")
        return 1
    allbad, failed_selftest = set(), False
    for tname, (ofile, fcfiles, items) in TARGETS.items():
        if only and tname != only:
            continue
        print(f"== {tname}: {ofile} vs {fcfiles}")
        fc_texts = [(fc / f).read_text() for f in fcfiles]
        files = sorted({ofile_of(it, ofile) for it in items})
        missing = [f for f in files if not (ours_dir / f).exists()]
        if missing:
            print(f"DIFFERENT  {tname}: our file(s) {missing} missing")
            allbad.add(tname)
            continue
        ours_texts = {f: (ours_dir / f).read_text() for f in files}
        allbad |= compare(ours_texts, fc_texts, items, ofile)
        if "--self-test" in args:
            caught = set()
            for item in items:
                name, kw, _, (old, new), _k = item[:5]
                f = ofile_of(item, ofile)
                ours = ours_texts[f]
                i = ours.find(kw)
                j = ours.find("\n\n", i + len(kw))
                seg = ours[i:j]
                m = seg.replace(old, new, 1)
                if i < 0 or m == seg:
                    print(f"SELF-TEST BROKEN: no mutation site in {name}")
                    return 1
                print(f"-- plant {name} ({f}): {old!r} -> {new!r}")
                if name in compare({**ours_texts, f: ours[:i] + m + ours[j:]}, fc_texts, items, ofile):
                    caught.add(name)
            want = {n for n, *_ in items}
            print(f"self-test {tname}: caught {sorted(caught)} want {sorted(want)}")
            if caught != want:
                failed_selftest = True
    if failed_selftest:
        print("FAIL: self-test")
        return 1
    print("FAIL: " + ", ".join(sorted(allbad)) if allbad else "PASS: every item equal to formal-conjectures " + PIN[:8])
    return 1 if allbad else 0


if __name__ == "__main__":
    sys.exit(main())
