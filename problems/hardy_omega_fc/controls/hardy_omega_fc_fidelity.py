#!/usr/bin/env python3
"""Statement fidelity for hardy_omega_fc against formal-conjectures (FC).

    python3 -I controls/hardy_omega_fc_fidelity.py FC_CHECKOUT [--self-test] [--only divisor|circle|circle_c1]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (any other commit is refused).
For each target file pair (ours, FC) compares, after whitespace normalisation, every definition the statement
depends on, the statement itself (up to `:= by`), the namespace and the `open` lines in force, and (circle) the
`ℝ²` notation, which is FC's own (FormalConjecturesForMathlib/Geometry/2d.lean), not Mathlib's.
Exit 0 iff every item is equal. --self-test mutates one token in each of OUR items and requires every mutation to
be reported (set comparison of caught items against planted items, not a count).
Package path, relative to this script: ../HardyOmegaFC/{Divisor,Circle}.lean. Use --ours DIR to point elsewhere.
"""
import pathlib, re, subprocess, sys

PIN = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
HERE = pathlib.Path(__file__).resolve().parent.parent

# target -> (our file, FC file(s), items); item = (name, keyword, statement_only, mutation (old, new), fc_file_index
# [, our file overriding the target's])
TARGETS = {
    "divisor": ("HardyOmegaFC/Divisor.lean", ["FormalConjectures/Wikipedia/DirichletDivisorProblem.lean"], [
        ("divisorSummatory", "noncomputable def divisorSummatory ", False, ("Finset.Icc 1", "Finset.Icc 0"), 0),
        ("divisorError", "noncomputable def divisorError ", False, ("2 * eulerMascheroniConstant - 1", "2 * eulerMascheroniConstant + 1"), 0),
        ("d_namespace", "namespace DirichletDivisorProblem", False, ("DirichletDivisorProblem", "DirichletDivisorProblm"), 0),
        ("d_open", "open Filter Asymptotics Real", False, ("Asymptotics Real", "Asymptotics"), 0),
        # D4: the theorem lives in DivisorHardy.lean (it imports the proof, which imports Divisor.lean's definitions);
        # that file's namespace and open line are checked too, since they are what the statement elaborates under.
        ("divisor_error_hardy", "theorem divisor_error_hardy ", True, ("(1 : ℝ) / 4", "(1 : ℝ) / 3"), 0, "HardyOmegaFC/DivisorHardy.lean"),
        ("h_namespace", "namespace DirichletDivisorProblem", False, ("DirichletDivisorProblem", "DirichletDivisorProblm"), 0, "HardyOmegaFC/DivisorHardy.lean"),
        ("h_open", "open Filter Asymptotics Real", False, ("Asymptotics Real", "Asymptotics"), 0, "HardyOmegaFC/DivisorHardy.lean"),
        # D0: Dirichlet's O(√x), in DivisorDirichlet.lean (imports LeanClassics.DivisorProblem)
        ("divisor_error_dirichlet", "theorem divisor_error_dirichlet ", True, ("Real.sqrt x", "Real.log x"), 0, "HardyOmegaFC/DivisorDirichlet.lean"),
        ("dd_namespace", "namespace DirichletDivisorProblem", False, ("DirichletDivisorProblem", "DirichletDivisorProblm"), 0, "HardyOmegaFC/DivisorDirichlet.lean"),
        ("dd_open", "open Filter Asymptotics Real", False, ("Asymptotics Real", "Asymptotics"), 0, "HardyOmegaFC/DivisorDirichlet.lean"),
    ]),
    "circle": ("HardyOmegaFC/Circle.lean", ["FormalConjectures/Wikipedia/GaussCircleProblem.lean",
                                            "FormalConjecturesForMathlib/Geometry/2d.lean"], [
        ("N", "noncomputable abbrev N ", False, ("closedBall", "ball"), 0),
        ("E", "noncomputable abbrev E ", False, ("π * r ^ 2", "π * r ^ 3"), 0),
        ("c_namespace", "namespace GaussCircleProblem", False, ("GaussCircleProblem", "GaussCircleProblm"), 0),
        ("c_open1", "open Filter\n", False, ("Filter", "Finset"), 0),
        ("c_open2", "open scoped EuclideanGeometry Real Topology", False, ("Real Topology", "Topology"), 0),
        ("R2_notation", 'scoped[EuclideanGeometry] notation "ℝ²"', False, ("Fin 2", "Fin 3"), 1),
        # C6: the theorem lives in CircleHardy.lean (it imports the proof, which imports Circle.lean's definitions);
        # that file's namespace and open lines are checked too, since they are what the statement elaborates under.
        ("error_not_isLittleO", "theorem error_not_isLittleO ", True, ("√√r.log", "√r.log"), 0,
         "HardyOmegaFC/CircleHardy.lean"),
        ("ch_namespace", "namespace GaussCircleProblem", False, ("GaussCircleProblem", "GaussCircleProblm"), 0,
         "HardyOmegaFC/CircleHardy.lean"),
        ("ch_open1", "open Filter\n", False, ("Filter", "Finset"), 0, "HardyOmegaFC/CircleHardy.lean"),
        ("ch_open2", "open scoped EuclideanGeometry Real Topology", False, ("Real Topology", "Topology"), 0,
         "HardyOmegaFC/CircleHardy.lean"),
    ]),
    # C1 (rung 1 of track C): FC's definitions, plus the conclusion of
    # `HardyC1.error_not_isLittleO_of_smoothedVoronoi` (CircleReduction.lean) compared with FC's statement text.
    # The full `circle` target (the theorem `error_not_isLittleO` itself) applies from rung C6 on.
    "circle_c1": ("HardyOmegaFC/Circle.lean", ["FormalConjectures/Wikipedia/GaussCircleProblem.lean",
                                               "FormalConjecturesForMathlib/Geometry/2d.lean"], [
        ("N", "noncomputable abbrev N ", False, ("closedBall", "ball"), 0),
        ("E", "noncomputable abbrev E ", False, ("π * r ^ 2", "π * r ^ 3"), 0),
        ("c_namespace", "namespace GaussCircleProblem", False, ("GaussCircleProblem", "GaussCircleProblm"), 0),
        ("c_open1", "open Filter\n", False, ("Filter", "Finset"), 0),
        ("c_open2", "open scoped EuclideanGeometry Real Topology", False, ("Real Topology", "Topology"), 0),
        ("R2_notation", 'scoped[EuclideanGeometry] notation "ℝ²"', False, ("Fin 2", "Fin 3"), 1),
        ("c1_conclusion", "¬E =o[atTop] (fun r => √r * √√r.log) := by", True, ("√√r.log", "√r.log"), 0,
         "HardyOmegaFC/CircleReduction.lean"),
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
        body = body.split(":= by")[0]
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
