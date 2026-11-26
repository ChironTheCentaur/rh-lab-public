#!/usr/bin/env python3
"""Statement fidelity for LittlewoodFC/Main.lean against formal-conjectures.

    python3 -I controls/littlewood_fc_fidelity.py FC_CHECKOUT [--self-test]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (the script refuses another commit).
Compares, after whitespace normalisation, the text of
  * `logIntegralTwo` and `logIntegral` definitions (ours must equal theirs),
  * the statement of `littlewood_pi_minus_li_infinite_sign_changes` (ours must equal theirs after replacing
    `Real.logIntegral` by `logIntegral`, the only rename),
  * the two copied integrand lemmas (statements and proofs).
Exit 0 iff every item is equal. --self-test mutates one token in each of our items and requires each mutation to be
reported (set comparison of the failing items against the mutated ones).
"""
import pathlib, re, subprocess, sys

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
HERE = pathlib.Path(__file__).resolve().parent.parent
OURS = HERE / "LittlewoodFC" / "Main.lean"
FC_LI = "FormalConjecturesForMathlib/Analysis/SpecialFunctions/LogIntegral.lean"
FC_SK = "FormalConjectures/Wikipedia/SkewesNumber.lean"

ITEMS = [  # (name, keyword, source file key, rename map applied to the FC text)
    ("logIntegralTwo", "noncomputable def logIntegralTwo", FC_LI, {}),
    ("logIntegral", "noncomputable def logIntegral ", FC_LI, {}),
    ("integrand_pos", "theorem logIntegralTwo_integrand_pos", FC_LI, {}),
    ("integrand_le_two", "theorem logIntegralTwo_integrand_le_two", FC_LI, {}),
    ("littlewood", "theorem littlewood_pi_minus_li_infinite_sign_changes", FC_SK, {"Real.logIntegral": "logIntegral"}),
]


def block(text, keyword, statement_only):
    i = text.find(keyword)
    if i < 0:
        return None
    rest = text[i:]
    # a declaration ends at the first blank line (both files separate declarations by blank lines)
    end = re.search(r"\n\s*\n", rest)
    body = rest[: end.start()] if end else rest
    if statement_only:
        body = body.split(":= by")[0]
    return " ".join(body.split())


def compare(ours_text, fc_texts):
    bad = set()
    for name, kw, src, ren in ITEMS:
        stmt_only = name == "littlewood"
        a = block(ours_text, kw, stmt_only)
        b = block(fc_texts[src], kw, stmt_only)
        if b is not None:
            for k, v in ren.items():
                b = b.replace(k, v)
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
    fc_texts = {FC_LI: (fc / FC_LI).read_text(), FC_SK: (fc / FC_SK).read_text()}
    ours = OURS.read_text()
    bad = compare(ours, fc_texts)
    if "--self-test" in sys.argv:
        planted = {}
        for name, kw, _, _ in ITEMS:
            i = ours.find(kw)
            seg_end = ours.find("\n\n", i)
            seg = ours[i:seg_end]
            # mutate one token inside the declaration's statement: first `Real.log` -> `Real.exp`, else `<` -> `≤`
            # (for the statement-only item the mutation must land in the statement, so use `<` there)
            m = seg.replace(" < ", " ≤ ", 1) if name == "littlewood" else seg.replace("Real.log", "Real.exp", 1)
            if m == seg:
                print(f"SELF-TEST BROKEN: no mutation site in {name}")
                return 1
            planted[name] = ours[:i] + m + ours[seg_end:]
        caught = set()
        for name, text in planted.items():
            print(f"-- plant {name}")
            if name in compare(text, fc_texts):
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
