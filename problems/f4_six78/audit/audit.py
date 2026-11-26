"""Axiom audit and build-failure controls for problems/f4_six78/lean. Run from anywhere:
    python3 audit.py              # exit 0 only if every check passes
    python3 audit.py --plant      # must exit 1: plants `theorem plantedSorry : False := sorryAx False false`
                                  # in Six78/Main.lean (no literal `sorry`, so only the axiom check can catch it)

1. Refuses `sorry`, `admit`, `native_decide`, `ofReduceBool`, `@[implemented_by]`, `@[extern]`, `axiom`,
   `debug.skipKernelTC` and `@[deprecated]` in Six78/*.lean.
2. `lake build`, then writes Audit.lean: `#print axioms` for every `theorem` in the sources (names read from the
   sources, so a new theorem cannot be left out) plus five planted controls, and runs it.
3. A theorem PASSES iff its axioms are a subset of {propext, Classical.choice, Quot.sound}; so a proof through
   `native_decide` (axiom `Lean.ofReduceBool`) FAILS, and `plant_native` shows that it does. Verdicts are compared
   as SETS of (name, verdict) with the expected set. Headline theorems must be among them.
4. Build-failure controls (each a file compiled against the built library; each MUST fail to compile):
   the 16-cycle check claimed true on the literal Exoo graph (which has 16-cycles), per vertex and whole;
   the 4- and 8-cycle checks claimed true on the cube Q3; a corrupted distance table claimed valid.
   The error text must name the `decide` failure, so a missing import cannot pass as a control.
5. Prints the sha256 of every source file, so the verdict is bound to these bytes."""
import hashlib, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
SRC = sorted((LEAN / "Six78").glob("*.lean"))
STD = {"propext", "Classical.choice", "Quot.sound"}
HEADLINE = {"Six78.six_cubic", "Six78.six_connected", "Six78.six_noCycles", "Six78.six_wiener",
            "Six78.six_pairwise_nonIso", "Six78.noCyc_sound", "Six78.dist_eq", "Six78.wiener_congr",
            "Six78.ctl_lit_has16", "Six78.ctl_lit_cyc16_17",
            "Six78.h82_main", "Six78.hamiltonianH82", "Six78.noCyclesH82", "Six78.ctl_H82p_chain"}
PLANTS = """
theorem plant_sorry : (1 : ℕ) = 2 := by sorry
axiom plant_ax : (1 : ℕ) = 2
theorem plant_axiom : (1 : ℕ) = 2 := plant_ax
theorem plant_indirect : (2 : ℕ) = 1 := plant_axiom.symm
theorem plant_native : (6 : ℕ) * 13 = 78 := by native_decide
theorem plant_clean : (1 : ℕ) + 1 = 2 := rfl
"""
EXPECT_PLANTS = {"plant_sorry": "FAIL", "plant_axiom": "FAIL", "plant_indirect": "FAIL", "plant_native": "FAIL",
                 "plant_clean": "PASS"}
FAIL_CONTROLS = {
    "lit16_vertex": "theorem x : Six78.cycAt Six78.Tlit 16 17 = true := by decide +kernel",
    "lit16_whole": "theorem x : Six78.noCyc 78 Six78.Tlit 16 = true := by decide +kernel",
    "q3_4": "theorem x : Six78.noCyc 8 Six78.Tq3 4 = true := by decide +kernel",
    "q3_8": "theorem x : Six78.noCyc 8 Six78.Tq3 8 = true := by decide +kernel",
    "dist_bad": "theorem x : Six78.distB 78 Six78.T0 Six78.D0up = true := by decide +kernel",
    "h82p_chain": "theorem x : (List.finRange 82).IsChain (Six78.graph 82 Six78.TH82p).Adj := by decide +kernel",
    "h82_cyc7": "theorem x : Six78.noCyc 82 Six78.TH82 7 = true := by decide +kernel",
}


def run(cmd, **kw):
    return subprocess.run(cmd, cwd=LEAN, capture_output=True, text=True, **kw)


def main():
    plant = "--plant" in sys.argv
    planted = LEAN / "Six78" / "Main.lean"
    original = planted.read_text()
    if plant:
        planted.write_text(original + "\ntheorem Six78.plantedSorry : False := sorryAx False false\n")
    try:
        return audit()
    finally:
        if plant:
            planted.write_text(original)


def audit():
    bad, names = [], []
    for f in SRC:
        text = f.read_text()
        print(hashlib.sha256(f.read_bytes()).hexdigest(), f.relative_to(LEAN.parent))
        for kw in (r"\bsorry\b", r"\badmit\b", r"native_decide", r"ofReduceBool", r"implemented_by", r"@\[extern",
                   r"^axiom ", r"skipKernelTC", r"@\[deprecated"):
            if re.search(kw, text, re.M):
                bad.append(f"{f.name}: forbidden `{kw}`")
        for m in re.finditer(r"^theorem\s+(\S+)", text, re.M):
            n = m.group(1)
            names.append(n if n.startswith("Six78.") else "Six78." + n)
    if bad:
        print("REFUSED:", *bad, sep="\n  ")
        print("VERDICT: FAIL (forbidden text)")
        return 1
    b = run(["lake", "build"])
    if b.returncode != 0:
        print(b.stdout[-3000:], b.stderr[-3000:])
        print("VERDICT: FAIL (build)")
        return 1
    audit_file = HERE / "Audit.lean"
    audit_file.write_text("import Six78\n" + PLANTS + "\n" +
                          "".join(f"#print axioms {n}\n" for n in names) +
                          "".join(f"#print axioms {n}\n" for n in EXPECT_PLANTS))
    r = run(["lake", "env", "lean", str(audit_file)])
    out = r.stdout + r.stderr
    (HERE / "audit.out").write_text(out)
    got = {}
    for m in re.finditer(r"'(\S+?)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out):
        ax = {a.strip() for a in (m.group(3) or "").split(",") if a.strip()}
        got[m.group(1)] = "PASS" if ax <= STD else "FAIL"
    want = {n: "PASS" for n in names} | EXPECT_PLANTS
    ok = set(got.items()) == set(want.items()) and HEADLINE <= set(names)
    for n in sorted(set(got) | set(want)):
        if got.get(n) != want.get(n):
            print(f"MISMATCH {n}: got {got.get(n)} want {want.get(n)}")
    print(f"theorems audited: {len(names)}; reports parsed: {len(got)}; plants {EXPECT_PLANTS}")
    # build-failure controls
    cdir = HERE / "controls"
    cdir.mkdir(exist_ok=True)
    for key, thm in FAIL_CONTROLS.items():
        f = cdir / f"Fail_{key}.lean"
        f.write_text("import Six78\nset_option maxRecDepth 100000\n" + thm + "\n")
        r = run(["lake", "env", "lean", str(f)])
        txt = r.stdout + r.stderr
        (cdir / f"Fail_{key}.out").write_text(txt)
        caught = r.returncode != 0 and re.search(r"decide", txt) is not None and "unknown" not in txt.lower()
        print(f"CONTROL {key}: {'FAILED as required' if caught else 'DID NOT FAIL'} (exit {r.returncode})")
        ok = ok and caught
    print("VERDICT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
