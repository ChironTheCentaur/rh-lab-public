#!/usr/bin/env python3
"""Generate controls/L3d2Plant.lean: each planted theorem is a REAL proof from ConnesCvS/EntryFreq.lean or
ConnesCvS/EntryFreqVals{1,2,3}.lean under a WRONG statement (one exact text mutation, asserted to apply exactly once),
plus RAW kernel checks of enclosures narrowed below what the computation gives (endpoints cut from the generated
Vals files, never typed). Lean must report an error inside each planted theorem and nowhere else
(controls/l3d2_plant.sh compares the sets of names). Run from the package root.
PRISTINE=1 writes the same blocks with no mutation (and the RAW checks at their true literals) to stdout's file
controls/L3d2Pristine.lean, which must compile with no error."""
import os, pathlib, re, sys
from fractions import Fraction
root = pathlib.Path(__file__).resolve().parent.parent
PRISTINE = os.environ.get("PRISTINE") == "1"


def blocks_of(modfile):
    lines = (root / "ConnesCvS" / modfile).read_text().splitlines()
    top = re.compile(r"(theorem|lemma|def|noncomputable def|structure|/-!|/--|end |open |namespace |set_option )")
    tops = [i for i, l in enumerate(lines) if top.match(l)]
    out = {}
    for s in tops:
        m = re.match(r"(?:theorem|lemma) (\w+)", lines[s])
        if not m:
            continue
        e = next((t for t in tops if t > s), len(lines))
        while e > s and lines[e - 1].strip() == "":
            e -= 1
        out[m.group(1)] = "\n".join(lines[s:e])
    return out


B = {k: "open Real Set LeanCert.Core LeanCert.Core.IntervalRat in\n" + v for k, v in blocks_of("EntryFreq.lean").items()}
V = {}
for s in (1, 2, 3):
    V.update({k: "open LeanCert.Core LeanCert.Core.IntervalRat in\n" + v
              for k, v in blocks_of(f"EntryFreqVals{s}.lean").items()})
B.update(V)
PLANTS = [  # (plant name, source theorem, old, new, what the wrong statement is)
    ("plant_invpos_sign", "mem_invPos", "x⁻¹ ∈ invPos I", "-x⁻¹ ∈ invPos I", "inverse of the wrong sign"),
    ("plant_DI_double", "mem_DI", "bj j ^ 2 + c ^ 2 ∈ DI C j", "bj j ^ 2 + 2 * c ^ 2 ∈ DI C j", "c^2 doubled"),
    ("plant_r1_shift", "mem_r1I", "r1 c j ∈ r1I C j", "r1 c (j + 1) ∈ r1I C j", "term index shifted"),
    ("plant_r2_double", "mem_r2I", "r2 c j ∈ r2I C j", "r2 (2 * c) j ∈ r2I C j", "frequency doubled"),
    ("plant_r3_shift", "mem_r3I", "r3 c j ∈ r3I C j", "r3 c (j + 1) ∈ r3I C j", "term index shifted"),
    ("plant_roundT_double", "mem_roundT", "x ∈ roundT k I", "2 * x ∈ roundT k I", "rounding of 2x"),
    ("plant_sum_extra", "mem_sumI", "∑ j ∈ Finset.range J, g j ∈ sumI k f J",
     "∑ j ∈ Finset.range (J + 1), g j ∈ sumI k f J", "one term too many"),
    ("plant_sub_shift", "mem_of_subI", "(hx : x ∈ I) : x ∈ K", "(hx : x ∈ I) : x + 1 ∈ K", "x + 1 in K"),
    ("plant_R3_nosum", "R3_mem", "(hS : ∑ j ∈ Finset.range J, r3 c j ∈ S)", "(hS : ∑ j ∈ Finset.range (J + 1), r3 c j ∈ S)",
     "sum hypothesis one term long"),
    ("plant_R2_shift", "R2_mem", "R2 c ∈ R2I J K C S", "R2 (c + 1) ∈ R2I J K C S", "frequency shifted"),
    ("plant_R1_doubled", "R1_mem", "R1 c ∈ R1I J K k1 k2 C S", "2 * R1 c ∈ R1I J K k1 k2 C S", "R1 doubled"),
    ("plant_Cn_shift", "cc_mem_Cn", "cc (Real.log 2) n ∈ Cn k n", "cc (Real.log 2) (n + 1) ∈ Cn k n", "frequency shifted"),
    ("plant_ok3_shift", "R3_of_ok", "R3 (cc (Real.log 2) n) ∈ E", "R3 (cc (Real.log 2) (n + 1)) ∈ E", "frequency shifted"),
    ("plant_ok2_shift", "R2_of_ok", "R2 (cc (Real.log 2) n) ∈ E", "R2 (cc (Real.log 2) (n + 1)) ∈ E", "frequency shifted"),
    ("plant_ok1_shift", "R1_of_ok", "R1 (cc (Real.log 2) n) ∈ E", "R1 (cc (Real.log 2) (n + 1)) ∈ E", "frequency shifted"),
    ("plant_val_R3", "R3_20", "R3 (cc (Real.log 2) 20) ∈", "R3 (cc (Real.log 2) 19) ∈", "R3 enclosure of c_20 claimed for c_19"),
    ("plant_val_R2", "R2_7", "R2 (cc (Real.log 2) 7) ∈", "R2 (cc (Real.log 2) 8) ∈", "R2 enclosure of c_7 claimed for c_8"),
    ("plant_val_R1", "R1_0", "R1 (cc (Real.log 2) 0) ∈", "R1 (cc (Real.log 2) 1) ∈", "R1 enclosure of c_0 claimed for c_1"),
]


def lit(s, n):
    """The two endpoints of E{s}_{n}, as Fractions, cut from the generated Vals file."""
    txt = (root / "ConnesCvS" / f"EntryFreqVals{s}.lean").read_text()
    m = re.search(rf"def E{s}_{n} : IntervalRat := mkI \((-?\d+)(?: / (\d+))? : ℚ\) \((-?\d+)(?: / (\d+))? : ℚ\)", txt)
    assert m, (s, n)
    return Fraction(int(m.group(1)), int(m.group(2) or 1)), Fraction(int(m.group(3)), int(m.group(4) or 1))


def q(x):
    return f"({x.numerator} / {x.denominator} : ℚ)"


ARGS = {1: ("ok1", "40 1000 12 21 10"), 2: ("ok2", "40 1000 6"), 3: ("ok3", "40 1000")}
txt1 = (root / "ConnesCvS" / "EntryFreqVals1.lean").read_text()
for s, (ok, args) in ARGS.items():  # the RAW checks below must use the real parameters
    assert f": {ok} {args} " in (root / "ConnesCvS" / f"EntryFreqVals{s}.lean").read_text(), (s, ok, args)
RAW = []
for pname, s, n, how in [("plant_narrow_R1", 1, 10, "lo"), ("plant_narrow_R2", 2, 13, "hi"), ("plant_narrow_R3", 3, 20, "lo")]:
    lo, hi = lit(s, n)
    mid = (lo + hi) / 2
    nlo, nhi = (mid, hi) if how == "lo" else (lo, mid)
    if PRISTINE:
        nlo, nhi = lo, hi
    ok, args = ARGS[s]
    RAW.append((pname, f"theorem {pname} : {ok} {args} {n} (mkI {q(nlo)} {q(nhi)}) = true := by decide +kernel",
                f"E{s}_{n} with its {how} end moved to the midpoint (half as wide as computed)"))
out = ["import ConnesCvS", "",
       "/-! PLANTED CONTROL (generated by controls/gen_l3d2_plant.py; do not edit by hand): real proofs under",
       "wrong statements. Every theorem below MUST fail to elaborate. -/" if not PRISTINE else
       "PRISTINE COPY of the planted blocks with no mutation: MUST compile with no error. -/", "",
       "namespace L3d2Plant",
       "open ConnesCvS ConnesCvS.SineForm ConnesCvS.EntrySeries ConnesCvS.EntryTail ConnesCvS.EntryConst",
       "open ConnesCvS.EntryInterval ConnesCvS.EntryFreq ConnesCvS.EntryFreqVals", "",
       "set_option maxRecDepth 100000", ""]
for pname, srcname, old, new, why in PLANTS:
    b = B[srcname]
    n = b.count(old)
    if n != 1:
        sys.exit(f"mutation for {pname} matches {n} times in {srcname}")
    if not PRISTINE:
        b = b.replace(old, new)
    b = re.sub(r"^(theorem|lemma) \w+", "theorem " + pname, b, count=1, flags=re.M)
    out += [f"-- {why}", b, ""]
for pname, text, why in RAW:
    out += [f"-- {why}", "open LeanCert.Core LeanCert.Core.IntervalRat in", text, ""]
out += ["end L3d2Plant", ""]
name = "L3d2Pristine.lean" if PRISTINE else "L3d2Plant.lean"
(root / "controls" / name).write_text("\n".join(out))
print(len(PLANTS) + len(RAW), "plants" if not PRISTINE else "pristine blocks")
