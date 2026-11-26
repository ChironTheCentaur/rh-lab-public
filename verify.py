#!/usr/bin/env python3
"""Build every package this repository lists and audit its axioms. Run from the repository root:

    python3 verify.py                    # every package in PACKAGES, in order
    python3 verify.py problems/xi_turan  # one package
    python3 verify.py --self-test        # the checker's own planted test, no Lean needed
    python3 verify.py --force            # re-run packages that already passed

Checkpoints: each package's result is saved in .verify/<package>.json as soon as it finishes, keyed by the sha256 of
the package's tracked inputs. A rerun skips a package whose saved result PASSED on identical inputs, so a fix to one
package resumes there; Lake keeps finished .olean files, so a failed package also resumes mid-build.

For each package it runs `lake build`, then

  * `lake env lean AxiomAudit.lean` must PASS: the set of names reported equals the set of `#print axioms` lines,
    each reported once, and every axiom set is a subset of {propext, Classical.choice, Quot.sound};
  * `lake env lean PlantedSorry.lean` must FAIL for EVERY name it prints (a planted `sorry` or extra axiom). If the
    control passes, the audit cannot see what it exists to see, and the package is reported FAIL.

The verdict comes from the `#print axioms` text, never from Lean's exit code: Lean exits 0 on a theorem that depends
on `sorry`. Results go to VERIFY_RESULT.json with the sha256 of every audited file.
"""
import hashlib, json, os, re, subprocess, sys, time

# The packages the README names, one per line, written by the export (PACKAGES.txt at the repository root).
PACKAGES = [l.strip() for l in open("PACKAGES.txt") if l.strip()] if os.path.exists("PACKAGES.txt") else []
# Steps a package needs before `lake build` (generated, uncommitted inputs): package -> [(cmd, cwd relative to pkg)].
PRE = {"problems/speiser_iff": [(["lake", "env", "true"], "../speiser"), (["bash", "setup_zeta23.sh"], ".")]}
# Round 2: packages whose Lake project sits in a subdirectory and whose own audit script judges them (each script
# compares SETS of (name, verdict), planted defects included, and prints the given line only on an exact match).
SCRIPTED = {
    "problems/graph_classics": ("lean", ["python3", "-I", "../audit/audit.py"], r"^AUDIT OK: \d+ theorems PASS, 4 planted defects FAIL"),
    "problems/f4_six78": ("lean", ["python3", "-I", "../audit/audit.py"], r"^VERDICT: PASS$"),
}
# Round 2: certificate packages with no Lean. Each command's own exit status is its verdict (documented in the
# package); every listed line must appear in the output. A package whose tools are missing is SKIPPED, never PASS.
DATA = {
    "problems/rh_shortint": {"needs": ["python3 -c 'import flint'"], "steps": [
        ("rung1", ["sha256sum", "-c", "SHA256SUMS"], r": OK$"),
        ("rung1", ["python3", "-I", "cert.py", "f_a3611_h40.json", "11987/10000", "20"], None),
        ("rung1", ["python3", "-I", "cert.py", "f_a4_h40.json", "11745/10000", "20"], None),
        ("rung3", ["sha256sum", "-c", "SHA256SUMS"], r": OK$"),
        ("rung3", ["python3", "-I", "cert_dual.py", "gd_a3611.json", "12477/10000", "10"], None),
        ("rung3", ["python3", "-I", "cert_dual.py", "gd_a4.json", "12277/10000", "10"], None),
        # Round 3: rung 3 tightened (rung3/tight/RESULT.md "Verify" block); the claim line and the 9/9 planted
        # controls are required in the output, not just exit 0.
        ("rung3", ["sha256sum", "-c", "tight/SHA256SUMS"], r": OK$"),
        ("rung3", ["python3", "-I", "cert_dual.py", "tight/gt9_a3611.json", "12246/10000", "10"], r"^claim sup\|G\| <= .*: PASS$"),
        ("rung3", ["python3", "-I", "cert_dual.py", "tight/gt9_a4.json", "12005/10000", "10"], r"^claim sup\|G\| <= .*: PASS$"),
        ("rung3", ["python3", "-I", "controls_dual.py", "tight/gt9_a3611.json", "1.2246", "1.1987"], r"^9/9 controls as expected"),
        ("rung3", ["python3", "-I", "controls_dual.py", "tight/gt9_a4.json", "1.2005", "1.1745"], r"^9/9 controls as expected")]},
    "problems/cubic_cages": {"needs": ["test -x \"$CADICAL\"", "test -x \"$DRATTRIM\"", "python3 -c 'import pysat, networkx'"], "steps": [
        (".", ["bash", "recheck.sh", "none_n22_g7"], r"RECHECK PASS none_n22_g7"),
        (".", ["bash", "recheck.sh", "unique_n10_g5", "petersen"], r"RECHECK PASS unique_n10_g5"),
        (".", ["bash", "recheck.sh", "unique_n14_g6", "heawood"], r"RECHECK PASS unique_n14_g6"),
        (".", ["bash", "recheck.sh", "unique_n24_g7", "mcgee"], r"RECHECK PASS unique_n24_g7"),
        (".", ["bash", "recheck.sh", "unique_n30_g8", "tutte8"], r"RECHECK PASS unique_n30_g8")]},
}
STANDARD = frozenset({"propext", "Classical.choice", "Quot.sound"})
_DEP = re.compile(r"^'(?P<name>[^\n]+)' depends on axioms: \[(?P<ax>[^\]]*)\]", re.M)
_NONE = re.compile(r"^'(?P<name>[^\n]+)' does not depend on any axioms", re.M)
_ERR = re.compile(r"(^|:\d+:\d+: )error\b", re.M)
_ASK = re.compile(r"^#print axioms[ \t]+(\S+)[ \t]*$", re.M)


def requested(src):
    return _ASK.findall(src.replace("\r\n", "\n"))


def parse(out):
    out = out.replace("\r\n", "\n")
    seen = {}
    for m in _DEP.finditer(out):
        seen.setdefault(m.group("name"), []).append(
            frozenset(a.strip() for a in m.group("ax").replace("\n", " ").split(",") if a.strip()))
    for m in _NONE.finditer(out):
        seen.setdefault(m.group("name"), []).append(frozenset())
    return seen, [l for l in out.splitlines() if _ERR.search(l)]


def strip_ns(name):
    return name.split(".")[-1]


INFILE_PLANT = re.compile(r"^Plants\.")   # controls planted inside AxiomAudit.lean itself: they must FAIL


def judge_audit(src, out, rc):
    """AxiomAudit.lean: every requested name is reported once; names in namespace `Plants.` are in-file controls and
    must each depend on a non-standard axiom; every other name must use only the standard axioms."""
    want = requested(src)
    seen, errs = parse(out)
    why = []
    if not want:
        why.append("no #print axioms lines: an audit of nothing cannot pass")
    if rc != 0:
        why.append(f"lean rc={rc}")
    if errs:
        why.append(f"error: {errs[0][:160]}")
    reports = dict(seen)
    if len(reports) != len(set(want)):
        why.append(f"{len(set(want))} names requested, {len(reports)} reported")
    unmatched = [w for w in set(want) if w not in reports and not any(r.endswith("." + w) for r in reports)]
    if unmatched:
        why.append(f"not reported: {sorted(unmatched)[:5]}")
    real = 0
    for n, sets in reports.items():
        if len(set(sets)) > 1:
            why.append(f"{n}: conflicting reports")
        u = frozenset().union(*sets)
        if INFILE_PLANT.search(n):
            if u <= STANDARD:
                why.append(f"in-file control {n} PASSED the axiom check (the audit cannot see what it exists to see)")
        else:
            real += 1
            if not u <= STANDARD:
                why.append(f"{n}: {sorted(u - STANDARD)}")
    return (not why), why, real


def judge_plant(src, out):
    """Every planted name must be reported, and each must depend on something outside STANDARD."""
    want = set(requested(src))
    seen, _ = parse(out)
    if not want:
        return False, ["plant file requests no names"]
    caught = {n for n, sets in seen.items() if not frozenset().union(*sets) <= STANDARD}
    missed = [w for w in want if not any(c == w or c.endswith("." + w) or c.endswith(w) for c in caught)]
    return (not missed and len(caught) >= len(want)), ([f"plant not caught: {missed}"] if missed else [])


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def run(cmd, cwd, log):
    t = time.time()
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    with open(log, "a") as f:
        f.write(f"$ {' '.join(cmd)}  (cwd {cwd}, rc {p.returncode}, {time.time() - t:.0f}s)\n{p.stdout}{p.stderr}\n")
    return p.returncode, p.stdout + p.stderr


def verify_data(pkg, log):
    r = {"package": pkg, "pass": False, "kind": "certificate"}
    for need in DATA[pkg]["needs"]:
        if subprocess.run(["bash", "-c", need]).returncode != 0:
            r.update(skipped=True, why=[f"SKIPPED: tool check failed: {need}"])
            return r
    why = []
    for cwd, cmd, line in DATA[pkg]["steps"]:
        rc, out = run(cmd, os.path.join(pkg, cwd), log)
        if rc != 0:
            why.append(f"{' '.join(cmd)}: rc {rc}")
        elif line and not re.search(line, out, re.M):
            why.append(f"{' '.join(cmd)}: no line {line!r}")
    r.update(why=why, pass_=not why)
    r["pass"] = r.pop("pass_")
    return r


def verify_scripted(pkg, log):
    sub, cmd, line = SCRIPTED[pkg]
    root = os.path.join(pkg, sub)
    r = {"package": pkg, "pass": False, "kind": "scripted audit"}
    run(["lake", "exe", "cache", "get"], root, log)
    rc, out = run(cmd, root, log)
    ok = rc == 0 and re.search(line, out, re.M) is not None
    r.update(audit_rc=rc, why=[] if ok else [f"audit script rc {rc} or no line {line!r}: " + out[-400:]], pass_=ok)
    r["pass"] = r.pop("pass_")
    return r


def verify(pkg, log):
    if pkg in DATA:
        return verify_data(pkg, log)
    if pkg in SCRIPTED:
        return verify_scripted(pkg, log)
    r = {"package": pkg, "pass": False}
    man = json.load(open(os.path.join(pkg, "lake-manifest.json")))
    if any(e["name"] == "mathlib" for e in man["packages"]):
        run(["lake", "exe", "cache", "get"], pkg, log)   # speed only; a failed download just builds from source
    for cmd, cwd in PRE.get(pkg, []):
        rc, out = run(cmd, os.path.normpath(os.path.join(pkg, cwd)), log)
        if rc != 0:
            r["why"] = [f"setup step {cmd} failed: " + out[-400:]]
            return r
    rc, out = run(["lake", "build"], pkg, log)
    r["build_rc"] = rc
    if rc != 0:
        r["why"] = ["lake build failed: " + out[-400:]]
        return r
    a = os.path.join(pkg, "AxiomAudit.lean")
    p = os.path.join(pkg, "PlantedSorry.lean")
    rc, out = run(["lake", "env", "lean", "AxiomAudit.lean"], pkg, log)
    ok_a, why_a, n = judge_audit(open(a).read(), out, rc)
    _, outp = run(["lake", "env", "lean", "PlantedSorry.lean"], pkg, log)
    ok_p, why_p = judge_plant(open(p).read(), outp)
    r.update(audited_names=n, audit_pass=ok_a, plant_caught=ok_p, why=why_a + why_p,
             sha256={"AxiomAudit.lean": sha(a), "PlantedSorry.lean": sha(p)}, pass_=ok_a and ok_p)
    r["pass"] = r.pop("pass_")
    return r


def self_test():
    src = "#print axioms a\n#print axioms b\n"
    good = "'a' depends on axioms: [propext,\n Classical.choice]\n'b' does not depend on any axioms\n"
    cases = {
        "good passes": judge_audit(src, good, 0)[0] is True,
        "sorry fails": judge_audit(src, good.replace("propext", "sorryAx"), 0)[0] is False,
        "missing name fails": judge_audit(src, "'a' depends on axioms: [propext]\n", 0)[0] is False,
        "extra axiom fails": judge_audit(src, good.replace("propext", "myAxiom"), 0)[0] is False,
        "error fails": judge_audit(src, good + "x.lean:1:2: error: boom\n", 0)[0] is False,
        "empty audit fails": judge_audit("", "", 0)[0] is False,
        "in-file plant failing is fine": judge_audit(src + "#print axioms Plants.p\n", good + "'Plants.p' depends on axioms: [sorryAx]\n", 0)[0] is True,
        "in-file plant passing fails": judge_audit(src + "#print axioms Plants.p\n", good + "'Plants.p' depends on axioms: [propext]\n", 0)[0] is False,
        "plant caught": judge_plant("#print axioms p\n", "'p' depends on axioms: [sorryAx]\n")[0] is True,
        "plant missed": judge_plant("#print axioms p\n", "'p' depends on axioms: [propext]\n")[0] is False,
        "plant unreported": judge_plant("#print axioms p\n", "")[0] is False,
        "scripted line required": re.search(SCRIPTED["problems/graph_classics"][2], "AUDIT OK: 1657 theorems PASS, 4 planted defects FAIL, 1 planted clean PASS", re.M) is not None
            and re.search(SCRIPTED["problems/graph_classics"][2], "AUDIT OK: 1657 theorems PASS, 3 planted defects FAIL", re.M) is None,
        "f4 line exact": re.search(SCRIPTED["problems/f4_six78"][2], "VERDICT: PASS", re.M) is not None
            and re.search(SCRIPTED["problems/f4_six78"][2], "VERDICT: FAIL", re.M) is None,
    }
    for k, v in cases.items():
        print(("ok   " if v else "FAIL ") + k)
    print("SELF-TEST", "PASS" if all(cases.values()) else "FAIL")
    return 0 if all(cases.values()) else 1


def inputs_sha(pkg):
    """sha256 of the EXPORT_MANIFEST.sha256 lines for problems/ (every package source, path dependencies included)
    plus verify.py. Top-level docs are not inputs, so editing the README keeps the checkpoints."""
    h = hashlib.sha256(pkg.encode() + b"\0" + open(__file__, "rb").read())
    with open("EXPORT_MANIFEST.sha256", "rb") as f:
        for line in f:
            if line.split(b"  ", 1)[-1].startswith(b"problems/"):
                h.update(line)
    return h.hexdigest()


def main(argv):
    if argv[:1] == ["--self-test"]:
        return self_test()
    force = "--force" in argv
    argv = [a for a in argv if a != "--force"]
    pkgs = argv or PACKAGES
    if not pkgs:
        print("VERIFY FAIL: no packages (PACKAGES.txt missing or empty)")
        return 1
    log = os.path.abspath("VERIFY_LOG.txt")
    res = []
    for p in pkgs:
        print(f"== {p}", flush=True)
        ck = os.path.join(".verify", p.replace("/", "__") + ".json")
        key = inputs_sha(p)
        if not force and os.path.exists(ck):
            old = json.load(open(ck))
            if old.get("pass") and old.get("inputs_sha256") == key:
                print("   PASS (checkpoint, inputs unchanged)", flush=True)
                res.append(old)
                continue
        r = verify(p, log)
        r["inputs_sha256"] = key
        r["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        os.makedirs(".verify", exist_ok=True)
        json.dump(r, open(ck, "w"), indent=1)
        res.append(r)
        print(f"   {'PASS' if r['pass'] else 'FAIL'}  names={r.get('audited_names')}  {r.get('why')}", flush=True)
    manifest = "EXPORT_MANIFEST.sha256"
    out = {"packages": res, "all_pass": all(r["pass"] for r in res) and len(res) == len(pkgs),
           "export_manifest_sha256": sha(manifest) if os.path.exists(manifest) else None}
    json.dump(out, open("VERIFY_RESULT.json", "w"), indent=1)
    print("VERIFY", "PASS" if out["all_pass"] else "FAIL", f"({sum(r['pass'] for r in res)}/{len(pkgs)} packages)")
    return 0 if out["all_pass"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
