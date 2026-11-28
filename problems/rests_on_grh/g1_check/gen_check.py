"""Generate G1Check.lean: each of the 9 _onGRH statements, cut verbatim from SectionA.lean, re-proved by its RH-free
theorem. Imports LeanClassics only (no GRH / Main). Optional --plant writes G1Plant.lean with `<` flipped in one."""
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
terms = {
 "frequently_Li_add_lt_primeCounting_onGRH": "(LeanClassics.PiLiIngham.primeCounting_sub_Li_add_sign_changes a).1",
 "frequently_Li_lt_primeCounting_onGRH": "LeanClassics.PiLiIngham.primeCounting_sub_Li_sign_changes.1",
 "frequently_Li_add_sqrt_lt_primeCounting_onGRH": "(LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm K).1",
 "frequently_primeCounting_lt_Li_sub_sqrt_onGRH": "(LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm K).2",
 "frequently_rate_onGRH": "LeanClassics.PiLiRate.frequently_rate",
 "frequently_rate_lower_onGRH": "LeanClassics.PiLiRateLower.frequently_rate_lower",
 "exists_theta_gt_rate_sq_onGRH": "LeanClassics.LittlewoodELI2.exists_theta_gt_rate_sq hE",
 "exists_theta_lt_rate_sq_onGRH": "LeanClassics.LittlewoodELI3.exists_theta_lt_rate_sq hE",
 "theta_gt_rate_sq_sharp_onGRH": "LeanClassics.SharpLittlewood.theta_gt_rate_sq_sharp hE hc0 hc",
}
plant = "--plant" in sys.argv
sections = re.findall(r"^section\n(.*?)^end\n", src, flags=re.M | re.S)
out = ["import LeanClassics", "", "open Filter Topology Asymptotics Complex", "", "namespace G1Check", ""]
found = []
for sec in sections:
    opens = [l for l in sec.splitlines() if l.startswith("open ")]
    decls = re.findall(r"^theorem (\S+)(.*?) :=\n  (.*?)$", sec, flags=re.M | re.S)
    body = []
    for name, stmt, old in decls:
        if name not in terms: continue
        assert "riemannHypothesis" in old, name
        s = stmt
        if plant and name == "frequently_rate_onGRH":
            assert s.count(" < ") == 1; s = s.replace(" < ", " > ")
        body.append(f"theorem {name.replace('_onGRH','_free')}{s} :=\n  {terms[name]}\n")
        found.append(name)
    if body:
        out += ["section"] + opens + body + ["end", ""]
out += ["end G1Check", ""]
if not plant:
    out[-1:] = [f"#print axioms G1Check.{n.replace('_onGRH','_free')}" for n in terms] + [""]
assert sorted(found) == sorted(terms), (sorted(set(terms) - set(found)))
sys.stdout.write("\n".join(out))
